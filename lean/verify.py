"""Verify the frozen grammar proofs with the pinned Lean release and Python 3.11+."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
MANIFEST = "53a6d2ff4cefe551c35a8525a3ff563649dafb6f27b701aac2ce23c5e7d0024e"
LEAN = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KEY = {"PR034V9." + name for name in
       ("fixed_grammar", "signed_grammar", "Consumer.exact_fixed", "Consumer.exact_signed")}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    path = ROOT / "SHA256SUMS"
    require(digest(path) == MANIFEST, "Wrong SHA256SUMS. Check the revision and LF endings.")
    files = {}
    for row in path.read_text(encoding="ascii").splitlines():
        checksum, name = row.split("  ")
        require(re.fullmatch(r"(?:PR034V9/)?[a-zA-Z0-9._-]+", name)
                and ".." not in name and name not in files, f"Bad filename {name}")
        files[name] = checksum
    actual = {f.relative_to(ROOT).as_posix() for f in (ROOT / "PR034V9").rglob("*.lean")}
    actual.update(f.name for f in ROOT.glob("*.lean"))
    require(len(files) == 100 and actual == {f for f in files if f.endswith(".lean")},
            "Unexpected file list")
    return files


def check(directory, files):
    for name, checksum in files.items():
        require(digest(directory / name) == checksum, f"Hash mismatch for {name}")


def prepare(directory, files):
    for name in files:
        dest = directory / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, dest)
    check(directory, files)
    need = re.compile(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|partial|opaque|"
                      r"implemented_by|extern|run_tac)\b")
    proof = [f for f in files if f.endswith(".lean") and f != "Replay.lean"]
    for name in proof:
        require(not need.search((directory / name).read_text(encoding="utf-8")),
                f"Inspect proof source {name}")
    pin = (directory / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(pin == "leanprover/lean4:v4.24.0", "Wrong toolchain pin")
    require(json.loads((directory / "lake-manifest.json").read_bytes())["packages"] == [],
            "Unexpected package dependency")
    print(f"{len(files)} hashes match. Scanned {len(proof)} proof and audit files.", flush=True)


def check_output(audit, replay):
    profiles = {}
    for line in audit.splitlines():
        match = re.fullmatch(r"'(PR034V9\..+?)' (?:does not depend on any axioms|"
                             r"depends on axioms: \[(.*)\])", line.strip())
        if match:
            name, deps = match.groups()
            values = set(deps.split(", ")) if deps else set()
            require(name not in profiles and values <= ALLOWED, f"Inspect axiom list for {name}")
            profiles[name] = values
    require(len(profiles) == 197 and all(profiles.get(n) == ALLOWED for n in KEY),
            "Missing audit or unexpected theorem assumptions")
    done = re.findall(r"^Kernel replay passed for (PR034V9\..+)\.$", replay, re.MULTILINE)
    require(len(done) == 197 and set(done) == profiles.keys(), "Replay target mismatch")
    for line in ("Found 1275 theorem declarations across 95 project modules.",
                 "Rechecking 4416 declarations including dependencies."):
        require(line in replay.splitlines(), f"Missing replay result {line}")


def verify(directory, toolchain):
    env = os.environ.copy()
    if toolchain:
        env["PATH"] = str(toolchain.resolve(strict=True)) + os.pathsep + env["PATH"]
    env["LEAN_NUM_THREADS"] = "2"
    env.pop("LEAN_PATH", None)

    def call(program, *args):
        path = shutil.which(program, path=env["PATH"])
        require(path, f"Missing {program}. Install the pinned Lean distribution first.")
        print("+", program, *args, flush=True)
        result = subprocess.run([path, *args], env=env, cwd=directory, encoding="utf-8",
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = result.stdout
        print(output, end="", flush=True)
        require(not result.returncode, f"{program} exited with code {result.returncode}")
        require(not re.search(r"PANIC at |^(?:warning|error|uncaught exception):",
                              output, re.MULTILINE), f"Diagnostic from {program}")
        return output

    call("lean", "--version")
    call("lake", "--version")
    require(call("lean", "--githash").strip() == LEAN, "Wrong Lean commit")
    require(not (directory / ".lake").exists(), "Expected an empty build directory")
    call("lake", "--wfail", "--no-cache", "--rehash", "build")
    opts = ("env", "lean", "--trust=0", "-DwarningAsError=true")
    audit = call("lake", *opts, "-o", ".lake/build/lib/lean/Audit.olean", "Audit.lean")
    replay = call("lake", *opts, "--run", "Replay.lean")
    check_output(audit, replay)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain-bin", type=Path, help="directory containing lean and lake")
    parser.add_argument("--scratch", type=Path, help="existing parent for the temporary build")
    parser.add_argument("--sources-only", action="store_true", help="skip Lean and kernel replay")
    args = parser.parse_args()
    start = time.monotonic()
    files = sources()
    with tempfile.TemporaryDirectory(prefix="primitive-", dir=args.scratch) as work:
        directory = Path(work).resolve()
        prepare(directory, files)
        if args.sources_only:
            print("Source checks only. Lean was not run.")
            return
        verify(directory, args.toolchain_bin)
        check(directory, files)
    print(f"Build, 197 axiom checks, replay and final hashes passed in {time.monotonic()-start:.1f}s.")


if __name__ == "__main__":
    main()
