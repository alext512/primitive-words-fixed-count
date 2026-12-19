# Verifying the two grammars

The [statements](PR034V9/Statements.lean) and [proof guide](GUIDE.md) are starting points for checking the match to the [paper](../paper/manuscript.md). The namespace `PR034V9` is retained so the reviewed Lean inputs remain byte-identical.

## Run a fresh verification

Use Python 3.11 or later and the full [Lean 4.24.0 release](https://github.com/leanprover/lean4/releases/tag/v4.24.0), including Lake and the standard library. The [toolchain file](lean-toolchain) selects `leanprover/lean4:v4.24.0`. The verifier checks the Lean commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. There are no additional [Lake packages](lake-manifest.json) or Python dependencies.

From this directory run

~~~sh
python -I -B -X utf8 verify.py
~~~

If your Python command is `python3`, use that name. For an offline run, point to the `bin` directory of an already installed distribution. This bypasses any need for a toolchain manager to obtain the release. You can also choose an existing writable parent for the temporary build.

~~~sh
python -I -B -X utf8 verify.py --toolchain-bin "/path/to/lean/bin" --scratch "/path/to/scratch"
~~~

The [Python verifier](verify.py) uses a new directory and two Lean workers. Keep LF line endings, including on Windows. The repository attributes set this for Git checkouts. The temporary directory is discarded on exit. To check hashes and scan sources alone, add `--sources-only`. That option skips the proof.

An alternative is the original [PowerShell verifier](verify.ps1), requiring PowerShell 7.3 or later and the same installed Lean release. From this directory use `pwsh -NoProfile -File ./verify.ps1`. It also accepts `-ToolchainBin` and `-ScratchRoot`. It performs the same clean Lean commands, with a different set of wrapper checks. The Python script additionally pins the manifest itself and compares the sets of names in the audit and replay.

## What to inspect

| Source | Role |
| --- | --- |
| [Statements.lean](PR034V9/Statements.lean) | `fixed_grammar` and `signed_grammar` quantify over all words and put one finite list of short rules before the input. |
| [Productions.lean](PR034V9/Productions.lean) and [Leftmost.lean](PR034V9/Leftmost.lean) | Leftmost derivations and the conversion from finite parses. |
| [SignedLists.lean](PR034V9/SignedLists.lean) and [Fixed.lean](PR034V9/Fixed.lean) | Concrete lists, totals, modular shifts, proper powers and run counts. |
| [Audit.lean](Audit.lean) | Cross-checks using literal blocks and indexed input lists, concrete examples, and named axiom lists. `Consumer.exact_signed` starts from a list of the designated length. Cite `signed_grammar` for the whole encoded language and rule-length guarantee. |
| [Replay.lean](Replay.lean) | Separate audit executable. It traverses dependencies, rejects unapproved axioms, checks the standard axiom types and replays declarations into a fresh kernel environment. |

For a direct inspection of the Lean steps, the two wrappers run the following in a fresh copy of the files listed in [SHA256SUMS](SHA256SUMS). These commands alone omit the wrapper's integrity checks.

~~~sh
lean --version
lake --version
lean --githash
lake --wfail --no-cache --rehash build
lake env lean --trust=0 -DwarningAsError=true -o .lake/build/lib/lean/Audit.olean Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean
~~~

## Expected evidence

The [complete recorded run](verification.txt) used Windows x86-64, CPython 3.11.9 and Lean 4.24.0. Build order and durations can differ. It completed 96 Lake jobs. The audit and replay cover the same 197 named targets. For each grammar and both consumer checks the axiom set is exactly `propext`, `Classical.choice` and `Quot.sound`. No other axioms occur in the checked dependency closure.

~~~text
Found 1275 theorem declarations across 95 project modules.
Rechecking 4416 declarations including dependencies.
Replayed 4414 entries in 158 checked module batches.
~~~

The two counts differ because Lean handles quotient primitives together. The replay verifies all 4,416 resulting declaration types, including those primitives. Look for `Kernel replay passed` for both `PR034V9.fixed_grammar` and `PR034V9.signed_grammar`, a final success message and a zero exit status.

The proof relies on Lean's kernel and the standard axioms above. The source manifest checks that the inputs match the reviewed edition. A human reader must still check that the formal statements capture the intended claim. Classical choice is used in assembling finitely many realizable sign records. The result is a grammar existence theorem.
