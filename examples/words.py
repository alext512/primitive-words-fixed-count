"""Cross-check the application to runs independently of the signed test suite."""
from itertools import product
from pathlib import Path
from runpy import run_path
from time import process_time

if not __debug__:
    raise SystemExit("Use assertions")
start = process_time()
source = run_path(str(Path(__file__).with_name("check.py")))
counts = [0, 0]


def check(w):
    # Literal power test on the word, without decomposing it first.
    m = len(w)
    primitive = all(m % d or w[:d] * (m // d) != w for d in range(1, m))
    runs = [len(t) for t in w.split("A")[1:]]
    n = len(runs)
    assert w == "".join("A" + "B" * k for k in runs)
    primes = {p for p in range(2, n + 1)
              if n % p == 0 and all(p % d for d in range(2, p))}
    signs = [k + 1 for k in runs]
    assert source["property_holds"](signs, primes) == primitive
    if primitive:
        witness = source["construct"](signs, primes)
        branch = source["compile_test"](n, primes, witness)
        assert source["replay"](signs, branch)
        for p in primes:
            assert not source["replay"](signs[:n // p] * p, branch)
    return primitive


assert check('AABB') and not check('ABAB')
assert check(''.join('A' + 'B'*k for k in (1, 0, 2, 0, 1, 1)))
for m in range(1, 14):
    for letters in product("AB", repeat=m-1):
        counts[check("A" + "".join(letters))] += 1
print("Through length 13, powers and primitive words", counts)
for n in (210, 420, 2310):
    # Sum of lists of smaller periods, with a different factor needed at each shift.
    pp = [p for p in (2, 3, 5, 7, 11) if n % p == 0]
    periods = [4 if p == 2 and n % 4 == 0 else p for p in pp]
    terms = [sum(i % p == 0 for p in periods) for i in range(n)]
    word = "".join("A" + "B" * k for k in terms)
    assert check(word)
    assert all(not check("".join("A" + "B" * k for k in terms[:n//p]) * p) for p in pp)
    print("Separators", n, "length", len(word), "forced powers", len(pp))
print("CPU", process_time() - start)
