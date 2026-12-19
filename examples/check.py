"""Construct, validate and replay certificates for the fixed-count theorem. Python 3.11.

All masks and comparisons use zero-based cyclic positions. The second half of
this file checks certificate syntax and replays its tests without recomputing
any boundary choices, active components, or private directions.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from math import isqrt, prod
from random import Random
from time import process_time


def rot(x, k):
    k %= len(x)
    return x[k:] + x[:k]


def sign(t):
    return int(t > 0) - int(t < 0)


def fails(x, p):
    assert len(x) % p == 0
    return x != rot(x, len(x) // p)


def boundary(x, h, s):
    v = rot(x, s)
    return [sum(v[i:i + h]) for i in range(0, len(x), h)]


def axes(r, sizes):
    """List a union of the two coordinate subgroups with multiplicities."""
    a = sizes[0]
    if r % a == 0:
        return list(range(a)) * (r // a)
    for j in sizes[1:]:
        if r >= j and (r - j) % a == 0:
            return list(range(0, a*j, a)) + list(range(a)) * ((r - j) // a)
    raise ValueError((r, sizes))


ROWS = ('DDEEBCG', 'DEEABFG', 'EEADFBG', 'EADDGHC', 'ADDEIGB')
TRIPLES = dict(zip("ABCDEFGHI", [
    (-4, 2, 2), (-3, 1, 2), (-3, 2, 1), (1, -3, 2), (1, 2, -3),
    (2, -3, 1), (2, -1, -1), (2, 1, -3), (2, 2, -4)], strict=True))


def saturated(S, q):
    """Integer coefficients and common positive scale from Sections 9-11."""
    R = sorted(set(S) - {q})
    assert q in S and q >= 3
    if q in (3, 5) and 2 not in S:
        # Distinguish the three axes by using an actual tuple for each value.
        # 3t, 3t+5 and 3t+7 suffice for all eligible primes.
        coordinates = {}
        for r in R:
            j = (0, 7, 5)[r % 3]
            assert r >= j
            extra = [(0, a, 0) for a in range(5)] if j == 5 else (
                [(0, 0, a) for a in range(7)] if j == 7 else [])
            coordinates[r] = [(a, 0, 0) for a in range(3)] * ((r-j)//3) + extra
        d = prod(r-1 for r in R) if q == 5 else 1
        K = 2*d

        def value(i):
            t = i % q
            if t >= 3:
                u = prod((r-1 if i % r == 0 else -1) for r in R)
                return (2 if t == 3 else -2) * u
            a = b = c = 0
            for r in R:
                x, y, z = coordinates[r][i % r]
                a, b, c = a+x, b+y, c+z
            return d * TRIPLES[ROWS[b % 5][c % 7]][(a+t) % 3]
    else:
        # The integer j in axes() encodes (j % 2, j // 2). Add separately.
        order = 5 if q == 5 else 3
        coordinates = {r: axes(r, (2, order)) for r in R}
        if q == 5:
            assert 3 not in S
            K = 2
            seed = (2, -2, 2, -1, -1)
            rows = [rot(seed, i) for i in range(5)]
        else:
            c = q - 6
            K = 4*c
            rows = []
            for j, first in enumerate([[4, -3, -2], [-3, 4, -2], [-1, -1, 4]]):
                second = [-4 if j == i else 2 for i in range(3)]
                rows.append([c*u for u in first + second] + [(1, 1, -2)[j]]*c)

        def value(i):
            a = b = 0
            for r in R:
                u = coordinates[r][i % r]
                a, b = a + u % 2, b + u // 2
            return (-1)**(a % 2) * rows[b % order][i % q]
    return [value(i) for i in range(prod(S))], K


def collapse(v, p):
    """Sum over a coordinate. The others have combined modulus len(v)/p."""
    d = len(v) // p
    return [sum(v[i::d]) for i in range(d)]


def component(V, P, q):
    """Prefer averages to differences until every retained axis has sum zero."""
    d = len(V) // q
    a = collapse(V, q)
    F = [q*t - a[i % d] for i, t in enumerate(V)]
    assert any(F)
    S = {q}
    for p in sorted(P - {q}):
        reduced = collapse(F, p)
        if any(reduced):
            F = reduced
        else:
            S.add(p)
    return frozenset(S), F


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def two_slices(v, p):
    """Two unequal slices of a nonzero centered table and their difference."""
    d = len(v) // p

    def entry(a, i):
        # CRT with residues i mod d and a mod p.
        return v[i + d * ((a-i)*inv % p)]

    inv = pow(d, -1, p)
    k = next(i for i, t in enumerate(v) if t)
    a = k % p
    b = next(j for j in range(p) if entry(j, k % d) != v[k])
    return a, b, [entry(a, i)-entry(b, i) for i in range(d)]


def permute(W, F, S):
    """Construct a nonorthogonal permutation by lifting transposition differences."""
    if not S:
        assert len(W) == len(F) == 1 and W[0]*F[0]
        return [0]
    p = max(S)
    d = len(W)//p
    a, b, x = two_slices(W, p)
    u, v, y = two_slices(F, p)
    order = permute(x, y, S - {p})
    A = [a, b] + [i for i in range(p) if i not in (a, b)]
    B = [u, v] + [i for i in range(p) if i not in (u, v)]
    pi = dict(zip(B, A, strict=True))
    inv = pow(d, -1, p)
    for _ in range(2):
        J = [order[i % d] for i in range(len(W))]
        indices = [j + d * ((pi[i % p]-j)*inv % p) for i, j in enumerate(J)]
        if dot([W[j] for j in indices], F):
            return indices
        pi[u], pi[v] = pi[v], pi[u]
    raise AssertionError("both lifts orthogonal")


def positive_table(V, P, q, keep_open):
    S, F = component(V, P, q)
    c = prod(S)
    if keep_open:
        W, K = saturated(S, q)
    else:
        W = [prod((p-1 if i % p == 0 else -1) for p in S) for i in range(c)]
        K = 1
    w = [W[j] for j in permute(W, F, S)]
    for _ in range(q):
        if dot(w, F) > 0:
            assert dot(w * (len(V)//c), V) > 0
            return S, w, K
        w = rot(w, c//q)
    raise AssertionError("no positive permutation")


@dataclass(frozen=True)
class Pair:
    p: int                   # orbit size
    d: int                   # interval length
    a: int                   # first starting slot, second is at a + n/p
    first: int               # two prescribed signs
    second: int


@dataclass(frozen=True)
class Plan:
    start: int               # rotate to make this slot the first one
    cuts: tuple              # original piece offsets inside an open block
    earlier: tuple           # comparison pairs at strictly smaller scales
    q: int
    terminal: Pair | None    # present for sign test, absent for weights
    S: frozenset
    weights: tuple           # integers with implicit divisor K
    K: int
    opened: frozenset        # block residues modulo the length of weights
    child: object            # Plan or None for the final total


def choose_cover(x, P, A, aligned, oldq):
    """Greedily minimize the eligible boundaries. Prefer earlier offsets."""
    h = len(x) // prod(P)
    D = {}
    seen = set()
    for t in sorted(A):
        v = boundary(x, h, t)
        directions = {p for p in P if fails(v, p)}
        if directions - seen:
            D[t] = directions
            seen.update(directions)
            if seen == P:
                break
    assert seen == P
    for t in reversed(list(D)):
        if all(any(p in D[u] for u in D if t != u) for p in D[t]):
            del D[t]
    eligible = sorted(set(D) & aligned)
    assert eligible
    if len(eligible) == 1 and oldq is not None:
        q, s = oldq, eligible[0]
    else:
        q, s = max((p, t) for t in eligible for p in D[t]
                   if not any(p in D[u] for u in D if t != u))
    assert q in D[s] and all(q not in D[t] for t in D if t != s)
    if len(D) > 1:
        assert any(p not in D[s] for p in range(2, q)
                   if all(p % i for i in range(2, isqrt(p)+1)))
    return set(D), q, s


def comparison(V, s, h, p):
    b = len(V)
    i = next(i for i in range(b) if sign(V[i]) != sign(V[(i+b//p) % b]))
    return Pair(p, h, s+h*i, sign(V[i]), sign(V[(i+b//p) % b]))


def select(x, T, trace):
    P, n, pairs = T, len(x), []
    h = n // prod(P)
    A = aligned = set(range(h))
    q = None
    while True:
        before = q
        A, q, s = choose_cover(x, P, A, aligned, before)
        V = boundary(x, h, s)
        signs = list(map(sign, V))
        R = {p for p in P if fails(signs, p)}
        if trace is not None:
            trace.append((h, tuple(sorted(A)), s, q, tuple(sorted(R))))
        if len(A) == 1 or q in R or not R:
            break
        pairs += [comparison(V, s, h, p) for p in sorted(R)]
        P = P - R
        L = prod(R)
        aligned = {s+j*h for j in range(L)}
        A = {a+j*h for a in A for j in range(L)}
        h *= L

    cuts = tuple(sorted((t-s) % h for t in A)) + (h,)
    multi = len(A) > 1
    terminal = None
    opened = set()
    if R:
        if not multi:
            q = max(R)
        terminal = comparison(V, s, h, q)
        S, w, K = frozenset([q]), [1]*q, 1
        if multi:
            i = (terminal.a-s)//h
            opened.add(min(set(range(q)) - {i % q, (i+len(V)//q) % q}))
    else:
        S, w, K = positive_table(V, P, q, multi)
        if multi:
            d = len(w) // q
            for i in range(d):
                opened.add(next(j for j in range(i, len(w), d) if w[j] == K))

    def closed(a):
        return ((a-s) % n)//h % len(w) not in opened

    earlier = []
    for pair in pairs:
        for j in range(q):
            a = (pair.a+j*(n//q)) % n
            if closed(a) and closed(a+n//pair.p):
                earlier.append(Pair(pair.p, pair.d, a, pair.first, pair.second))
                break
        else:
            raise AssertionError("all translates blocked")
    # Construct the actual output in one pass on the selected block grid.
    z = []
    y = rot(x, s)
    for i, t in enumerate(V):
        j = i % len(w)
        if j in opened:
            z.extend(w[j]*sum(y[h*i+a:h*i+b]) for a, b in zip(cuts, cuts[1:]))
        else:
            z.append(w[j]*t)
    return (s, cuts, tuple(earlier), q, terminal, S, tuple(w), K,
            frozenset(opened)), z, P-S


def construct(x, T, traces=None):
    """Coverage algorithm. Inputs are signed integer lists with the property."""
    T = frozenset(T)
    assert sum(x) > 0 and all(fails(x, p) for p in T)
    if not T:
        return None
    trace = None if traces is None else []
    data, z, next_T = select(x, T, trace)
    if traces is not None:
        traces.append(trace)
    return Plan(*data, construct(z, next_T, traces))


# Independent validation and execution. Only numerical data in Plan are used.
# In particular the coverage algorithm's terminal output z is unavailable.
@dataclass(frozen=True)
class Layer:
    n: int
    signs: tuple      # (first slot, number of slots, required sign)
    slots: tuple      # (first slot, number of slots, integer multiplier)


def compile_test(n, T, plan):
    """Check all structural hypotheses for soundness and emit a linear test."""
    T = frozenset(T)
    assert n > 0
    assert all(p > 1 and n % p == 0 and
               all(p % i for i in range(2, isqrt(p)+1)) for p in T)
    layers = []
    while T:
        assert isinstance(plan, Plan)
        s, q, S = plan.start, plan.q, plan.S
        W, K, O = plan.weights, plan.K, plan.opened
        removed = {t.p for t in plan.earlier}
        assert len(removed) == len(plan.earlier) and removed <= T
        P = T - removed
        assert q in S <= P
        b, c = prod(P), prod(S)
        h = n // b
        assert 0 <= s < h and len(W) == c and all(W) and K > 0
        assert tuple(sorted(set(plan.cuts))) == plan.cuts
        assert plan.cuts[0] == 0 and plan.cuts[-1] == h
        assert O <= set(range(c))
        if O:
            assert len(plan.cuts) > 2 and q >= 3
            assert len(O) == c//q == len({j % (c//q) for j in O})
        else:
            assert len(plan.cuts) == 2

        signs, slots = [], []

        def check_pair(pair):
            assert 0 <= pair.a < n and pair.d > 0
            assert pair.first in (-1, 0, 1) and pair.second in (-1, 0, 1)
            assert pair.first != pair.second
            assert h % pair.d == 0 and (pair.a-s) % pair.d == 0
            for j, t in enumerate((pair.first, pair.second)):
                a = (pair.a+j*(n//pair.p)) % n
                i, offset = divmod((a-s) % n, h)
                assert i % c not in O and offset+pair.d <= h
                signs.append((a, pair.d, t))

        widths = sorted({t.d for t in plan.earlier} | {h})
        assert all(w % d == 0 for d, w in zip(widths, widths[1:]))
        for pair in plan.earlier:
            assert pair.d < h
            check_pair(pair)

        if plan.terminal is not None:
            assert S == {q} and W == (1,)*q and K == 1
            assert plan.terminal.p == q and plan.terminal.d == h
            check_pair(plan.terminal)
        else:
            for p in S:
                # A line is an orbit under step c/p. No projection data used.
                d = c // p
                assert all(sum(W[i::d]) == 0 for i in range(d))
            if O:
                assert max(W) <= K and all(W[j] == K for j in O)
        for i in range(b):
            start = (s + i*h) % n
            j = i % c
            if j in O:
                for a, end in zip(plan.cuts, plan.cuts[1:]):
                    slots.append(((start+a) % n, end-a, W[j]))
            else:
                if plan.terminal is None:
                    signs.append((start, h, 1))
                slots.append((start, h, W[j]))
        # Check actual endpoint alignment, total length and each shift transfer.
        assert sum(u[1] for u in slots) == n
        assert all((a+d) % n == v[0] for (a, d, _), v in zip(slots, rot(slots, 1)))
        for p in P-S:
            assert len(slots) % p == 0
            translated = [((a+n//p) % n, d, k) for a, d, k in slots]
            assert translated == rot(slots, len(slots)//p)
        layers.append(Layer(n, tuple(signs), tuple(slots)))
        n, T, plan = len(slots), P-S, plan.child
    assert plan is None
    return tuple(layers)


def replay(x, layers, outputs=None):
    """Only signs of block totals, substitutions and a final strict total."""
    for layer in layers:
        assert len(x) == layer.n
        prefix = [0]
        for t in x + x:
            prefix.append(prefix[-1]+t)
        if any(sign(prefix[a+d]-prefix[a]) != t for a, d, t in layer.signs):
            return False
        x = [k*(prefix[a+d]-prefix[a]) for a, d, k in layer.slots]
        if outputs is not None:
            outputs.append(x)
    return sum(x) > 0


# Exact stress tests and fully enumerated small inputs.
rng = Random(3409)
stats = Counter()


def profile(P, sizes, mean):
    """Periodic components, with one constant or a product interaction."""
    b = prod(P)
    return [mean + (prod((p-1 if i % p == 0 else -1) for p in sizes)
                    if sizes else 0) for i in range(b)]


def realize(rows, first=None):
    """Invert the sliding sums at every residue. Force a sign at this scale."""
    h, b = len(rows), len(rows[0])
    assert len({sum(row) for row in rows}) == 1
    assert all(len(v) == b for v in rows)
    # Large cancelling entries fix the signs regardless of the increments.
    if first is None:
        bound = 1 + 3*max(sum(map(abs, row)) for row in rows)
        first = [-bound] * (h-1)
    r = list(first) + [rows[0][0]-sum(first)]
    assert len(r) == h
    data = rows + [rot(rows[0], 1)]
    x = []
    for i in range(b):
        x.extend(r)
        r = [a + data[j+1][i] - data[j][i] for j, a in enumerate(r)]
    assert x[:h] == r
    assert all(boundary(x, h, j) == v for j, v in enumerate(rows))
    return x


def example():
    a, c = [1,-1,0], [1,-1,0,0,0]
    V = [3+5*c[i % 5]+a[i % 3] for i in range(30)]
    U = [3+(-1)**i+c[i % 5] for i in range(30)]
    x = realize([V, U], [0])
    # Compare the first transfer with the numerical manuscript, fixing that
    # choice even if the constructive algorithm obtains a different permutation.
    z = [15, 2, 30, -42, 15, 0, 32, -42]
    plan = Plan(0, (0, 1, 10), (Pair(5, 2, 20, 1, -1),),
                3, None, frozenset([3]), (1, 2, -3), 2, frozenset([1]),
                construct(z, {2}))
    result = []
    assert replay(x, compile_test(60, {2, 3, 5}, plan), result)
    assert result[0] == z and sum(z) == 10
    return x


def coarse_examples():
    # Two successive enlargements, with signs first changing at 3 and then 5.
    row = profile({2, 7}, {7}, 150)
    mid = realize([row]*5)
    V = realize([mid]*3)
    U = profile({2, 3, 5, 7}, {2}, 10)
    yield 'twice', {2, 3, 5, 7}, realize([V, U])
    # The largest private prime changes from 5 to 7. Both original boundaries
    # detect 7 and both have a lift detecting 7, but only one such lift is used.
    Q = {2, 5, 7}
    V = realize([profile(Q, S, 30) for S in [{5}, {7}, set()]])
    U = realize([profile(Q, S, 30) for S in [{2}, {7}, set()]])
    yield 'switch', {2, 3, 5, 7}, realize([V, U])
    # Three nested earlier scales in one step of the outer induction.
    row = profile({2, 11}, {11}, 1050)
    for r in [7, 5, 3]:
        row = realize([row]*r)
    P = {2, 3, 5, 7, 11}
    yield 'thrice', P, realize([row, profile(P, {2}, 10)])
    # Remove two sign directions simultaneously.
    mid = profile({2, 7}, {7}, 150)
    yield 'simultaneous', {2, 3, 5, 7}, realize([realize([mid]*15),
             profile({2, 3, 5, 7}, {2}, 10)])


def property_holds(x, T):
    """Use literal equality with a power rather than the certificate machinery."""
    return sum(x) > 0 and all(x != x[:len(x)//p]*p for p in T)


def check_one(x, T):
    traces = []
    plan = construct(x, T, traces)
    layers = compile_test(len(x), T, plan)
    assert replay(x, layers)
    assert replay([t*10**21 for t in x], layers)
    stats['constructed'] += 1
    stats['layers'] += len(layers)
    bad = [[-t for t in x], [0]*len(x)]
    for p in T:
        u = [abs(t)+1 for t in x[:len(x)//p]]*p
        bad.append(u)
    for y in bad:
        assert not property_holds(y, T) and not replay(y, layers)
        stats['forced failures'] += 1
    for _ in range(3):
        y = x[:]
        y[rng.randrange(len(y))] += rng.randint(-200, 200)
        verdict = replay(y, layers)
        assert not verdict or property_holds(y, T)
        stats['mutations accepted' if verdict else 'mutations rejected'] += 1
    return plan, traces


def small():
    for n in range(1, 8):
        primes = [p for p in [2, 3, 5, 7] if n % p == 0]
        for k in range(len(primes)+1):
            for T in combinations(primes, k):
                pool, x_bad = set(), []
                for raw in product((-1, 0, 1), repeat=n):
                    x = list(raw)
                    if property_holds(x, T):
                        test = compile_test(n, T, construct(x, T))
                        assert replay(x, test)
                        pool.add(test)
                        stats['small positives'] += 1
                    else:
                        x_bad.append(x)
                for layers in pool:
                    assert not any(replay(y, layers) for y in x_bad)
                stats['small distinct tests'] += len(pool)
                stats['small negatives'] += len(x_bad)
                stats['negative cross checks'] += len(x_bad)*len(pool)


def special():
    x = example()
    plan, trace = check_one(x, {2, 3, 5})
    assert plan.earlier == (Pair(5, 2, 20, 1, -1),)
    print("Section 17", trace[0])
    for name, P, x in coarse_examples():
        plan, trace = check_one(x, P)
        print(name, len(x), trace[0])
        if name == 'switch':
            assert [r[3] for r in trace[0]] == [5, 7]
            assert plan.start == 2
        elif name == 'simultaneous':
            assert trace[0][0][-1] == (3, 5)
        else:
            assert len(trace[0]) == (4 if name == 'thrice' else 3)
        for t in [1, *rng.sample(range(len(x)), 3)]:
            check_one(rot(x, t), P)


def full_tables():
    # For every case force a genuine high-order component containing q,
    # retaining a smaller private direction outside it.
    for q, other, l in [
            (3, [5, 7, 11], 2), (5, [3, 7, 11], 2),
            (5, [2, 7, 11], 3), (7, [2, 3, 11], 5),
            (11, [2, 3, 5], 7), (13, [2, 3, 7], 5)]:
        S = set(other) | {q}
        P = S | {l}
        V = profile(P, S, 10**4)
        U = profile(P, P - {q}, 10**4)
        x = realize([V, U])
        plan, trace = check_one(x, P)
        assert plan.q == q and plan.S == S
        assert len(plan.opened) == prod(other) and len(trace) == 2
        print("weight", q, other, "scale", plan.K, "open residues", len(plan.opened))
        # Also test the sign rule using zero and positive sums.
        V = [v*q if i % q == 0 else 0
             for i, v in enumerate(profile(P, set(other), 10**4))]
        U = profile(P, P - {q}, 10**4)
        plan, _ = check_one(realize([V, U]), P)
        assert plan.terminal is not None and plan.terminal.p == q
        assert {plan.terminal.first, plan.terminal.second} == {0, 1}

    # Include extreme cases where no smaller prime is missing for q >= 7.
    for r in range(1, 6):
        for S in combinations([2, 3, 5, 7, 11, 13], r):
            c = prod(S)
            for q in S:
                if q == 2 or (q == 3 and 2 in S) or (q == 5 and 2 in S and 3 in S):
                    continue
                W, K = saturated(S, q)
                assert len(W) == c and all(W) and max(W) == K
                for p in S:
                    assert not any(collapse(W, p))
                    stats['lines'] += c//p
                assert all(max(W[a::c//q]) == K for a in range(c//q))
                stats['tables'] += 1


def random_checks():
    for P in [{2}, {3}, {2, 3}, {2, 5}, {2, 3, 5}, {3, 5, 7}, {2, 3, 5, 7}]:
        for _ in range(45):
            h = rng.randrange(1, 6)
            n = h*prod(P)
            x = [rng.randrange(-9, 12) for _ in range(n)]
            x[0] += max(0, 1-sum(x))
            if property_holds(x, P):
                check_one(x, P)
            # Choose boundary supports independently and require every prime.
            mean = rng.choice([1, 4, 101])
            rows = []
            for j in range(h):
                S = {p for p in sorted(P) if rng.getrandbits(1)}
                row = profile(P, S, mean)
                rows.append(rot(row, rng.randrange(len(row))))
            x = realize(rows)
            if property_holds(x, P):
                check_one(x, P)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Use Python without optimization to enable assertions")
    start = process_time()
    special()
    full_tables()
    small()
    random_checks()
    print(dict(sorted(stats.items())))
    print("CPU", process_time()-start)
