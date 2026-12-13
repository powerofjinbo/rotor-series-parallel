"""Exact, independent checks of the calculations in the rotor paper.

Run with python -I tests/exact.py. All arithmetic here is rational.
The tests are finite regression checks, not a replacement for the proof.
"""

import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random

ONE = (Q(1),)
ZERO = (Q(0),)
T = (Q(0), Q(1))
U = (Q(1, 2), Q(1, 2))


def plus(f, g):
    h = list(f) + [Q(0)] * max(0, len(g) - len(f))
    for i, w in enumerate(g):
        h[i] += w
    return tuple(h)


def scale(f, r):
    return tuple(Q(r) * a for a in f)


def times(f, g):
    h = [Q(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] += a * b
    return tuple(h)


def power(f, n):
    h = ONE
    for _ in range(n):
        h = times(h, f)
    return h


def substitute(f, g):
    h = (f[-1],)
    for a in f[-2::-1]:
        h = plus((a,), times(h, g))
    return h


def at_u(f):
    return substitute(f, (-1, 2))


def at_t(f):
    return substitute(f, U)


def rising(a, n):
    return prod((a + i for i in range(n)), start=Q(1))


@cache
def star_entry(d, i, j):
    """u^i star_d u^j, computed by the closed form in the paper."""
    a = Q(d - 1, 2)
    b = rising(a, i) * rising(a, j) / rising(2 * a, i + j)
    assert isinstance(b, Q)
    return tuple(
        b * comb(i, k) * comb(j, k) * factorial(k) / rising(a, k)
        for k in range(min(i, j) + 1)
    )


def star(d, f, g):
    h = ZERO
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            if a and b:
                h = plus(h, scale(star_entry(d, i, j), a * b))
    return h


def ultra(f):
    seq = [c * factorial(i) for i, c in enumerate(f)]
    assert all(a >= 0 for a in seq)
    support = [i for i, a in enumerate(seq) if a]
    assert support == list(range(min(support), max(support) + 1))
    return all(b * b >= a * c for a, b, c in zip(seq, seq[1:], seq[2:]))


def canonical(edges):
    return tuple(sorted((min(i, j), max(i, j)) for i, j in edges if i != j))


@cache
def pairings(vertices):
    """Wick pairings of the slots incident to an integrated spin."""
    if not vertices:
        return {(): 1}
    assert len(vertices) % 2 == 0
    out = Counter()
    a = vertices[0]
    for j in range(1, len(vertices)):
        b = vertices[j]
        for e, w in pairings(vertices[1:j] + vertices[j + 1 :]).items():
            out[canonical(e + ((a, b),))] += w
    return dict(out)


@cache
def wick(d, edges, keep):
    """Exact integral of raw dot products. Optionally hold spins 0,1 fixed.

    No shifted coefficients or Gegenbauer multiplication matrices are used.
    """
    if not edges:
        return ONE
    deg = Counter(v for edge in edges for v in edge if not keep or v > 1)
    if not deg:
        return (Q(0),) * len(edges) + (Q(1),)
    if any(x % 2 for x in deg.values()):
        return ZERO
    v = min(deg, key=deg.get)
    nbs = tuple(b if a == v else a for a, b in edges if a == v or b == v)
    rest = tuple(e for e in edges if v not in e)
    denominator = prod(d + j for j in range(0, deg[v], 2))
    out = ZERO
    for e, mult in pairings(nbs).items():
        out = plus(out, scale(wick(d, canonical(rest + e), keep), Q(mult, denominator)))
    return out


def integrate(d, weights, keep=False):
    """Each edge weight is given as a polynomial in the *raw* dot product."""
    nonzero = [[(e, i, a) for i, a in enumerate(w) if a] for e, w in weights.items()]
    total = ZERO
    for term in product(*nonzero):
        edges = canonical(e for e, i, _ in term for _ in range(i))
        total = plus(total, scale(wick(d, edges, keep), prod(a for e, i, a in term)))
    return total


def insert(weights, f, g):
    return {
        e: times(w, power(T, f.get(e, 0) + g.get(e, 0))) for e, w in weights.items()
    }


def cov(d, weights, f, g):
    z, x, y, h = [
        integrate(d, insert(weights, left, right))[0]
        for left, right in [({}, {}), (f, {}), ({}, g), (f, g)]
    ]
    assert z > 0 and h * z >= x * y
    return (h * z - x * y) / (z * z)


def coefficient_test():
    # Compare the spherical convolution formula with direct sphere moments.
    count = 0
    for d in (3, 4, 5, 7, 12, 31):
        for i, j in product(range(7), repeat=2):
            direct = at_u(
                integrate(d, {(0, 2): power(U, i), (1, 2): power(U, j)}, True)
            )
            assert direct == star_entry(d, i, j)
            count += 1
        wick.cache_clear()
    return count


def random_ulc(rng, m):
    f = [Q(1)]
    # Factorial-scaled consecutive ratios decrease, but roots need not be real.
    for j, q in enumerate(
        sorted((rng.randrange(1, 12) for _ in range(m)), reverse=True)
    ):
        f.append(f[-1] * Q(q, 3 * (j + 1)))
    return tuple(f)


def semigroup_test():
    rng = Random(621)
    count = 0
    for d in (3, 4, 5, 6, 13, 48):
        for _ in range(50):
            f = random_ulc(rng, rng.randrange(1, 12))
            g = random_ulc(rng, rng.randrange(1, 12))
            assert ultra(f) and ultra(g) and ultra(times(f, g))
            h = star(d, f, g)
            assert ultra(h)
            count += 1
    return count


def d2(a, b, c, e, mat):
    return mat[a][c] * mat[b][e] - mat[a][e] * mat[b][c]


def jacobi(d, w):
    # The basis is normalized at 1. Positive diagonal scaling does not change signs.
    mat = [[Q(0) for _ in range(w)] for _ in range(w)]
    for i in range(w):
        mat[i][i] = Q(1, 2)
        div = 2 * (2 * i + d - 2)
        if i > 0:
            mat[i][i - 1] = Q(i, div)
        if i + 1 < w:
            mat[i][i + 1] = Q(i + d - 2, div)
    return mat


def matpoly(f, A):
    w = len(A)
    h = [[Q(0) for _ in A] for _ in A]
    for c in f[::-1]:
        h = [
            [
                sum(A[i][k] * h[k][j] for k in range(w)) + (c if i == j else 0)
                for j in range(w)
            ]
            for i in range(w)
        ]
    return h


def matrix_test():
    rng = Random(620)
    count = 0
    for d in (3, 4, 5, 13):
        w = 7
        A = jacobi(d, w)
        minors = [
            (*a, *c)
            for a in combinations(range(w), 2)
            for c in combinations(range(w), 2)
        ]
        for run in range(18):
            coeff = [Q(1)]
            ratios = sorted((rng.randrange(1, 8) for _ in range(8)), reverse=True)
            for r in ratios:
                coeff.append(coeff[-1] * Q(r, 4))
            if run == 0:
                coeff = [Q(1)] * 9
            mat = matpoly(coeff, A)
            for a, b, c, e in minors:
                assert d2(a, b, c, e, mat) >= 0
                count += 1
        bad = matpoly((1, 0, 1), A)
        assert d2(0, 1, 1, 2, bad) < 0
    return count


def boundary_examples():
    # Pentagon with two noncrossing chords. All five rim bonds are marked.
    rim = ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4))
    chords = ((0, 2), (0, 3))
    edges = rim + chords
    weights = {e: (Q(1), Q(i + 1, i + 2)) for i, e in enumerate(edges)}
    left = {rim[0]: 2, rim[2]: 1, rim[4]: 1}
    right = {rim[1]: 1, rim[3]: 3}
    out = {}
    for d in (3, 4, 5, 8):
        x = cov(d, weights, left, right)
        assert x > 0
        out[str(d)] = str(x)

        # Same example contracted by the beta series formula.
        def contract(f, g):
            t = {e: at_u(w) for e, w in insert(weights, f, g).items()}
            h = times(star(d, t[rim[0]], t[rim[1]]), t[chords[0]])
            h = times(star(d, h, t[rim[2]]), t[chords[1]])
            h = star(d, h, t[rim[3]])
            return star(d, h, t[rim[4]])

        for f, g in [({}, {}), (left, {}), ({}, right), (left, right)]:
            # Closing the two terminals means u=1.
            assert sum(contract(f, g)) == integrate(d, insert(weights, f, g))[0]
        wick.cache_clear()
    return out


def hidden_block():
    # A genuinely non-series-parallel K5 inside a single two-terminal attachment.
    # Weighted by u on every edge, and then by a degree-1 inhomogeneous family.
    edges = list(combinations(range(5), 2))
    out = {}
    for d in (3, 4, 5, 9):
        w = {e: U for e in edges}
        poly = at_u(integrate(d, w, True))
        assert min(poly) >= 0
        w = {e: (Q(1), Q(i + 1, i + 3)) for i, e in enumerate(edges)}
        h = at_u(integrate(d, w, True))
        assert min(h) >= 0
        out[str(d)] = {
            "uniform": [str(t) for t in poly],
            "varying": [str(t) for t in h],
        }
        wick.cache_clear()
    return out


def obstruction():
    # The naive coefficient transfer is not order preserving.
    g = power((1, 1), 11)
    x, y = (star(3, (Q(0),) * m + ONE, g) for m in (10, 11))
    s, t = x[1] / x[0], y[1] / y[0]
    assert s == Q(9699690, 612467) and t == Q(16542119, 1048576) and s > t
    return [str(s), str(t)]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    results = {}
    for name, test in [
        ("power_pairs", coefficient_test),
        ("ulc_pairs", semigroup_test),
        ("matrix_minors", matrix_test),
        ("chorded_pentagon_covariances", boundary_examples),
        ("K5_two_terminal", hidden_block),
        ("reversed_ratios", obstruction),
    ]:
        results[name] = test()
        print(name, "passed", flush=True)
    print(json.dumps(results, sort_keys=True))
