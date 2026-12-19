"""Exact finite checks for docs/E288_Sixteenth_20261218.md.

Domain: 0 <= x < b < c <= d, integral sum on [x+1,b] and [c,d].
The finite part covers EVERY h=d-c+1 for b<65536 using necessary
inequalities proved in the note.  No cap is placed on c.  Reject a candidate
only by an integer interval bound, a necessary congruence or exact rational
inequality.  The prime certificates are for the separate large-b argument.
Run with --symbolic for independent SymPy checks of the displayed identities.
"""

from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction
from math import factorial, isqrt, lcm
from random import Random

LIMIT = 1 << 16
SCALE = 1 << 128
PROGRESSIONS = (
    (65099, 24), (130003, 48), (259619, 24), (518099, 54),
    (1035403, 48), (2070479, 54), (4138951, 6),
)
# Entries are (x,b,c,d,m), so the first denominator is x+1.
EXPECTED = [(0, 3, 6, 6, 2), (1, 3, 6, 6, 1), (2, 6, 20, 20, 1)]


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def harmonic_segment(a, b):
    return sum((Fraction(1, i) for i in range(a, b + 1)), Fraction(0))


def exact(x, b, c, d, m):
    return (0 <= x < b < c <= d
            and harmonic_segment(x + 1, b) + harmonic_segment(c, d) == m)


def certificates():
    assert all(exact(*sol) for sol in EXPECTED)
    assert not exact(0, 2, 3, 3, 2)
    assert not exact(2, 6, 21, 21, 1)
    assert not exact(0, 3, 6, 7, 2)
    assert not exact(0, 3, 3, 3, 2)
    assert not exact(-1, 1, 2, 2, 0)
    rng = Random(288)
    for _ in range(256):
        x, b, c, d = sorted(rng.sample(range(50), 4))
        m = rng.randrange(1, 6)
        denoms = [*range(x+1, b+1), *range(c, d+1)]
        common = lcm(*denoms)
        assert exact(x, b, c, d, m) == (sum(common//j for j in denoms) == m*common)
    assert sum(Fraction(99, 100)**j / factorial(j) for j in range(5)) > Fraction(13, 5)
    assert Fraction(11, 4)**27 * Fraction(25, 24) < 26 * 2**35
    assert Fraction(11, 4)**2 * Fraction(25, 23) < 9
    assert 2**44 > 220 * 2**35
    assert LIMIT**4 > 800 * 60**3 * 2**35
    first = LIMIT
    for p, s in PROGRESSIONS:
        assert 6 <= s <= 60
        assert p + 3*s <= first <= 2*p - 1
        assert all(prime(p + i*s) for i in range(4))
        first = 2*p
    assert first >= 2**22
    print(f"prime certificates={len(PROGRESSIONS)}, coverage=[{LIMIT},{first-1}]")


def finite():
    # A[j]/SCALE <= H_j < (A[j]+j)/SCALE for j>0.
    A, pi = [0], [0]
    triples = lengths = boxes = tested = 0
    max_b = 0
    hits = []
    for b in range(1, LIMIT):
        A.append(A[-1] + SCALE // b)
        pi.append(pi[-1] + prime(b))
        H, C = b - 1, b + 1
        if b >= 30:
            H = (b - 1) // 2
            N = pi[b] - pi[b // 2]
            C = max(C, N * (b // 2 + 1)**2 - b - H + 1)
        width = b + SCALE * H // C
        for m in range(1, A[b] // SCALE + 3):
            z = A[b] - m * SCALE
            # R=A[x]-z, 0 < R <= width. Both searches exclude index b.
            for x in range(bisect_right(A, z, 0, b), bisect_right(A, z + width, 0, b)):
                triples += 1
                R = A[x] - z
                assert R > b  # verified for every surviving triple, never a cut
                primes = ([p for p in range(b, b // 2, -1) if pi[p] > pi[p-1]]
                          if b >= 30 else [])
                for h in range(1, H + 1):
                    lengths += 1
                    # (R-b)/SCALE < delta <= R/SCALE, h/d <= delta <= h/c.
                    lo = max(C, (h*SCALE + R - 1) // R - h + 1)
                    hi = h*SCALE // (R - b)
                    if lo > hi:
                        continue
                    # [lo,hi+h-1] must contain k*p**2-p for each half-band prime.
                    if any((lo+p-1)//(p*p) == (hi+h-1+p)//(p*p) for p in primes):
                        continue
                    boxes += 1
                    max_b = max(max_b, b)
                    left = harmonic_segment(x + 1, b)
                    for c in range(lo, hi + 1):
                        tested += 1
                        d = c + h - 1
                        if left + harmonic_segment(c, d) == m:
                            hits.append((x, b, c, d, m))
    print(f"1 <= b < {LIMIT}, all lengths, triples={triples}, lengths={lengths}, "
          f"boxes={boxes}, max_b_after_congruences={max_b}, exact_tests={tested}")
    assert sorted(hits) == EXPECTED, hits
    print("exact (x,b,c,d,m) =", sorted(hits))


def symbolic():
    import sympy as sp
    p, s = sp.symbols("p s", positive=True)
    for j in range(1, 4):
        terms = [p + i*s for i in range(j + 1)]
        lhs = sum((-1)**i * sp.binomial(j, i) / t**2 for i, t in enumerate(terms))
        rhs = sp.factorial(j) * s**j * sum(1/t for t in terms) / sp.prod(terms)
        assert sp.cancel(lhs - rhs) == 0
    assert all(sp.isprime(a + i*r) for a, r in PROGRESSIONS for i in range(4))
    for x, b, c, d, m in EXPECTED:
        assert sp.harmonic(b)-sp.harmonic(x)+sp.harmonic(d)-sp.harmonic(c-1) == m
    print("SymPy verified 3 difference identities, 28 primes and 3 harmonic identities")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--symbolic", action="store_true")
    args = parser.parse_args()
    certificates()
    finite()
    if args.symbolic:
        symbolic()
    print("PASS (finite checks only)")
