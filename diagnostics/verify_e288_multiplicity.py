"""Finite tests for the quadratic contact bound in E288_Multiplicity_20261218.md.

Over Q, Phi(X) = exp(-sum_{n>=1} B_n(1/2) X^n/n).  For an odd prime
p with p-1>d, row (r,k) is p^k times coefficient r+k*(p-1).
Index both axes by i+j<=d in lexicographic order.  The matrix for
X^i (Phi-1)^j must be lower triangular mod p with nonzero diagonal.
Also check the ORIGINAL monomial columns and the inverse coordinate.
These examples test identities.  The uniform bound needs the paper proof.
"""

from fractions import Fraction as Q
from math import isqrt
from random import Random

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def integral_mod(v, p):
    a, b = v.as_integer_ratio()
    if b % p == 0:
        raise ValueError("nonintegral p-adic input")
    return (a % p) * pow(b, -1, p) % p


def series(n):
    # Independent evaluation via SymPy Bernoulli polynomials and Y'=S'Y.
    h = [Q(0)] + [-Q(sp.bernoulli(i, sp.S.Half))/i for i in range(1, n+1)]
    y = [Q(1)]
    for i in range(1, n+1):
        y.append(sum(t*h[t]*y[i-t] for t in range(2, i+1, 2))/i if i % 2 == 0 else Q(0))
    return h, y


def multiply(a, b):
    result = [Q(0)] * len(a)
    for i, v in enumerate(a):
        if not v:
            continue
        for j in range(0, len(a)-i, 2):
            if b[j]:
                result[i+j] += v*b[j]
    return result


def rank_mod(rows, p):
    m = [row.copy() for row in rows]
    rank = 0
    for j in range(len(m[0])):
        pivot = next((r for r in range(rank, len(m)) if m[r][j] % p), None)
        if pivot is None:
            continue
        m[pivot], m[rank] = m[rank], m[pivot]
        inv = pow(m[rank][j], -1, p)
        for r in range(rank+1, len(m)):
            q = m[r][j]*inv % p
            if q:
                m[r] = [(x-q*y) % p for x, y in zip(m[r], m[rank])]
        rank += 1
    return rank


def fixtures():
    assert integral_mod(Q(1, 2), 3) == 2
    assert integral_mod(Q(7, 2), 7) == 0
    for q, p in [(Q(1, 3), 3), (Q(-11, 25), 5)]:
        try:
            integral_mod(q, p)
        except ValueError:
            continue
        raise AssertionError("missed a nonintegral fraction")
    h, y = series(6)
    assert h[2] == Q(1, 24) and h[4] == -Q(7, 960)
    assert y[2] == Q(1, 24) and y[4] == -Q(37, 5760)
    assert integral_mod(3*y[2], 3) and integral_mod(5*y[4], 5)
    # Two genuine failures if an assumption is removed.
    assert (27*y[6]).denominator % 3 == 0  # beyond the order p*(p-1)-1
    assert len({i+j*2 for i in range(3) for j in range(3-i)}) < 6  # p=3,d=2
    rng = Random(288)
    for _ in range(48):
        n, p = rng.randint(1, 6), rng.choice([3, 5, 7, 11])
        m = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        assert (rank_mod(m, p) == n) == (int(sp.Matrix(m).det()) % p != 0)


def check(d, p):
    e = p-1
    assert d < e and all(p % a for a in range(2, isqrt(p)+1))
    n = d*e
    h, y = series(n)
    for i in range(n+1):
        integral_mod(p**(i//e)*h[i], p)
        integral_mod(p**(i//e)*y[i], p)
    c = integral_mod(p*y[e], p)
    assert c == integral_mod(p*h[e], p) != 0
    assert c == pow(p-1, -1, p)
    one = [Q(1)] + [Q(0)]*n
    raw, shifted = [one], [one]
    for _ in range(d):
        raw.append(multiply(raw[-1], y))
        shifted.append(multiply(shifted[-1], [Q(0), *y[1:]]))
    pairs = [(i, j) for i in range(d+1) for j in range(d-i+1)]
    rows = []
    for a, (r, k) in enumerate(pairs):
        row = []
        for b, (i, j) in enumerate(pairs):
            t = r + k*e - i
            val = integral_mod(p**k*shifted[j][t], p) if t >= 0 else 0
            if a < b:
                assert val == 0
            if a == b:
                assert val == pow(c, k, p)
            row.append(integral_mod(p**k*raw[j][t], p) if t >= 0 else 0)
        rows.append(row)
    assert rank_mod(rows, p) == len(pairs)
    print(f"d={d:2} p={p:2} full_rank={len(rows):3} maximum_order_bound={n-d:3}")


def inverse_check():
    # V(w)=w*Phi(1/w). Its inverse v*G(1/v) has G=1/Phi(z/G).
    # Lagrange inversion applied to X/Phi(X), with the exceptional index 1.
    n = 12
    _, y = series(n)
    powers = [[Q(1)] + [Q(0)]*n]
    for j in range(n):
        powers.append(multiply(powers[-1], y))
    g = [Q(1), Q(0)] + [-powers[k-1][k]/(k-1) for k in range(2, n+1)]
    assert g[2] == -Q(1, 24)
    # Phi(X) * G(X/Phi(X)) == 1 through X^n, cleared by Phi^(n-1).
    for k in range(n+1):
        assert sum(g[j]*powers[n-j][k-j] for j in range(k+1)) == powers[n-1][k]
    # Recompute the exact maximum order for low degrees with rational row ranks.
    for d in range(1, 5):
        p = int(sp.nextprime(d+1))
        e = p-1
        _, phi = series(d*e)
        vecs = [[Q(1)] + [Q(0)]*(d*e)]
        for _ in range(d):
            vecs.append(multiply(vecs[-1], phi))
        rows = [[vecs[j][t-i] if t >= i else Q(0)
                 for i in range(d+1) for j in range(d+1-i)] for t in range(d*e+1)]
        pivots = sp.Matrix(rows).T.rref()[1]
        assert len(pivots) == (d+1)*(d+2)//2
        assert pivots[-1] <= d*e
        print(f"d={d}, exact J0={pivots[-1]-d}")


if __name__ == "__main__":
    fixtures()
    for deg in range(1, 11):
        check(deg, int(sp.nextprime(deg+1)))
    inverse_check()
    print("PASS (finite checks only)")
