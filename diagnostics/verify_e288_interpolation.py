"""Finite regression checks for docs/E288_Interpolation_Separation_20261218.md.

No search. Run with assertions enabled and SymPy 1.14.
Integers 0 <= x < b < c <= d represent (x,b] and [c,d].
The test is exact integrality, counting each included denominator once.
(1,3,6,6) and (2,6,20,20) pass. (0,2,3,3) and (2,6,21,21) fail.
"""

from fractions import Fraction as Q
from math import comb, factorial, lcm, prod
from random import Random

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def exact_solution(x, b, c, d):
    if not 0 <= x < b < c <= d:
        raise ValueError("Intervals must be nonempty, positive and ordered")
    return sum(Q(1, i) for r in (range(x + 1, b + 1), range(c, d + 1))
               for i in r).denominator == 1


def small_examples():
    for case in [(1, 3, 6, 6), (2, 6, 20, 20), (0, 3, 6, 6)]:
        assert exact_solution(*case)
    for case in [(0, 2, 3, 3), (2, 6, 21, 21), (1, 3, 6, 7)]:
        assert not exact_solution(*case)
    for case in [(-1, 2, 3, 3), (1, 1, 3, 3), (0, 1, 1, 2), (0, 1, 3, 2)]:
        try:
            exact_solution(*case)
        except ValueError:
            continue
        raise AssertionError("Invalid interval accepted")
    rng = Random(288)
    for _ in range(64):
        x, b, c, e = sorted(rng.sample(range(36), 4))
        value = sp.harmonic(b) - sp.harmonic(x) + sp.harmonic(e - 1) - sp.harmonic(c - 1)
        assert exact_solution(x, b, c, e - 1) == bool(value.is_integer)
    moment = lambda n: (1 - Q(1, n*n)) / 12
    assert moment(3) - moment(2) == Q(5, 432) < Q(1, 64)
    print("Intervals, boundaries, 64 exact comparisons and moment correction OK")


def series_checks():
    # Independent inverse by Lagrange inversion. For v=i the limit is -i*Phi_i.
    D = 4
    n = 2*D
    phi = [Q(0), Q(1, 2)] + [Q(-sp.bernoulli(i)/i) for i in range(2, n+1)]

    def exp_series(k):
        c = [Q(1)]
        for j in range(1, n+1):
            c.append(k * sum(i * phi[i] * c[j-i] for i in range(1, j+1)) / j)
        return c

    ex = {k: exp_series(k) for k in range(-n, n+1)}
    coeff = {}
    for i in range(D+1):
        coeff[i] = [Q(1)] + [
            -i*phi[v] if v == i else Q(i, i-v)*ex[v-i][v] for v in range(1, n+1)]
        for j in range(n+1):
            assert sum(coeff[i][v]*ex[i-v][j-v] for v in range(j+1)) == int(j == 0)
    assert coeff[1][1:3] == [Q(-1, 2), Q(-1, 24)]
    cols = [(i, j) for i in range(D+1) for j in range(D+1-i)]
    # Re-expand w^h t^k t^lambda as g(p)^(k+lambda) g(q)^(h-k-lambda).
    for lam in range(D+1):
        lead = set()
        for i, j in cols:
            output = {}
            for v in range(n+1):
                for u in range(n+1):
                    h, k = i+j-v-u, i-v-lam
                    if h < -D:
                        continue
                    assert -3*D <= k <= D
                    if h == i+j:
                        lead.add((h, k))
                    weight = coeff[i][v]*coeff[j][u]
                    for r in range(h+D+1):
                        for s in range(h+D+1-r):
                            term = k+lam-r, h-k-lam-s
                            output[term] = (output.get(term, Q(0)) + weight *
                                            ex[k+lam][r] * ex[h-k-lam][s])
            assert {k: v for k, v in output.items() if v} == {(i, j): Q(1)}
        assert len(lead) == len(cols)
    print("Inverse coefficients and all 75 shifted columns through h=-4 OK")


def grid_and_block_checks():
    for D in range(1, 6):
        pts = [(i, s-i) for s in range(D+1) for i in range(s+1)]
        grid = sp.Matrix([[comb(x, i)*comb(y, j) for i, j in pts] for x, y in pts])
        assert grid.is_lower and grid.det() == 1

    # Test the transfer on the leading homogeneous layer at D=1, basis X,Y.
    # C0 Y = C1 X, so the uncut spaces attain ratio 2.
    x, y = sp.symbols("x y")
    C0 = sp.Matrix([[0, 0], [0, 1], [1, 0]])
    C1 = sp.Matrix([[0, 1], [1, 0], [0, 0]])
    assert C0[:, 1] == C1[:, 0]
    row = sp.Matrix([y, -x])
    a = sp.Matrix([[1, 0], [0, 1], [1, 1]])
    b = sp.Matrix([[1, 1], [1, -1], [0, 1]])
    make = lambda M, C: sp.kronecker_product(M, C)
    uncut = make(a, C0).row_join(make(b, C1))
    assert uncut.rank() < uncut.cols
    cut = make(a, C0*row).row_join(make(b, C1*row))
    minor = cut.extract([1, 2, 4, 5], range(4)).det()
    assert sp.factor(minor) in (2*y**4, -2*y**4)
    for p, q in [(1, 0), (0, 1), (7, 3), (41, 19)]:
        assert cut.subs({x: p, y: q}).rank() == 4
    assert cut.subs({x: 0, y: 0}).rank() == 0
    print("Five interpolation grids and a symbolic block matrix with a rank drop OK")


def taylor_checks():
    T, z = sp.symbols("T z")
    for D, n in [(1, 3), (3, 3), (4, 2)]:
        M = lcm(*range(1, D+2))
        order = (D+1)*(n+1)
        basis = []
        for v in range(order):
            k, ell = divmod(v, D+1)
            bn = lambda h: prod(T-j for j in range(h))/sp.Integer(factorial(h))
            basis.append(sp.Poly(bn(D+1)**k * bn(ell), T))
        change = sp.Matrix([[f.nth(j) for j in range(order)] for f in basis])
        assert change.is_lower and change.det()
        indices = [(lam, j) for lam in range(D+1) for j in range(n+1)]
        powers = sp.Matrix([[comb(v, j)*lam**(v-j) if v >= j else 0
                             for lam, j in indices] for v in range(order)])
        alt = sp.Matrix([[sp.Poly(f.as_expr().subs(T, lam+z), z).nth(j)
                          for lam, j in indices] for f in basis])
        assert alt == change*powers
        assert all((val*M**j).is_integer for i, (_, j) in enumerate(indices)
                   for val in alt[:, i])
    print("Three Taylor basis changes, including all derivative denominators, OK")


def pairing_checks():
    # A nontrivial exact kernel with a scalar target and three frequencies.
    z = sp.symbols("z")
    D, n, m = 2, 3, 4
    indices = [(lam, j) for lam in range(D+1) for j in range(n+1)]
    N = len(indices)
    rows = sp.Matrix([[comb(v, j)*lam**(v-j) if v >= j else 0 for lam, j in indices]
                      for v in range(N-1)])
    vec, = rows.nullspace()
    vec = vec*lcm(*(int(a.q) for a in vec))
    assert rows*vec == sp.zeros(N-1, 1)
    polys = [sum(vec[lam*(n+1)+j]*z**j/sp.factorial(j) for j in range(n+1))
             for lam in range(D+1)]
    g = sum(sp.exp(lam*(z-m))*P for lam, P in enumerate(polys))
    pairings = []
    for v in range(6):
        value = sp.factorial(n)*sp.diff(g, z, v).subs(z, m)
        assert value.is_integer
        direct = sum(a*comb(v, i)*lam**(v-i)*m**(j-i) *
                     (factorial(n)//factorial(j-i))
                     for (lam, j), a in zip(indices, vec)
                     for i in range(min(v, j)+1))
        assert direct == value
        pairings.append(value)
    assert any(pairings)
    print("Scalar Taylor kernel and six exact differentiated pairings OK")


if __name__ == "__main__":
    small_examples()
    series_checks()
    grid_and_block_checks()
    taylor_checks()
    pairing_checks()
    print("Only finite algebraic checks. No certification of the asymptotic theorem.")
