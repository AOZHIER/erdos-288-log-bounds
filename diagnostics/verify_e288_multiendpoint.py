"""Finite checks for docs/E288_MultiEndpoint_20261219.md, with SymPy.

The paper counts integers 0<=x<b<c<=d with H_b-H_x+H_d-H_(c-1) integral.
For the spacing argument the DIFFERENCE of the two totals must be nonzero.
Small positive fixtures (0,3,6,6), (2,6,20,20) and negative fixtures
(0,2,3,3), (2,6,21,21) precede the matrix checks. No asymptotic inference
is made from these checks. Run with assertions enabled, no search.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, comb, factorial, prod
from random import Random

import sympy as sp

if not __debug__:
    raise RuntimeError("Assertions required")


def fixtures():
    def total(x, b, c, d):
        if not 0 <= x < b < c <= d:
            raise ValueError("ordered intervals required")
        return sum(Q(1, a) for a in [*range(x+1, b+1), *range(c, d+1)])

    assert total(0, 3, 6, 6) == 2 and total(2, 6, 20, 20) == 1
    assert total(1, 3, 6, 6) == 1
    assert total(0, 2, 3, 3).denominator != 1
    assert total(2, 6, 21, 21).denominator != 1
    for case in [(-1, 3, 6, 6), (3, 3, 6, 6), (0, 3, 3, 6), (0, 3, 6, 4)]:
        try:
            total(*case)
        except ValueError:
            continue
        raise AssertionError("Invalid domain")
    # The second and third known solutions have the SAME total.
    assert total(1, 3, 6, 6) - total(2, 6, 20, 20) == 0
    rng = Random(28819)
    for _ in range(32):
        x, b, c, d = sorted(rng.sample(range(1, 45), 4))
        assert total(x, b, c, d) == sp.harmonic(b)-sp.harmonic(x)+sp.harmonic(d)-sp.harmonic(c-1)


def algebra():
    # Simple configuration of three lines. All six choices of 1 or 2 lines
    # have slope 1. The full configuration has slope 3/2.
    lines = [sp.Matrix(v) for v in [(1, 0), (0, 1), (1, 1)]]
    for size in (1, 2, 3):
        for vs in combinations(lines, size):
            rank = sp.Matrix.hstack(*vs).rank()
            assert (2*size == 3*rank) == (size == 3)
            assert 2*size <= 3*rank
    e = sp.eye(3)
    coeff = [e[:, [0, 1]], e[:, [1, 2]], e[:, [2, 0]]]
    def blown(cols):
        return sp.Matrix.hstack(*(sp.kronecker_product(z, v) for z, v in zip(coeff, cols)))
    T = blown(lines)
    assert T.shape == (6, 6) and abs(T.det()) == 1
    assert blown([lines[0], lines[1], lines[0]]).det() == 0

    # Recover the full Mat_6 action by closing under generator products.
    gen = []
    inv = T.inv()
    for a, v in enumerate(lines):
        for i, j in product(range(3), range(2)):
            b = sp.zeros(6, 6)
            b[2*i:2*i+2, 2*a+j] = v
            gen.append(inv*b)
    words = [sp.eye(6)]
    # Each generator has rank one, so product images up to sign are finite.
    seen = {tuple(words[0])}
    for w in words:
        for g in gen:
            h = g*w
            if h.is_zero_matrix or tuple(h) in seen:
                continue
            words.append(h)
            seen.add(tuple(h))
        assert len(words) < 1000
    assert sp.Matrix([list(w) for w in words]).rank() == 36

    # Two isomorphic copies, with one simple eigenspace over Q(sqrt(2)).
    kron = sp.kronecker_product
    U = sp.Matrix([[0, 2], [1, 0]])
    B = kron(sp.eye(6), U)
    for a in gen:
        assert B*kron(a, sp.eye(2)) == kron(a, sp.eye(2))*B
    for root in (sp.sqrt(2), -sp.sqrt(2)):
        W = kron(sp.eye(6), sp.Matrix([root, 1]))
        assert B*W == root*W and W.rank() == 6
    assert sp.Matrix(4, 4, lambda i, j: (B**(i+j)).trace()).rank() == 2
    # Separate triangular algebra, with nonzero radical.
    basis = []
    for i, j in [(0, 0), (0, 1), (1, 1)]:
        a = sp.zeros(2)
        a[i, j] = 1
        basis.append(a)
    gram = sp.Matrix(3, 3, lambda i, j: (basis[i]*basis[j]).trace())
    assert gram.nullspace() == [sp.Matrix([0, 1, 0])]
    assert basis[1].nullspace() == [sp.Matrix([1, 0])]
    print("Slopes, square maps, 36-dimensional algebra, two conjugate simple spaces and radical OK")


def arithmetic():
    # Recover the centered log series from psi(2v) and psi(v) independently.
    for j in range(1, 17):
        shifted = -sp.bernoulli(j, sp.S.Half)/j
        coeff = -sp.S.Half if j == 1 else -sp.bernoulli(j)/j
        assert (sp.Rational(2, 2**j)-1)*coeff == shifted
    # Test the reduction of a box of Laurent monomials at dependent points.
    rng = Random(288)
    for case in range(3):
        z = [(101, 103, 101, 103), (3, 9, 27, 81), (11, 13, 17, 19)][case]
        D, J = 2, 4
        box = list(product(range(D+1), repeat=4))
        def evaluate(powers):
            return prod(Q(t)**i for t, i in zip(z, powers))
        reps = {}
        for a in box:
            reps.setdefault(evaluate(a), a)
        if case < 2:
            assert len(reps) < len(box)
        for _ in range(96):
            lam, alpha = rng.randrange(D+1), rng.choice(box)
            expo = [a-lam*eps-rng.randrange(J+1) for a, eps in zip(alpha, (1, -1, -1, 1))]
            qr = [divmod(j+J+D, D+1) for j in expo]
            shift = [(D+1)*q for q, _ in qr]
            remain = reps[evaluate([r for _, r in qr])]
            assert evaluate(expo) == evaluate(shift)*evaluate(remain)/prod(z)**(J+D)
    # The normalization of the five groups of columns and a worst-case
    # determinant budget, checked with exact rational logarithmic ratios.
    for tau in [Q(1, 2), Q(3, 5), Q(1, 5), Q(7, 100), Q(1, 50), Q(1, 123)]:
        q = ceil(200/tau)
        assert 30*q/tau + Q(101, 100)*5*q*(q+3) < comb(5*q, 2)
        assert 3*(q+3)**2 > (q+3)*(2*(q+3)+1)
    x, b = 4, 109
    v, u, lam = Q(2*x+1, 2), Q(2*b+1, 2), Q(3, 11)
    q = 6
    for i, j in product(range(q), range(5)):
        assert (2*v)**i*(2*u)**j == v**(q+3)*2**(i+j)*lam**(-j)*(1/v)**(q+3-i-j)*(lam*u/v)**j
    print("16 centered coefficients, 288 box reductions, five column groups and constants OK")


def weighted_windows():
    # Exhaust both ends of each Laurent support and test floor/ceiling
    # transitions for the separate truncation orders used in section 9.
    count = 0
    for k in (2, 4, 6):
        K = 8*k + 32
        for D in (1, 2, 7, 53):
            for R in (Q(1), Q(17, 16), Q(7, 2), Q(131, 5)):
                width, cut = ceil(D*R), ceil(K*D*R)
                assert width/R <= 2*D and cut/R >= K*D
                for lam, eps, col, shift in product((0, D), (-1, 1), (0, width), (0, cut)):
                    exp = col-lam*eps-shift
                    num = exp+cut+D
                    q, r = divmod(num, width+1)
                    assert 0 <= num <= cut+2*D+width
                    assert 0 <= q <= K+2 and 0 <= r <= width
                    assert exp == q*(width+1)+r-cut-D
                    count += 1
    # S / (S/R^2)^(1/10) with R = (S^theta)^2 at k=4.
    for theta in (Q(0), Q(1, 8), Q(6, 25), Q(1, 4)):
        gain = (1-4*theta)/10
        assert 1-gain == Q(9, 10)+Q(2, 5)*theta
        assert (gain > 0) == (theta < Q(1, 4))
    print(f"{count} weighted support endpoints and four exponent checks OK")


def pairings():
    # Section 4 with n=2, three scalar source lines and eight constraints.
    n, m, u = 2, 3, 4
    cols = list(product(range(3), range(n+1)))
    C = sp.Matrix([[1, 0, 1], [0, 1, 1]])
    A = sp.Matrix(2*u, len(cols), lambda i, k:
                  C[i % 2, cols[k][0]]*comb(i//2, cols[k][1])*cols[k][0]**(i//2-cols[k][1])
                  if i//2 >= cols[k][1] else 0)
    a, = A.nullspace()
    a = a*sp.ilcm(*(entry.q for entry in a))
    assert A*a == sp.zeros(2*u, 1)
    assert all(any(a[3*k+j] for j in range(3)) for k in range(3))
    z, r = sp.symbols("z r")
    basis = [sp.exp(lam*z)*sum(a[3*lam+j]*z**j/factorial(j) for j in range(n+1))
             for lam in range(3)]
    wr = sp.simplify(sp.wronskian(basis, z)*sp.exp(-3*z))
    assert sp.Poly(wr, z).degree() <= 6 and wr != 0
    assert all(sp.diff(wr, z, j).subs(z, 0) == 0 for j in range(4))
    g = (7*r+2)*sum(f*sp.exp(-i*m) for i, f in enumerate(basis))
    values = []
    for v in range(4):
        calc = sp.simplify(factorial(n)*sp.diff(g, z, v).subs(z, m))
        direct = (7*r+2)*sum(a[k]*comb(v, j)*lam**(v-j)*m**(i-j)*factorial(n)/factorial(i-j)
                              for k, (lam, i) in enumerate(cols) for j in range(min(v, i)+1))
        assert sp.expand(calc-direct) == 0
        norm = sp.expand(calc.subs(r, sp.sqrt(2))*calc.subs(r, -sp.sqrt(2)))
        assert norm.is_integer
        values.append(norm)
    assert any(values)
    print("Taylor kernel, Wronskian and four conjugate norm pairings OK")


if __name__ == "__main__":
    fixtures()
    algebra()
    arithmetic()
    weighted_windows()
    pairings()
    print("PASS: finite algebraic checks only")
