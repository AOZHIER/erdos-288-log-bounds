"""Complete exact verification script for the streamlined Erdős–Graham #288 singleton-tail manuscript.

Verifies with ZERO floating-point trust (pure Python integers, fractions.Fraction,
exact 64-bit integer interval sorting, and optional SymPy symbolic checks):
  1. Unit tests (fixtures: known positive solutions, negative cases, invalid inputs,
     exact Euler–Maclaurin bracket tests, exact uint64 division sanity checks).
  2. Direct rational function R(z), partial fractions, residue sum = 0, Vandermonde
     harmonic clearing, exact positive Vandermonde expansion of Q across all 7
     residue classes mod 7, and positive series bounds for small b.
  3. Generalized Lucas theorem (negative upper index) and first-order mod p^2 lift.
  4. All 168 affine vertices across ALL SIX prime zones (including Row II_0:
     t in (2/7, 1/3), j >= 1) and all 7 residue classes r = 0..6 for p >= 7/eps.
  5. Local divisibility across all 6 zones, shared blocks, N < v cases, and
     large-prime pairing (p > 3a) for all b in [7, 364].
  6. Exact Fraction certification of ALL streamlined analytic constants:
       - t_*, alpha_* = 2 - t_*, F(t_*) = lam_I, Vandermonde-binomial lam_Q,
         and sharp kappa_* = (lam_Q - lam_I)/7 = 0.97993744... < 0.980
       - Telescoping majorant upper bound and concavity lower bound for I (a >= 1000)
       - Exact Vandermonde + Binomial Theorem bound 0 < Q < 3(a+1) exp(a lam_Q) (b >= 7)
       - 6-zone arithmetic mass Phi_{13, eps}, one-sided S_sq^+, and S_lin
       - Monotone-path bad-prime bound for K = 80 via Büthe Thm. 2 (< 10,300)
       - Two-regime closure for b >= 10,000,000, kappa = 0.980, q <= exp(0.0014 b),
         and u <= exp(0.0058 b) using Büthe (2018, Thm. 2), Dusart (2018, Thm. 4.2),
         and Rosser–Schoenfeld (1962, Thm. 9).
  7. Complete exact enumeration of ALL solutions (both +1/c and -1/c) for 1 <= b <= 500.
  8. Verification that prod_{b/2 < p <= b} p >= 2^339 >> 2^58 for all 490 <= b <= 2,846
     and Büthe Thm. 2 closure for all b >= 2,846.
  9. Complete rigorous 64-bit integer interval sorting sieve over all 0 <= x < b <= 10,000,000
     followed by exact Fraction Euler–Maclaurin + atanh elimination of EVERY survivor with
     490 <= b <= 10,000,000 and 0 <= x <= 3*(b // 7).

Run:
    python -B publication/erdos288-singleton-journal/verify_e288_singleton_complete.py --symbolic
"""

from argparse import ArgumentParser
import bisect
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm, prod
from random import Random
import time

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled (do not pass -O)")


# ---------------------------------------------------------------------------
# Basic exact helpers
# ---------------------------------------------------------------------------

def choose(n: int, k: int) -> int:
    """Generalized binomial coefficient C(n, k) for arbitrary integer n and k >= 0."""
    if k < 0:
        return 0
    return comb(n, k) if n >= 0 else ((-1) ** k) * comb(k - 1 - n, k)


def H_exact(n: int) -> F:
    return sum((F(1, i) for i in range(1, n + 1)), F(0))


def is_singleton_solution(x: int, b: int, c: int, sign: int = 1) -> bool:
    if not (0 <= x < b and c >= 1 and sign in (1, -1)):
        raise ValueError("invalid parameters")
    return (H_exact(b) - H_exact(x) + F(sign, c)).denominator == 1


def log_interval(q, M: int = 24) -> tuple[F, F]:
    """Certified exact Fraction enclosure [lo, hi] of log(q) for rational q > 0 via atanh."""
    q = F(q)
    assert q > 0
    if q == 1:
        return F(0), F(0)
    e = 0
    while q < 1:
        q *= 2
        e -= 1
    while q > 2:
        q /= 2
        e += 1

    def atanh_log(x: F) -> tuple[F, F]:
        y = (x - 1) / (x + 1)
        assert 0 <= y <= F(1, 3)
        y2 = y * y
        pw = y
        s = F(0)
        for i in range(M):
            s += pw / (2 * i + 1)
            pw *= y2
        lo = 2 * s
        hi = lo + 2 * pw / ((2 * M + 1) * (1 - y2))
        return lo, hi

    a, b = atanh_log(q)
    u, v = atanh_log(F(2))
    return a + min(e * u, e * v), b + max(e * u, e * v)


def sqrt_interval(q, digits: int = 15) -> tuple[F, F]:
    """Certified exact Fraction enclosure [lo, hi] of sqrt(q) for rational q > 0."""
    q = F(q)
    assert q > 0
    S = 10 ** digits
    n = isqrt((q.numerator * S * S) // q.denominator)
    lo, hi = F(n, S), F(n + 1, S)
    assert lo * lo <= q <= hi * hi
    return lo, hi


def entropy_bounds(terms: list[tuple[int, F | int]], M: int = 22) -> tuple[F, F]:
    """Certified Fraction enclosure of sum_j coeff_j * arg_j * log(arg_j)."""
    lo, hi = F(0), F(0)
    for coeff, arg in terms:
        a, b = log_interval(arg, M=M)
        r, s = coeff * F(arg) * a, coeff * F(arg) * b
        lo += min(r, s)
        hi += max(r, s)
    return lo, hi


def em_tail_bounds(n: int) -> tuple[F, F]:
    """Exact Fraction bracket enclosing H_n - gamma - log(n) for every integer n >= 1.

    Follows from the alternating remainder property of the asymptotic expansion of
    psi_Gamma(z) (Olver et al. 2010, eq. (5.11.2) and Section 5.11(ii)) at z = n.
    """
    assert n >= 1
    n2 = n * n
    n4 = n2 * n2
    n6 = n4 * n2
    n8 = n4 * n4
    n10 = n8 * n2
    n12 = n6 * n6
    lo = (F(1, 2 * n) - F(1, 12 * n2) + F(1, 120 * n4)
          - F(1, 252 * n6) + F(1, 240 * n8) - F(1, 132 * n10))
    hi = lo + F(691, 32760 * n12)
    return lo, hi


def primes_up_to(N: int) -> list[int]:
    s = bytearray(b"\x01") * (N + 1)
    s[0] = s[1] = 0
    for i in range(2, isqrt(N) + 1):
        if s[i]:
            s[i * i:N + 1:i] = b"\x00" * len(s[i * i:N + 1:i])
    return [i for i, v in enumerate(s) if v]


# ---------------------------------------------------------------------------
# 1. Fixtures & unit tests
# ---------------------------------------------------------------------------

def run_fixtures():
    for case in [(0, 1, 1), (0, 2, 2), (1, 2, 2), (0, 3, 6), (1, 3, 6), (2, 6, 20)]:
        assert is_singleton_solution(*case, sign=1), case
    for case in [(0, 2, 2), (0, 4, 12), (1, 4, 12)]:
        assert is_singleton_solution(*case, sign=-1), case
    for case in [(0, 3, 7), (0, 3, 5), (2, 6, 21), (0, 2, 3), (0, 4, 11)]:
        assert not is_singleton_solution(*case, sign=1), case
    for case in [(-1, 3, 6), (3, 3, 6), (0, 3, 0)]:
        try:
            is_singleton_solution(*case, sign=1)
        except ValueError:
            continue
        raise AssertionError(f"Expected ValueError for {case}")
    rng = Random(20261225)
    for _ in range(80):
        b, c = rng.randrange(1, 50), rng.randrange(1, 150)
        x = rng.randrange(b)
        d = lcm(*range(x + 1, b + 1), c)
        assert is_singleton_solution(x, b, c, 1) == ((sum(d // i for i in range(x + 1, b + 1)) + d // c) % d == 0)
        assert is_singleton_solution(x, b, c, -1) == ((sum(d // i for i in range(x + 1, b + 1)) - d // c) % d == 0)
    H100 = [F(0)]
    for i in range(1, 101):
        H100.append(H100[-1] + F(1, i))
    for x, b in [(1, 2), (2, 6), (5, 20), (10, 50), (37, 100)]:
        l1, u1 = em_tail_bounds(b)
        l2, u2 = em_tail_bounds(x)
        lg_lo, lg_hi = log_interval(F(b, x), M=18)
        assert lg_lo + l1 - u2 < H100[b] - H100[x] < lg_hi + u1 - l2
    print("[1/9] Fixtures, adversarial inputs, and Euler–Maclaurin bracket tests: PASS")


# ---------------------------------------------------------------------------
# 2. Direct rational function, partial fractions, Vandermonde Q, and lifts
# ---------------------------------------------------------------------------

def residues(b: int) -> list[int]:
    a = b // 7
    g = b - 6 * a - 1
    return [((-1) ** i) * comb(b, i) * choose(-i - 1, a) * choose(b - 3 * a - 1 - i, g) for i in range(b + 1)]


def rational_R(b: int, k: int) -> F:
    a = b // 7
    g = b - 6 * a - 1
    return F(factorial(b) * prod(k - j for j in range(1, a + 1)),
             factorial(a) * factorial(g) * prod((k + i) * (k + b - i) for i in range(3 * a + 1)))


def verify_small_forms_and_lifts():
    for b in range(7, 64):
        a = b // 7
        c = residues(b)
        poles = [*range(3 * a + 1), *range(b - 3 * a, b + 1)]
        assert sum(c) == 0
        for i in poles:
            direct = F(factorial(b) * prod(-i - j for j in range(1, a + 1)),
                       factorial(a) * factorial(b - 6 * a - 1) * prod(k - i for k in poles if k != i))
            assert c[i] == direct
        assert all(c[i] == 0 for i in range(3 * a + 1, b - 3 * a))
        for k in (1, a, a + 1, 2 * a + 3, b + 1):
            assert rational_R(b, k) == sum(F(v, k + i) for i, v in enumerate(c))
        q = sum(c[:3 * a + 1])
        # Exact positive Vandermonde expansion of Q (Proposition 8.2)
        q_vand = sum(comb(a, l) * comb(b, l) * comb(6 * a - l, 3 * a) for l in range(a + 1))
        assert q == q_vand > 0
        p = (sum(c[i] * H_exact(i) for i in range(3 * a + 1))
             - sum(c[b - i] * (H_exact(b) - H_exact(b - i)) for i in range(3 * a + 1)))
        I_val = q * H_exact(b) - p
        assert I_val == -sum(v * H_exact(i) for i, v in enumerate(c))
        assert I_val > sum(rational_R(b, k) for k in range(a + 1, 2 * a + 2)) > 0
        assert (lcm(*range(1, 3 * a + 1)) * p).denominator == 1

    # Also check Q == q_vand up to b = 120
    for b in range(64, 121):
        a = b // 7
        q = sum(residues(b)[:3 * a + 1])
        q_vand = sum(comb(a, l) * comb(b, l) * comb(6 * a - l, 3 * a) for l in range(a + 1))
        assert q == q_vand > 0

    lift_cnt = 0
    for p in (3, 5, 7, 11):
        for m in range(-4, 5):
            for j in range(4):
                for e in range(1, p):
                    for s in range(e):
                        x = choose(m * p + s, j * p + e)
                        assert x % p == 0
                        rhs = m * choose(m - 1, j) * ((-1) ** (e - 1 - s)) * factorial(s) * factorial(e - 1 - s)
                        assert ((x // p) * factorial(e) - rhs) % p == 0
                        lift_cnt += 1
    print(f"[2/9] 57 direct rational forms, 114 Vandermonde Q checks & {lift_cnt} mod-p^2 lifts: PASS")


# ---------------------------------------------------------------------------
# 3. Six-zone affine vertex certificate (all 7 residue classes, p >= 7/eps)
# ---------------------------------------------------------------------------

ZONES6 = [
    ("I1",  F(1, 5), F(2, 7), 0),
    ("II0", F(2, 7), F(1, 3), 1),
    ("I2",  F(2, 5), F(3, 7), 0),
    ("II",  F(4, 7), F(2, 3), 0),
    ("III", F(3, 5), F(2, 3), 0),
    ("IV",  F(4, 5), F(1, 1), 0),
]

EPS = F(1, 15000)
J_EFF = 13


def verify_six_zone_vertices():
    g_max = EPS / 7
    cnt = 0
    for name, low, high, _ in ZONES6:
        for r in range(7):
            for t in (low + EPS, high - EPS):
                for g in (F(0), g_max):
                    e = t + (r - 1) * g
                    assert 0 <= e < 1
                    if name == "I1":
                        v, w = 7 * t + r * g - 1, 3 * t
                        assert 0 <= v < 1 and 0 <= w < 1
                        assert v > t + e and w + e + t >= 1 - g
                        assert 1 < 7 * t + r * g < 2 and 5 * t + r * g > 1
                    elif name == "II0":
                        v, w, z = 7 * t + r * g - 2, 3 * t, 4 * t + (r - 1) * g - 1
                        assert 0 <= v < z < e < 1 and 0 <= w < 1
                    elif name == "I2":
                        v, w = 7 * t + r * g - 2, 3 * t - 1
                        assert 0 <= v < 1 and 0 <= w < 1
                        assert v > t + e and w + e + t >= 1 - g
                    elif name == "II":
                        v, w, z = 7 * t + r * g - 4, 3 * t - 1, 4 * t + (r - 1) * g - 2
                        assert 0 <= v < z < e < 1 and v < w < 1
                    elif name == "III":
                        v, w, z = 7 * t + r * g - 4, 3 * t - 1, 4 * t + (r - 1) * g - 2
                        assert 0 <= v < z < e < 1 and v < w < 1
                        ell = z - v
                        assert ell == e - g - z == 2 - 3 * t - g
                        assert z >= 1 - g - t and 0 <= 2 * ell < 1 - g - t
                    elif name == "IV":
                        w, z = 3 * t - 2, 4 * t + (r - 1) * g - 3
                        assert 0 <= w < 1 and 0 <= 1 - g - t <= z < e
                    cnt += 1
    print(f"[3/9] All {cnt} six-zone affine vertices (incl. Row II_0, eps=1/15000, p>=105,000): PASS")


# ---------------------------------------------------------------------------
# 4. Local block divisibility across all 6 zones & all 7 residues
# ---------------------------------------------------------------------------

def local_criteria_6zones(b: int, p: int) -> tuple[str, int]:
    a = b // 7
    u, e, w, z, v = (t % p for t in (a, b - 6 * a - 1, 3 * a, b - 3 * a - 1, b))
    if v > u + e and w + e + u >= p - 1:
        if p <= 3 * a:
            return "I", 1
        if b < 2 * p and p <= b - 2 * a and b - 6 * a - 1 < p:
            return "I1_large", 1
    if p <= 3 * a:
        if v < z < e:
            if z >= p - 1 - u and 0 <= z - v == e - 1 - z and 2 * (z - v) < p - 1 - u and v < w:
                return "III", 2
            if a // p >= 1 and 7 * u + (b % 7) - 2 * p == v:
                return "II0", 1
            return "II", 1
        if p - 1 - u <= z < e:
            return "IV", 1
    return "", 0


def verify_local_blocks():
    counts = {"I": 0, "I1_large": 0, "II0": 0, "II": 0, "III": 0, "IV": 0}
    seen_res = {k: set() for k in counts}
    for b in range(7, 365):
        a = b // 7
        c = residues(b)
        q = sum(c[:3 * a + 1])
        d, full = lcm(*range(1, 3 * a + 1)), lcm(*range(1, b + 1))
        harmonics = [0]
        for i in range(1, b + 1):
            harmonics.append(harmonics[-1] + full // i)
        dp, rem = divmod(d * (q * harmonics[-1] + sum(t * h for t, h in zip(c, harmonics))), full)
        assert rem == 0
        G = 1
        for p in primes_up_to(b):
            if p <= max(2, isqrt(b + a)):
                continue
            tag, s = local_criteria_6zones(b, p)
            if not s:
                continue
            counts[tag] += 1
            seen_res[tag].add(b % 7)
            G *= p ** s
            assert all(t % (p ** (s - 1)) == 0 for t in c)
            for start in range(0, b + 1, p):
                end = min(start + p, b + 1)
                assert sum(c[start:min(end, 3 * a + 1)]) % (p ** s) == 0
                assert sum(c[max(start, b - 3 * a):end]) % (p ** s) == 0
            assert q % (p ** s) == 0 and dp % (p ** s) == 0
            if tag == "I1_large":
                assert all((c[p + y] + c[y]) % p == 0 for y in range(b - p + 1))
        assert dp % G == 0 and q % G == 0
    for tag in ("I", "I1_large", "II0", "II", "III", "IV"):
        assert seen_res[tag] == set(range(7)), (tag, seen_res[tag])
    print(f"[4/9] Local 6-zone block divisibility (b<=364, all 7 residues hit in every zone): {counts} PASS")


# ---------------------------------------------------------------------------
# 5. Pure-Fraction certification of streamlined analytic bounds & b_0 = 10,000,000
# ---------------------------------------------------------------------------

def verify_analytic_effective_bounds():
    # (a) Large-start H_b - H_x < 0.9 for all b >= 77, x > 3*(b//7)
    assert log_interval(F(83, 34))[1] < F(9, 10)
    assert F(17, 77 - 16) < F(1, 2)

    # (b) Exact saddle points t_* = (sqrt(541)-11)/10 and alpha_* = 2 - t_*
    s541_lo, s541_hi = sqrt_interval(541, 15)
    t_lo, t_hi = (s541_lo - 11) / 10, (s541_hi - 11) / 10
    a_lo, a_hi = 2 - t_hi, 2 - t_lo

    # Certify lam_I = F(t_*)
    Ft_lo_l, Ft_lo_h = entropy_bounds([(1, 7), (2, t_lo), (-1, t_lo - 1),
                                       (-1, t_lo + 3), (1, t_lo + 4), (-1, t_lo + 7)])
    Fp_arg = (t_lo * t_lo * (t_lo + 4)) / ((t_lo - 1) * (t_lo + 3) * (t_lo + 7))
    _, Fp_hi = log_interval(Fp_arg, M=16)
    lamI_lo = Ft_lo_l
    lamI_hi = Ft_lo_h + Fp_hi * (t_hi - t_lo)
    assert F(-3263468, 10**7) < lamI_lo <= lamI_hi < F(-3263467, 10**7)

    # Certify Vandermonde-binomial lam_Q = log(7^7 (6-a)^6 / (3^3 (1-a)(7-a)^7 (3-a)^3))
    num_lo = (F(7) ** 7) * ((6 - a_hi) ** 6)
    num_hi = (F(7) ** 7) * ((6 - a_lo) ** 6)
    den_lo = (F(3) ** 3) * (1 - a_hi) * ((7 - a_hi) ** 7) * ((3 - a_hi) ** 3)
    den_hi = (F(3) ** 3) * (1 - a_lo) * ((7 - a_lo) ** 7) * ((3 - a_lo) ** 3)
    lamQ_lo, _ = log_interval(num_lo / den_hi, M=22)
    _, lamQ_hi = log_interval(num_hi / den_lo, M=22)
    assert F(65332153, 10**7) < lamQ_lo <= lamQ_hi < F(65332154, 10**7)

    # Certify sharp asymptotic kappa_* = (lam_Q - lam_I)/7 < 0.980
    kstar_lo = (lamQ_lo - lamI_hi) / 7
    kstar_hi = (lamQ_hi - lamI_lo) / 7
    assert F(9799374, 10**7) < kstar_lo <= kstar_hi < F(9799375, 10**7) < F(980, 1000)

    # Certify (1 - alpha_*/7)^{-6} < 2.0201 < 3 (Proposition 8.2)
    assert (F(7) / (7 - a_hi)) ** 6 < F(20201, 10000) < 3

    # (c) Proposition 8.1 telescoping majorant & concavity lower bound (a >= 1000)
    # Upper: 7^5 * sqrt(448/(2*pi)) * e^{1/4000} < 150,000
    _, sq448_hi = sqrt_interval(F(448) / (2 * F(31415, 10000)), 12)
    assert F(1, 4000) < log_interval(F(1001, 1000), M=16)[0]
    assert (7 ** 5) * sq448_hi * F(1001, 1000) < 150_000
    # Lower at k_0 = floor(t_* a): F'(1.224) < 0.01 and sqrt prefactor > e^{-3.55}
    tc = F(1224, 1000)
    assert log_interval((tc * tc * (tc + 4)) / ((tc - 1) * (tc + 3) * (tc + 7)), M=16)[1] < F(1, 100)
    tl, tu = F(12249, 10000), F(1226, 1000)
    rad_lo = (7 * (tl - 1)) / (2 * F(31416, 10000) * tu * tu * (tu + 4) * (tu + 3) * (tu + 7))
    pref_lo, _ = sqrt_interval(rad_lo, 12)
    assert log_interval(pref_lo, M=16)[0] > F(-355, 100)

    # (d) Exact two-regime effective proof for a0 = 1,428,571 (b0 = 10,000,000)
    a0 = 1_428_571
    b0 = 10_000_000
    assert b0 // 7 == a0
    p_min = F(a0) / (J_EFF - EPS)
    assert p_min >= 1423 and p_min >= 7 / EPS and p_min * p_min > 8 * a0 + 6

    Phi_J = sum(1 / (j + L + EPS) - 1 / (j + U - EPS) for _, L, U, j0 in ZONES6 for j in range(j0, J_EFF))
    S_lin = sum(1 / (j + L + EPS) + 1 / (j + U - EPS) for _, L, U, j0 in ZONES6 for j in range(j0, J_EFF))
    S_sq_one_hi = sum(sqrt_interval(1 / (j + L + EPS), 12)[1] for _, L, U, j0 in ZONES6 for j in range(j0, J_EFF))
    assert S_lin < F(523852, 10000) and S_sq_one_hi < F(388584, 10000)

    # Regime 1 (a0 <= a <= 2e18): Büthe Thm. 2 one-sided 0 < x - theta(x) <= 1.95*sqrt(x)
    sa0_lo, _ = sqrt_interval(a0, 12)
    _, s3_hi = sqrt_interval(3, 12)
    assert 5 * (2 * 10**18) == 10**19
    logG_r1 = Phi_J - F(195, 100) * S_sq_one_hi / sa0_lo
    logD_r1 = 3 + F(94, 100) * s3_hi / sa0_lo
    assert logG_r1 > F(2685166, 10**6) and logD_r1 < F(3001363, 10**6)
    assert log_interval(F(300_000) / sa0_lo, M=16)[1] < 6
    margin_r1 = logG_r1 - logD_r1 - lamI_hi - F(6, a0)
    assert margin_r1 > F(101, 10000)

    # Regime 2 (a > 2e18): Büthe Thm. 2 (x <= 10^19) + Dusart Thm. 4.2 (x > 10^19) + Rosser-Schoenfeld Thm. 9
    lg19_lo, _ = log_interval(10**19, M=20)
    assert F(1513, 10) / (lg19_lo ** 4) < F(42, 10**6)
    assert F(195, 100) ** 2 < (F(42, 10**6) ** 2) * (153 * 10**15)
    assert F(94, 100) ** 2 < (F(43, 10**6) ** 2) * (6 * 10**18)
    logG_r2 = Phi_J - F(42, 10**6) * S_lin
    logD_r2 = 3 + 3 * F(43, 10**6)
    assert logG_r2 > F(2746363, 10**6) and logD_r2 <= F(3000129, 10**6)
    margin_r2 = logG_r2 - logD_r2 - lamI_hi - F(6, a0)
    assert margin_r2 > F(725, 10000)

    # Corollary 1.2(b): q <= exp(0.0014 b)
    assert F(14, 10000) * (7 + F(6, a0)) < margin_r1

    # Condition Q * Delta < I for kappa = 0.980
    kappa = F(980, 1000)
    err1_hi = (log_interval(3 * (a0 + 1), M=16)[1] + F(3, 2) * log_interval(a0, M=16)[1] + 4) / a0
    assert err1_hi < F(41, a0)
    margin_cond1 = 7 * kappa - (lamQ_hi - lamI_lo) - err1_hi
    assert margin_cond1 > F(4, 10000)

    # (e) Monotone-path bad-prime bound for K = 80 via Büthe Thm. 2 (< 10,300)
    _, s80_hi = sqrt_interval(80, 12)
    _, l80_hi = log_interval(80, M=16)
    _, l1pl80_hi = log_interval(1 + l80_hi, M=16)
    assert (80 + (3 * 80) // 7) * (80 + F(94, 100) * s80_hi + l1pl80_hi) < 10_300

    assert b0 // 80 >= 1423
    sb0_lo, _ = sqrt_interval(b0, 12)
    den_r1 = F(79, 80) - F(195, 100) / sb0_lo - F(10_300, b0)
    den_r2 = F(79, 80) - F(42, 10**6) * (1 + F(1, 80)) - F(10_300, b0)
    assert den_r1 > F(98585, 100000) > kappa + F(58, 10000)
    assert den_r2 > F(98642, 100000) > kappa + F(58, 10000)

    print(f"[5/9] Pure-Fraction analytic certification (b0={b0:,}, kappa=0.980, kappa_*={float(kstar_hi):.7f}, "
          f"margin_R1/a={float(margin_r1):.6f}, den_R1/b={float(den_r1):.6f}): PASS")


# ---------------------------------------------------------------------------
# 6. Exhaustive exact enumeration for 1 <= b <= 500 (both signs)
# ---------------------------------------------------------------------------

def verify_small_range_500():
    H = [F(0)]
    for i in range(1, 501):
        H.append(H[-1] + F(1, i))
    plus_sols = []
    minus_sols = []
    for b in range(1, 501):
        for x in range(b):
            S = H[b] - H[x]
            mp = S.numerator // S.denominator + 1
            if (mp - S).numerator == 1:
                plus_sols.append((x, b, (mp - S).denominator, mp))
            mm = S.numerator // S.denominator
            if S == mm:
                mm -= 1
            if (S - mm).numerator == 1 and b - x >= 2:
                minus_sols.append((x, b, (S - mm).denominator, mm))
    assert plus_sols == [(0, 1, 1, 2), (0, 2, 2, 2), (1, 2, 2, 1),
                         (0, 3, 6, 2), (1, 3, 6, 1), (2, 6, 20, 1)], plus_sols
    assert minus_sols == [(0, 2, 2, 1), (0, 4, 12, 2), (1, 4, 12, 1)], minus_sols
    print("[6/9] Exhaustive exact enumeration 1 <= b <= 500: 6 (+1/c) and 3 (-1/c, b-x>=2) solutions: PASS")


# ---------------------------------------------------------------------------
# 7. Exact prime-product lower bound prod_{b/2 < p <= b} p > 2^58 for all b >= 490
# ---------------------------------------------------------------------------

def verify_prime_product_58bits():
    ps = primes_up_to(2_846)
    threshold = 1 << 58
    min_prod = None
    lo_idx = bisect.bisect_right(ps, 490 // 2)
    hi_idx = bisect.bisect_right(ps, 490)
    cur = prod(ps[lo_idx:hi_idx])
    for b in range(490, 2_847):
        while hi_idx < len(ps) and ps[hi_idx] <= b:
            cur *= ps[hi_idx]
            hi_idx += 1
        while lo_idx < hi_idx and ps[lo_idx] <= b // 2:
            cur //= ps[lo_idx]
            lo_idx += 1
        assert cur > threshold, (b, cur.bit_length())
        if min_prod is None or cur < min_prod:
            min_prod = cur
    # For b >= 2,846 (b/2 >= 1,423): Büthe Thm. 2 gives theta(b) - theta(b/2) > 0.5*b - 1.95*sqrt(b) > 1318 > 58*log 2
    _, s2846_hi = sqrt_interval(2_846, 12)
    assert F(2_846, 2) - F(195, 100) * s2846_hi > 1_318 > 58 * log_interval(2)[1]
    print(f"[7/9] Exact prime product prod_(b/2<p<=b) p >= 2^{min_prod.bit_length() - 1} >> 2^58 for 490 <= b <= 2,846 (+ Büthe for b>=2,846): PASS")


# ---------------------------------------------------------------------------
# 8. Rigorous 64-bit integer sorting sieve + exact Fraction certification up to B = 10,000,000
# ---------------------------------------------------------------------------

def verify_range_10m():
    t0 = time.time()
    B = 10_000_000
    S = np.uint64(1 << 58)
    MASK = np.uint64((1 << 58) - 1)
    ks = np.arange(1, B + 1, dtype=np.uint64)
    a = S // ks
    for k_chk in (1, 2, 3, 7, 490, 1234567, B):
        assert int(a[k_chk - 1]) == (1 << 58) // k_chk

    A = np.empty(B + 1, dtype=np.uint64)
    A[0] = 0
    np.cumsum(a, out=A[1:])
    assert int(A[B]) < (1 << 63)
    assert int(A[1000]) == sum((1 << 58) // k for k in range(1, 1001))

    r = A & MASK
    del A, a, ks
    order = np.argsort(r, kind="mergesort")
    rs = r[order]
    tol = np.uint64(B)
    N = B + 1

    survivors = []
    step = 1
    while step < N:
        diff = rs[step:] - rs[:-step]
        idx = np.nonzero(diff <= tol)[0]
        if len(idx) == 0:
            break
        for i in idx:
            u, v = int(order[i]), int(order[i + step])
            x, b = (u, v) if u < v else (v, u)
            d_back = (int(r[x]) - int(r[b])) & int(MASK)
            if d_back <= b - x and b >= 490 and x <= 3 * (b // 7):
                survivors.append((x, b))
        step += 1

    i = N - 1
    while i > 0 and int(S) - int(rs[i]) + int(rs[0]) <= int(tol):
        j = 0
        while j < i:
            if int(S) - int(rs[i]) + int(rs[j]) > int(tol):
                break
            u, v = int(order[i]), int(order[j])
            x, b = (u, v) if u < v else (v, u)
            d_back = (int(r[x]) - int(r[b])) & int(MASK)
            if d_back <= b - x and b >= 490 and x <= 3 * (b // 7):
                survivors.append((x, b))
            j += 1
        i -= 1
    t1 = time.time()

    min_dist = F(1)
    closest = None
    min_x = B + 1
    for x, b in survivors:
        assert x >= 10, f"Unexpected x < 10 survivor: {(x, b)}"
        if x < min_x:
            min_x = x
        l1, u1 = em_tail_bounds(b)
        l2, u2 = em_tail_bounds(x)
        lg_lo, lg_hi = log_interval(F(b, x), M=14)
        lo = lg_lo + l1 - u2
        hi = lg_hi + u1 - l2
        m_lo = lo.numerator // lo.denominator
        m_hi = hi.numerator // hi.denominator
        assert m_lo == m_hi, f"Straddles integer: {(x, b)}"
        dist_lo = min(lo - m_lo, (m_lo + 1) - hi)
        assert dist_lo > F(1, 1 << 58), f"Could satisfy 1/c < 2^-58: {(x, b)}"
        if dist_lo < min_dist:
            min_dist = dist_lo
            closest = (x, b, m_lo if (lo - m_lo) < (m_lo + 1 - hi) else m_lo + 1)
    t2 = time.time()
    print(f"[8/9] Exhaustive 64-bit sieve + exact Fraction elimination (490 <= b <= {B:,}): "
          f"{len(survivors)} survivors (min_x={min_x}) eliminated in {t2 - t0:.2f}s (sieve {t1 - t0:.2f}s, cert {t2 - t1:.2f}s); "
          f"min ||H_b - H_x|| >= {float(min_dist):.4e} at {closest}: PASS")


# ---------------------------------------------------------------------------
# 9. Optional SymPy symbolic checks
# ---------------------------------------------------------------------------

def verify_symbolic():
    import sympy as sp
    X, t, alpha, a, k, j = sp.symbols("X t alpha a k j")
    assert sp.expand(t ** 2 * (t + 4) - (t - 1) * (t + 3) * (t + 7)) == -5 * t ** 2 - 11 * t + 21
    assert sp.expand((1 - alpha) * (7 - alpha) * (3 - alpha) - alpha ** 2 * (6 - alpha)) == 5 * alpha ** 2 - 31 * alpha + 21
    assert sp.expand((7 * a + j) * (k + 4 * a - 1 + j) - (a - 1 + j) * (k + 7 * a + j) - ((6 * a + 1) * k + 3 * a * (7 * a + j))) == 0
    for b in (7, 8, 10, 13, 14, 17, 20):
        aa = b // 7
        E = sp.prod(X - jj for jj in range(1, aa + 1)) / sp.factorial(aa)
        E *= sp.prod(X + jj for jj in range(3 * aa + 1, b - 3 * aa)) / sp.factorial(b - 6 * aa - 1)
        c = residues(b)
        den = sp.Poly(sp.prod(X + i for i in range(b + 1)), X)
        lhs = sp.Poly(factorial(b) * E, X)
        rhs = sum(value * den.exquo(sp.Poly(X + i, X)) for i, value in enumerate(c))
        assert lhs.domain == rhs.domain == sp.ZZ and lhs == rhs
        for jj in range(1, 3 * aa + 1):
            poly = sp.prod(b + X - l for l in range(jj)) / factorial(jj)
            assert sp.Poly(poly, X).nth(1) == comb(b, jj) * (sp.harmonic(b) - sp.harmonic(b - jj))
    for ell in range(6):
        N = 2 * ell + 1
        poly = lambda i: sp.prod((X - i - jj) * (ell + i - jj) for jj in range(ell))
        assert sp.expand(sum(((-1) ** i) * comb(N, i) * poly(i) for i in range(N + 1))) == 0
    print("[9/9] SymPy symbolic identities (partial fractions, Vandermonde, saddle, telescoping, finite diff): PASS")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--symbolic", action="store_true")
    args = parser.parse_args()
    run_fixtures()
    verify_small_forms_and_lifts()
    verify_six_zone_vertices()
    verify_local_blocks()
    verify_analytic_effective_bounds()
    verify_small_range_500()
    verify_prime_product_58bits()
    verify_range_10m()
    if args.symbolic:
        verify_symbolic()
    else:
        print("[9/9] SymPy symbolic pass skipped (pass --symbolic to enable)")
    print("PASS_TIER_3 (exact finite arithmetic, rational certificates, and b <= 10,000,000 verification)")
