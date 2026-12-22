"""Exact checks for paper.md.

Domain: integers 0 <= x < b, c >= 1. The target is integrality of
H_b-H_x+1/c. The paper's asserted strict bound is asymptotic ONLY.
No floating point tests or blind search. This program verifies the finite
certificates and samples identities, not all quantifiers in the proof.
Run with -B and optionally --symbolic (SymPy 1.14).
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm, prod
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def choose(n, k):
    """Generalized binomial with an integer upper entry."""
    if k < 0:
        return 0
    return comb(n, k) if n >= 0 else (-1)**k * comb(k-1-n, k)


def H(n):
    return sum((F(1, i) for i in range(1, n+1)), F(0))


def solution(x, b, c):
    if not (0 <= x < b and c >= 1):
        raise ValueError("invalid interval")
    return (H(b)-H(x)+F(1, c)).denominator == 1


def fixtures():
    for case in [(0, 3, 6), (1, 3, 6), (2, 6, 20), (0, 1, 1)]:
        assert solution(*case)
    for case in [(0, 3, 7), (0, 3, 5), (2, 6, 21), (0, 2, 3)]:
        assert not solution(*case)
    for case in [(-1, 3, 6), (3, 3, 6), (0, 3, 0)]:
        try:
            solution(*case)
        except ValueError:
            continue
        raise AssertionError(case)
    rng = Random(28871)
    for _ in range(80):
        b, c = rng.randrange(1, 50), rng.randrange(1, 150)
        x = rng.randrange(b)
        d = lcm(*range(x+1, b+1), c)
        assert solution(x, b, c) == ((sum(d//i for i in range(x+1, b+1))+d//c) % d == 0)


def log_interval(q):
    """Bounds via atanh after scaling into [1,2]."""
    q = F(q)
    assert q > 0

    def atanh_log(x):
        y = (x-1)/(x+1)
        assert 0 <= y <= F(1, 3)
        M = 24
        lo = 2*sum(y**(2*i+1)/(2*i+1) for i in range(M))
        return lo, lo + 2*y**(2*M+1)/((2*M+1)*(1-y*y))

    e = 0
    while q < 1:
        q *= 2
        e -= 1
    while q > 2:
        q /= 2
        e += 1
    a, b = atanh_log(q)
    u, v = atanh_log(F(2))
    return a + min(e*u, e*v), b + max(e*u, e*v)


def entropy_bounds(terms):
    lo, hi = F(0), F(0)
    for coeff, arg in terms:
        a, b = log_interval(arg)
        r, s = coeff*arg*a, coeff*arg*b
        lo += min(r, s)
        hi += max(r, s)
    return lo, hi


EPS = F(1, 10000)
ZONES = [(F(1, 5), F(2, 7)), (F(2, 5), F(3, 7)), (F(4, 7), F(2, 3)),
         (F(3, 5), F(2, 3)), (F(4, 5), F(1))]


def constants():
    gain = sum(1/(j+low+EPS)-1/(j+high-EPS)
               for low, high in ZONES for j in range(32))
    assert F("2.717923") < gain < F("2.717924")
    t = F("1.226")
    lo, hi = entropy_bounds([(1, 7), (2, t), (-1, t-1), (-1, t+3), (1, t+4), (-1, t+7)])
    assert F("-.327") < lo <= hi < F("-.326")
    assert (10*F("1.2259")+11)**2 < 541 < (10*t+11)**2
    assert log_interval(F(1, 5))[0] > -4 and log_interval(9)[1] < 4
    assert hi+24*F("0.0001") < F("-.3236")
    assert 7*log_interval(7)[1]-5-5*log_interval(100)[0] < -1
    lo, hi = entropy_bounds([(1, 7), (1, F(9, 2)), (2, F(1, 2)), (-3, F(7, 2))])
    assert F("6.5425") < lo <= hi < F("6.5426")
    assert F("6.55")-7*F(".99") < F("-.34") < F("-.32")
    assert F("3.01")-F("2.70") < F(".32") and F(199, 200) > F(".99")
    print("Exact log enclosures, 160 prime subintervals and final strict margins OK")


def region_certificate():
    # Affine comparisons on the vertices in (u/p,1/p) suffice throughout
    # each rectangle. The checks include the shifts r=0 and r=6.
    count = 0
    for zone, (low, high) in enumerate(ZONES):
        for r in range(7):
            for t in (low+EPS, high-EPS):
                for g in (F(0), F(1, 10**6)):
                    # All of u,e,v,w,z below are divided by p.
                    e = t+(r-1)*g
                    assert 0 <= e < 1
                    if zone < 2:
                        v, w = 7*t+r*g-1-zone, 3*t-zone
                        assert 0 <= v < 1 and 0 <= w < 1
                        assert v > t+e and w+e+t >= 1-g
                        if zone == 0:
                            assert 1 < 7*t+r*g < 2 and 5*t+r*g >= 1
                    elif zone < 4:
                        v, w, z = 7*t+r*g-4, 3*t-1, 4*t+(r-1)*g-2
                        assert 0 <= v < z < e < 1 and v < w < 1
                        if zone == 3:
                            ell = z-v
                            assert ell == e-g-z == 2-3*t-g
                            assert z >= 1-g-t and 0 <= 2*ell < 1-g-t
                    else:
                        w, z = 3*t-2, 4*t+(r-1)*g-3
                        assert 0 <= w < 1 and 0 <= 1-g-t <= z < e
                    count += 1
    print(f"{count} affine vertices for all seven residue classes OK")


def residues(b):
    a = b//7
    g = b-6*a-1
    return [(-1)**i*comb(b, i)*choose(-i-1, a)*choose(b-3*a-1-i, g) for i in range(b+1)]


def rational(b, k):
    a = b//7
    g = b-6*a-1
    return F(factorial(b)*prod(k-j for j in range(1, a+1)),
             factorial(a)*factorial(g)*prod((k+i)*(k+b-i) for i in range(3*a+1)))


def small_forms():
    for b in range(7, 57):
        a = b//7
        c = residues(b)
        poles = [*range(3*a+1), *range(b-3*a, b+1)]
        assert sum(c) == 0
        for i in poles:
            # Direct derivative of the canceled denominator, no binomial residue formula.
            direct = F(factorial(b)*prod(-i-j for j in range(1, a+1)),
                       factorial(a)*factorial(b-6*a-1)*prod(k-i for k in poles if k != i))
            assert c[i] == direct
        assert all(c[i] == 0 for i in range(3*a+1, b-3*a))
        assert sum(i**(5*a)*v for i, v in enumerate(c)) == 0
        for k in [1, a, a+1, 2*a+3, b+1]:
            assert rational(b, k) == sum(F(v, k+i) for i, v in enumerate(c))
        q = sum(c[:3*a+1])
        assert q == sum(comb(a, i)*comb(b, i)*comb(6*a-i, 3*a)
                        for i in range(a+1))
        for n in [0, a-1, a, a+1, 1226*a//1000, 10*a]:
            term = F(comb(n, a)*comb(n+b-3*a, b-6*a-1), (n+b+1)*comb(n+b, b))
            assert term == rational(b, n+1)
            if n >= a:
                mass = term * (n+b) * (n+b+1)
                nxt = rational(b, n+2) * (n+b+1) * (n+b+2)
                assert nxt*(n+1-a)*(n+3*a+2)*(n+b) == mass*(n+1)**2*(n+b-3*a+1)
        p = sum(c[i]*H(i) for i in range(3*a+1))
        p -= sum(c[b-i]*(H(b)-H(b-i)) for i in range(3*a+1))
        I = q*H(b)-p
        assert I == -sum(y*H(i) for i, y in enumerate(c))
        assert I > sum(rational(b, k) for k in range(a+1, 2*a+2)) > 0
        assert (lcm(*range(1, 3*a+1))*p).denominator == 1
    print("50 direct rational functions, partial fractions, positive Q, mass ratios and clearing OK")


def lift_checks():
    count = 0
    for p in (3, 5, 7, 11):
        for m in range(-4, 5):
            for j in range(4):
                for e in range(1, p):
                    for s in range(e):
                        x = choose(m*p+s, j*p+e)
                        assert x % p == 0
                        rhs = m*choose(m-1, j)*(-1)**(e-1-s)*factorial(s)*factorial(e-1-s)
                        assert (x//p*factorial(e)-rhs) % p == 0
                        count += 1
    print(f"{count} first-order lifts, including negative upper entries OK")

def local_criteria(b, p):
    # Use the actual inequalities rather than p>10^6 and trimmed intervals.
    # They test many small-prime cases to which the local arguments still apply.
    a = b//7
    u, e, w, z, v = (t % p for t in (a, b-6*a-1, 3*a, b-3*a-1, b))
    if v > u+e and w+e+u >= p-1:
        if p <= 3*a:
            return 1, 1
        if b < 2*p and p <= b-2*a and b-6*a-1 < p:
            return 1, 1
    if p <= 3*a:
        if v < z < e:
            if z >= p-1-u and 0 <= z-v == e-1-z and 2*(z-v) < p-1-u and v <= w:
                return 3, 2
            return 2, 1
        if p-1-u <= z < e:
            return 4, 1
    return 0, 0


def blocks():
    counts = [0]*5
    doubled, paired = set(), set()
    for b in range(7, 302):
        a = b//7
        c = residues(b)
        q = sum(c[:3*a+1])
        d, full = lcm(*range(1, 3*a+1)), lcm(*range(1, b+1))
        harmonics = [0]
        for i in range(1, b+1):
            harmonics.append(harmonics[-1]+full//i)
        dp, rem = divmod(d*(q*harmonics[-1]+sum(t*h for t, h in zip(c, harmonics))), full)
        assert rem == 0
        G = 1
        for p in range(max(3, isqrt(b+a)+1), b+1):
            if any(p % i == 0 for i in range(2, isqrt(p)+1)):
                continue
            case, s = local_criteria(b, p)
            if not case:
                continue
            counts[case] += 1
            G *= p**s
            assert all(t % p**(s-1) == 0 for t in c)
            for start in range(0, b+1, p):
                end = min(start+p, b+1)
                assert sum(c[start:min(end, 3*a+1)]) % p**s == 0
                assert sum(c[max(start, b-3*a):end]) % p**s == 0
            assert q % p**s == dp % p**s == 0, (b, p, case)
            if s == 2:
                doubled.add(b % 7)
            if p > 3*a:
                paired.add(b % 7)
                assert all((c[p+y]+c[y]) % p == 0 for y in range(b-p+1))
        assert dp % G == q % G == 0
        # Raw Q retains the full clearing factor in the scaled coefficient.
        for x in (0, a, 3*a):
            assert ((q//G)*d*harmonics[x]) % full == 0
    assert paired == doubled == set(range(7))
    print(f"{sum(counts)} local checks, by type I,II,III,IV = {counts[1:]}, all residues OK")


def symbolic():
    import sympy as sp
    X, t = sp.symbols("X t")
    assert sp.expand(t**2*(t+4)-(t-1)*(t+3)*(t+7)) == -5*t**2-11*t+21
    for b in (7, 8, 10, 13, 14, 17, 20):
        a = b//7
        E = sp.prod(X-j for j in range(1, a+1))/sp.factorial(a)
        E *= sp.prod(X+j for j in range(3*a+1, b-3*a))/sp.factorial(b-6*a-1)
        c = residues(b)
        # Check the polynomial identity after clearing all linear factors.
        den = sp.Poly(sp.prod(X+i for i in range(b+1)), X)
        lhs = sp.Poly(factorial(b)*E, X)
        rhs = sum(value*den.exquo(sp.Poly(X+i, X)) for i, value in enumerate(c))
        assert lhs.domain == rhs.domain == sp.ZZ and lhs == rhs
        for j in range(1, 3*a+1):
            poly = sp.prod(b+X-l for l in range(j))/factorial(j)
            assert sp.Poly(poly, X).nth(1) == comb(b, j)*(sp.harmonic(b)-sp.harmonic(b-j))
    for ell in range(6):
        N = 2*ell+1
        poly = lambda i: sp.prod((X-i-j)*(ell+i-j) for j in range(ell))
        assert sp.expand(sum((-1)**i*comb(N, i)*poly(i) for i in range(N+1))) == 0
    print("SymPy rational identities, endpoint derivatives and degree cancellations OK")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--symbolic", action="store_true")
    args = parser.parse_args()
    fixtures()
    constants()
    region_certificate()
    small_forms()
    lift_checks()
    blocks()
    if args.symbolic:
        symbolic()
    print("PASS: finite checks only, not a formal verification of the theorem")
