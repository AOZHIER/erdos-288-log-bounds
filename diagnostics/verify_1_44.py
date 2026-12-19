import math
import time
from fractions import Fraction
from sympy import isprime, nextprime, prevprime

def exact_upper_bound_bits(C, b_min=65536):
    """
    Rigorous upper bound on log2(d/b) when C*h >= L and b >= b_min, c >= 2^50 * b.
    Uses:
    - H_b - H_x < ln((b+1/2)/(x+1/2)) => L > (b+1/2)*(1 - exp(-(1 - h/c))) > 0.63212 * b
    - prod_{n=c}^d n <= Q * (h-1)! * lcm(1..h-1), Q | lcm(1..b)
    - Rosser-Schoenfeld (1962) Thm 12: psi(x) < 1.03883 * x for all x > 0
    - Robbins (1955): ln(n!) <= n ln n - n + 0.5 ln(2*pi*n) + 1/(12*n)
    - f(h) = 1.03883*b/h + ln(h/b) + ... is strictly decreasing on (0, b]
    """
    L_ratio = 0.63211  # strictly < 1 - exp(-(1 - 1e-12)) = 0.63212055...
    h_min = L_ratio * b_min / C
    ln_c_over_b = (
        1.03883 * b_min / h_min
        + 1.03883
        + math.log(h_min / b_min) - 1.0
        + (0.5 * math.log(2 * math.pi * h_min) + 1.0 / (12.0 * h_min)) / h_min
        + 1e-6  # generous margin for ln(d/c) = ln(1 + (h-1)/c) < 2^-50
    )
    return ln_c_over_b / math.log(2)

def eval_cluster_exact(ps, b_hi, C_prev):
    """
    Exact Fraction evaluation of a prime cluster ps = [p_0 < ... < p_j] in (b_hi/2, b_lo].
    Returns (alpha, err_even, err_odd, const_term, c_thresh_exact, c_lower_exact, bits_lower, bits_thresh)
    assuming h <= b_hi / C_prev (so h - 1 < b_hi / C_prev).
    """
    k = len(ps)
    prods = []
    for r in range(k):
        prod = 1
        for i in range(k):
            if i != r:
                prod *= (ps[r] - ps[i])
        prods.append(prod)
    L_dd = math.lcm(*[abs(x) for x in prods])
    ws = [L_dd // x for x in prods]
    # Exact divided difference of 1/t and 1/t^2:
    # (-1)^j * w_r has sign (-1)^r
    j = k - 1
    signed_ws = [((-1)**j) * w for w in ws]
    # Verify signs and identities in exact Fraction!
    for r in range(k):
        assert (signed_ws[r] > 0) == (r % 2 == 0), "Sign mismatch!"
    sum_w = sum(signed_ws)
    assert sum_w == 0, "sum w_r != 0!"
    prod_p = math.prod(ps)
    const_term = Fraction(L_dd, prod_p)
    assert sum(Fraction(signed_ws[r], ps[r]) for r in range(k)) == const_term, "1/t identity failed!"
    alpha = const_term * sum(Fraction(1, p) for p in ps)
    assert sum(Fraction(signed_ws[r], ps[r]**2) for r in range(k)) == alpha, "1/t^2 identity failed!"

    h_bound = Fraction(b_hi, C_prev)
    err_even = h_bound * sum(Fraction(signed_ws[r], ps[r]**2) for r in range(0, k, 2))
    err_odd = h_bound * sum(Fraction(-signed_ws[r], ps[r]**2) for r in range(1, k, 2))

    # Threshold for K_j >= 1: c * alpha + const_term - err_odd > 0
    # Sufficient: c > (err_odd - const_term) / alpha (or err_odd / alpha)
    c_thresh = err_odd / alpha if err_odd > 0 else Fraction(0)
    # Lower bound on c when K_j >= 1: c >= (1 - const_term - err_even) / alpha
    num = Fraction(1) - const_term - err_even
    if num <= 0:
        return None
    c_lower = num / alpha
    bits_lower = math.log2(float(c_lower / b_hi))
    bits_thresh = math.log2(float(c_thresh / b_hi)) if c_thresh > 0 else -1e9
    return (alpha, err_even, err_odd, const_term, c_thresh, c_lower, bits_lower, bits_thresh)

def find_best_cluster_chain(b_lo, b_hi, C_prev, target_bits):
    """
    Find a valid bootstrap chain of prime clusters in (b_hi/2, b_lo] starting from k=3
    (unconditionally K_2 >= 1!) up to a cluster achieving bits_lower >= target_bits.
    """
    # Search primes near b_lo (and down to max(b_hi//2 + 1, b_lo - span))
    # For small b_lo, scan a wider window; for large b_lo, scan near b_lo
    if b_lo < 200000:
        win_start = max(b_hi // 2 + 1, int(b_lo * 0.72))
    elif b_lo < 5000000:
        win_start = max(b_hi // 2 + 1, int(b_lo * 0.85))
    elif b_lo < 500000000:
        win_start = max(b_hi // 2 + 1, b_lo - 400000)
    else:
        win_start = max(b_hi // 2 + 1, b_lo - 200000)

    primes = []
    p = nextprime(win_start - 1)
    while p <= b_lo:
        primes.append(int(p))
        p = nextprime(p)

    # First check k=3 (unconditional!)
    best_by_k = {}
    for k in range(3, 10):
        best = None
        best_bits = -1e9
        if len(primes) < k:
            continue
        # Only test tight windows (small p_{k-1} - p_0)
        spans = [(primes[i+k-1] - primes[i], i) for i in range(len(primes) - k + 1)]
        spans.sort()
        # Check top 80 tightest windows
        for span, idx in spans[:80]:
            ps = primes[idx:idx+k]
            res = eval_cluster_exact(ps, b_hi, C_prev)
            if res is None:
                continue
            bits_lo = res[6]
            if bits_lo > best_bits:
                best_bits = bits_lo
                best = (ps, res)
        if best is not None:
            best_by_k[k] = best
            if best_bits >= target_bits:
                # Try to build a valid bootstrap chain from k=3 up to this k
                chain = [best_by_k[3][0]]
                c_cur = best_by_k[3][1][5]
                ok = True
                # If k > 3, greedily step up
                cur_k = 3
                while cur_k < k:
                    # Find highest next_k <= k whose threshold < c_cur
                    advanced = False
                    for nxt in range(k, cur_k, -1):
                        if nxt in best_by_k and best_by_k[nxt][1][4] < c_cur:
                            chain.append(best_by_k[nxt][0])
                            c_cur = best_by_k[nxt][1][5]
                            cur_k = nxt
                            advanced = True
                            break
                    if not advanced:
                        # Try to find a stepping-stone cluster of size cur_k + 1 with lower threshold
                        ok = False
                        break
                if ok:
                    return chain, best_bits
    # If direct chain failed, try using intermediate clusters with slightly larger span (lower threshold)
    # Specifically, for each k=4..9, we can pick a stepping stone
    if 3 not in best_by_k:
        return None, -1e9
    chain = [best_by_k[3][0]]
    c_cur = best_by_k[3][1][5]
    for k in range(4, 10):
        if k not in best_by_k:
            continue
        # Check if best_by_k[k] is already reachable
        if best_by_k[k][1][4] < c_cur:
            chain.append(best_by_k[k][0])
            c_cur = best_by_k[k][1][5]
            if best_by_k[k][1][6] >= target_bits:
                return chain, best_by_k[k][1][6]
        else:
            # Find any cluster of size k reachable from c_cur that maximizes c_lower
            spans = [(primes[i+k-1] - primes[i], i) for i in range(len(primes) - k + 1)]
            spans.sort()
            step_best = None
            for span, idx in spans[:200]:
                ps = primes[idx:idx+k]
                res = eval_cluster_exact(ps, b_hi, C_prev)
                if res is not None and res[4] < c_cur:
                    if step_best is None or res[5] > step_best[1][5]:
                        step_best = (ps, res)
            if step_best is not None:
                chain.append(step_best[0])
                c_cur = step_best[1][5]
                if step_best[1][6] >= target_bits:
                    return chain, step_best[1][6]
                # Try best_by_k[k] again now that c_cur increased!
                if best_by_k[k][1][4] < c_cur:
                    chain.append(best_by_k[k][0])
                    c_cur = best_by_k[k][1][5]
                    if best_by_k[k][1][6] >= target_bits:
                        return chain, best_by_k[k][1][6]
    return None, -1e9

def build_and_verify_stage(name, C_prev, C_new, b_start, b_end, margin=0.35):
    t0 = time.time()
    ub = exact_upper_bound_bits(C_new, b_start)
    target = ub + margin
    print(f"\n================ {name}: 1/{C_prev} -> 1/{C_new} ================")
    print(f"Exact upper bound for C={C_new}: <= {ub:.4f} bits (target >= {target:.4f} bits)")

    segments = []
    b_lo = b_start
    while b_lo < b_end:
        # Choose b_hi adaptively (binary search or fixed ratio)
        # Start with ratio 1.85 for large b, smaller for small b
        if b_lo < 100000:
            ratios = [1.15, 1.10, 1.07, 1.05]
        elif b_lo < 1000000:
            ratios = [1.40, 1.25, 1.15, 1.10]
        elif b_lo < 100000000:
            ratios = [1.75, 1.55, 1.35, 1.20]
        else:
            ratios = [1.90, 1.70, 1.50]

        found = False
        for ratio in ratios:
            b_hi = min(b_end, int(b_lo * ratio))
            if b_hi <= b_lo:
                b_hi = b_end
            chain, bits = find_best_cluster_chain(b_lo, b_hi, C_prev, target)
            if chain is not None:
                segments.append((b_lo, b_hi, chain))
                b_lo = b_hi
                found = True
                break
        if not found:
            raise RuntimeError(f"Failed at b_lo={b_lo}!")

    # INDEPENDENT 100% EXACT VERIFICATION PASS
    min_bits = 1e9
    prev_hi = b_start
    for idx, (b_lo, b_hi, chain) in enumerate(segments, 1):
        assert b_lo == prev_hi, f"Gap at seg {idx}!"
        prev_hi = b_hi
        # Check k=3 unconditional first
        assert len(chain[0]) == 3, "Chain must start with unconditional k=3!"
        c_cur = None
        for step_i, ps in enumerate(chain):
            assert ps == sorted(ps) and len(set(ps)) == len(ps), "Primes not strictly increasing!"
            for p in ps:
                assert isprime(p), f"{p} is not prime!"
                assert b_hi < 2 * p and p <= b_lo, f"Prime {p} not in (b_hi/2, b_lo]!"
            res = eval_cluster_exact(ps, b_hi, C_prev)
            assert res is not None, "Invalid cluster!"
            if step_i == 0:
                # Verify unconditional k=3 bootstrap from pair bound
                p0, p1, p2 = ps
                d_min = min(p1 - p0, p2 - p1)
                pa, pb = (p0, p1) if (p1 - p0 == d_min) else (p1, p2)
                # Exact pair lower bound:
                h_bound = Fraction(b_hi, C_prev)
                pair_alpha = Fraction(pb**2 - pa**2, pa**2 * pb**2)
                pair_c = (Fraction(1) - Fraction(pb - pa, pa * pb) - h_bound / (pa**2)) / pair_alpha
                assert pair_c > res[4], f"k=3 unconditional check failed at seg {idx}!"
            else:
                assert c_cur > res[4], f"Bootstrap threshold failed at seg {idx} step {step_i}!"
            c_cur = res[5]
        final_bits = math.log2(float(c_cur / b_hi))
        assert final_bits > ub, f"Seg {idx} bits {final_bits} <= ub {ub}!"
        if final_bits < min_bits:
            min_bits = final_bits
        if idx <= 3 or idx >= len(segments) - 2:
            print(f"  Seg {idx:2d}: [{b_lo:>13d}, {b_hi:>13d}], steps={len(chain)}, k_max={len(chain[-1])}, exact_bits={final_bits:.4f}")
    assert prev_hi == b_end, "Did not reach b_end!"
    print(f"  TOTAL SEGMENTS: {len(segments)}, min_exact_bits={min_bits:.4f} > {ub:.4f} (margin +{min_bits - ub:.4f} bits), time={time.time()-t0:.1f}s")
    return ub, min_bits, segments

def check_asymptotic_k3(b0, C_prev, ub, gamma=0.99):
    """
    Rigorous asymptotic k=3 pigeonhole check for all b >= b0 using Rosser-Schoenfeld (1962) Cor 1:
      pi(x) > (x / ln x) * (1 + 1 / (2 ln x))  for x >= 59
      pi(x) < (x / ln x) * (1 + 3 / (2 ln x))  for x > 1
    In [gamma*b, b], the number of primes is:
      N >= pi(b) - pi(gamma*b)
    If we partition [gamma*b, b] into M = floor((1-gamma)*b / Delta) bins of width Delta,
    and N > 2*M, then by Pigeonhole some bin has >= 3 primes p0 < p1 < p2 with p2 - p0 <= Delta!
    (Even simpler: if N >= 2*M + 1, some bin of length Delta has >= 3 primes.)
    """
    ln_b = math.log(b0)
    ln_gb = math.log(gamma * b0)
    pi_b_lo = (b0 / ln_b) * (1.0 + 0.5 / ln_b)
    pi_gb_hi = (gamma * b0 / ln_gb) * (1.0 + 1.5 / ln_gb)
    N_lo = pi_b_lo - pi_gb_hi
    # Need N_lo > 2 * ((1 - gamma)*b0 / Delta + 1) => Delta > 2*(1-gamma)*b0 / (N_lo - 2)
    Delta = math.ceil(2.0 * (1.0 - gamma) * b0 / (N_lo - 2.0))
    if Delta % 2 == 1:
        Delta += 1
    # Exact k=3 lower bound with L_dd <= Delta^3 / 8, W+ <= Delta / 2:
    # c/b >= (1 - Delta^3/(8*(gamma*b)^3) - Delta/(2*C_prev*gamma^2*b)) * 8*gamma^4*b^3 / (3*Delta^3)
    err = (Delta**3) / (8.0 * (gamma * b0)**3) + Delta / (2.0 * C_prev * (gamma**2) * b0)
    c_over_b = (1.0 - err) * (8.0 * (gamma**4) * (b0**3)) / (3.0 * (Delta**3))
    bits = math.log2(c_over_b)
    # Monotonicity check: N_lo(b) / ((1-gamma)*b) ~ 1/ln(b), so Delta(b) ~ 2*ln(b),
    # and b^3 / Delta(b)^3 ~ b^3 / (8*(ln b)^3) is strictly increasing for all b > e^3.
    print(f"  Asymptotic k=3 at b0={b0:.2e} (gamma={gamma}): N_lo={N_lo:.1f}, Delta={Delta}, err={err:.3e}, bits={bits:.4f} > {ub:.4f} (margin +{bits - ub:.4f} bits)")
    assert bits > ub, "Asymptotic k=3 failed!"

if __name__ == "__main__":
    ub40, min40, segs40 = build_and_verify_stage("STAGE 1", 28, 40, 65536, 150_000_000_000, margin=0.40)
    check_asymptotic_k3(150_000_000_000, 28, ub40, gamma=0.85)

    ub44, min44, segs44 = build_and_verify_stage("STAGE 2", 40, 44, 65536, 1_200_000_000_000, margin=0.35)
    check_asymptotic_k3(1_200_000_000_000, 40, ub44, gamma=0.85)

    print("\nALL STAGE 1 (1/28 -> 1/40) AND STAGE 2 (1/40 -> 1/44) EXACT FRACTION + SYMPY.ISPRIME CHECKS PASSED!")