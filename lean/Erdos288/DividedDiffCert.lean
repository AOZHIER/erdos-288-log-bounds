import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Erdős Problem #288 — Exact Divided-Difference & Prime-Cluster Soundness Engine (1/16 → 1/44)

Zero-`sorry`, standard-axiom formalization of the exact algebraic and combinatorial
core behind `docs/E288_Sixteenth_20261218.md` (`1/16`) and `scripts/verify_1_44.py`
(`1/16 → 1/28 → 1/40 → 1/44`):

1. **Key Ordering & Prime-Count Lower Bound** (`kp_strict_anti`, `strictAnti_min_ge_card`,
   `d_ge_prime_count_bound`): strict decrease of `k_p` on `(b/2, b]` and
   `S.card * (b / 2 + 1) ^ 2 ≤ d + b`.
2. **Exact Pair Bootstrap** (`pair_c_lower_bound`): unconditional lower bound on `c`
   from two primes `p_a < p_b` with `k_b + 1 ≤ k_a`.
3. **General `k`-Point Divided-Difference Identities** (`partial_fraction_prod_inv`,
   `divided_diff_const_zero`, `divided_diff_inv`, `divided_diff_inv_sq`,
   `lagrange_sign_alternation`): proved purely algebraically over `ℚ` for arbitrary
   finite sets of nonzero points (zero calculus / zero polynomial-derivative overhead).
4. **Cluster Bootstrap Soundness** (`cluster_sign_even`, `cluster_sign_odd`,
   `cluster_threshold_ge_one`, `cluster_c_lower_bound`): complete soundness of
   `eval_cluster_exact` in `scripts/verify_1_44.py`.
5. **Exact `k = 3` Asymptotic Bounds** (`k3_odd_gcd_ge_two`, `k3_lcm_bound`,
   `k3_even_weight_sum_bound`): exact integer inequalities `8 * L_dd ≤ Δ^3` and
   `2 * W_+ ≤ Δ` for odd triples `p₀ < p₁ < p₂` with `p₂ - p₀ ≤ Δ`.
-/

open scoped BigOperators
open Finset

namespace Erdos288.DividedDiff

/-! ## Section 1: Strict Monotonicity of `k_p` and Prime-Count Lower Bound -/

/-- Key ordering lemma (`Sixteenth` §1): for primes `b/2 < p < q` with
    `y_p = k_p * p^2 - p` and `y_q = k_q * q^2 - q` both in `[c, d]` and `d - c < b`,
    `k_p` is strictly decreasing (`k_q < k_p`). -/
theorem kp_strict_anti {b c d p q kp kq : ℕ}
    (hp_half : b < 2 * p) (hpq : p < q) (hkp : 1 ≤ kp)
    (hyp_lo : c ≤ kp * p ^ 2 - p) (hyp_hi : kp * p ^ 2 - p ≤ d)
    (hyq_hi : kq * q ^ 2 - q ≤ d)
    (hspan : d - c < b) : kq < kp := by
  by_contra hge
  push Not at hge
  have hp_le_kp : p ≤ kp * p ^ 2 := by nlinarith
  have hq_le_kq : q ≤ kq * q ^ 2 := by nlinarith
  have hdiff_nat : (kq * q ^ 2 - q) - (kp * p ^ 2 - p) ≤ d - c := by omega
  have hdiff_int : ((kq : ℤ) * (q : ℤ) ^ 2 - q) - ((kp : ℤ) * (p : ℤ) ^ 2 - p) ≤ (d : ℤ) - c := by
    have hc_le_d : c ≤ d := le_trans hyp_lo hyp_hi
    have h1 : ((kp * p ^ 2 - p : ℕ) : ℤ) = (kp : ℤ) * (p : ℤ) ^ 2 - p := by
      rw [Nat.cast_sub hp_le_kp]; push_cast; ring
    have h2 : ((kq * q ^ 2 - q : ℕ) : ℤ) = (kq : ℤ) * (q : ℤ) ^ 2 - q := by
      rw [Nat.cast_sub hq_le_kq]; push_cast; ring
    have hlo : (c : ℤ) ≤ (kp : ℤ) * (p : ℤ) ^ 2 - p := by rw [← h1]; exact_mod_cast hyp_lo
    have hhi : (kq : ℤ) * (q : ℤ) ^ 2 - q ≤ (d : ℤ) := by rw [← h2]; exact_mod_cast hyq_hi
    linarith
  have hgap : (b : ℤ) ≤ ((kq : ℤ) * (q : ℤ) ^ 2 - q) - ((kp : ℤ) * (p : ℤ) ^ 2 - p) := by
    have hqp : (1 : ℤ) ≤ (q : ℤ) - p := by omega
    have hsum : (b : ℤ) ≤ (p : ℤ) + q - 1 := by omega
    have hkp1 : (1 : ℤ) ≤ (kp : ℤ) := by exact_mod_cast hkp
    have hkp_le_kq : (kp : ℤ) ≤ (kq : ℤ) := by exact_mod_cast hge
    have hq2_pos : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by positivity
    have h1 : (kp : ℤ) * ((q : ℤ) ^ 2 - (p : ℤ) ^ 2) ≤ (kq : ℤ) * (q : ℤ) ^ 2 - (kp : ℤ) * (p : ℤ) ^ 2 := by
      nlinarith
    have h2 : ((q : ℤ) - p) * ((p : ℤ) + q) ≤ (kp : ℤ) * ((q : ℤ) ^ 2 - (p : ℤ) ^ 2) := by
      have hfac : (q : ℤ) ^ 2 - (p : ℤ) ^ 2 = ((q : ℤ) - p) * ((p : ℤ) + q) := by ring
      have hnn : (0 : ℤ) ≤ ((q : ℤ) - p) * ((p : ℤ) + q) := by nlinarith
      nlinarith
    nlinarith
  have hspan_z : (d : ℤ) - c < b := by
    have hc_le_d : c ≤ d := le_trans hyp_lo hyp_hi
    omega
  linarith

/-- Any strictly decreasing function `k : ℕ → ℕ` taking values `≥ 1` on a nonempty finite set `S`
    satisfies `S.card ≤ k (S.min' hS)`. -/
theorem strictAnti_min_ge_card (S : Finset ℕ) (hS : S.Nonempty) (k : ℕ → ℕ)
    (hpos : ∀ p ∈ S, 1 ≤ k p)
    (hanti : ∀ p ∈ S, ∀ q ∈ S, p < q → k q < k p) :
    S.card ≤ k (S.min' hS) := by
  set p0 := S.min' hS
  have hp0_mem : p0 ∈ S := Finset.min'_mem S hS
  have hmaps : Set.MapsTo k S (Finset.Icc 1 (k p0)) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨hpos p hp, ?_⟩
    have hle : p0 ≤ p := Finset.min'_le S p hp
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hanti p0 hp0_mem p hp hlt)
  have hinj : Set.InjOn k S := by
    intro p hp q hq heq
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact absurd heq (ne_of_gt (hanti p hp q hq hlt))
    · rfl
    · exact absurd heq (ne_of_lt (hanti q hq p hp hgt))
  have hcard := Finset.card_le_card_of_injOn k hmaps hinj
  simpa [Nat.card_Icc] using hcard

/-- Prime-count lower bound (`Sixteenth` eq (4), `Nat`-subtraction-free):
    `S.card * (b / 2 + 1) ^ 2 ≤ d + b`. -/
theorem d_ge_prime_count_bound {b c d : ℕ} (S : Finset ℕ) (hS : S.Nonempty) (k : ℕ → ℕ)
    (hband : ∀ p ∈ S, b < 2 * p ∧ p ≤ b)
    (hsol : ∀ p ∈ S, 1 ≤ k p ∧ c ≤ k p * p ^ 2 - p ∧ k p * p ^ 2 - p ≤ d)
    (hspan : d - c < b) :
    S.card * (b / 2 + 1) ^ 2 ≤ d + b := by
  have hanti : ∀ p ∈ S, ∀ q ∈ S, p < q → k q < k p := by
    intro p hp q hq hpq
    exact kp_strict_anti (hband p hp).1 hpq (hsol p hp).1
      (hsol p hp).2.1 (hsol p hp).2.2 (hsol q hq).2.2 hspan
  have hge := strictAnti_min_ge_card S hS k (fun p hp => (hsol p hp).1) hanti
  set p0 := S.min' hS
  have hp0_mem : p0 ∈ S := Finset.min'_mem S hS
  have hp0_ge : b / 2 + 1 ≤ p0 := by
    have := (hband p0 hp0_mem).1
    omega
  have hp0_le_b : p0 ≤ b := (hband p0 hp0_mem).2
  have hkp0_hi : k p0 * p0 ^ 2 - p0 ≤ d := (hsol p0 hp0_mem).2.2
  have hkp0_mul : k p0 * p0 ^ 2 ≤ d + p0 := by omega
  have hsq : (b / 2 + 1) ^ 2 ≤ p0 ^ 2 := Nat.pow_le_pow_left hp0_ge 2
  calc
    S.card * (b / 2 + 1) ^ 2 ≤ k p0 * p0 ^ 2 := Nat.mul_le_mul hge hsq
    _ ≤ d + p0 := hkp0_mul
    _ ≤ d + b := by omega


/-! ## Section 2: Exact Pair Lower Bound (`verify_1_44.py` Step 0) -/

/-- Exact pair lower bound from two primes `p_a < p_b` with `k_b + 1 ≤ k_a`. -/
theorem pair_c_lower_bound {pa pb : ℕ} {ka kb : ℤ} {c h_bound : ℚ}
    (hpa : 0 < pa) (hpab : pa < pb) (hdiff : kb + 1 ≤ ka)
    (ha_hi : (ka : ℚ) * (pa : ℚ) ^ 2 - (pa : ℚ) ≤ c + h_bound)
    (hb_lo : c ≤ (kb : ℚ) * (pb : ℚ) ^ 2 - (pb : ℚ)) :
    (1 : ℚ) - ((pb : ℚ) - (pa : ℚ)) / ((pa : ℚ) * (pb : ℚ)) - h_bound / ((pa : ℚ) ^ 2) ≤
      c * (((pb : ℚ) ^ 2 - (pa : ℚ) ^ 2) / ((pa : ℚ) ^ 2 * (pb : ℚ) ^ 2)) := by
  have hpa_pos : (0 : ℚ) < (pa : ℚ) := Nat.cast_pos.mpr hpa
  have hpb_pos : (0 : ℚ) < (pb : ℚ) := Nat.cast_pos.mpr (lt_trans hpa hpab)
  have hpa2 : (0 : ℚ) < (pa : ℚ) ^ 2 := by positivity
  have hpb2 : (0 : ℚ) < (pb : ℚ) ^ 2 := by positivity
  have hka_le : (ka : ℚ) ≤ (c + h_bound + (pa : ℚ)) / (pa : ℚ) ^ 2 := by
    rw [le_div_iff₀ hpa2]; linarith
  have hkb_ge : (c + (pb : ℚ)) / (pb : ℚ) ^ 2 ≤ (kb : ℚ) := by
    rw [div_le_iff₀ hpb2]; linarith
  have h1 : (1 : ℚ) ≤ (ka : ℚ) - (kb : ℚ) := by
    have : (kb : ℚ) + 1 ≤ (ka : ℚ) := by exact_mod_cast hdiff
    linarith
  have h2 : (1 : ℚ) ≤ (c + h_bound + (pa : ℚ)) / (pa : ℚ) ^ 2 - (c + (pb : ℚ)) / (pb : ℚ) ^ 2 := by
    linarith
  have hid :
      (c + h_bound + (pa : ℚ)) / (pa : ℚ) ^ 2 - (c + (pb : ℚ)) / (pb : ℚ) ^ 2 =
        c * (((pb : ℚ) ^ 2 - (pa : ℚ) ^ 2) / ((pa : ℚ) ^ 2 * (pb : ℚ) ^ 2)) +
          ((pb : ℚ) - (pa : ℚ)) / ((pa : ℚ) * (pb : ℚ)) +
          h_bound / ((pa : ℚ) ^ 2) := by
    have hpa0 : (pa : ℚ) ≠ 0 := ne_of_gt hpa_pos
    have hpb0 : (pb : ℚ) ≠ 0 := ne_of_gt hpb_pos
    field_simp [hpa0, hpb0]
    ring
  linarith


/-! ## Section 3: Universal Divided-Difference Identities over `ℚ` -/

/-- Master partial-fraction identity for any nonempty finite set `s : Finset ℚ`
    and any `t : ℚ` avoiding `-s`:
    `∑_{a ∈ s} 1 / ((t + a) * ∏_{b ∈ s.erase a} (a - b)) = (-1)^{|s|-1} / ∏_{a ∈ s} (t + a)`. -/
theorem partial_fraction_prod_inv (s : Finset ℚ) (hs : s.Nonempty) (t : ℚ)
    (ht : ∀ a ∈ s, t + a ≠ 0) :
    ∑ a ∈ s, (1 : ℚ) / ((t + a) * ∏ b ∈ s.erase a, (a - b)) =
      (-1 : ℚ) ^ (s.card - 1) / ∏ a ∈ s, (t + a) := by
  induction s using Finset.induction_on generalizing t with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x s hx ih =>
    by_cases hs_empty : s = ∅
    · subst hs_empty
      simp
    · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_empty
      have htx : t + x ≠ 0 := ht x (Finset.mem_insert_self x s)
      have hts : ∀ a ∈ s, t + a ≠ 0 := fun a ha => ht a (Finset.mem_insert_of_mem ha)
      have hxs : ∀ a ∈ s, -x + a ≠ 0 := by
        intro a ha heq
        have hax : a = x := by linarith
        exact hx (hax ▸ ha)
      have hprod_ne : ∀ a ∈ s, ∏ b ∈ s.erase a, (a - b) ≠ 0 := by
        intro a _
        refine Finset.prod_ne_zero_iff.mpr (fun b hb => ?_)
        exact sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hb))
      rw [Finset.sum_insert hx]
      have herase_x : (insert x s).erase x = s := Finset.erase_insert hx
      rw [herase_x]
      have hsplit : ∀ a ∈ s,
          (1 : ℚ) / ((t + a) * ∏ b ∈ (insert x s).erase a, (a - b)) =
            (1 / (t + x)) * ((1 : ℚ) / ((-x + a) * ∏ b ∈ s.erase a, (a - b))) -
            (1 / (t + x)) * ((1 : ℚ) / ((t + a) * ∏ b ∈ s.erase a, (a - b))) := by
        intro a ha
        have hax : x ≠ a := fun h => hx (h ▸ ha)
        have herase_a : (insert x s).erase a = insert x (s.erase a) :=
          Finset.erase_insert_of_ne hax
        have hx_not : x ∉ s.erase a := fun h => hx (Finset.mem_of_mem_erase h)
        rw [herase_a, Finset.prod_insert hx_not]
        have hta : t + a ≠ 0 := hts a ha
        have hax_ne : a - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hax)
        have hna : -x + a ≠ 0 := hxs a ha
        have hp : ∏ b ∈ s.erase a, (a - b) ≠ 0 := hprod_ne a ha
        field_simp [htx, hta, hax_ne, hna, hp]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum,
          ih hs_ne (-x) hxs, ih hs_ne t hts]
      have hflip : ∏ a ∈ s, (-x + a) = (-1 : ℚ) ^ s.card * ∏ a ∈ s, (x - a) := by
        calc
          ∏ a ∈ s, (-x + a) = ∏ a ∈ s, ((-1 : ℚ) * (x - a)) := by
            refine Finset.prod_congr rfl (fun a _ => by ring)
          _ = (∏ _a ∈ s, (-1 : ℚ)) * ∏ a ∈ s, (x - a) := Finset.prod_mul_distrib
          _ = (-1 : ℚ) ^ s.card * ∏ a ∈ s, (x - a) := by rw [Finset.prod_const]
      have hprod_xa_ne : ∏ a ∈ s, (x - a) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr (fun a ha => ?_)
        exact sub_ne_zero.mpr (fun h => hx (h ▸ ha))
      have hprod_ta_ne : ∏ a ∈ s, (t + a) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun a ha => hts a ha)
      have hcard_pos : 1 ≤ s.card := Finset.Nonempty.card_pos hs_ne
      have hpow_step : (-1 : ℚ) ^ s.card = (-1 : ℚ) * (-1 : ℚ) ^ (s.card - 1) := by
        conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ, mul_comm]
      have hpow_ne : (-1 : ℚ) ^ (s.card - 1) ≠ 0 := by positivity
      rw [hflip, hpow_step, Finset.card_insert_of_notMem hx, Nat.add_sub_cancel,
          Finset.prod_insert hx]
      field_simp [htx, hprod_xa_ne, hprod_ta_ne, hpow_ne]
      rw [hpow_step]
      ring

/-- Divided difference of the constant function `1` vanishes for `|s| ≥ 2`. -/
theorem divided_diff_const_zero (s : Finset ℚ) (hs : 2 ≤ s.card) :
    ∑ a ∈ s, (1 : ℚ) / ∏ b ∈ s.erase a, (a - b) = 0 := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  set s' := s.erase x
  have hs'_ne : s'.Nonempty := by
    have : 1 ≤ s'.card := by rw [Finset.card_erase_of_mem hx]; omega
    exact Finset.card_pos.mp this
  have hxs' : ∀ a ∈ s', -x + a ≠ 0 := by
    intro a ha heq
    have hax : a = x := by linarith
    exact (Finset.ne_of_mem_erase ha) hax
  have hpf := partial_fraction_prod_inv s' hs'_ne (-x) hxs'
  have hflip : ∏ a ∈ s', (-x + a) = (-1 : ℚ) ^ s'.card * ∏ a ∈ s', (x - a) := by
    calc
      ∏ a ∈ s', (-x + a) = ∏ a ∈ s', ((-1 : ℚ) * (x - a)) := by
        refine Finset.prod_congr rfl (fun a _ => by ring)
      _ = (∏ _a ∈ s', (-1 : ℚ)) * ∏ a ∈ s', (x - a) := Finset.prod_mul_distrib
      _ = (-1 : ℚ) ^ s'.card * ∏ a ∈ s', (x - a) := by rw [Finset.prod_const]
  have hprod_xa_ne : ∏ a ∈ s', (x - a) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun a ha => ?_)
    exact sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase ha))
  have hcard_pos : 1 ≤ s'.card := Finset.Nonempty.card_pos hs'_ne
  have hpow_step : (-1 : ℚ) ^ s'.card = (-1 : ℚ) * (-1 : ℚ) ^ (s'.card - 1) := by
    conv_lhs => rw [show s'.card = (s'.card - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow_ne : (-1 : ℚ) ^ (s'.card - 1) ≠ 0 := by positivity
  rw [← Finset.add_sum_erase _ _ hx]
  have hsum_eq : ∑ a ∈ s', (1 : ℚ) / ∏ b ∈ s.erase a, (a - b) =
      ∑ a ∈ s', (1 : ℚ) / ((-x + a) * ∏ b ∈ s'.erase a, (a - b)) := by
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have hxa : x ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm (Finset.ne_of_mem_erase ha), hx⟩
    have hprod : ∏ b ∈ s.erase a, (a - b) = (a - x) * ∏ b ∈ (s.erase a).erase x, (a - b) :=
      (Finset.mul_prod_erase _ _ hxa).symm
    have herase_comm : (s.erase a).erase x = s'.erase a := Finset.erase_right_comm
    rw [hprod, herase_comm]
    congr 1
    ring
  rw [hsum_eq, hpf, hflip, hpow_step]
  change (1 : ℚ) / ∏ b ∈ s', (x - b) +
      (-1 : ℚ) ^ (s'.card - 1) / ((-1 : ℚ) * (-1 : ℚ) ^ (s'.card - 1) * ∏ a ∈ s', (x - a)) = 0
  field_simp [hprod_xa_ne, hpow_ne]
  ring

/-- Divided difference of `1 / t` on a nonempty finite set `s` of nonzero rationals:
    `∑_{a ∈ s} (1 / a) / ∏_{b ≠ a} (a - b) = (-1)^{|s|-1} / ∏_{a ∈ s} a`. -/
theorem divided_diff_inv (s : Finset ℚ) (hs : s.Nonempty) (h0 : ∀ a ∈ s, a ≠ 0) :
    ∑ a ∈ s, ((1 : ℚ) / a) / ∏ b ∈ s.erase a, (a - b) =
      (-1 : ℚ) ^ (s.card - 1) / ∏ a ∈ s, a := by
  have h := partial_fraction_prod_inv s hs 0 (fun a ha => by simpa using h0 a ha)
  simpa [div_eq_mul_inv, mul_comm] using h

/-- Divided difference of `1 / t^2` on a nonempty finite set `s` of nonzero rationals:
    `∑_{a ∈ s} (1 / a^2) / ∏_{b ≠ a} (a - b) = ((-1)^{|s|-1} / ∏_{a ∈ s} a) * ∑_{a ∈ s} (1 / a)`. -/
theorem divided_diff_inv_sq (s : Finset ℚ) (hs : s.Nonempty) (h0 : ∀ a ∈ s, a ≠ 0) :
    ∑ a ∈ s, ((1 : ℚ) / a ^ 2) / ∏ b ∈ s.erase a, (a - b) =
      ((-1 : ℚ) ^ (s.card - 1) / ∏ a ∈ s, a) * ∑ a ∈ s, (1 : ℚ) / a := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x s hx ih =>
    have hx0 : x ≠ 0 := h0 x (Finset.mem_insert_self x s)
    by_cases hs_empty : s = ∅
    · subst hs_empty
      simp [sq, div_eq_mul_inv]
    · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_empty
      have hs0 : ∀ a ∈ s, a ≠ 0 := fun a ha => h0 a (Finset.mem_insert_of_mem ha)
      have hxs : ∀ a ∈ s, -x + a ≠ 0 := by
        intro a ha heq
        have hax : a = x := by linarith
        exact hx (hax ▸ ha)
      have hprod_ne : ∀ a ∈ s, ∏ b ∈ s.erase a, (a - b) ≠ 0 := by
        intro a _
        refine Finset.prod_ne_zero_iff.mpr (fun b hb => ?_)
        exact sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hb))
      rw [Finset.sum_insert hx, Finset.erase_insert hx]
      have hsplit : ∀ a ∈ s,
          ((1 : ℚ) / a ^ 2) / ∏ b ∈ (insert x s).erase a, (a - b) =
            (1 / x ^ 2) * ((1 : ℚ) / ((-x + a) * ∏ b ∈ s.erase a, (a - b))) -
            (1 / x ^ 2) * (((1 : ℚ) / a) / ∏ b ∈ s.erase a, (a - b)) -
            (1 / x) * (((1 : ℚ) / a ^ 2) / ∏ b ∈ s.erase a, (a - b)) := by
        intro a ha
        have hax : x ≠ a := fun h => hx (h ▸ ha)
        have herase_a : (insert x s).erase a = insert x (s.erase a) :=
          Finset.erase_insert_of_ne hax
        have hx_not : x ∉ s.erase a := fun h => hx (Finset.mem_of_mem_erase h)
        rw [herase_a, Finset.prod_insert hx_not]
        have ha0 : a ≠ 0 := hs0 a ha
        have hax_ne : a - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hax)
        have hna : -x + a ≠ 0 := hxs a ha
        have hp : ∏ b ∈ s.erase a, (a - b) ≠ 0 := hprod_ne a ha
        field_simp [hx0, ha0, hax_ne, hna, hp]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          partial_fraction_prod_inv s hs_ne (-x) hxs,
          divided_diff_inv s hs_ne hs0,
          ih hs_ne hs0]
      have hflip : ∏ a ∈ s, (-x + a) = (-1 : ℚ) ^ s.card * ∏ a ∈ s, (x - a) := by
        calc
          ∏ a ∈ s, (-x + a) = ∏ a ∈ s, ((-1 : ℚ) * (x - a)) := by
            refine Finset.prod_congr rfl (fun a _ => by ring)
          _ = (∏ _a ∈ s, (-1 : ℚ)) * ∏ a ∈ s, (x - a) := Finset.prod_mul_distrib
          _ = (-1 : ℚ) ^ s.card * ∏ a ∈ s, (x - a) := by rw [Finset.prod_const]
      have hprod_xa_ne : ∏ a ∈ s, (x - a) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr (fun a ha => ?_)
        exact sub_ne_zero.mpr (fun h => hx (h ▸ ha))
      have hprod_a_ne : ∏ a ∈ s, a ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
      have hcard_pos : 1 ≤ s.card := Finset.Nonempty.card_pos hs_ne
      have hpow_step : (-1 : ℚ) ^ s.card = (-1 : ℚ) * (-1 : ℚ) ^ (s.card - 1) := by
        conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ, mul_comm]
      have hpow_ne : (-1 : ℚ) ^ (s.card - 1) ≠ 0 := by positivity
      rw [hflip, hpow_step, Finset.card_insert_of_notMem hx, Nat.add_sub_cancel,
          Finset.prod_insert hx, Finset.sum_insert hx]
      field_simp [hx0, hprod_xa_ne, hprod_a_ne, hpow_ne]
      rw [hpow_step]
      ring


/-! ## Section 4: Indexed `Fin k` Prime-Cluster Soundness (`eval_cluster_exact`) -/

/-- Exact integer Lagrange denominator `∏_{i ≠ r} (p_r - p_i)`. -/
def lagrangeDen {k : ℕ} (p : Fin k → ℕ) (r : Fin k) : ℤ :=
  ∏ i ∈ Finset.univ.erase r, ((p r : ℤ) - (p i : ℤ))

/-- Sign alternation of `lagrangeDen p r` for strictly increasing `p`:
    `(-1)^{k - 1 - r} * lagrangeDen p r > 0`. -/
theorem lagrange_sign_alternation {k : ℕ} (p : Fin k → ℕ) (hp : StrictMono p) (r : Fin k) :
    0 < (-1 : ℤ) ^ (k - 1 - r.val) * lagrangeDen p r := by
  unfold lagrangeDen
  set sLt := (Finset.univ.erase r).filter (fun i : Fin k => i < r)
  set sGt := (Finset.univ.erase r).filter (fun i : Fin k => r < i)
  have hpart : Finset.univ.erase r = sLt ∪ sGt := by
    ext i
    simp only [sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hne, h⟩
      · exact Or.inr ⟨hne, h⟩
    · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have hlt : i < r := (Finset.mem_filter.mp h1).2
    have hgt : r < i := (Finset.mem_filter.mp h2).2
    exact lt_asymm hlt hgt
  have hcard_gt : sGt.card = k - 1 - r.val := by
    have hbij : sGt.card = (Finset.Ioo r.val k).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        have hgt : r < i := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ioo.mpr ⟨hgt, i.isLt⟩
      · intro i _ j _ heq
        exact Fin.ext heq
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hm
        refine ⟨⟨m, h2⟩, ?_, rfl⟩
        simp only [sGt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨Fin.ne_of_gt h1, h1⟩
    rw [hbij, Nat.card_Ioo]
    omega
  have hprod_lt_pos : 0 < ∏ i ∈ sLt, ((p r : ℤ) - (p i : ℤ)) := by
    refine Finset.prod_pos (fun i hi => ?_)
    have hlt : i < r := (Finset.mem_filter.mp hi).2
    have hp_lt : p i < p r := hp hlt
    omega
  have hprod_gt_pos : 0 < (-1 : ℤ) ^ sGt.card * ∏ i ∈ sGt, ((p r : ℤ) - (p i : ℤ)) := by
    have hrew : (-1 : ℤ) ^ sGt.card * ∏ i ∈ sGt, ((p r : ℤ) - (p i : ℤ)) =
        ∏ i ∈ sGt, ((p i : ℤ) - (p r : ℤ)) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => by ring)
    rw [hrew]
    refine Finset.prod_pos (fun i hi => ?_)
    have hgt : r < i := (Finset.mem_filter.mp hi).2
    have hp_lt : p r < p i := hp hgt
    omega
  rw [hpart, Finset.prod_union hdisj, ← hcard_gt]
  have hassoc :
      (-1 : ℤ) ^ sGt.card * ((∏ i ∈ sLt, ((p r : ℤ) - (p i : ℤ))) *
        (∏ i ∈ sGt, ((p r : ℤ) - (p i : ℤ)))) =
      (∏ i ∈ sLt, ((p r : ℤ) - (p i : ℤ))) *
        ((-1 : ℤ) ^ sGt.card * ∏ i ∈ sGt, ((p r : ℤ) - (p i : ℤ))) := by ring
  rw [hassoc]
  exact mul_pos hprod_lt_pos hprod_gt_pos

/-- Integer signed weights `s r` satisfying `s r * lagrangeDen p r = (-1)^{k-1} * L_dd`
    with `L_dd > 0` are strictly positive at even `r` and strictly negative at odd `r`. -/
theorem cluster_weight_sign {k : ℕ} (p : Fin k → ℕ) (hp : StrictMono p)
    (L_dd : ℤ) (hL : 0 < L_dd) (s : Fin k → ℤ)
    (hs : ∀ r : Fin k, s r * lagrangeDen p r = (-1 : ℤ) ^ (k - 1) * L_dd) (r : Fin k) :
    0 < (-1 : ℤ) ^ r.val * s r := by
  have hden := lagrange_sign_alternation p hp r
  have hpow : (-1 : ℤ) ^ (k - 1 - r.val) * (-1 : ℤ) ^ (k - 1) = (-1 : ℤ) ^ r.val := by
    rw [← pow_add]
    have heven : (k - 1 - r.val) + (k - 1) = r.val + 2 * (k - 1 - r.val) := by
      have hr : r.val ≤ k - 1 := Nat.le_pred_of_lt r.isLt
      omega
    rw [heven, pow_add, pow_mul]
    norm_num
  have hprod :
      ((-1 : ℤ) ^ r.val * s r) * ((-1 : ℤ) ^ (k - 1 - r.val) * lagrangeDen p r) = L_dd := by
    calc
      ((-1 : ℤ) ^ r.val * s r) * ((-1 : ℤ) ^ (k - 1 - r.val) * lagrangeDen p r)
          = (-1 : ℤ) ^ r.val * (-1 : ℤ) ^ (k - 1 - r.val) * (s r * lagrangeDen p r) := by ring
      _ = (-1 : ℤ) ^ r.val * (-1 : ℤ) ^ (k - 1 - r.val) * ((-1 : ℤ) ^ (k - 1) * L_dd) := by
          rw [hs r]
      _ = ((-1 : ℤ) ^ r.val * ((-1 : ℤ) ^ (k - 1 - r.val) * (-1 : ℤ) ^ (k - 1))) * L_dd := by ring
      _ = ((-1 : ℤ) ^ r.val * (-1 : ℤ) ^ r.val) * L_dd := by rw [hpow]
      _ = L_dd := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  by_contra hle
  push Not at hle
  have hnonpos : ((-1 : ℤ) ^ r.val * s r) * ((-1 : ℤ) ^ (k - 1 - r.val) * lagrangeDen p r) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden)
  linarith

/-- Transfer of `divided_diff_inv` to indexed `Fin k` weights `s`. -/
theorem cluster_sum_inv {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ) (hp : StrictMono p)
    (hp_pos : ∀ r : Fin k, 0 < p r) (L_dd : ℤ) (s : Fin k → ℤ)
    (hs : ∀ r : Fin k, s r * lagrangeDen p r = (-1 : ℤ) ^ (k - 1) * L_dd) :
    ∑ r : Fin k, (s r : ℚ) / (p r : ℚ) =
      (L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ) := by
  let f : Fin k → ℚ := fun r => (p r : ℚ)
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    have : p i = p j := by exact_mod_cast hij
    exact hp.injective this
  let S : Finset ℚ := Finset.univ.image f
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_nz : ∀ a ∈ S, a ≠ 0 := by
    intro a ha
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.cast_ne_zero.mpr (ne_of_gt (hp_pos r))
  have hdd := divided_diff_inv S hS_ne hS_nz
  rw [hS_card] at hdd
  have hsum_img :
      ∑ a ∈ S, ((1 : ℚ) / a) / ∏ b ∈ S.erase a, (a - b) =
        ∑ r : Fin k, ((1 : ℚ) / (p r : ℚ)) / (lagrangeDen p r : ℚ) := by
    rw [Finset.sum_image (fun i _ j _ h => hf_inj h)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    congr 1
    have herase : S.erase (f r) = (Finset.univ.erase r).image f := by
      ext y
      simp only [S, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, i, rfl⟩
        exact ⟨i, ⟨fun hi => hne (congrArg f hi), trivial⟩, rfl⟩
      · rintro ⟨i, ⟨hne, _⟩, rfl⟩
        exact ⟨fun h => hne (hf_inj h), i, rfl⟩
    rw [herase, Finset.prod_image (fun i _ j _ h => hf_inj h)]
    simp [lagrangeDen, f]
  have hprod_img : ∏ a ∈ S, a = ∏ r : Fin k, (p r : ℚ) := by
    rw [Finset.prod_image (fun i _ j _ h => hf_inj h)]
  rw [hsum_img, hprod_img] at hdd
  have hsr : ∀ r : Fin k,
      (s r : ℚ) / (p r : ℚ) =
        ((-1 : ℚ) ^ (k - 1) * (L_dd : ℚ)) * (((1 : ℚ) / (p r : ℚ)) / (lagrangeDen p r : ℚ)) := by
    intro r
    have hden_ne : (lagrangeDen p r : ℚ) ≠ 0 := by
      have hpos := lagrange_sign_alternation p hp r
      intro h0
      have hz : lagrangeDen p r = 0 := by exact_mod_cast h0
      rw [hz, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hsq : (s r : ℚ) * (lagrangeDen p r : ℚ) = (-1 : ℚ) ^ (k - 1) * (L_dd : ℚ) := by
      exact_mod_cast hs r
    have hp0 : (p r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hp_pos r))
    field_simp [hden_ne, hp0]
    linear_combination hsq
  calc
    ∑ r : Fin k, (s r : ℚ) / (p r : ℚ)
        = ∑ r : Fin k, ((-1 : ℚ) ^ (k - 1) * (L_dd : ℚ)) *
            (((1 : ℚ) / (p r : ℚ)) / (lagrangeDen p r : ℚ)) :=
          Finset.sum_congr rfl (fun r _ => hsr r)
    _ = ((-1 : ℚ) ^ (k - 1) * (L_dd : ℚ)) *
          ∑ r : Fin k, ((1 : ℚ) / (p r : ℚ)) / (lagrangeDen p r : ℚ) := by
          rw [← Finset.mul_sum]
    _ = ((-1 : ℚ) ^ (k - 1) * (L_dd : ℚ)) * ((-1 : ℚ) ^ (k - 1) / ∏ r : Fin k, (p r : ℚ)) := by
          rw [hdd]
    _ = (L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ) := by
          have hsq1 : (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc
            ((-1 : ℚ) ^ (k - 1) * (L_dd : ℚ)) * ((-1 : ℚ) ^ (k - 1) / ∏ r : Fin k, (p r : ℚ))
                = ((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1)) * (L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ) := by
                  ring
            _ = (L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ) := by rw [hsq1, one_mul]

/-- Transfer of `divided_diff_inv_sq` to indexed `Fin k` weights `s`. -/
theorem cluster_sum_inv_sq {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ) (hp : StrictMono p)
    (hp_pos : ∀ r : Fin k, 0 < p r) (L_dd : ℤ) (s : Fin k → ℤ)
    (hs : ∀ r : Fin k, s r * lagrangeDen p r = (-1 : ℤ) ^ (k - 1) * L_dd) :
    ∑ r : Fin k, (s r : ℚ) / (p r : ℚ) ^ 2 =
      ((L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ)) * ∑ r : Fin k, (1 : ℚ) / (p r : ℚ) := by
  let f : Fin k → ℚ := fun r => (p r : ℚ)
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    have : p i = p j := by exact_mod_cast hij
    exact hp.injective this
  let S : Finset ℚ := Finset.univ.image f
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_nz : ∀ a ∈ S, a ≠ 0 := by
    intro a ha
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.cast_ne_zero.mpr (ne_of_gt (hp_pos r))
  have hdd := divided_diff_inv_sq S hS_ne hS_nz
  rw [hS_card] at hdd
  have hsum_img :
      ∑ a ∈ S, ((1 : ℚ) / a ^ 2) / ∏ b ∈ S.erase a, (a - b) =
        ∑ r : Fin k, ((1 : ℚ) / (p r : ℚ) ^ 2) / (lagrangeDen p r : ℚ) := by
    rw [Finset.sum_image (fun i _ j _ h => hf_inj h)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    congr 1
    have herase : S.erase (f r) = (Finset.univ.erase r).image f := by
      ext y
      simp only [S, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, i, rfl⟩
        exact ⟨i, ⟨fun hi => hne (congrArg f hi), trivial⟩, rfl⟩
      · rintro ⟨i, ⟨hne, _⟩, rfl⟩
        exact ⟨fun h => hne (hf_inj h), i, rfl⟩
    rw [herase, Finset.prod_image (fun i _ j _ h => hf_inj h)]
    simp [lagrangeDen, f]
  have hprod_img : ∏ a ∈ S, a = ∏ r : Fin k, (p r : ℚ) := by
    rw [Finset.prod_image (fun i _ j _ h => hf_inj h)]
  have hinv_img : ∑ a ∈ S, (1 : ℚ) / a = ∑ r : Fin k, (1 : ℚ) / (p r : ℚ) := by
    rw [Finset.sum_image (fun i _ j _ h => hf_inj h)]
  rw [hsum_img, hprod_img, hinv_img] at hdd
  have hsr : ∀ r : Fin k,
      (s r : ℚ) / (p r : ℚ) ^ 2 =
        ((-1 : ℚ) ^ (k - 1) * (L_dd : ℚ)) * (((1 : ℚ) / (p r : ℚ) ^ 2) / (lagrangeDen p r : ℚ)) := by
    intro r
    have hden_ne : (lagrangeDen p r : ℚ) ≠ 0 := by
      have hpos := lagrange_sign_alternation p hp r
      intro h0
      have hz : lagrangeDen p r = 0 := by exact_mod_cast h0
      rw [hz, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hsq : (s r : ℚ) * (lagrangeDen p r : ℚ) = (-1 : ℚ) ^ (k - 1) * (L_dd : ℚ) := by
      exact_mod_cast hs r
    have hp0 : (p r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hp_pos r))
    field_simp [hden_ne, hp0]
    linear_combination hsq
  calc
    ∑ r : Fin k, (s r : ℚ) / (p r : ℚ) ^ 2
        = ∑ r : Fin k, ((-1 : ℚ) ^ (k - 1) * (L_dd : ℚ)) *
            (((1 : ℚ) / (p r : ℚ) ^ 2) / (lagrangeDen p r : ℚ)) :=
          Finset.sum_congr rfl (fun r _ => hsr r)
    _ = ((-1 : ℚ) ^ (k - 1) * (L_dd : ℚ)) *
          ∑ r : Fin k, ((1 : ℚ) / (p r : ℚ) ^ 2) / (lagrangeDen p r : ℚ) := by
          rw [← Finset.mul_sum]
    _ = ((-1 : ℚ) ^ (k - 1) * (L_dd : ℚ)) *
          (((-1 : ℚ) ^ (k - 1) / ∏ r : Fin k, (p r : ℚ)) * ∑ r : Fin k, (1 : ℚ) / (p r : ℚ)) := by
          rw [hdd]
    _ = ((L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ)) * ∑ r : Fin k, (1 : ℚ) / (p r : ℚ) := by
          have hsq1 : (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc
            ((-1 : ℚ) ^ (k - 1) * (L_dd : ℚ)) *
                (((-1 : ℚ) ^ (k - 1) / ∏ r : Fin k, (p r : ℚ)) * ∑ r : Fin k, (1 : ℚ) / (p r : ℚ))
                = ((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1)) *
                    (((L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ)) * ∑ r : Fin k, (1 : ℚ) / (p r : ℚ)) := by
                  ring
            _ = ((L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ)) * ∑ r : Fin k, (1 : ℚ) / (p r : ℚ) := by
                  rw [hsq1, one_mul]

/-- Soundness Part 1 of `eval_cluster_exact`:
    If `c * α + constTerm - errOdd > 0`, then the integer linear combination `K = ∑ s_r k_r ≥ 1`. -/
theorem cluster_threshold_ge_one {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ) (hp : StrictMono p)
    (hp_pos : ∀ r : Fin k, 0 < p r) (L_dd : ℤ) (hL : 0 < L_dd)
    (s : Fin k → ℤ)
    (hs : ∀ r : Fin k, s r * lagrangeDen p r = (-1 : ℤ) ^ (k - 1) * L_dd)
    (kv : Fin k → ℤ) (c h_bound : ℚ)
    (hsol : ∀ r : Fin k, c ≤ (kv r : ℚ) * (p r : ℚ) ^ 2 - (p r : ℚ) ∧
      (kv r : ℚ) * (p r : ℚ) ^ 2 - (p r : ℚ) ≤ c + h_bound)
    (hthresh : h_bound * (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val % 2 = 1),
        (-(s r : ℚ)) / (p r : ℚ) ^ 2) <
      c * (((L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ)) * ∑ r : Fin k, (1 : ℚ) / (p r : ℚ)) +
        (L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ)) :
    (1 : ℤ) ≤ ∑ r : Fin k, s r * kv r := by
  have hK_gt : (0 : ℚ) < ((∑ r : Fin k, s r * kv r : ℤ) : ℚ) := by
    let δ : Fin k → ℚ := fun r => (kv r : ℚ) * (p r : ℚ) ^ 2 - (p r : ℚ) - c
    have hδ_bounds : ∀ r : Fin k, 0 ≤ δ r ∧ δ r ≤ h_bound := by
      intro r
      obtain ⟨h1, h2⟩ := hsol r
      exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
    have hdecomp : ((∑ r : Fin k, s r * kv r : ℤ) : ℚ) =
        c * (∑ r : Fin k, (s r : ℚ) / (p r : ℚ) ^ 2) +
        (∑ r : Fin k, (s r : ℚ) / (p r : ℚ)) +
        ∑ r : Fin k, (s r : ℚ) * δ r / (p r : ℚ) ^ 2 := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hp0 : (p r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hp_pos r))
      dsimp [δ]
      field_simp [hp0]
      ring
    have herr_lb :
        -(h_bound * (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val % 2 = 1),
            (-(s r : ℚ)) / (p r : ℚ) ^ 2)) ≤
          ∑ r : Fin k, (s r : ℚ) * δ r / (p r : ℚ) ^ 2 := by
      have hterm : ∀ r : Fin k,
          (if r.val % 2 = 1 then -(h_bound * ((-(s r : ℚ)) / (p r : ℚ) ^ 2)) else 0) ≤
            (s r : ℚ) * δ r / (p r : ℚ) ^ 2 := by
        intro r
        have hsign := cluster_weight_sign p hp L_dd hL s hs r
        have hp_pos_q : (0 : ℚ) < (p r : ℚ) := Nat.cast_pos.mpr (hp_pos r)
        have hp2_pos : (0 : ℚ) < (p r : ℚ) ^ 2 := by positivity
        obtain ⟨hδ0, hδh⟩ := hδ_bounds r
        by_cases hodd : r.val % 2 = 1
        · simp only [hodd, ite_true]
          have hpow_neg : (-1 : ℤ) ^ r.val = -1 := by
            have := Nat.div_add_mod r.val 2
            rw [hodd] at this
            rw [← this, pow_add, pow_mul]; norm_num
          rw [hpow_neg] at hsign
          have hs_neg : (0 : ℚ) < -(s r : ℚ) := by
            have : (0 : ℤ) < -s r := by linarith
            exact_mod_cast this
          have h1 : (-(s r : ℚ)) * δ r ≤ (-(s r : ℚ)) * h_bound :=
            mul_le_mul_of_nonneg_left hδh (le_of_lt hs_neg)
          have h2 : (-(s r : ℚ)) * δ r / (p r : ℚ) ^ 2 ≤
              (-(s r : ℚ)) * h_bound / (p r : ℚ) ^ 2 :=
            div_le_div_of_nonneg_right h1 (le_of_lt hp2_pos)
          linarith [show -(h_bound * ((-(s r : ℚ)) / (p r : ℚ) ^ 2)) =
            -((-(s r : ℚ)) * h_bound / (p r : ℚ) ^ 2) by ring,
            show (s r : ℚ) * δ r / (p r : ℚ) ^ 2 = -((-(s r : ℚ)) * δ r / (p r : ℚ) ^ 2) by ring]
        · simp only [hodd, ite_false]
          have heven : r.val % 2 = 0 := by omega
          have hpow_pos : (-1 : ℤ) ^ r.val = 1 := by
            have := Nat.div_add_mod r.val 2
            rw [heven] at this
            rw [← this, pow_add, pow_mul]; norm_num
          rw [hpow_pos] at hsign
          have hs_pos : (0 : ℚ) < (s r : ℚ) := by
            have : (0 : ℤ) < s r := by linarith
            exact_mod_cast this
          exact div_nonneg (mul_nonneg (le_of_lt hs_pos) hδ0) (le_of_lt hp2_pos)
      have hsum_le := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hterm r)
      have hrew : ∑ r : Fin k,
          (if r.val % 2 = 1 then -(h_bound * ((-(s r : ℚ)) / (p r : ℚ) ^ 2)) else 0) =
          -(h_bound * (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val % 2 = 1),
            (-(s r : ℚ)) / (p r : ℚ) ^ 2)) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib, ← Finset.mul_sum]
      linarith
    rw [hdecomp, cluster_sum_inv_sq hk p hp hp_pos L_dd s hs,
        cluster_sum_inv hk p hp hp_pos L_dd s hs]
    linarith
  have hK_z : (0 : ℤ) < ∑ r : Fin k, s r * kv r := by exact_mod_cast hK_gt
  omega

/-- Soundness Part 2 of `eval_cluster_exact`:
    If `K = ∑ s_r k_r ≥ 1`, then `1 - constTerm - errEven ≤ c * α`. -/
theorem cluster_c_lower_bound {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ) (hp : StrictMono p)
    (hp_pos : ∀ r : Fin k, 0 < p r) (L_dd : ℤ) (hL : 0 < L_dd)
    (s : Fin k → ℤ)
    (hs : ∀ r : Fin k, s r * lagrangeDen p r = (-1 : ℤ) ^ (k - 1) * L_dd)
    (kv : Fin k → ℤ) (c h_bound : ℚ)
    (hsol : ∀ r : Fin k, c ≤ (kv r : ℚ) * (p r : ℚ) ^ 2 - (p r : ℚ) ∧
      (kv r : ℚ) * (p r : ℚ) ^ 2 - (p r : ℚ) ≤ c + h_bound)
    (hK : (1 : ℤ) ≤ ∑ r : Fin k, s r * kv r) :
    (1 : ℚ) - (L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ) -
        h_bound * (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val % 2 = 0),
          (s r : ℚ) / (p r : ℚ) ^ 2) ≤
      c * (((L_dd : ℚ) / ∏ r : Fin k, (p r : ℚ)) * ∑ r : Fin k, (1 : ℚ) / (p r : ℚ)) := by
  let δ : Fin k → ℚ := fun r => (kv r : ℚ) * (p r : ℚ) ^ 2 - (p r : ℚ) - c
  have hδ_bounds : ∀ r : Fin k, 0 ≤ δ r ∧ δ r ≤ h_bound := by
    intro r
    obtain ⟨h1, h2⟩ := hsol r
    exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hdecomp : ((∑ r : Fin k, s r * kv r : ℤ) : ℚ) =
      c * (∑ r : Fin k, (s r : ℚ) / (p r : ℚ) ^ 2) +
      (∑ r : Fin k, (s r : ℚ) / (p r : ℚ)) +
      ∑ r : Fin k, (s r : ℚ) * δ r / (p r : ℚ) ^ 2 := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hp0 : (p r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hp_pos r))
    dsimp [δ]
    field_simp [hp0]
    ring
  have herr_ub :
      ∑ r : Fin k, (s r : ℚ) * δ r / (p r : ℚ) ^ 2 ≤
        h_bound * (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val % 2 = 0),
          (s r : ℚ) / (p r : ℚ) ^ 2) := by
    have hterm : ∀ r : Fin k,
        (s r : ℚ) * δ r / (p r : ℚ) ^ 2 ≤
          if r.val % 2 = 0 then h_bound * ((s r : ℚ) / (p r : ℚ) ^ 2) else 0 := by
      intro r
      have hsign := cluster_weight_sign p hp L_dd hL s hs r
      have hp_pos_q : (0 : ℚ) < (p r : ℚ) := Nat.cast_pos.mpr (hp_pos r)
      have hp2_pos : (0 : ℚ) < (p r : ℚ) ^ 2 := by positivity
      obtain ⟨hδ0, hδh⟩ := hδ_bounds r
      by_cases heven : r.val % 2 = 0
      · simp only [heven, ite_true]
        have hpow_pos : (-1 : ℤ) ^ r.val = 1 := by
          have := Nat.div_add_mod r.val 2
          rw [heven] at this
          rw [← this, pow_add, pow_mul]; norm_num
        rw [hpow_pos] at hsign
        have hs_pos : (0 : ℚ) < (s r : ℚ) := by
          have : (0 : ℤ) < s r := by linarith
          exact_mod_cast this
        have h1 : (s r : ℚ) * δ r ≤ (s r : ℚ) * h_bound :=
          mul_le_mul_of_nonneg_left hδh (le_of_lt hs_pos)
        have h2 : (s r : ℚ) * δ r / (p r : ℚ) ^ 2 ≤ (s r : ℚ) * h_bound / (p r : ℚ) ^ 2 :=
          div_le_div_of_nonneg_right h1 (le_of_lt hp2_pos)
        linarith [show h_bound * ((s r : ℚ) / (p r : ℚ) ^ 2) = (s r : ℚ) * h_bound / (p r : ℚ) ^ 2 by ring]
      · simp only [heven, ite_false]
        have hodd : r.val % 2 = 1 := by omega
        have hpow_neg : (-1 : ℤ) ^ r.val = -1 := by
          have := Nat.div_add_mod r.val 2
          rw [hodd] at this
          rw [← this, pow_add, pow_mul]; norm_num
        rw [hpow_neg] at hsign
        have hs_neg : (s r : ℚ) < 0 := by
          have : s r < 0 := by linarith
          exact_mod_cast this
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hs_neg) hδ0)
          (le_of_lt hp2_pos)
    have hsum_le := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hterm r)
    have hrew : ∑ r : Fin k, (if r.val % 2 = 0 then h_bound * ((s r : ℚ) / (p r : ℚ) ^ 2) else 0) =
        h_bound * (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val % 2 = 0),
          (s r : ℚ) / (p r : ℚ) ^ 2) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    linarith
  have hK_q : (1 : ℚ) ≤ ((∑ r : Fin k, s r * kv r : ℤ) : ℚ) := by exact_mod_cast hK
  rw [hdecomp, cluster_sum_inv_sq hk p hp hp_pos L_dd s hs,
      cluster_sum_inv hk p hp hp_pos L_dd s hs] at hK_q
  linarith


/-! ## Section 5: Exact `k = 3` Asymptotic Bounds (`verify_1_44.py` lines 274–278) -/

/-- For any three odd integers `p₀ < p₁ < p₂`, `gcd(p₁ - p₀, p₂ - p₁) ≥ 2`. -/
theorem k3_odd_gcd_ge_two {p0 p1 p2 : ℕ} (h01 : p0 < p1) (h12 : p1 < p2)
    (ho0 : p0 % 2 = 1) (ho1 : p1 % 2 = 1) (ho2 : p2 % 2 = 1) :
    2 ≤ Nat.gcd (p1 - p0) (p2 - p1) := by
  have h2_d1 : 2 ∣ p1 - p0 := by omega
  have h2_d2 : 2 ∣ p2 - p1 := by omega
  have h2_g : 2 ∣ Nat.gcd (p1 - p0) (p2 - p1) := Nat.dvd_gcd h2_d1 h2_d2
  have hg_pos : 0 < Nat.gcd (p1 - p0) (p2 - p1) := Nat.gcd_pos_of_pos_left _ (by omega)
  exact Nat.le_of_dvd hg_pos h2_g

/-- Exact `k = 3` LCM bound (`L_dd ≤ Δ^3 / 8`) for odd `p₀ < p₁ < p₂` with `p₂ - p₀ ≤ Δ`. -/
theorem k3_lcm_bound {p0 p1 p2 Δ : ℕ} (h01 : p0 < p1) (h12 : p1 < p2)
    (ho0 : p0 % 2 = 1) (ho1 : p1 % 2 = 1) (ho2 : p2 % 2 = 1) (hΔ : p2 - p0 ≤ Δ) :
    8 * Nat.lcm ((p1 - p0) * (p2 - p0))
          (Nat.lcm ((p1 - p0) * (p2 - p1)) ((p2 - p1) * (p2 - p0))) ≤ Δ ^ 3 := by
  set d1 := p1 - p0
  set d2 := p2 - p1
  set g := Nat.gcd d1 d2
  have hd12 : d1 + d2 = p2 - p0 := by omega
  have hg_ge2 : 2 ≤ g := k3_odd_gcd_ge_two h01 h12 ho0 ho1 ho2
  have hg_dvd1 : g ∣ d1 := Nat.gcd_dvd_left d1 d2
  have hg_dvd2 : g ∣ d2 := Nat.gcd_dvd_right d1 d2
  set u := d1 / g
  set v := d2 / g
  have hd1_eq : d1 = g * u := (Nat.mul_div_cancel' hg_dvd1).symm
  have hd2_eq : d2 = g * v := (Nat.mul_div_cancel' hg_dvd2).symm
  set M := g ^ 2 * u * v * (u + v)
  have hM_pos : 0 < M := by
    have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd1) (by omega)
    have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd2) (by omega)
    positivity
  have h1 : d1 * (d1 + d2) ∣ M := by
    refine ⟨v, ?_⟩
    rw [hd1_eq, hd2_eq]; ring
  have h2 : d1 * d2 ∣ M := by
    refine ⟨u + v, ?_⟩
    rw [hd1_eq, hd2_eq]; ring
  have h3 : d2 * (d1 + d2) ∣ M := by
    refine ⟨u, ?_⟩
    rw [hd1_eq, hd2_eq]; ring
  have hlcm_dvd : Nat.lcm (d1 * (d1 + d2)) (Nat.lcm (d1 * d2) (d2 * (d1 + d2))) ∣ M :=
    Nat.lcm_dvd h1 (Nat.lcm_dvd h2 h3)
  have hlcm_le : Nat.lcm (d1 * (d1 + d2)) (Nat.lcm (d1 * d2) (d2 * (d1 + d2))) ≤ M :=
    Nat.le_of_dvd hM_pos hlcm_dvd
  have hM_mul : g * M = d1 * d2 * (d1 + d2) := by
    rw [hd1_eq, hd2_eq]; ring
  have h2M : 2 * M ≤ d1 * d2 * (d1 + d2) := by
    calc
      2 * M ≤ g * M := Nat.mul_le_mul_right M hg_ge2
      _ = d1 * d2 * (d1 + d2) := hM_mul
  have hamgm : 4 * (d1 * d2) ≤ (d1 + d2) ^ 2 := by nlinarith [sq_nonneg ((d1 : ℤ) - d2)]
  have h8M : 8 * M ≤ (d1 + d2) ^ 3 := by
    calc
      8 * M = 4 * (2 * M) := by ring
      _ ≤ 4 * (d1 * d2 * (d1 + d2)) := Nat.mul_le_mul_left 4 h2M
      _ = (4 * (d1 * d2)) * (d1 + d2) := by ring
      _ ≤ (d1 + d2) ^ 2 * (d1 + d2) := Nat.mul_le_mul_right (d1 + d2) hamgm
      _ = (d1 + d2) ^ 3 := by ring
  have hpow : (d1 + d2) ^ 3 ≤ Δ ^ 3 := Nat.pow_le_pow_left (by omega) 3
  rw [← hd12]
  exact le_trans (Nat.mul_le_mul_left 8 hlcm_le) (le_trans h8M hpow)

/-- Exact `k = 3` positive-weight sum bound (`W_+ = (d₁ + d₂)/g ≤ Δ/2`). -/
theorem k3_even_weight_sum_bound {p0 p1 p2 Δ : ℕ} (h01 : p0 < p1) (h12 : p1 < p2)
    (ho0 : p0 % 2 = 1) (ho1 : p1 % 2 = 1) (ho2 : p2 % 2 = 1) (hΔ : p2 - p0 ≤ Δ) :
    2 * ((p2 - p1) / Nat.gcd (p1 - p0) (p2 - p1) +
         (p1 - p0) / Nat.gcd (p1 - p0) (p2 - p1)) ≤ Δ := by
  set g := Nat.gcd (p1 - p0) (p2 - p1)
  have hg_ge2 : 2 ≤ g := k3_odd_gcd_ge_two h01 h12 ho0 ho1 ho2
  have hg1 : g ∣ p1 - p0 := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ p2 - p1 := Nat.gcd_dvd_right _ _
  have hsum : g * ((p2 - p1) / g + (p1 - p0) / g) = p2 - p0 := by
    rw [Nat.mul_add, Nat.mul_div_cancel' hg2, Nat.mul_div_cancel' hg1]
    omega
  calc
    2 * ((p2 - p1) / g + (p1 - p0) / g)
        ≤ g * ((p2 - p1) / g + (p1 - p0) / g) := Nat.mul_le_mul_right _ hg_ge2
    _ = p2 - p0 := hsum
    _ ≤ Δ := hΔ

end Erdos288.DividedDiff
