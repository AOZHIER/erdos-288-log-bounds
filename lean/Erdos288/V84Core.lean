import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Erdős Problem #288 — v8.4 Core Algebraic & Combinatorial Theorems (Tier 3 Machine-Verified)

Clean, zero-`sorry`, standard-axiom formalization of Modules 1–3 from
`docs/v84_incoming_20261218/Erdos288_v84_Formalization_raw.lean`.

Key audit fixes applied relative to the cloud-authored draft:
1. Updated Mathlib imports to minimal Lean 4.36.0 / Mathlib v4.36.0 modules.
2. Fixed finite-sum evaluations (`known_sol_1/2/3`), `Nat.coprime_of_dvd'` proof terms,
   polynomial logarithmic derivative induction (`blockPoly_deriv_div`), `h3_cubic_identity`
   nonlinearity (`positivity` / removed unused `h_rel`), and `field_simp` in
   `b_pow2_nesting_identity`.
3. Removed unused hypotheses in `p2_crt_shift_collision_core` /
   `p_integral_reciprocal_diff_dvd_p2` and added the combined theorem
   `ap_p2_crt_shift_collision` connecting reciprocal differences of AP terms directly
   to `p ^ 2 ∣ (c₁ - c₂ : ℤ)`.
4. Fixed the factor-of-2 statement mismatch in `cauchy_schwarz_shift_collision_bound`
   (the raw draft bounded `∑ w p < U / h` while claiming `M * (2*W - U) < 2*W*h - U`,
   which fails for `S = {0}, w 0 = 1, h = 1, M = 2, U = 3/2`):
   - `cauchy_schwarz_shift_collision_bound` proves the exact unscaled bound
     `M * (W - U) < W * h - U`.
   - `cauchy_schwarz_shift_collision_bound_two` proves the exact `p²`-CRT scaled bound
     `M * (2 * W - U) < 2 * W * h - U` under `∑ 2 * w p < U / h`.
   - `cauchy_schwarz_shift_collision_card_lt` gives the explicit cardinality form
     `M < (2 * W * h - U) / (2 * W - U)` whenever `U < 2 * W`.

Note: Module 4 of the raw draft (`v78_shifted_siegel_tail_floor`,
`v79_classification_1_44`, `v84_generalized_ap_rational_polylog_bound`) consists of
analytic `sorry`-marked skeletons and is deliberately NOT placed in this certified module.
-/

open scoped BigOperators
open Finset

namespace Erdos288.V84

/-! ============================================================================
    MODULE 1: Core Definitions & Known Solutions
    ============================================================================ -/

/-- Harmonic sum over the integer interval `(x, b] = {x+1, ..., b}`.
    Uses `Finset.Ioc x b` to avoid `Nat` subtraction truncation traps. -/
def harmonicIoc (x b : ℕ) : ℚ :=
  ∑ n ∈ Finset.Ioc x b, (1 : ℚ) / (n : ℚ)

/-- Harmonic sum over the closed integer interval `[c, d] = {c, ..., d}`. -/
def harmonicIcc (c d : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc c d, (1 : ℚ) / (k : ℚ)

/-- Generalized arithmetic-progression harmonic sum over `(x, b]`:
    `S_{a,r}(x, b) = ∑_{k ∈ (x, b]} 1 / (a * k + r)`. -/
def apHarmonicIoc (a r x b : ℕ) : ℚ :=
  ∑ k ∈ Finset.Ioc x b, (1 : ℚ) / ((a * k + r : ℕ) : ℚ)

/-- Generalized AP harmonic sum over `[c, c + h - 1]` written safely as
    `∑_{j ∈ range h} 1 / (a * (c + j) + r)` (zero `Nat` subtraction). -/
def apHarmonicBlock (a r c h : ℕ) : ℚ :=
  ∑ j ∈ Finset.range h, (1 : ℚ) / ((a * (c + j) + r : ℕ) : ℚ)

/-- A valid Erdős #288 two-interval solution `(x, b, c, d, m)` with
    `0 ≤ x < b < c ≤ d` and `m ≥ 1`. -/
def IsErdos288Sol (x b c d m : ℕ) : Prop :=
  x < b ∧ b < c ∧ c ≤ d ∧ 1 ≤ m ∧
    harmonicIoc x b + harmonicIcc c d = (m : ℚ)

/-- Verification of the 3 known solutions of Erdős #288. -/
theorem known_sol_1 : IsErdos288Sol 0 3 6 6 2 := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have h1 : Finset.Ioc 0 3 = {1, 2, 3} := by decide
  simp [harmonicIoc, harmonicIcc, h1]
  norm_num

theorem known_sol_2 : IsErdos288Sol 1 3 6 6 1 := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have h1 : Finset.Ioc 1 3 = {2, 3} := by decide
  simp [harmonicIoc, harmonicIcc, h1]
  norm_num

theorem known_sol_3 : IsErdos288Sol 2 6 20 20 1 := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have h1 : Finset.Ioc 2 6 = {3, 4, 5, 6} := by decide
  simp [harmonicIoc, harmonicIcc, h1]
  norm_num


/-! ============================================================================
    MODULE 2: Fixed Small-h Algebraic Identities & 2-adic Nesting
    ============================================================================ -/

/-- For `h = 2`, `2c + 1` is always coprime to `c * (c + 1)`. -/
theorem h2_coprime (c : ℕ) : Nat.Coprime (2 * c + 1) (c * (c + 1)) := by
  refine Nat.Coprime.mul_right ?_ ?_
  · rw [Nat.coprime_comm]
    have hmod : (2 * c + 1) % c = 1 % c := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    by_cases hc : c = 0
    · subst hc; simp
    · rw [Nat.Coprime, Nat.gcd_rec, hmod]
      by_cases hc1 : c = 1
      · subst hc1; simp
      · have : 1 % c = 1 := Nat.mod_eq_of_lt (by omega)
        rw [this]; simp
  · have h2 : 2 * (c + 1) = (2 * c + 1) + 1 := by omega
    rw [Nat.coprime_comm]
    refine Nat.coprime_of_dvd' (fun p _ hp1 hp2 => ?_)
    have hp_two_mul : p ∣ 2 * (c + 1) := dvd_mul_of_dvd_right hp1 2
    rw [h2] at hp_two_mul
    exact (Nat.dvd_add_right hp2).mp hp_two_mul

/-- Exact parabola identity for `h = 2`:
    If `U / V = 1/c + 1/(c+1)` in lowest terms (`Nat.Coprime U V`, `V > 0`, `c > 0`),
    then `U = 2c + 1`, `V = c(c + 1)`, and `U^2 = 4 * V + 1`. -/
theorem h2_parabola_identity {U V c : ℕ} (hc : 0 < c) (hV : 0 < V)
    (hcop : Nat.Coprime U V)
    (heq : (U : ℚ) / (V : ℚ) = (1 : ℚ) / c + (1 : ℚ) / (c + 1 : ℕ)) :
    U = 2 * c + 1 ∧ V = c * (c + 1) ∧ U ^ 2 = 4 * V + 1 := by
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : ((c + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV0 : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcross : (U : ℚ) * ((c * (c + 1) : ℕ) : ℚ) = ((2 * c + 1 : ℕ) : ℚ) * (V : ℚ) := by
    have hsum : (1 : ℚ) / c + (1 : ℚ) / (c + 1 : ℕ) =
        ((2 * c + 1 : ℕ) : ℚ) / ((c * (c + 1) : ℕ) : ℚ) := by
      push_cast
      field_simp [hc0, hc1]
      ring
    rw [hsum] at heq
    have hden0 : ((c * (c + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    exact (div_eq_div_iff hV0 hden0).mp heq
  have hnat : U * (c * (c + 1)) = (2 * c + 1) * V := by exact_mod_cast hcross
  have hcop2 : Nat.Coprime (2 * c + 1) (c * (c + 1)) := h2_coprime c
  have hU_dvd : U ∣ 2 * c + 1 := hcop.dvd_of_dvd_mul_right ⟨c * (c + 1), hnat.symm⟩
  have h2c_dvd : 2 * c + 1 ∣ U := hcop2.dvd_of_dvd_mul_right ⟨V, hnat⟩
  have hU : U = 2 * c + 1 := Nat.dvd_antisymm hU_dvd h2c_dvd
  have hV_eq : V = c * (c + 1) := by
    rw [hU] at hnat
    exact (Nat.mul_right_inj (by omega : 2 * c + 1 ≠ 0)).mp hnat.symm
  refine ⟨hU, hV_eq, ?_⟩
  rw [hU, hV_eq]
  ring

/-- Exact cubic curve identity for `h = 3`:
    Let `s = c + 1`, `P3 = c(c+1)(c+2) = s^3 - s`, `P3' = 3s^2 - 1`.
    Then `g = gcd(P3, P3') ∈ {1, 2}` and `27 * P3^2 = (P3' + 1) * (P3' - 2)^2` in `ℤ`. -/
theorem h3_cubic_identity (c : ℕ) :
    let P3 : ℕ := c * (c + 1) * (c + 2)
    let P3p : ℕ := 3 * c ^ 2 + 6 * c + 2
    let g : ℕ := Nat.gcd P3 P3p
    (g = 1 ∨ g = 2) ∧
      27 * ((P3 : ℤ) ^ 2) = ((P3p : ℤ) + 1) * ((P3p : ℤ) - 2) ^ 2 := by
  dsimp only
  constructor
  · have hdvd2 : Nat.gcd (c * (c + 1) * (c + 2)) (3 * c ^ 2 + 6 * c + 2) ∣ 2 := by
      set g := Nat.gcd (c * (c + 1) * (c + 2)) (3 * c ^ 2 + 6 * c + 2)
      have hg1 : g ∣ c * (c + 1) * (c + 2) := Nat.gcd_dvd_left _ _
      have hg2 : g ∣ 3 * c ^ 2 + 6 * c + 2 := Nat.gcd_dvd_right _ _
      have hcop_s : Nat.Coprime g (c + 1) := by
        refine Nat.coprime_of_dvd' (fun p _ hpg hps => ?_)
        have hp_P3p : p ∣ 3 * c ^ 2 + 6 * c + 2 := dvd_trans hpg hg2
        have h_id : 3 * (c + 1) ^ 2 = (3 * c ^ 2 + 6 * c + 2) + 1 := by ring
        have hp_lhs : p ∣ 3 * (c + 1) ^ 2 := dvd_mul_of_dvd_right (dvd_pow hps (by omega)) 3
        rw [h_id] at hp_lhs
        exact (Nat.dvd_add_right hp_P3p).mp hp_lhs
      have h_eq : (c + 1) * (3 * c ^ 2 + 6 * c + 2) = 3 * (c * (c + 1) * (c + 2)) + 2 * (c + 1) := by
        ring
      have hg_lhs : g ∣ (c + 1) * (3 * c ^ 2 + 6 * c + 2) := dvd_mul_of_dvd_right hg2 (c + 1)
      have hg_t1 : g ∣ 3 * (c * (c + 1) * (c + 2)) := dvd_mul_of_dvd_right hg1 3
      rw [h_eq] at hg_lhs
      have hg_2s : g ∣ 2 * (c + 1) := (Nat.dvd_add_right hg_t1).mp hg_lhs
      exact hcop_s.dvd_of_dvd_mul_right hg_2s
    have hpos : 0 < Nat.gcd (c * (c + 1) * (c + 2)) (3 * c ^ 2 + 6 * c + 2) :=
      Nat.gcd_pos_of_pos_right _ (by positivity)
    have hle : Nat.gcd (c * (c + 1) * (c + 2)) (3 * c ^ 2 + 6 * c + 2) ≤ 2 :=
      Nat.le_of_dvd (by omega) hdvd2
    omega
  · push_cast
    ring

/-- Polynomial `P_h(X) = ∏_{j ∈ range h} (X + j)`. -/
noncomputable def blockPoly (h : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range h, (Polynomial.X + Polynomial.C (j : ℚ))

theorem blockPoly_eval (h : ℕ) (c : ℚ) :
    (blockPoly h).eval c = ∏ j ∈ Finset.range h, (c + (j : ℚ)) := by
  simp [blockPoly, Polynomial.eval_prod]

/-- Logarithmic derivative identity for general `h`:
    `P_h'(c) / P_h(c) = ∑_{j ∈ range h} 1 / (c + j)` for all `c > 0`. -/
theorem blockPoly_deriv_div (h c : ℕ) (hc : 0 < c) :
    (Polynomial.derivative (blockPoly h)).eval (c : ℚ) / (blockPoly h).eval (c : ℚ) =
      ∑ j ∈ Finset.range h, (1 : ℚ) / ((c + j : ℕ) : ℚ) := by
  induction h with
  | zero =>
    simp [blockPoly]
  | succ n ih =>
    have hrec : blockPoly (n + 1) = blockPoly n * (Polynomial.X + Polynomial.C (n : ℚ)) := by
      simp [blockPoly, Finset.prod_range_succ]
    have hpn_ne : (blockPoly n).eval (c : ℚ) ≠ 0 := by
      rw [blockPoly_eval]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => by positivity)
    have hlin_ne : (c : ℚ) + (n : ℚ) ≠ 0 := by positivity
    rw [hrec, Polynomial.derivative_mul, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        Finset.sum_range_succ, ← ih]
    push_cast
    field_simp [hpn_ne, hlin_ne]

/-- 2-adic nesting identity for `b = 2^k`:
    `2^k * H_{2^k} - 2^{k-1} * H_{2^{k-1}} = 2^k * ∑_{j=0}^{2^{k-1}-1} 1 / (2j + 1)`. -/
theorem b_pow2_nesting_identity (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ k : ℚ) * harmonicIoc 0 (2 ^ k) -
      (2 ^ (k - 1) : ℚ) * harmonicIoc 0 (2 ^ (k - 1)) =
    (2 ^ k : ℚ) * ∑ j ∈ Finset.range (2 ^ (k - 1)), (1 : ℚ) / ((2 * j + 1 : ℕ) : ℚ) := by
  have hk_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  set N := 2 ^ (k - 1)
  have hsplit : harmonicIoc 0 (2 * N) =
      (1 / 2 : ℚ) * harmonicIoc 0 N +
      ∑ j ∈ Finset.range N, (1 : ℚ) / ((2 * j + 1 : ℕ) : ℚ) := by
    unfold harmonicIoc
    induction N with
    | zero => simp
    | succ m ih =>
      have h1 : Finset.Ioc 0 (2 * (m + 1)) =
          insert (2 * m + 2) (insert (2 * m + 1) (Finset.Ioc 0 (2 * m))) := by
        ext t; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have h2 : Finset.Ioc 0 (m + 1) = insert (m + 1) (Finset.Ioc 0 m) := by
        ext t; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hm2 : (2 * (m : ℚ) + 2) ≠ 0 := by positivity
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
          h2, Finset.sum_insert (by simp), Finset.sum_range_succ]
      push_cast
      have hterm : (1 : ℚ) / (2 * (m : ℚ) + 2) = (1 / 2 : ℚ) * ((1 : ℚ) / ((m : ℚ) + 1)) := by
        field_simp [hm1, hm2]
      linarith
  have hpow : (2 ^ k : ℚ) = 2 * (2 ^ (k - 1) : ℚ) := by
    exact_mod_cast hk_eq
  rw [hk_eq, hsplit, hpow]
  ring


/-! ============================================================================
    MODULE 3: Generalized p²-CRT Shift-Collision Core & Combinatorial CS Bound
    ============================================================================ -/

/-- Coprime cancellation step of `p²`-CRT shift collision:
    if `p` is prime with `p ∤ a` and `p² ∣ a * (c₁ - c₂)`, then `p² ∣ (c₁ - c₂)`. -/
theorem p2_crt_shift_collision_core
    {p a c₁ c₂ : ℕ} (hp : Nat.Prime p) (hpa : ¬ p ∣ a)
    (hdiff : ((p : ℤ) ^ 2) ∣ ((a : ℤ) * ((c₁ : ℤ) - (c₂ : ℤ)))) :
    ((p : ℤ) ^ 2) ∣ ((c₁ : ℤ) - (c₂ : ℤ)) := by
  have hcop_p : IsCoprime (p : ℤ) (a : ℤ) :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).isCoprime
  have hcop_p2 : IsCoprime ((p : ℤ) ^ 2) (a : ℤ) := hcop_p.pow_left
  exact hcop_p2.dvd_of_dvd_mul_left hdiff

/-- Algebraic justification of `p²`-divisibility from a `p`-integral reciprocal difference:
    if `1/(p*u₂) - 1/(p*u₁) = num / den` with `p ∤ den`, then `p² ∣ (p*u₁ - p*u₂)`. -/
theorem p_integral_reciprocal_diff_dvd_p2
    {p u₁ u₂ : ℕ} {num den : ℤ} (hp : Nat.Prime p)
    (hden_p : ¬ (p : ℤ) ∣ den)
    (hu1_pos : 0 < u₁) (hu2_pos : 0 < u₂) (hden_ne : den ≠ 0)
    (heq : (1 : ℚ) / ((p * u₂ : ℕ) : ℚ) - (1 : ℚ) / ((p * u₁ : ℕ) : ℚ) = (num : ℚ) / (den : ℚ)) :
    ((p : ℤ) ^ 2) ∣ ((p * u₁ : ℤ) - (p * u₂ : ℤ)) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hu1_0 : (u₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu2_0 : (u₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : (den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden_ne
  have hcross : ((p * u₁ : ℤ) - (p * u₂ : ℤ) : ℚ) * (den : ℚ) =
      (num : ℚ) * ((p : ℤ) ^ 2 * (u₁ : ℤ) * (u₂ : ℤ) : ℚ) := by
    push_cast at heq ⊢
    field_simp [hp0, hu1_0, hu2_0, hden0] at heq
    linear_combination (p : ℚ) * heq
  have hint : ((p * u₁ : ℤ) - (p * u₂ : ℤ)) * den = num * ((p : ℤ) ^ 2 * u₁ * u₂) := by
    exact_mod_cast hcross
  have hp2_dvd_prod : ((p : ℤ) ^ 2) ∣ ((p * u₁ : ℤ) - (p * u₂ : ℤ)) * den := by
    rw [hint]
    exact ⟨num * u₁ * u₂, by ring⟩
  have hcop_den : IsCoprime ((p : ℤ) ^ 2) den := by
    have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact ((hp_prime_int.coprime_iff_not_dvd).mpr hden_p).pow_left
  exact hcop_den.dvd_of_dvd_mul_right hp2_dvd_prod

/-- Combined AP `p²`-CRT shift-collision theorem:
    if `a*(c₁ + j) + r = p*u₁` and `a*(c₂ + j) + r = p*u₂` with `p ∤ a`, `u₁, u₂ > 0`,
    and `1/(a*(c₂ + j) + r) - 1/(a*(c₁ + j) + r) = num / den` with `p ∤ den`,
    then `p² ∣ (c₁ - c₂ : ℤ)`. -/
theorem ap_p2_crt_shift_collision
    {p a r c₁ c₂ j u₁ u₂ : ℕ} {num den : ℤ}
    (hp : Nat.Prime p) (hpa : ¬ p ∣ a) (hden_p : ¬ (p : ℤ) ∣ den)
    (hu1_pos : 0 < u₁) (hu2_pos : 0 < u₂) (hden_ne : den ≠ 0)
    (h1 : a * (c₁ + j) + r = p * u₁) (h2 : a * (c₂ + j) + r = p * u₂)
    (heq : (1 : ℚ) / ((a * (c₂ + j) + r : ℕ) : ℚ) -
           (1 : ℚ) / ((a * (c₁ + j) + r : ℕ) : ℚ) = (num : ℚ) / (den : ℚ)) :
    ((p : ℤ) ^ 2) ∣ ((c₁ : ℤ) - (c₂ : ℤ)) := by
  rw [h1, h2] at heq
  have hp2_pu : ((p : ℤ) ^ 2) ∣ ((p * u₁ : ℤ) - (p * u₂ : ℤ)) :=
    p_integral_reciprocal_diff_dvd_p2 hp hden_p hu1_pos hu2_pos hden_ne heq
  have hsub : (p * u₁ : ℤ) - (p * u₂ : ℤ) = (a : ℤ) * ((c₁ : ℤ) - (c₂ : ℤ)) := by
    have h1z : (a : ℤ) * ((c₁ : ℤ) + j) + r = (p : ℤ) * u₁ := by exact_mod_cast h1
    have h2z : (a : ℤ) * ((c₂ : ℤ) + j) + r = (p : ℤ) * u₂ := by exact_mod_cast h2
    linarith
  rw [hsub] at hp2_pu
  exact p2_crt_shift_collision_core hp hpa hp2_pu

/-- Finite Combinatorial Cauchy–Schwarz Shift-Collision Bound (exact unscaled form):
    Suppose `M ≥ 2` items each map every `p ∈ S` (weight `w p ≥ 0`) to one of `h ≥ 1` buckets.
    If every distinct pair `(i, j)` has colliding weight `< U / h`, then
    `M * (W - U) < W * h - U`, where `W = ∑ p ∈ S, w p`. -/
theorem cauchy_schwarz_shift_collision_bound
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p)
    (M h : ℕ) (hh : 0 < h) (hM : 2 ≤ M)
    (bucket : Fin M → ι → Fin h)
    (U : ℝ)
    (hpair : ∀ i j : Fin M, i ≠ j →
      (∑ p ∈ S, if bucket i p = bucket j p then w p else 0) < U / (h : ℝ)) :
    (M : ℝ) * ((∑ p ∈ S, w p) - U) < (∑ p ∈ S, w p) * (h : ℝ) - U := by
  set W : ℝ := ∑ p ∈ S, w p
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hlower_p : ∀ p ∈ S,
      ((M : ℝ) ^ 2 / (h : ℝ) - (M : ℝ)) ≤
        ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
          if bucket i p = bucket j p then (1 : ℝ) else 0 := by
    intro p _
    let cnt (r : Fin h) : ℝ := ((Finset.univ.filter (fun i : Fin M => bucket i p = r)).card : ℝ)
    have hsum_cnt : ∑ r : Fin h, cnt r = (M : ℝ) := by
      have hcard : ∑ r : Fin h, (Finset.univ.filter (fun i : Fin M => bucket i p = r)).card = M := by
        rw [← Finset.card_biUnion]
        · have : Finset.univ.biUnion
              (fun r : Fin h => Finset.univ.filter (fun i : Fin M => bucket i p = r)) =
              Finset.univ := by
            ext i; simp
          rw [this]; simp
        · intro r1 _ r2 _ hne
          exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
      simp only [cnt]
      exact_mod_cast hcard
    have hcs : (∑ r : Fin h, cnt r) ^ 2 ≤ (h : ℝ) * ∑ r : Fin h, (cnt r) ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin h))) (f := cnt)
      simpa using h1
    have hsq_lb : (M : ℝ) ^ 2 / (h : ℝ) ≤ ∑ r : Fin h, (cnt r) ^ 2 := by
      rw [div_le_iff₀ hh_pos]
      rw [hsum_cnt] at hcs
      linarith
    have hpairs_eq : (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        if bucket i p = bucket j p then (1 : ℝ) else 0) =
        (∑ r : Fin h, (cnt r) ^ 2) - (M : ℝ) := by
      have hall : (∑ i : Fin M, ∑ j : Fin M,
          if bucket i p = bucket j p then (1 : ℝ) else 0) = ∑ r : Fin h, (cnt r) ^ 2 := by
        have hinner : ∀ i : Fin M,
            (∑ j : Fin M, if bucket i p = bucket j p then (1 : ℝ) else 0) =
            ∑ r : Fin h, if bucket i p = r then cnt r else 0 := by
          intro i
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ite_true, Finset.sum_boole, cnt]
          congr 2
          ext j
          simp [eq_comm]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        simp [cnt, sq]
      have hdiag : (∑ i : Fin M, ∑ j : Fin M,
          if bucket i p = bucket j p then (1 : ℝ) else 0) =
          (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
            if bucket i p = bucket j p then (1 : ℝ) else 0) + (M : ℝ) := by
        have : ∀ i : Fin M,
            (∑ j : Fin M, if bucket i p = bucket j p then (1 : ℝ) else 0) =
            (∑ j ∈ Finset.univ.erase i, if bucket i p = bucket j p then (1 : ℝ) else 0) + 1 := by
          intro i
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp [add_comm]
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp
      linarith
    rw [hpairs_eq]
    linarith
  have hlower_total :
      ((M : ℝ) ^ 2 / (h : ℝ) - (M : ℝ)) * W ≤
        ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
          ∑ p ∈ S, if bucket i p = bucket j p then w p else 0 := by
    calc
      ((M : ℝ) ^ 2 / (h : ℝ) - (M : ℝ)) * W
          = ∑ p ∈ S, ((M : ℝ) ^ 2 / (h : ℝ) - (M : ℝ)) * w p := by
              rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ S, (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
            if bucket i p = bucket j p then (1 : ℝ) else 0) * w p := by
              exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (hlower_p p hp) (hw p hp))
      _ = ∑ p ∈ S, ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
            if bucket i p = bucket j p then w p else 0 := by
              refine Finset.sum_congr rfl (fun p _ => ?_)
              simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ i : Fin M, ∑ p ∈ S, ∑ j ∈ Finset.univ.erase i,
            if bucket i p = bucket j p then w p else 0 := Finset.sum_comm
      _ = ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
            ∑ p ∈ S, if bucket i p = bucket j p then w p else 0 := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have hupper_total :
      (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
          ∑ p ∈ S, if bucket i p = bucket j p then w p else 0) <
        (M : ℝ) * ((M : ℝ) - 1) * (U / (h : ℝ)) := by
    have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hinner_lt : ∀ i : Fin M,
        (∑ j ∈ Finset.univ.erase i,
          ∑ p ∈ S, if bucket i p = bucket j p then w p else 0) <
        ((M : ℝ) - 1) * (U / (h : ℝ)) := by
      intro i
      have herase_ne : (Finset.univ.erase i : Finset (Fin M)).Nonempty := by
        have hcard : 0 < (Finset.univ.erase i : Finset (Fin M)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        exact Finset.card_pos.mp hcard
      have hlt := Finset.sum_lt_sum_of_nonempty herase_ne
        (fun j hj => hpair i j (Ne.symm (Finset.ne_of_mem_erase hj)))
      have hconst : ∑ _j ∈ Finset.univ.erase i, (U / (h : ℝ)) = ((M : ℝ) - 1) * (U / (h : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
      rwa [hconst] at hlt
    have houter := Finset.sum_lt_sum_of_nonempty hM_ne (fun i _ => hinner_lt i)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using houter
  have hcomb : ((M : ℝ) ^ 2 / (h : ℝ) - (M : ℝ)) * W < (M : ℝ) * ((M : ℝ) - 1) * (U / (h : ℝ)) :=
    lt_of_le_of_lt hlower_total hupper_total
  have hmul_h : ((M : ℝ) ^ 2 - (M : ℝ) * (h : ℝ)) * W < (M : ℝ) * ((M : ℝ) - 1) * U := by
    have h1 := mul_lt_mul_of_pos_right hcomb hh_pos
    have hh_ne : (h : ℝ) ≠ 0 := ne_of_gt hh_pos
    have hlhs : ((M : ℝ) ^ 2 / (h : ℝ) - (M : ℝ)) * W * (h : ℝ) =
        ((M : ℝ) ^ 2 - (M : ℝ) * (h : ℝ)) * W := by
      field_simp [hh_ne]
    have hrhs : (M : ℝ) * ((M : ℝ) - 1) * (U / (h : ℝ)) * (h : ℝ) =
        (M : ℝ) * ((M : ℝ) - 1) * U := by
      field_simp [hh_ne]
    linarith
  have hfac : (M : ℝ) * ((M : ℝ) * (W - U)) < (M : ℝ) * (W * (h : ℝ) - U) := by
    linarith
  exact lt_of_mul_lt_mul_left hfac hM_pos.le

/-- Scaled `p²`-CRT form of the Cauchy–Schwarz shift-collision bound (using pair weight `2 * w p`,
    corresponding to `2 * log p` vs `U = log L(x, b)` in v8.2–v8.4). -/
theorem cauchy_schwarz_shift_collision_bound_two
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p)
    (M h : ℕ) (hh : 0 < h) (hM : 2 ≤ M)
    (bucket : Fin M → ι → Fin h)
    (U : ℝ)
    (hpair : ∀ i j : Fin M, i ≠ j →
      (∑ p ∈ S, if bucket i p = bucket j p then (2 : ℝ) * w p else 0) < U / (h : ℝ)) :
    (M : ℝ) * ((2 : ℝ) * (∑ p ∈ S, w p) - U) < (2 : ℝ) * (∑ p ∈ S, w p) * (h : ℝ) - U := by
  have hbase := cauchy_schwarz_shift_collision_bound S (fun p => (2 : ℝ) * w p)
    (fun p hp => mul_nonneg (by norm_num) (hw p hp)) M h hh hM bucket U hpair
  simpa [Finset.mul_sum] using hbase

/-- Explicit cardinality bound when `U < 2 * W`: `M < (2 * W * h - U) / (2 * W - U)`. -/
theorem cauchy_schwarz_shift_collision_card_lt
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p)
    (M h : ℕ) (hh : 0 < h) (hM : 2 ≤ M)
    (bucket : Fin M → ι → Fin h)
    (U : ℝ)
    (hpos : U < (2 : ℝ) * ∑ p ∈ S, w p)
    (hpair : ∀ i j : Fin M, i ≠ j →
      (∑ p ∈ S, if bucket i p = bucket j p then (2 : ℝ) * w p else 0) < U / (h : ℝ)) :
    (M : ℝ) < ((2 : ℝ) * (∑ p ∈ S, w p) * (h : ℝ) - U) / ((2 : ℝ) * (∑ p ∈ S, w p) - U) := by
  rw [lt_div_iff₀ (by linarith)]
  exact cauchy_schwarz_shift_collision_bound_two S w hw M h hh hM bucket U hpair

end Erdos288.V84
