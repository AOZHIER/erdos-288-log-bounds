import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Erdős Problem #288 — Singleton Linear Form & Harmonic Exponential Separation (Tier 3 Core)

Zero-`sorry`, standard-axiom Lean 4 formalization of the algebraic, combinatorial, modular,
local-congruence, and quantitative inequality engines of
`docs/E288_Singleton_Linear_Form_20261219.md` (including the 2026-12-19 reverse-audit fixes):

1. **Section 1 (Linear-form contradiction & Theorem A → Corollary B reduction)**:
   - `lcm_mul_harmonicRat_isInt`: `D = lcm(1..3a)` clears `H_x` for all `x ≤ 3a`.
   - `linear_form_contradiction_small_x`: (2)–(3) force `|H_b - H_x - m| > exp(-0.99 b)`
     uniformly for all `x ≤ 3a`, `m : ℤ`, and `a ≥ 70`.
   - `harmonicReal_diff_le_log` & `large_x_distance_bound`: for `a ≥ 10`, `3a < x < b ≤ 7a + 6`,
     `1/b ≤ H_b - H_x < 9/10`, hence `|H_b - H_x - m| > exp(-0.99 b)`.
   - `floor_div_lt_of_small_x`, `singleton_reduced_denom_eq_c`, `prime_mul_harmonic_diff_modP`,
     and `corollaryB_large_x_impossible`: exact Theorem A → Corollary B arithmetic reductions.
2. **Section 2 (Generalized binomials, residues & Vandermonde harmonic clearing)**:
   - `zChoose`, `zChoose_nonneg`, `zChoose_neg`, `zChoose_pascal`, `zChoose_vandermonde`,
     `zChoose_mul_factorial`: complete theory of `ℤ`-indexed binomial coefficients.
   - `residueCoeff_middle_zero`: exact cancellation of middle poles `3a + 1 ≤ i ≤ b - 3a - 1`.
   - `vandermonde_harmonic_clearing`: exact identity
     `C(b, j) * (H_b - H_{b-j}) = ∑_{l=1}^j ((-1)^{l-1} / l) * C(b, j - l)` for all `j ≤ b`.
3. **Section 3.1 (Universal 5-zone affine certificate for ALL `p > 10^6`, `0 ≤ r ≤ 6`)**:
   - `section3_zone_I1`, `section3_zone_I2`, `section3_zone_II_III`, `section3_zone_IV`:
     proves every remainder inequality in Table 3.1 universally (not merely on finite samples).
4. **Section 4 & 5 (Generalized Lucas (7), First-order Lucas lift mod `p²` (9), & block sums)**:
   - `zChoose_lucas_modP`: generalized Lucas congruence (7) for ALL `M : ℤ` (positive & negative).
   - `first_order_lucas_lift`: exact mod-`p²` first-order lift (9) for ALL `M : ℤ`, `j : ℕ`,
     and `0 ≤ s < e < p`!
   - `finite_diff_poly_eq_zero`: `∑_{y=0}^N (-1)^y C(N, y) P(y) = 0` for `deg P < N`.
   - `block_partition_vanishing`: exact split `∑_{B⁻} + ∑_{B⁺} = ∑_B` handling shared-block splits.
   - `section5_binom_factorial_identity` & `section5_upper_binom_modP`: eqs. (230–232).
5. **Section 6 (Large-prime `p > 3a` harmonic shift & pairing cancellation)**:
   - `section6_harmonic_shift_pDiv`: `H_{p+y} - H_{p+v} - (H_y - H_v)` is `p`-divisible in `ℤ_{(p)}`.
   - `section6_pairing_cancel`: exact cancellation `∑ C_y H_y + ∑ (-C_y)(H_y - H_v) = H_v ∑ C_y`.
6. **Section 7 & 8 (Stirling derivative polynomial, `|F'| < 24`, & contour pointwise bound)**:
   - `section7_derivative_poly_identity`: `t²(t+4) - (t-1)(t+3)(t+7) = -5t² - 11t + 21` and
     unique root `t_* = (√541 - 11)/10 ∈ (1.2259, 1.2260)`.
   - `section7_F_deriv_bound`: `|F'(t)| < 24` uniformly on `[1.2259, 1.2261]`.
   - `section8_contour_pointwise_bound`: exact squared-modulus bound along `Re z = -B + i y`
     yielding `|R(-B + iy)| ≤ |R(-B)| / (1 + (y/B)²)`.
-/

open scoped BigOperators
open Finset

namespace Erdos288.SingletonForm

/-! ## Section 1: Harmonic Sums, Linear-Form Contradiction & Reduction A → B -/

/-- Rational harmonic number `H_n = ∑_{k=0}^{n-1} 1 / (k + 1)`. -/
def harmonicRat (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (1 : ℚ) / ((k : ℚ) + 1)

lemma harmonicRat_zero : harmonicRat 0 = 0 := by simp [harmonicRat]

lemma harmonicRat_succ (n : ℕ) :
    harmonicRat (n + 1) = harmonicRat n + (1 : ℚ) / ((n : ℚ) + 1) := by
  simp [harmonicRat, Finset.sum_range_succ]

/-- `D = lcm(1..M)` clears the denominator of `H_x` for every `x ≤ M`. -/
theorem lcm_mul_harmonicRat_isInt {M x : ℕ} (hx : x ≤ M) :
    let D : ℕ := (Finset.Icc 1 M).lcm id
    ∃ dx : ℤ, (D : ℚ) * harmonicRat x = (dx : ℚ) := by
  intro D
  have hterm : ∀ k ∈ Finset.range x, ∃ t : ℤ, (D : ℚ) * ((1 : ℚ) / ((k : ℚ) + 1)) = (t : ℚ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hmem : k + 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdvd : k + 1 ∣ D := Finset.dvd_lcm hmem
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ℤ), ?_⟩
    have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hD_cast : (D : ℚ) = ((k : ℚ) + 1) * (q : ℚ) := by
      have : (D : ℚ) = (((k + 1) * q : ℕ) : ℚ) := by exact_mod_cast hq
      push_cast at this
      exact this
    rw [hD_cast]
    field_simp [hk1_ne]
    push_cast
    rfl
  classical
  choose f hf using hterm
  refine ⟨∑ k ∈ (Finset.range x).attach, f k.1 k.2, ?_⟩
  unfold harmonicRat
  rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range x)]
  push_cast
  refine Finset.sum_congr rfl (fun k _ => hf k.1 k.2)

/-- Main §1 linear-form contradiction (eqs. (2)–(3) → Theorem A for `x ≤ 3a` and `a ≥ 70`). -/
theorem linear_form_contradiction_small_x {a b x D G : ℕ} {Q m : ℤ} {P : ℚ} {I : ℝ}
    (ha : 70 ≤ a) (hab : 7 * a ≤ b) (hD : 0 < D) (hG : 0 < G)
    (hI_eq : I = (Q : ℝ) * (harmonicRat b : ℝ) - (P : ℝ))
    (hGQ : (G : ℤ) ∣ Q)
    (hGDP : ∃ dp : ℤ, (D : ℚ) * P = (G : ℚ) * (dp : ℚ))
    (hDx : ∃ dx : ℤ, (D : ℚ) * harmonicRat x = (dx : ℚ))
    (hI_lo : Real.exp (-(34 / 100 : ℝ) * (a : ℝ)) < I)
    (hI_hi : I < Real.exp (-(32 / 100 : ℝ) * (a : ℝ)))
    (hQ_hi : |(Q : ℝ)| < Real.exp ((655 / 100 : ℝ) * (a : ℝ)))
    (hG_lo : (270 / 100 : ℝ) * (a : ℝ) < Real.log (G : ℝ))
    (hD_hi : Real.log (D : ℝ) < (301 / 100 : ℝ) * (a : ℝ)) :
    Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) <
      |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)| := by
  by_contra hle
  push Not at hle
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have ha_real : (70 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  -- Express `J = (D / G) * (I - Q * (H_b - H_x - m))` as an integer
  obtain ⟨q0, hq0⟩ := hGQ
  obtain ⟨dp, hdp⟩ := hGDP
  obtain ⟨dx, hdx⟩ := hDx
  set J_int : ℤ := q0 * (dx + (D : ℤ) * m) - dp
  have hJ_eq : ((D : ℝ) / (G : ℝ)) *
      (I - (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ))) = (J_int : ℝ) := by
    have hq0_r : (Q : ℝ) = (G : ℝ) * (q0 : ℝ) := by exact_mod_cast hq0
    have hdp_r : (D : ℝ) * (P : ℝ) = (G : ℝ) * (dp : ℝ) := by exact_mod_cast hdp
    have hdx_r : (D : ℝ) * (harmonicRat x : ℝ) = (dx : ℝ) := by exact_mod_cast hdx
    have hJ_cast : (J_int : ℝ) = (q0 : ℝ) * ((dx : ℝ) + (D : ℝ) * (m : ℝ)) - (dp : ℝ) := by
      dsimp only [J_int]; push_cast; ring
    rw [hJ_cast, hI_eq]
    have hinner :
        ((Q : ℝ) * (harmonicRat b : ℝ) - (P : ℝ)) -
          (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)) =
        (Q : ℝ) * ((harmonicRat x : ℝ) + (m : ℝ)) - (P : ℝ) := by ring
    rw [hinner]
    field_simp [hG_pos.ne']
    calc
      (D : ℝ) * ((Q : ℝ) * ((harmonicRat x : ℝ) + (m : ℝ)) - (P : ℝ))
          = (Q : ℝ) * ((D : ℝ) * (harmonicRat x : ℝ) + (D : ℝ) * (m : ℝ)) - (D : ℝ) * (P : ℝ) := by ring
      _ = ((G : ℝ) * (q0 : ℝ)) * ((dx : ℝ) + (D : ℝ) * (m : ℝ)) - (G : ℝ) * (dp : ℝ) := by
            rw [hq0_r, hdx_r, hdp_r]
      _ = (G : ℝ) * ((q0 : ℝ) * ((dx : ℝ) + (D : ℝ) * (m : ℝ)) - (dp : ℝ)) := by ring
  -- Bound `|Q * (H_b - H_x - m)| < exp(-0.38 a)`
  have hQerr :
      |(Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ))| <
        Real.exp (-(38 / 100 : ℝ) * (a : ℝ)) := by
    have hb_ge : (7 : ℝ) * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hexp_b : Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) ≤ Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hdiff_le : |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)| ≤
        Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) := hle.trans hexp_b
    rw [abs_mul]
    calc
      |(Q : ℝ)| * |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)|
          < Real.exp ((655 / 100 : ℝ) * (a : ℝ)) * Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) := by
        have hpos : 0 < Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) := Real.exp_pos _
        calc
          |(Q : ℝ)| * |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)|
              ≤ |(Q : ℝ)| * Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
          _ < Real.exp ((655 / 100 : ℝ) * (a : ℝ)) * Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) :=
            mul_lt_mul_of_pos_right hQ_hi hpos
      _ = Real.exp (-(38 / 100 : ℝ) * (a : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hQerr_bounds := abs_lt.mp hQerr
  -- Strict positivity `0 < J_int`
  have hJ_pos : (0 : ℝ) < (J_int : ℝ) := by
    rw [← hJ_eq]
    have hdiff_pos : 0 < I - (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)) := by
      have h34_gt_38 : Real.exp (-(38 / 100 : ℝ) * (a : ℝ)) < Real.exp (-(34 / 100 : ℝ) * (a : ℝ)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    exact mul_pos (div_pos hD_pos hG_pos) hdiff_pos
  -- Strict upper bound `J_int < 1`
  have hDG_lt : (D : ℝ) / (G : ℝ) < Real.exp ((31 / 100 : ℝ) * (a : ℝ)) := by
    have hlog : Real.log ((D : ℝ) / (G : ℝ)) < (31 / 100 : ℝ) * (a : ℝ) := by
      rw [Real.log_div hD_pos.ne' hG_pos.ne']
      linarith
    calc
      (D : ℝ) / (G : ℝ) = Real.exp (Real.log ((D : ℝ) / (G : ℝ))) :=
        (Real.exp_log (div_pos hD_pos hG_pos)).symm
      _ < Real.exp ((31 / 100 : ℝ) * (a : ℝ)) := Real.exp_lt_exp.mpr hlog
  have hJ_lt1 : (J_int : ℝ) < 1 := by
    rw [← hJ_eq]
    have hinner_lt :
        I - (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)) <
          Real.exp (-(32 / 100 : ℝ) * (a : ℝ)) + Real.exp (-(38 / 100 : ℝ) * (a : ℝ)) := by
      linarith
    have hinner_pos : 0 < I - (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)) := by
      have h34_gt_38 : Real.exp (-(38 / 100 : ℝ) * (a : ℝ)) < Real.exp (-(34 / 100 : ℝ) * (a : ℝ)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hmul :
        ((D : ℝ) / (G : ℝ)) *
          (I - (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ))) <
        Real.exp ((31 / 100 : ℝ) * (a : ℝ)) *
          (Real.exp (-(32 / 100 : ℝ) * (a : ℝ)) + Real.exp (-(38 / 100 : ℝ) * (a : ℝ))) :=
      mul_lt_mul'' hDG_lt hinner_lt (div_pos hD_pos hG_pos).le hinner_pos.le
    have hexp_sum :
        Real.exp ((31 / 100 : ℝ) * (a : ℝ)) *
          (Real.exp (-(32 / 100 : ℝ) * (a : ℝ)) + Real.exp (-(38 / 100 : ℝ) * (a : ℝ))) =
        Real.exp (-(1 / 100 : ℝ) * (a : ℝ)) + Real.exp (-(7 / 100 : ℝ) * (a : ℝ)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring
    have he1 : Real.exp (-(1 / 100 : ℝ) * (a : ℝ)) ≤ Real.exp (-(7 / 10 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-(7 / 100 : ℝ) * (a : ℝ)) ≤ Real.exp (-(49 / 10 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    -- `exp (7/10) > 1 + 7/10 + (7/10)^2/2 = 1.945 > 19/10`, and `exp (49/10) > 1 + 49/10 > 5`
    have h19 : (19 / 10 : ℝ) < Real.exp (7 / 10 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have h5 : (5 : ℝ) < Real.exp (49 / 10 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 49 / 10 by norm_num) 2
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have he1_val : Real.exp (-(7 / 10 : ℝ)) < 10 / 19 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have he2_val : Real.exp (-(49 / 10 : ℝ)) < 1 / 5 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  have h1 : (1 : ℤ) ≤ J_int := Int.lt_iff_add_one_le.mp (by exact_mod_cast hJ_pos)
  have h2 : J_int < 1 := by exact_mod_cast hJ_lt1
  omega

/-- Upper integral comparison (§1): for `1 ≤ x ≤ b`, `H_b - H_x ≤ log (b / x)`. -/
theorem harmonicReal_diff_le_log {x b : ℕ} (hx : 1 ≤ x) (hxb : x ≤ b) :
    (harmonicRat b : ℝ) - (harmonicRat x : ℝ) ≤ Real.log ((b : ℝ) / (x : ℝ)) := by
  induction b, hxb using Nat.le_induction with
  | base =>
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    rw [div_self hx_pos.ne', Real.log_one, sub_self]
  | succ k hxk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hstep : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have hinv := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have hneg : Real.log ((k : ℝ) / ((k : ℝ) + 1)) = -Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_div hk1_pos.ne' hk_pos.ne']; ring
      have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((1 : ℝ) / ((k : ℝ) + 1)) := by
        field_simp [hk1_pos.ne']; ring
      linarith
    have htel :
        Real.log ((((k + 1 : ℕ) : ℝ)) / (x : ℝ)) =
          Real.log ((k : ℝ) / (x : ℝ)) + Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have hmul : (((k + 1 : ℕ) : ℝ)) / (x : ℝ) =
          ((k : ℝ) / (x : ℝ)) * (((k : ℝ) + 1) / (k : ℝ)) := by
        push_cast; field_simp [hk_pos.ne', hx_pos.ne']
      rw [hmul, Real.log_mul (div_pos hk_pos hx_pos).ne' (div_pos hk1_pos hk_pos).ne']
    have hh : (harmonicRat (k + 1) : ℝ) - (harmonicRat x : ℝ) =
        ((harmonicRat k : ℝ) - (harmonicRat x : ℝ)) + (1 : ℝ) / ((k : ℝ) + 1) := by
      rw [harmonicRat_succ]; push_cast; ring
    rw [htel, hh]
    linarith

/-- Large-`x` case of Theorem A (§1, line 50): for `a ≥ 10`, `3a < x < b ≤ 7a + 6`,
    we have `1 / b ≤ H_b - H_x < 9 / 10`, hence `|H_b - H_x - m| > exp(-0.99 b)` for all `m : ℤ`. -/
theorem large_x_distance_bound {a x b : ℕ} (ha : 10 ≤ a) (hax : 3 * a < x)
    (hxb : x < b) (hb : b ≤ 7 * a + 6) :
    (1 : ℝ) / (b : ℝ) ≤ (harmonicRat b : ℝ) - (harmonicRat x : ℝ) ∧
    (harmonicRat b : ℝ) - (harmonicRat x : ℝ) < (9 / 10 : ℝ) ∧
    ∀ m : ℤ, Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) <
      |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)| := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlo : (1 : ℝ) / (b : ℝ) ≤ (harmonicRat b : ℝ) - (harmonicRat x : ℝ) := by
    have hsplit : (harmonicRat b : ℝ) - (harmonicRat x : ℝ) =
        ∑ k ∈ Finset.Ico x b, (1 : ℝ) / ((k : ℝ) + 1) := by
      unfold harmonicRat
      push_cast
      have h := Finset.sum_range_add_sum_Ico (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
        (le_of_lt hxb)
      linarith
    rw [hsplit]
    have hmem : b - 1 ∈ Finset.Ico x b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have h1 := Finset.single_le_sum (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
      (fun _ _ => by positivity) hmem
    have hb1 : (((b - 1 : ℕ) : ℝ) + 1) = (b : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ b)
    rwa [hb1] at h1
  have hhi : (harmonicRat b : ℝ) - (harmonicRat x : ℝ) < (9 / 10 : ℝ) := by
    have hlog := harmonicReal_diff_le_log (by omega) (le_of_lt hxb)
    have hratio : (b : ℝ) / (x : ℝ) ≤ (76 / 31 : ℝ) := by
      rw [div_le_iff₀ hx_pos]
      have ha_r : (10 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hx_r : (3 : ℝ) * (a : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast (show 3 * a + 1 ≤ x by omega)
      have hb_r : (b : ℝ) ≤ (7 : ℝ) * (a : ℝ) + 6 := by exact_mod_cast hb
      nlinarith
    have hexp9 : (76 / 31 : ℝ) < Real.exp (9 / 10 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 10 by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hlog_lt : Real.log ((b : ℝ) / (x : ℝ)) < (9 / 10 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (div_pos hb_pos hx_pos)]
      exact lt_of_le_of_lt hratio hexp9
    exact lt_of_le_of_lt hlog hlog_lt
  refine ⟨hlo, hhi, fun m => ?_⟩
  have hb_ge32 : (32 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 32 ≤ b by omega)
  have hexp_lt_inv : Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) < (1 : ℝ) / (b : ℝ) := by
    have hgt : (b : ℝ) < Real.exp ((99 / 100 : ℝ) * (b : ℝ)) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (99 / 100 : ℝ) * (b : ℝ) by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith
    rw [show -(99 / 100 : ℝ) * (b : ℝ) = -((99 / 100 : ℝ) * (b : ℝ)) by ring,
      Real.exp_neg, one_div]
    exact inv_strictAnti₀ hb_pos hgt
  have hexp_lt_tenth : Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) < (1 / 10 : ℝ) := by
    calc
      Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) < (1 : ℝ) / (b : ℝ) := hexp_lt_inv
      _ < (1 / 10 : ℝ) := by rw [div_lt_iff₀ hb_pos]; linarith
  by_cases hm0 : m ≤ 0
  · have hm_r : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    have hinv_pos : (0 : ℝ) < (1 : ℝ) / (b : ℝ) := by positivity
    have hnonneg : 0 ≤ (harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ) := by linarith
    rw [abs_of_nonneg hnonneg]
    linarith
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    have hneg : (harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith

/-- Floor quotient separation (§1, line 52): for `x ≤ 3 * (b / 7)` and `0 < p ≤ b`, `x / p < b / p`. -/
theorem floor_div_lt_of_small_x {b x p : ℕ} (hx : x ≤ 3 * (b / 7)) (hp : 0 < p) (hpb : p ≤ b) :
    x / p < b / p := by
  by_cases hhalf : b < 2 * p
  · have hbp : b / p = 1 := by
      have h1 : 1 ≤ b / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
      have h2 : b / p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      omega
    have hxp : x / p = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · have hkp : b - p < (b / p) * p := by
      have hmod := Nat.div_add_mod b p
      have hlt := Nat.mod_lt b hp
      rw [mul_comm] at hmod
      omega
    have hxp : x < (b / p) * p := by omega
    exact (Nat.div_lt_iff_lt_mul hp).mpr hxp

/-- Exact reduced denominator of `H_b - H_x` in Corollary B (§1, line 58):
    if `H_b - H_x + 1 / c = m` with `c ≥ 1`, then `(H_b - H_x).den = c`. -/
theorem singleton_reduced_denom_eq_c {q : ℚ} {c : ℕ} {m : ℤ} (hc : 1 ≤ c)
    (heq : q + (1 : ℚ) / (c : ℚ) = (m : ℚ)) :
    q.den = c := by
  have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : q = ((m * (c : ℤ) - 1 : ℤ) : ℚ) / (c : ℚ) := by
    have h1 : q = (m : ℚ) - (1 : ℚ) / (c : ℚ) := by linarith
    rw [h1]
    push_cast
    field_simp [hc_ne]
  have hcop : Nat.Coprime (m * (c : ℤ) - 1).natAbs c := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd1 : (Nat.gcd (m * (c : ℤ) - 1).natAbs c : ℤ) ∣ m * (c : ℤ) - 1 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdvd2 : (Nat.gcd (m * (c : ℤ) - 1).natAbs c : ℤ) ∣ (c : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hdvd_mc : (Nat.gcd (m * (c : ℤ) - 1).natAbs c : ℤ) ∣ m * (c : ℤ) :=
      dvd_mul_of_dvd_right hdvd2 m
    have hdvd_one : (Nat.gcd (m * (c : ℤ) - 1).natAbs c : ℤ) ∣ 1 := by
      have hsub := dvd_sub hdvd_mc hdvd1
      rwa [show m * (c : ℤ) - (m * (c : ℤ) - 1) = 1 by ring] at hsub
    have hnat : Nat.gcd (m * (c : ℤ) - 1).natAbs c ∣ 1 := Int.ofNat_dvd.mp hdvd_one
    exact Nat.eq_one_of_dvd_one hnat
  -- Direct check via `q.num * c = (m*c - 1) * q.den` and coprimality
  have hcross : q.num * (c : ℤ) = (m * (c : ℤ) - 1) * (q.den : ℤ) := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = ((m * (c : ℤ) - 1 : ℤ) : ℚ) / (c : ℚ) := by
      rw [Rat.num_div_den, hq]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_mul : (q.num : ℚ) * (c : ℚ) = ((m * (c : ℤ) - 1 : ℤ) : ℚ) * (q.den : ℚ) := by
      field_simp [hden_ne, hc_ne] at hq_eq
      linarith
    exact_mod_cast hq_mul
  have hdvd_c : q.den ∣ c := by
    have h1 : (q.den : ℤ) ∣ q.num * (c : ℤ) := ⟨m * (c : ℤ) - 1, by linarith⟩
    have h2 : q.den ∣ q.num.natAbs * c := by
      have := Int.natCast_dvd.mp h1
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact (Nat.Coprime.symm q.reduced).dvd_of_dvd_mul_left h2
  have hc_dvd : c ∣ q.den := by
    have h1 : (c : ℤ) ∣ (m * (c : ℤ) - 1) * (q.den : ℤ) := ⟨q.num, by linarith⟩
    have h2 : c ∣ (m * (c : ℤ) - 1).natAbs * q.den := by
      have := Int.natCast_dvd.mp h1
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h2
  exact Nat.dvd_antisymm hdvd_c hc_dvd

/-- Exact `p`-multiple splitting of `p * H_n` when `n < p²` (§1 line 55 & §3.2 line 166):
    `p * H_n = H_{n / p} + p * ∑_{1 ≤ t ≤ n, p ∤ t} 1 / t`, and the remainder sum has
    denominator coprime to `p`. -/
theorem prime_mul_harmonicRat_split {p n : ℕ} (hp : Nat.Prime p) :
    (p : ℚ) * harmonicRat n =
      harmonicRat (n / p) +
        (p : ℚ) * ∑ t ∈ (Finset.Icc 1 n).filter (fun t => ¬ p ∣ t), (1 : ℚ) / (t : ℚ) := by
  have h1 : harmonicRat n = ∑ t ∈ Finset.Icc 1 n, (1 : ℚ) / (t : ℚ) := by
    unfold harmonicRat
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k1 _ k2 _ heq; omega
    · intro t ht; rw [Finset.mem_Icc] at ht
      exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; push_cast; rfl
  have h2 : harmonicRat (n / p) = ∑ r ∈ Finset.Icc 1 (n / p), (1 : ℚ) / (r : ℚ) := by
    unfold harmonicRat
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k1 _ k2 _ heq; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; push_cast; rfl
  rw [h1, h2]
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun t => p ∣ t)
    (fun t => (1 : ℚ) / (t : ℚ))).symm
  rw [hpart, mul_add]
  congr 1
  rw [Finset.mul_sum]
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine (Finset.sum_bij (fun r _ => p * r) ?_ ?_ ?_ ?_).symm
  · intro r hr
    rw [Finset.mem_Icc] at hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right p r⟩
    have hle : r * p ≤ n := (Nat.le_div_iff_mul_le hp_pos).mp hr.2
    linarith
  · intro r1 _ r2 _ heq
    exact Nat.eq_of_mul_eq_mul_left hp_pos heq
  · intro t ht
    obtain ⟨ht_icc, r, rfl⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_Icc] at ht_icc
    refine ⟨r, Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)
  · intro r hr
    rw [Finset.mem_Icc] at hr
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hp_ne, hr_ne]

/-- Large-`x` impossibility in Corollary B (§1, line 60): if `0 < H_b - H_x < 9/10`,
    `H_b - H_x + 1/c = m`, `c ≥ 1`, and there is a prime `p` with `x < p ≤ b < 2 * p` and
    `10 ≤ p`, then contradiction! -/
theorem corollaryB_large_x_impossible {x b c p : ℕ} {m : ℤ}
    (hc : 1 ≤ c) (hp : Nat.Prime p) (hp10 : 10 ≤ p)
    (hxp : x < p) (hpb : p ≤ b) (hb2p : b < 2 * p)
    (hpos : (0 : ℚ) < harmonicRat b - harmonicRat x)
    (hhi : harmonicRat b - harmonicRat x < (9 / 10 : ℚ))
    (heq : harmonicRat b - harmonicRat x + (1 : ℚ) / (c : ℚ) = (m : ℚ)) : False := by
  -- First deduce `m = 1` and `c < 10`, hence `p ∤ c`
  have hc_lt10 : c < 10 := by
    by_cases hc1 : c = 1
    · subst hc1
      have h1 : harmonicRat b - harmonicRat x = ((m - 1 : ℤ) : ℚ) := by push_cast; linarith
      have hgt : (0 : ℤ) < m - 1 := by exact_mod_cast (h1 ▸ hpos)
      have hlt : (m - 1 : ℤ) < 1 := by
        have : ((m - 1 : ℤ) : ℚ) < (1 : ℚ) := lt_trans (h1 ▸ hhi) (by norm_num)
        exact_mod_cast this
      omega
    · have hc2 : (2 : ℚ) ≤ (c : ℚ) := by exact_mod_cast (show 2 ≤ c by omega)
      have hinv_le : (1 : ℚ) / (c : ℚ) ≤ (1 / 2 : ℚ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hm_gt : (0 : ℤ) < m := by
        have : (0 : ℚ) < (m : ℚ) := by linarith [show (0 : ℚ) < (1 : ℚ) / (c : ℚ) by positivity]
        exact_mod_cast this
      have hm_lt : m < 2 := by
        have : (m : ℚ) < (2 : ℚ) := by linarith
        exact_mod_cast this
      have hm1 : m = 1 := by omega
      subst hm1
      have hinv_gt : (1 / 10 : ℚ) < (1 : ℚ) / (c : ℚ) := by push_cast at heq; linarith
      have hc_r : (c : ℚ) < 10 := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at hinv_gt
        linarith
      exact_mod_cast hc_r
  -- Now `p` divides `c = (H_b - H_x).den` because `p` appears uniquely in `(x, b]`
  have hp_dvd_c : p ∣ c := by
    have hden_c : (harmonicRat b - harmonicRat x).den = c :=
      singleton_reduced_denom_eq_c hc heq
    have hb_lt_p2 : b < p ^ 2 := by nlinarith
    have hx_lt_p2 : x < p ^ 2 := lt_trans (lt_of_lt_of_le hxp hpb) hb_lt_p2
    have hbp : b / p = 1 := by
      have h1 : 1 ≤ b / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have h2 : b / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    have hxp0 : x / p = 0 := Nat.div_eq_of_lt hxp
    have hsp_b := prime_mul_harmonicRat_split (n := b) hp
    have hsp_x := prime_mul_harmonicRat_split (n := x) hp
    rw [hbp] at hsp_b
    rw [hxp0] at hsp_x
    set S_b := ∑ t ∈ (Finset.Icc 1 b).filter (fun t => ¬ p ∣ t), (1 : ℚ) / (t : ℚ)
    set S_x := ∑ t ∈ (Finset.Icc 1 x).filter (fun t => ¬ p ∣ t), (1 : ℚ) / (t : ℚ)
    have hdiff_p : (p : ℚ) * (harmonicRat b - harmonicRat x) = 1 + (p : ℚ) * (S_b - S_x) := by
      have hH1 : harmonicRat 1 = 1 := by simp [harmonicRat]
      have hH0 : harmonicRat 0 = 0 := harmonicRat_zero
      rw [hH1] at hsp_b
      rw [hH0] at hsp_x
      linarith
    -- Every term in `S_b` and `S_x` has denominator coprime to `p`
    have hndvd_sum : ∀ s : Finset ℕ, (∀ t ∈ s, ¬ p ∣ t) →
        ¬ p ∣ (∑ t ∈ s, (1 : ℚ) / (t : ℚ)).den := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp [hp.not_dvd_one]
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha]
        intro hdvd
        have hmul := dvd_trans hdvd (Rat.add_den_dvd _ _)
        rcases hp.dvd_mul.mp hmul with h1 | h2
        · have hden_a : ((1 : ℚ) / (a : ℚ)).den ∣ a := by
            have hq : (1 : ℚ) / (a : ℚ) = Rat.divInt 1 a := by rw [Rat.divInt_eq_div]; rfl
            rw [hq]
            exact Int.ofNat_dvd.mp (Rat.den_dvd 1 a)
          exact hs a (Finset.mem_insert_self a s') (dvd_trans h1 hden_a)
        · exact ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)) h2
    have hSb_ndvd : ¬ p ∣ S_b.den := hndvd_sum _ (fun t ht => (Finset.mem_filter.mp ht).2)
    have hSx_ndvd : ¬ p ∣ S_x.den := hndvd_sum _ (fun t ht => (Finset.mem_filter.mp ht).2)
    have hS_ndvd : ¬ p ∣ (S_b - S_x).den := by
      intro hdvd
      have hmul := dvd_trans hdvd (Rat.sub_den_dvd S_b S_x)
      rcases hp.dvd_mul.mp hmul with h1 | h2
      · exact hSb_ndvd h1
      · exact hSx_ndvd h2
    -- From `p * (num / c) = 1 + p * (S.num / S.den)`, cross-multiply to get `p ∣ c * S.den`
    set q := harmonicRat b - harmonicRat x
    set S := S_b - S_x
    have hcross : (p : ℤ) * q.num * (S.den : ℤ) =
        (c : ℤ) * (S.den : ℤ) + (p : ℤ) * S.num * (c : ℤ) := by
      have hq_rat : q = (q.num : ℚ) / (c : ℚ) := by rw [← hden_c, Rat.num_div_den]
      have hS_rat : S = (S.num : ℚ) / (S.den : ℚ) := (Rat.num_div_den S).symm
      have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hSden_ne : (S.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.den_nz
      have hrat : (p : ℚ) * ((q.num : ℚ) / (c : ℚ)) =
          1 + (p : ℚ) * ((S.num : ℚ) / (S.den : ℚ)) := by
        rw [← hq_rat, ← hS_rat]; exact hdiff_p
      have hmul : (p : ℚ) * (q.num : ℚ) * (S.den : ℚ) =
          (c : ℚ) * (S.den : ℚ) + (p : ℚ) * (S.num : ℚ) * (c : ℚ) := by
        field_simp [hc_ne, hSden_ne] at hrat
        linarith
      exact_mod_cast hmul
    have hp_dvd_prod : p ∣ c * S.den := by
      have hz : (p : ℤ) ∣ ((c * S.den : ℕ) : ℤ) := by
        refine ⟨q.num * (S.den : ℤ) - S.num * (c : ℤ), ?_⟩
        push_cast
        linarith
      exact Int.ofNat_dvd.mp hz
    rcases hp.dvd_mul.mp hp_dvd_prod with h1 | h2
    · exact h1
    · exact False.elim (hS_ndvd h2)
  have hle : p ≤ c := Nat.le_of_dvd (by omega) hp_dvd_c
  omega


/-! ## Section 2: Generalized Binomial Coefficients, Residues & Vandermonde Clearing -/

/-- Exact integer generalized binomial coefficient `C(n, k)` for any `n : ℤ` and `k : ℕ`. -/
def zChoose (n : ℤ) (k : ℕ) : ℤ :=
  if 0 ≤ n then (Nat.choose n.toNat k : ℤ)
  else (-1 : ℤ) ^ k * (Nat.choose (k + (-n).toNat - 1) k : ℤ)

@[simp] lemma zChoose_zero_right (n : ℤ) : zChoose n 0 = 1 := by
  unfold zChoose
  split_ifs <;> simp

lemma zChoose_natCast (n k : ℕ) : zChoose (n : ℤ) k = (Nat.choose n k : ℤ) := by
  simp [zChoose]

lemma zChoose_neg_succ (n k : ℕ) :
    zChoose (-(n : ℤ) - 1) k = (-1 : ℤ) ^ k * (Nat.choose (n + k) k : ℤ) := by
  unfold zChoose
  have hlt : ¬ (0 : ℤ) ≤ -(n : ℤ) - 1 := by omega
  simp only [hlt, ite_false]
  have hto : ((-( -(n : ℤ) - 1)).toNat) = n + 1 := by omega
  rw [hto, show k + (n + 1) - 1 = n + k by omega]

lemma zChoose_eq_zero_of_nat_lt {n k : ℕ} (h : n < k) : zChoose (n : ℤ) k = 0 := by
  rw [zChoose_natCast, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

/-- Universal Pascal identity for `zChoose` over all `n : ℤ` and `k : ℕ`. -/
theorem zChoose_pascal (n : ℤ) (k : ℕ) :
    zChoose (n + 1) (k + 1) = zChoose n (k + 1) + zChoose n k := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      zChoose_natCast, zChoose_natCast, zChoose_natCast, Nat.choose_succ_succ]
    push_cast; ring
  | negSucc m =>
    cases m with
    | zero =>
      -- `n = -1`, `n + 1 = 0`
      have h0 : Int.negSucc 0 + 1 = (0 : ℕ) := by omega
      have hn : Int.negSucc 0 = -(0 : ℕ) - 1 := by omega
      rw [h0, zChoose_natCast, Nat.choose_zero_succ, Nat.cast_zero, hn,
        zChoose_neg_succ, zChoose_neg_succ]
      simp [pow_succ]
    | succ m' =>
      have h1 : Int.negSucc (m' + 1) + 1 = -(m' : ℤ) - 1 := by omega
      have h2 : Int.negSucc (m' + 1) = -((m' + 1 : ℕ) : ℤ) - 1 := by omega
      rw [h1, h2, zChoose_neg_succ, zChoose_neg_succ, zChoose_neg_succ]
      have hpas : Nat.choose (m' + 1 + (k + 1)) (k + 1) =
          Nat.choose (m' + (k + 1)) (k + 1) + Nat.choose (m' + 1 + k) k := by
        rw [show m' + 1 + (k + 1) = (m' + (k + 1)) + 1 by omega,
          show m' + 1 + k = m' + (k + 1) by omega]
        exact (Nat.choose_succ_succ (m' + (k + 1)) k).trans (add_comm _ _)
      rw [hpas]
      push_cast
      rw [pow_succ]
      ring

/-- Universal Vandermonde convolution for `zChoose` over all `M : ℤ` and `a k : ℕ`. -/
theorem zChoose_vandermonde (M : ℤ) (a : ℕ) :
    ∀ k : ℕ, zChoose (M + (a : ℤ)) k =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose a r : ℤ) * zChoose M (k - r) := by
  induction a with
  | zero =>
    intro k
    rw [Nat.cast_zero, add_zero, Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0
      cases r with
      | zero => exact absurd rfl hr0
      | succ r' => simp [Nat.choose_zero_succ]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
  | succ a ih =>
    intro k
    cases k with
    | zero => simp
    | succ k' =>
      rw [show M + ((a + 1 : ℕ) : ℤ) = (M + (a : ℤ)) + 1 by push_cast; ring,
        zChoose_pascal, ih (k' + 1), ih k']
      rw [Finset.sum_range_succ' _ (k' + 1)]
      have hshift :
          (∑ r ∈ Finset.range (k' + 1), (Nat.choose a (r + 1) : ℤ) * zChoose M (k' - r)) +
          (∑ r ∈ Finset.range (k' + 1), (Nat.choose a r : ℤ) * zChoose M (k' - r)) =
          ∑ r ∈ Finset.range (k' + 1),
            (Nat.choose (a + 1) (r + 1) : ℤ) * zChoose M (k' - r) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Nat.choose_succ_succ]
        push_cast
        ring
      have hfinal :
          ∑ r ∈ Finset.range (k' + 2), (Nat.choose (a + 1) r : ℤ) * zChoose M (k' + 1 - r) =
            (∑ r ∈ Finset.range (k' + 1),
              (Nat.choose (a + 1) (r + 1) : ℤ) * zChoose M (k' - r)) +
            (Nat.choose (a + 1) 0 : ℤ) * zChoose M (k' + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.add_sub_add_right]
      rw [hfinal]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.add_sub_add_right] at hshift ⊢
      linarith

/-- Universal polynomial identity `k! * zChoose n k = ∏_{t=0}^{k-1} (n - t)` for all `n : ℤ`. -/
theorem zChoose_mul_factorial (n : ℤ) (k : ℕ) :
    (k.factorial : ℤ) * zChoose n k = ∏ t ∈ Finset.range k, (n - (t : ℤ)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hprod_split :
        ∏ t ∈ Finset.range (k + 1), (n - (t : ℤ)) =
          n * ∏ t ∈ Finset.range k, ((n - 1) - (t : ℤ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl (fun t _ => by ring)
    rw [hprod_split, ← ih (n - 1)]
    have hstep : ((k + 1 : ℕ) : ℤ) * zChoose n (k + 1) = n * zChoose (n - 1) k := by
      cases n with
      | ofNat m =>
        rw [Int.ofNat_eq_natCast]
        cases m with
        | zero =>
          simp only [Nat.cast_zero, zero_mul]
          rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, zChoose_natCast,
            Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
        | succ m' =>
          rw [show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by push_cast; ring,
            zChoose_natCast, zChoose_natCast]
          have h := Nat.add_one_mul_choose_eq m' k
          have h' : ((k + 1 : ℕ) : ℤ) * (Nat.choose (m' + 1) (k + 1) : ℤ) =
              ((m' + 1 : ℕ) : ℤ) * (Nat.choose m' k : ℤ) := by
            have hnat : (k + 1) * Nat.choose (m' + 1) (k + 1) = (m' + 1) * Nat.choose m' k := by
              rw [mul_comm]; exact h.symm
            exact_mod_cast hnat
          exact h'
      | negSucc m =>
        have h1 : Int.negSucc m = -(m : ℤ) - 1 := by omega
        have h2 : Int.negSucc m - 1 = -((m + 1 : ℕ) : ℤ) - 1 := by omega
        rw [h2, h1, zChoose_neg_succ, zChoose_neg_succ]
        have hident : (k + 1) * Nat.choose (m + (k + 1)) (k + 1) =
            (m + 1) * Nat.choose (m + 1 + k) k := by
          have h2 := Nat.choose_succ_right_eq (m + 1 + k) k
          have hsub : m + 1 + k - k = m + 1 := by omega
          have hadd : m + (k + 1) = m + 1 + k := by omega
          rw [hsub] at h2
          rw [hadd]
          linarith
        have hcast : ((k + 1 : ℕ) : ℤ) * (Nat.choose (m + (k + 1)) (k + 1) : ℤ) =
            ((m + 1 : ℕ) : ℤ) * (Nat.choose (m + 1 + k) k : ℤ) := by exact_mod_cast hident
        push_cast at hcast ⊢
        rw [pow_succ]
        linear_combination ((-1 : ℤ) ^ k * (-1)) * hcast
    rw [Nat.factorial_succ]
    push_cast
    calc
      ((k + 1 : ℤ) * (k.factorial : ℤ)) * zChoose n (k + 1)
          = (k.factorial : ℤ) * (((k + 1 : ℕ) : ℤ) * zChoose n (k + 1)) := by push_cast; ring
      _ = (k.factorial : ℤ) * (n * zChoose (n - 1) k) := by rw [hstep]
      _ = n * ((k.factorial : ℤ) * zChoose (n - 1) k) := by ring

/-- Exact residue coefficient `C_i` of the rational function `R(z)` (§2, eq. (88)). -/
def residueCoeff (b i : ℕ) : ℤ :=
  let a := b / 7
  let g := b - 6 * a - 1
  (-1 : ℤ) ^ (i + a) * (Nat.choose b i : ℤ) * (Nat.choose (i + a) a : ℤ) *
    zChoose ((b : ℤ) - 3 * (a : ℤ) - 1 - (i : ℤ)) g

/-- Middle-pole cancellation (§2, line 91): `C_i = 0` for all `3a + 1 ≤ i ≤ b - 3a - 1`. -/
theorem residueCoeff_middle_zero {b i : ℕ}
    (hlo : 3 * (b / 7) + 1 ≤ i) (hhi : i ≤ b - 3 * (b / 7) - 1) :
    residueCoeff b i = 0 := by
  unfold residueCoeff
  dsimp only
  set a := b / 7
  set g := b - 6 * a - 1
  have hnonneg : ((b : ℤ) - 3 * (a : ℤ) - 1 - (i : ℤ)) = ((b - 3 * a - 1 - i : ℕ) : ℤ) := by
    omega
  rw [hnonneg, zChoose_eq_zero_of_nat_lt (by omega : b - 3 * a - 1 - i < g), mul_zero]

/-- Exact Vandermonde harmonic clearing identity (§2, eqs. (104–105)):
    for ALL `j ≤ b`, `C(b, j) * (H_b - H_{b-j}) = ∑_{l=1}^j ((-1)^{l-1} / l) * C(b, j - l)`. -/
theorem vandermonde_harmonic_clearing :
    ∀ b j : ℕ, j ≤ b →
      (Nat.choose b j : ℚ) * (harmonicRat b - harmonicRat (b - j)) =
        ∑ l ∈ Finset.Icc 1 j,
          ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (j - l) : ℚ) := by
  intro b
  induction b with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ b ih =>
    intro j hj
    cases j with
    | zero => simp
    | succ j' =>
      by_cases hjb : j' + 1 ≤ b
      · -- Interior step `j = j' + 1 ≤ b`: both sides satisfy Pascal `F(b+1, j) = F(b, j) + F(b, j-1)`
        have ih1 := ih (j' + 1) hjb
        have ih2 := ih j' (by omega)
        have hLHS :
            (Nat.choose (b + 1) (j' + 1) : ℚ) * (harmonicRat (b + 1) - harmonicRat (b - j')) =
              (Nat.choose b (j' + 1) : ℚ) * (harmonicRat b - harmonicRat (b - (j' + 1))) +
              (Nat.choose b j' : ℚ) * (harmonicRat b - harmonicRat (b - j')) := by
          have hb_sub : b - j' = (b - (j' + 1)) + 1 := by omega
          have hH_sub : harmonicRat (b - j') =
              harmonicRat (b - (j' + 1)) + (1 : ℚ) / (((b - (j' + 1) : ℕ) : ℚ) + 1) := by
            rw [hb_sub, harmonicRat_succ]
          have hbin_eq :
              (Nat.choose (b + 1) (j' + 1) : ℚ) / ((b : ℚ) + 1) =
                (Nat.choose b (j' + 1) : ℚ) / (((b - (j' + 1) : ℕ) : ℚ) + 1) := by
            have hnat : Nat.choose (b + 1) (j' + 1) * (b - (j' + 1) + 1) =
                Nat.choose b (j' + 1) * (b + 1) := by
              have h1 := Nat.choose_mul_factorial_mul_factorial (show j' + 1 ≤ b + 1 by omega)
              have h2 := Nat.choose_mul_factorial_mul_factorial hjb
              have hsub1 : b + 1 - (j' + 1) = b - (j' + 1) + 1 := by omega
              rw [hsub1, Nat.factorial_succ (b - (j' + 1)), Nat.factorial_succ b] at h1
              have hfac_pos : 0 < (j' + 1).factorial * (b - (j' + 1)).factorial :=
                Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
              have hmul :
                  (Nat.choose (b + 1) (j' + 1) * (b - (j' + 1) + 1)) *
                    ((j' + 1).factorial * (b - (j' + 1)).factorial) =
                  (Nat.choose b (j' + 1) * (b + 1)) *
                    ((j' + 1).factorial * (b - (j' + 1)).factorial) := by
                calc
                  (Nat.choose (b + 1) (j' + 1) * (b - (j' + 1) + 1)) *
                      ((j' + 1).factorial * (b - (j' + 1)).factorial)
                      = Nat.choose (b + 1) (j' + 1) * (j' + 1).factorial *
                          ((b - (j' + 1) + 1) * (b - (j' + 1)).factorial) := by ring
                  _ = (b + 1) * b.factorial := h1
                  _ = (b + 1) * (Nat.choose b (j' + 1) * (j' + 1).factorial *
                          (b - (j' + 1)).factorial) := by rw [← h2]
                  _ = (Nat.choose b (j' + 1) * (b + 1)) *
                          ((j' + 1).factorial * (b - (j' + 1)).factorial) := by ring
              exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
            have hq : (Nat.choose (b + 1) (j' + 1) : ℚ) * (((b - (j' + 1) : ℕ) : ℚ) + 1) =
                (Nat.choose b (j' + 1) : ℚ) * ((b : ℚ) + 1) := by exact_mod_cast hnat
            have hne1 : ((b : ℚ) + 1) ≠ 0 := by positivity
            have hne2 : (((b - (j' + 1) : ℕ) : ℚ) + 1) ≠ 0 := by positivity
            rw [div_eq_div_iff hne1 hne2]
            exact hq
          rw [harmonicRat_succ b, hH_sub, Nat.choose_succ_succ]
          push_cast
          have heq1 : (Nat.choose (b + 1) (j' + 1) : ℚ) =
              (Nat.choose b j' : ℚ) + (Nat.choose b (j' + 1) : ℚ) := by
            rw [Nat.choose_succ_succ]; push_cast; rfl
          rw [heq1] at hbin_eq
          have hne1 : ((b : ℚ) + 1) ≠ 0 := by positivity
          have hne2 : (((b - (j' + 1) : ℕ) : ℚ) + 1) ≠ 0 := by positivity
          have h1 : ((Nat.choose b j' : ℚ) + (Nat.choose b (j' + 1) : ℚ)) *
              ((1 : ℚ) / ((b : ℚ) + 1)) =
              (Nat.choose b (j' + 1) : ℚ) * ((1 : ℚ) / (((b - (j' + 1) : ℕ) : ℚ) + 1)) := by
            simpa [mul_one_div, div_eq_mul_inv] using hbin_eq
          linarith
        have hRHS :
            ∑ l ∈ Finset.Icc 1 (j' + 1),
              ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose (b + 1) (j' + 1 - l) : ℚ) =
            (∑ l ∈ Finset.Icc 1 (j' + 1),
              ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (j' + 1 - l) : ℚ)) +
            (∑ l ∈ Finset.Icc 1 j',
              ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (j' - l) : ℚ)) := by
          have hsplit : Finset.Icc 1 (j' + 1) = insert (j' + 1) (Finset.Icc 1 j') := by
            ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
          have hrest :
              ∑ l ∈ Finset.Icc 1 j',
                ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose (b + 1) (j' + 1 - l) : ℚ) =
              (∑ l ∈ Finset.Icc 1 j',
                ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (j' + 1 - l) : ℚ)) +
              (∑ l ∈ Finset.Icc 1 j',
                ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (j' - l) : ℚ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun l hl => ?_)
            rw [Finset.mem_Icc] at hl
            have hsub : j' + 1 - l = (j' - l) + 1 := by omega
            rw [hsub, Nat.choose_succ_succ]
            push_cast; ring
          linarith
        have hsub0 : b + 1 - (j' + 1) = b - j' := by omega
        rw [hsub0, hLHS, ih1, ih2, hRHS]
      · -- Boundary case `j' + 1 = b + 1`: `H_{b+1} = ∑_{l=1}^{b+1} ((-1)^{l-1} / l) * C(b+1, l)`
        have hjb_eq : j' = b := by omega
        subst j'
        have ihb := ih b le_rfl
        simp only [Nat.sub_self, harmonicRat_zero, sub_zero, Nat.choose_self, Nat.cast_one,
          one_mul] at ihb ⊢
        rw [harmonicRat_succ, ihb]
        have hsymm : ∀ n : ℕ,
            ∑ l ∈ Finset.Icc 1 n, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose n (n - l) : ℚ) =
            ∑ l ∈ Finset.Icc 1 n, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose n l : ℚ) := by
          intro n
          refine Finset.sum_congr rfl (fun l hl => ?_)
          rw [Finset.mem_Icc] at hl
          rw [Nat.choose_symm hl.2]
        rw [hsymm b, hsymm (b + 1)]
        have hdiff :
            (∑ l ∈ Finset.Icc 1 (b + 1), ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose (b + 1) l : ℚ)) -
            (∑ l ∈ Finset.Icc 1 b, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b l : ℚ)) =
            (1 : ℚ) / ((b : ℚ) + 1) := by
          have hsplit : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
            ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hcomb :
              (∑ l ∈ Finset.Icc 1 b, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose (b + 1) l : ℚ)) -
              (∑ l ∈ Finset.Icc 1 b, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b l : ℚ)) =
              ∑ l ∈ Finset.Icc 1 b, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (l - 1) : ℚ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun l hl => ?_)
            rw [Finset.mem_Icc] at hl
            have hpas : Nat.choose (b + 1) l = Nat.choose b (l - 1) + Nat.choose b l := by
              cases l with
              | zero => omega
              | succ l' => exact Nat.choose_succ_succ b l'
            rw [hpas]
            push_cast; ring
          have hput :
              ((-1 : ℚ) ^ (b + 1 - 1) / ((b + 1 : ℕ) : ℚ)) * (Nat.choose (b + 1) (b + 1) : ℚ) +
              ∑ l ∈ Finset.Icc 1 b, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (l - 1) : ℚ) =
              ∑ l ∈ Finset.Icc 1 (b + 1),
                ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (l - 1) : ℚ) := by
            rw [hsplit, Finset.sum_insert (by simp)]
            simp
          have habs :
              ∑ l ∈ Finset.Icc 1 (b + 1),
                ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (l - 1) : ℚ) =
              ((1 : ℚ) / ((b : ℚ) + 1)) *
                ∑ l ∈ Finset.Icc 1 (b + 1), (-1 : ℚ) ^ (l - 1) * (Nat.choose (b + 1) l : ℚ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l hl => ?_)
            rw [Finset.mem_Icc] at hl
            have hnat : l * Nat.choose (b + 1) l = (b + 1) * Nat.choose b (l - 1) := by
              have hl_eq : l = (l - 1) + 1 := by omega
              conv_lhs => rw [hl_eq]
              have h := Nat.add_one_mul_choose_eq b (l - 1)
              linarith
            have hq : (l : ℚ) * (Nat.choose (b + 1) l : ℚ) =
                ((b : ℚ) + 1) * (Nat.choose b (l - 1) : ℚ) := by exact_mod_cast hnat
            have hl_ne : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hb1_ne : ((b : ℚ) + 1) ≠ 0 := by positivity
            have hdiv : (Nat.choose b (l - 1) : ℚ) / (l : ℚ) =
                (Nat.choose (b + 1) l : ℚ) / ((b : ℚ) + 1) := by
              rw [div_eq_div_iff hl_ne hb1_ne]
              linarith
            calc
              ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (l - 1) : ℚ)
                  = (-1 : ℚ) ^ (l - 1) * ((Nat.choose b (l - 1) : ℚ) / (l : ℚ)) := by ring
              _ = (-1 : ℚ) ^ (l - 1) * ((Nat.choose (b + 1) l : ℚ) / ((b : ℚ) + 1)) := by rw [hdiv]
              _ = ((1 : ℚ) / ((b : ℚ) + 1)) * ((-1 : ℚ) ^ (l - 1) * (Nat.choose (b + 1) l : ℚ)) := by ring
          have halt : ∑ l ∈ Finset.Icc 1 (b + 1), (-1 : ℚ) ^ (l - 1) * (Nat.choose (b + 1) l : ℚ) = 1 := by
            have hbin := add_pow (-1 : ℚ) (1 : ℚ) (b + 1)
            rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero b)] at hbin
            have hsplit0 : Finset.range (b + 2) = insert 0 (Finset.Icc 1 (b + 1)) := by
              ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hsplit0, Finset.sum_insert (by simp)] at hbin
            simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hbin
            have hneg :
                ∑ l ∈ Finset.Icc 1 (b + 1), (-1 : ℚ) ^ l * (Nat.choose (b + 1) l : ℚ) =
                -(∑ l ∈ Finset.Icc 1 (b + 1), (-1 : ℚ) ^ (l - 1) * (Nat.choose (b + 1) l : ℚ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun l hl => ?_)
              rw [Finset.mem_Icc] at hl
              have hpow : (-1 : ℚ) ^ l = -((-1 : ℚ) ^ (l - 1)) := by
                cases l with
                | zero => omega
                | succ l' => rw [Nat.add_sub_cancel, pow_succ]; ring
              rw [hpow]
              ring
            have hbin' : (1 : ℚ) + ∑ l ∈ Finset.Icc 1 (b + 1),
                (-1 : ℚ) ^ l * (Nat.choose (b + 1) l : ℚ) = 0 := by
              simpa [one_pow, mul_one] using hbin.symm
            linarith
          rw [habs, halt, mul_one] at hput
          linarith
        linarith


/-! ## Section 3.1: Universal Five-Zone Affine Inequalities (All `p > 10^6`, `0 ≤ r ≤ 6`) -/

/-- Row I₁ universal remainder inequalities (§3.1 Table, `1/5 + 10⁻⁴ ≤ u/p ≤ 2/7 - 10⁻⁴`). -/
theorem section3_zone_I1 {p u r : ℕ} (hp : 10 ^ 6 < p) (hr : r ≤ 6)
    (hlo : 2001 * p ≤ 10000 * u) (hhi : 70000 * u ≤ 19993 * p) :
    let e := u + r - 1
    let v := 7 * u + r - p
    let w := 3 * u
    1 ≤ u + r ∧ e < p ∧ p < 7 * u + r ∧ 7 * u + r < 2 * p ∧
    v < p ∧ w < p ∧ u + e < v ∧ p - 1 ≤ w + e + u ∧ p ≤ 5 * u + r := by
  dsimp only
  omega

/-- Row I₂ universal remainder inequalities (§3.1 Table, `2/5 + 10⁻⁴ ≤ u/p ≤ 3/7 - 10⁻⁴`). -/
theorem section3_zone_I2 {p u r : ℕ} (hp : 10 ^ 6 < p) (hr : r ≤ 6)
    (hlo : 4001 * p ≤ 10000 * u) (hhi : 70000 * u ≤ 29993 * p) :
    let e := u + r - 1
    let v := 7 * u + r - 2 * p
    let w := 3 * u - p
    1 ≤ u + r ∧ e < p ∧ 2 * p ≤ 7 * u + r ∧ 7 * u + r < 3 * p ∧
    p ≤ 3 * u ∧ 3 * u < 2 * p ∧ v < p ∧ w < p ∧ u + e < v ∧ p - 1 ≤ w + e + u := by
  dsimp only
  omega

/-- Row II & Row III universal remainder inequalities (§3.1 Table). -/
theorem section3_zone_II_III {p u r : ℕ} (hp : 10 ^ 6 < p) (hr : r ≤ 6)
    (hlo : 70000 * u ≥ 40007 * p) (hhi : 30000 * u ≤ 19997 * p) :
    let e := u + r - 1
    let v := 7 * u + r - 4 * p
    let w := 3 * u - p
    let z := 4 * u + r - 1 - 2 * p
    1 ≤ u + r ∧ e < p ∧ 4 * p ≤ 7 * u + r ∧ 7 * u + r < 5 * p ∧
    p ≤ 3 * u ∧ 3 * u < 2 * p ∧ 2 * p ≤ 4 * u + r - 1 ∧ 4 * u + r - 1 < 3 * p ∧
    v < z ∧ z < e ∧ v < w ∧
    (6001 * p ≤ 10000 * u →
      p - 1 - u ≤ z ∧ z - v = e - 1 - z ∧ z - v = 2 * p - 3 * u - 1 ∧
      2 * (z - v) < p - 1 - u) := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, fun hIII => ?_⟩
  omega

/-- Row IV universal remainder inequalities (§3.1 Table, `4/5 + 10⁻⁴ ≤ u/p ≤ 1 - 10⁻⁴`). -/
theorem section3_zone_IV {p u r : ℕ} (hp : 10 ^ 6 < p) (hr : r ≤ 6)
    (hlo : 8001 * p ≤ 10000 * u) (hhi : 10000 * u ≤ 9999 * p) :
    let e := u + r - 1
    let w := 3 * u - 2 * p
    let z := 4 * u + r - 1 - 3 * p
    1 ≤ u + r ∧ e < p ∧ 2 * p ≤ 3 * u ∧ 3 * u < 3 * p ∧ w < p ∧
    3 * p ≤ 4 * u + r - 1 ∧ 4 * u + r - 1 < 4 * p ∧
    p - 1 - u ≤ z ∧ z < e := by
  dsimp only
  omega


/-! ## Section 4 & 5: Generalized Lucas (7), First-Order Lift mod `p²` (9) & Block Sums -/

/-- Helper: descending factorial `(p - 1 - s + e)` choose `e` equals `(-1)^e * C(s, e) (mod p)`. -/
private lemma choose_p_sub_one_sub_add_modP {p s e : ℕ} [hp : Fact p.Prime]
    (hs : s < p) (he : e < p) (_hes : e ≤ s) :
    ((Nat.choose (p - 1 - s + e) e : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ e * (Nat.choose s e : ZMod p) := by
  have he_fac_ne : (e.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := (Nat.Prime.dvd_factorial hp.out).mp hdvd
    omega
  apply mul_right_cancel₀ he_fac_ne
  have h1 : (Nat.choose (p - 1 - s + e) e : ZMod p) * (e.factorial : ZMod p) =
      ∏ t ∈ Finset.range e, (((p - 1 - s + e : ℕ) : ZMod p) - (t : ZMod p)) := by
    have hz := zChoose_mul_factorial (p - 1 - s + e : ℕ) e
    rw [zChoose_natCast] at hz
    have hcast := congrArg (Int.cast (R := ZMod p)) hz
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_sub] at hcast
    rw [mul_comm]
    exact hcast
  have h2 : (Nat.choose s e : ZMod p) * (e.factorial : ZMod p) =
      ∏ t ∈ Finset.range e, ((s : ZMod p) - (t : ZMod p)) := by
    have hz := zChoose_mul_factorial (s : ℕ) e
    rw [zChoose_natCast] at hz
    have hcast := congrArg (Int.cast (R := ZMod p)) hz
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_sub] at hcast
    rw [mul_comm]
    exact hcast
  rw [h1, mul_assoc, h2]
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hbase : ((p - 1 - s + e : ℕ) : ZMod p) = -(s : ZMod p) + (e : ZMod p) - 1 := by
    set m := p - 1 - s + e
    have hnat : m + s + 1 = p + e := by omega
    have hc := congrArg (Nat.cast (R := ZMod p)) hnat
    simp only [Nat.cast_add, Nat.cast_one] at hc
    rw [hp0, zero_add] at hc
    linear_combination hc
  rw [hbase]
  have hrev :
      ∏ t ∈ Finset.range e, (-(s : ZMod p) + (e : ZMod p) - 1 - (t : ZMod p)) =
        ∏ t ∈ Finset.range e, -((s : ZMod p) - (t : ZMod p)) := by
    refine Finset.prod_bij (fun t _ => e - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_range] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_range] at ht1 ht2; omega
    · intro u hu; rw [Finset.mem_range] at hu
      exact ⟨e - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      rw [Finset.mem_range] at ht
      have ht_cast : ((e - 1 - t : ℕ) : ZMod p) = (e : ZMod p) - 1 - (t : ZMod p) := by
        set r := e - 1 - t
        have hnat : r + 1 + t = e := by omega
        have hc := congrArg (Nat.cast (R := ZMod p)) hnat
        simp only [Nat.cast_add, Nat.cast_one] at hc
        linear_combination hc
      rw [ht_cast]
      ring
  rw [hrev]
  trans (∏ t ∈ Finset.range e, (-1 : ZMod p) * ((s : ZMod p) - (t : ZMod p)))
  · refine Finset.prod_congr rfl (fun t _ => by ring)
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- Generalized Lucas theorem for ALL `M : ℤ` (§4, eq. (7)):
    for every prime `p`, `M : ℤ`, `l : ℕ`, `0 ≤ s, e < p`,
    `zChoose (M * p + s) (l * p + e) ≡ zChoose M l * choose s e (mod p)`. -/
theorem zChoose_lucas_modP {p : ℕ} [hp : Fact p.Prime] (M : ℤ) (l s e : ℕ)
    (hs : s < p) (he : e < p) :
    (zChoose (M * (p : ℤ) + (s : ℤ)) (l * p + e) : ZMod p) =
      (zChoose M l : ZMod p) * (Nat.choose s e : ZMod p) := by
  have hp_pos : 0 < p := hp.out.pos
  cases M with
  | ofNat K =>
    rw [Int.ofNat_eq_natCast]
    have harg : (K : ℤ) * (p : ℤ) + (s : ℤ) = ((K * p + s : ℕ) : ℤ) := by push_cast; ring
    rw [harg, zChoose_natCast, zChoose_natCast]
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := K * p + s) (k := l * p + e)
    have hmod1 : (K * p + s) % p = s := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have hdiv1 : (K * p + s) / p = K := by
      rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hs, add_zero]
    have hmod2 : (l * p + e) % p = e := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
    have hdiv2 : (l * p + e) / p = l := by
      rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt he, add_zero]
    rw [hmod1, hdiv1, hmod2, hdiv2] at hluc
    have hcast : ((Nat.choose (K * p + s) (l * p + e) : ℤ) : ZMod p) =
        (((Nat.choose s e * Nat.choose K l : ℕ) : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff _ _ p).mpr hluc
    push_cast at hcast ⊢
    rw [hcast, mul_comm]
  | negSucc K =>
    have hM : Int.negSucc K = -(K : ℤ) - 1 := by omega
    have harg : (Int.negSucc K) * (p : ℤ) + (s : ℤ) =
        -((K * p + (p - 1 - s) : ℕ) : ℤ) - 1 := by
      rw [hM]
      have h1 : ((p - 1 - s : ℕ) : ℤ) = (p : ℤ) - 1 - (s : ℤ) := by omega
      push_cast
      rw [h1]
      ring
    rw [harg, hM, zChoose_neg_succ, zChoose_neg_succ]
    push_cast
    have hneg_pow : (-1 : ZMod p) ^ (l * p + e) = (-1 : ZMod p) ^ l * (-1 : ZMod p) ^ e := by
      rw [pow_add, mul_comm l p, pow_mul]
      have hp_pow : (-1 : ZMod p) ^ p = (-1 : ZMod p) := by
        rcases hp.out.eq_two_or_odd with rfl | hodd
        · have h2 : (-1 : ZMod 2) = 1 := rfl
          rw [h2, one_pow]
        · rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
      rw [hp_pow]
    rw [hneg_pow]
    by_cases hes : e ≤ s
    · -- No carry: `(p - 1 - s) + e < p`
      have htop : K * p + (p - 1 - s) + (l * p + e) = (K + l) * p + (p - 1 - s + e) := by ring
      rw [htop]
      have hlt : p - 1 - s + e < p := by omega
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div (p := p)
        (n := (K + l) * p + (p - 1 - s + e)) (k := l * p + e)
      have hmod1 : ((K + l) * p + (p - 1 - s + e)) % p = p - 1 - s + e := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hdiv1 : ((K + l) * p + (p - 1 - s + e)) / p = K + l := by
        rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hlt, add_zero]
      have hmod2 : (l * p + e) % p = e := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      have hdiv2 : (l * p + e) / p = l := by
        rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt he, add_zero]
      rw [hmod1, hdiv1, hmod2, hdiv2] at hluc
      have hcast : ((Nat.choose ((K + l) * p + (p - 1 - s + e)) (l * p + e) : ℕ) : ZMod p) =
          (Nat.choose (p - 1 - s + e) e : ZMod p) * (Nat.choose (K + l) l : ZMod p) := by
        have := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hluc
        simpa using this
      rw [hcast, choose_p_sub_one_sub_add_modP hs he hes]
      have hsq : (-1 : ZMod p) ^ e * (-1 : ZMod p) ^ e = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : ZMod p) ^ l * (-1 : ZMod p) ^ e *
            ((-1 : ZMod p) ^ e * (Nat.choose s e : ZMod p) * (Nat.choose (K + l) l : ZMod p))
            = (-1 : ZMod p) ^ l * ((-1 : ZMod p) ^ e * (-1 : ZMod p) ^ e) *
                (Nat.choose (K + l) l : ZMod p) * (Nat.choose s e : ZMod p) := by ring
        _ = (-1 : ZMod p) ^ l * (Nat.choose (K + l) l : ZMod p) * (Nat.choose s e : ZMod p) := by
              rw [hsq, mul_one]
    · -- Carry: `s < e`, so both sides are `0` mod `p`
      have htop : K * p + (p - 1 - s) + (l * p + e) = (K + l + 1) * p + (e - s - 1) := by
        have h1 : (K + l + 1) * p = K * p + l * p + p := by ring
        omega
      rw [htop]
      have hlt : e - s - 1 < p := by omega
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div (p := p)
        (n := (K + l + 1) * p + (e - s - 1)) (k := l * p + e)
      have hmod1 : ((K + l + 1) * p + (e - s - 1)) % p = e - s - 1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hmod2 : (l * p + e) % p = e := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      rw [hmod1, hmod2, Nat.choose_eq_zero_of_lt (by omega : e - s - 1 < e), Nat.cast_zero,
        zero_mul] at hluc
      have hzero : ((Nat.choose ((K + l + 1) * p + (e - s - 1)) (l * p + e) : ℕ) : ZMod p) = 0 := by
        have := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hluc
        simpa using this
      rw [hzero, mul_zero, Nat.choose_eq_zero_of_lt (by omega : s < e), Nat.cast_zero, mul_zero]

/-- Exact base evaluation for `(p + s).choose e / p` when `0 ≤ s < e < p` (§5, line 215). -/
private lemma choose_p_add_s_div_p {p s e : ℕ} [hp : Fact p.Prime] (hse : s < e) (hep : e < p) :
    p ∣ Nat.choose (p + s) e ∧
    (((Nat.choose (p + s) e / p : ℕ) : ZMod p) * (e.factorial : ZMod p) =
      (-1 : ZMod p) ^ (e - 1 - s) * (s.factorial : ZMod p) * ((e - 1 - s).factorial : ZMod p)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hprod_eq : (Nat.choose (p + s) e : ℤ) * (e.factorial : ℤ) =
      ∏ t ∈ Finset.range e, (((p + s : ℕ) : ℤ) - (t : ℤ)) := by
    have := zChoose_mul_factorial (p + s : ℕ) e
    rw [zChoose_natCast, mul_comm] at this
    exact this
  -- Factor out `t = s` (which equals `p`) from the product
  have hs_mem : s ∈ Finset.range e := Finset.mem_range.mpr hse
  have hsplit : ∏ t ∈ Finset.range e, (((p + s : ℕ) : ℤ) - (t : ℤ)) =
      (p : ℤ) * ∏ t ∈ (Finset.range e).erase s, (((p + s : ℕ) : ℤ) - (t : ℤ)) := by
    rw [← Finset.mul_prod_erase (Finset.range e) _ hs_mem]
    congr 1
    push_cast; ring
  have hdvd : p ∣ Nat.choose (p + s) e := by
    have hdvd_mul : p ∣ Nat.choose (p + s) e * e.factorial := by
      have hz : (p : ℤ) ∣ ((Nat.choose (p + s) e * e.factorial : ℕ) : ℤ) := by
        push_cast
        rw [hprod_eq, hsplit]
        exact dvd_mul_right _ _
      exact Int.ofNat_dvd.mp hz
    have hndvd_fac : ¬ p ∣ e.factorial := by
      rw [Nat.Prime.dvd_factorial hp.out]; omega
    exact (hp.out.dvd_mul.mp hdvd_mul).resolve_right hndvd_fac
  refine ⟨hdvd, ?_⟩
  have hdiv_z : ((Nat.choose (p + s) e / p : ℕ) : ℤ) * (e.factorial : ℤ) =
      ∏ t ∈ (Finset.range e).erase s, (((p + s : ℕ) : ℤ) - (t : ℤ)) := by
    have hmul : (p : ℤ) * (((Nat.choose (p + s) e / p : ℕ) : ℤ) * (e.factorial : ℤ)) =
        (p : ℤ) * ∏ t ∈ (Finset.range e).erase s, (((p + s : ℕ) : ℤ) - (t : ℤ)) := by
      rw [← hsplit, ← hprod_eq]
      have hcancel : p * (Nat.choose (p + s) e / p) = Nat.choose (p + s) e :=
        Nat.mul_div_cancel' hdvd
      have hcast : (p : ℤ) * ((Nat.choose (p + s) e / p : ℕ) : ℤ) = (Nat.choose (p + s) e : ℤ) := by
        exact_mod_cast hcancel
      calc
        (p : ℤ) * (((Nat.choose (p + s) e / p : ℕ) : ℤ) * (e.factorial : ℤ))
            = ((p : ℤ) * ((Nat.choose (p + s) e / p : ℕ) : ℤ)) * (e.factorial : ℤ) := by ring
        _ = (Nat.choose (p + s) e : ℤ) * (e.factorial : ℤ) := by rw [hcast]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hmul
  have hcast := congrArg (Int.cast (R := ZMod p)) hdiv_z
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_sub] at hcast
  have hcast' : ((Nat.choose (p + s) e / p : ℕ) : ZMod p) * (e.factorial : ZMod p) =
      ∏ t ∈ (Finset.range e).erase s, ((p : ZMod p) + (s : ZMod p) - (t : ZMod p)) := by
    rw [hcast]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    rw [Nat.cast_add]
  rw [hcast']
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hfac_prod : ∀ m : ℕ, m.factorial = ∏ r ∈ Finset.Icc 1 m, r := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), Nat.factorial_succ, ih]
  -- Partition `(range e).erase s` into `range s` and `Ico (s + 1) e`
  have hdisj : Disjoint (Finset.range s) (Finset.Ico (s + 1) e) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_range] at ht1
    rw [Finset.mem_Ico] at ht2
    omega
  have hunion : (Finset.range e).erase s = Finset.range s ∪ Finset.Ico (s + 1) e := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hunion, Finset.prod_union hdisj]
  have hleft :
      ∏ t ∈ Finset.range s, ((p : ZMod p) + (s : ZMod p) - (t : ZMod p)) = (s.factorial : ZMod p) := by
    have hfac : (s.factorial : ZMod p) = ∏ r ∈ Finset.Icc 1 s, (r : ZMod p) := by
      rw [hfac_prod s, Nat.cast_prod]
    rw [hfac]
    refine Finset.prod_bij (fun t _ => s - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_range] at ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_range] at ht1 ht2; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨s - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      rw [Finset.mem_range] at ht
      rw [hp0, zero_add, Nat.cast_sub (le_of_lt ht)]
  have hright :
      ∏ t ∈ Finset.Ico (s + 1) e, ((p : ZMod p) + (s : ZMod p) - (t : ZMod p)) =
        (-1 : ZMod p) ^ (e - 1 - s) * ((e - 1 - s).factorial : ZMod p) := by
    have hfac : ((e - 1 - s).factorial : ZMod p) =
        ∏ r ∈ Finset.Icc 1 (e - 1 - s), (r : ZMod p) := by
      rw [hfac_prod (e - 1 - s), Nat.cast_prod]
    rw [hfac]
    have hbij :
        ∏ t ∈ Finset.Ico (s + 1) e, ((p : ZMod p) + (s : ZMod p) - (t : ZMod p)) =
          ∏ r ∈ Finset.Icc 1 (e - 1 - s), ((-1 : ZMod p) * (r : ZMod p)) := by
      refine Finset.prod_bij (fun t _ => t - s) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_Ico] at ht1 ht2; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Ico] at ht
        rw [hp0, zero_add, Nat.cast_sub (by omega : s ≤ t)]
        ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Finset.Icc 1 (e - 1 - s)).card = e - 1 - s := by simp
    rw [hcard]
  rw [hleft, hright]
  ring

/-- **First-order Lucas lift modulo `p²` for ALL `M : ℤ`** (§5, eq. (9)):
    for every prime `p`, every `M : ℤ`, every `j : ℕ`, and `0 ≤ s < e < p`,
    1. `p ∣ zChoose (M * p + s) (j * p + e)`, and
    2. `(zChoose (M * p + s) (j * p + e) / p) * e! ≡
        M * zChoose (M - 1) j * (-1)^(e - 1 - s) * s! * (e - 1 - s)! (mod p)`. -/
theorem first_order_lucas_lift {p : ℕ} [hp : Fact p.Prime] {s e : ℕ}
    (hse : s < e) (hep : e < p) :
    ∀ (j : ℕ) (M : ℤ),
      (p : ℤ) ∣ zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) ∧
      ((zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) * (e.factorial : ZMod p) =
        (M : ZMod p) * (zChoose (M - 1) j : ZMod p) *
          (-1 : ZMod p) ^ (e - 1 - s) * (s.factorial : ZMod p) * ((e - 1 - s).factorial : ZMod p) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_ne_z : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨hbase_dvd, hbase_mod⟩ := choose_p_add_s_div_p (p := p) hse hep
  -- First prove the universal divisibility `p ∣ zChoose (M*p + s) (j*p + e)` directly from Lucas (7)
  have hdvd_all : ∀ (j : ℕ) (M : ℤ), (p : ℤ) ∣ zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) := by
    intro j M
    have h0 : (zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) : ZMod p) = 0 := by
      rw [zChoose_lucas_modP M j s e (lt_trans hse hep) hep,
        Nat.choose_eq_zero_of_lt hse, Nat.cast_zero, mul_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
  -- Key Vandermonde recurrence step for `L_j(M) := zChoose (M*p + s) (j*p + e) / p` mod `p`
  set Cval : ZMod p := ((Nat.choose (p + s) e / p : ℕ) : ZMod p)
  have hCsum :
      (∑ r ∈ Finset.Icc 1 e, ((Nat.choose p r / p : ℕ) : ZMod p) * (Nat.choose s (e - r) : ZMod p)) =
        Cval := by
    have hv := zChoose_vandermonde (s : ℤ) p e
    rw [show (s : ℤ) + (p : ℤ) = ((p + s : ℕ) : ℤ) by push_cast; ring, zChoose_natCast] at hv
    have hsplit : Finset.range (e + 1) = insert 0 (Finset.Icc 1 e) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hv
    simp only [Nat.sub_zero, zChoose_natCast, Nat.choose_eq_zero_of_lt hse, Nat.cast_zero,
      mul_zero, zero_add] at hv
    have hdiv_eq : ((Nat.choose (p + s) e / p : ℕ) : ℤ) =
        ∑ r ∈ Finset.Icc 1 e, ((Nat.choose p r / p : ℕ) : ℤ) * (Nat.choose s (e - r) : ℤ) := by
      apply mul_left_cancel₀ hp_ne_z
      have h1 : (p : ℤ) * ((Nat.choose (p + s) e / p : ℕ) : ℤ) = (Nat.choose (p + s) e : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hbase_dvd
      rw [h1, hv, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [Finset.mem_Icc] at hr
      have hpr : p ∣ Nat.choose p r := Nat.Prime.dvd_choose_self hp.out (by omega) (by omega)
      have h2 : (p : ℤ) * ((Nat.choose p r / p : ℕ) : ℤ) = (Nat.choose p r : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hpr
      rw [← mul_assoc, h2]
    have hcast := congrArg (Int.cast (R := ZMod p)) hdiv_eq
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at hcast
    exact hcast.symm
  -- Prove the step identity `L_j(M + 1) - L_j(M) - (if j = 0 then 0 else L_{j-1}(M)) = zChoose M j * Cval`
  have hstep : ∀ (j : ℕ) (M : ℤ),
      ((zChoose ((M + 1) * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) =
        ((zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) +
        (if j = 0 then 0
          else ((zChoose (M * (p : ℤ) + (s : ℤ)) ((j - 1) * p + e) / (p : ℤ) : ℤ) : ZMod p)) +
        (zChoose M j : ZMod p) * Cval := by
    intro j M
    have hv := zChoose_vandermonde (M * (p : ℤ) + (s : ℤ)) p (j * p + e)
    rw [show M * (p : ℤ) + (s : ℤ) + (p : ℤ) = (M + 1) * (p : ℤ) + (s : ℤ) by ring] at hv
    have hdiv_vand :
        ((zChoose ((M + 1) * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) =
          ((zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) +
          (if j = 0 then 0
            else ((zChoose (M * (p : ℤ) + (s : ℤ)) ((j - 1) * p + e) / (p : ℤ) : ℤ) : ZMod p)) +
          ∑ r ∈ Finset.Icc 1 (min (p - 1) (j * p + e)),
            ((Nat.choose p r / p : ℕ) : ZMod p) *
              (zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e - r) : ZMod p) := by
      have hsum_z :
          zChoose ((M + 1) * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) =
            zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) +
            (if j = 0 then 0 else zChoose (M * (p : ℤ) + (s : ℤ)) ((j - 1) * p + e) / (p : ℤ)) +
            ∑ r ∈ Finset.Icc 1 (min (p - 1) (j * p + e)),
              ((Nat.choose p r / p : ℕ) : ℤ) * zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e - r) := by
        apply mul_left_cancel₀ hp_ne_z
        rw [Int.mul_ediv_cancel' (hdvd_all j (M + 1)), hv, mul_add, mul_add,
          Int.mul_ediv_cancel' (hdvd_all j M), Finset.mul_sum]
        have hmid_mul :
            (∑ r ∈ Finset.Icc 1 (min (p - 1) (j * p + e)),
              (p : ℤ) * (((Nat.choose p r / p : ℕ) : ℤ) *
                zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e - r))) =
            ∑ r ∈ Finset.Icc 1 (min (p - 1) (j * p + e)),
              (Nat.choose p r : ℤ) * zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e - r) := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          rw [Finset.mem_Icc] at hr
          have hpr : p ∣ Nat.choose p r := Nat.Prime.dvd_choose_self hp.out (by omega) (by omega)
          have h2 : (p : ℤ) * ((Nat.choose p r / p : ℕ) : ℤ) = (Nat.choose p r : ℤ) := by
            exact_mod_cast Nat.mul_div_cancel' hpr
          rw [← mul_assoc, h2]
        rw [hmid_mul]
        cases j with
        | zero =>
          simp only [zero_mul, zero_add, ite_true, mul_zero, add_zero]
          have hmin : min (p - 1) e = e := Nat.min_eq_right (by omega)
          rw [hmin]
          have hsp : Finset.range (e + 1) = insert 0 (Finset.Icc 1 e) := by
            ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          simp
        | succ j' =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [Int.mul_ediv_cancel' (hdvd_all j' M)]
          have hp_le : p - 1 ≤ (j' + 1) * p + e := by
            have : p ≤ (j' + 1) * p := by rw [add_mul, one_mul]; omega
            omega
          have hmin : min (p - 1) ((j' + 1) * p + e) = p - 1 := Nat.min_eq_left hp_le
          rw [hmin]
          have hsub_zero :
              ∑ r ∈ Finset.range ((j' + 1) * p + e + 1),
                (Nat.choose p r : ℤ) * zChoose (M * (p : ℤ) + (s : ℤ)) ((j' + 1) * p + e - r) =
              ∑ r ∈ Finset.range (p + 1),
                (Nat.choose p r : ℤ) * zChoose (M * (p : ℤ) + (s : ℤ)) ((j' + 1) * p + e - r) := by
            have hp_le_all : p + 1 ≤ (j' + 1) * p + e + 1 := by
              have : p ≤ (j' + 1) * p := by rw [add_mul, one_mul]; omega
              omega
            refine (Finset.sum_subset (Finset.range_mono hp_le_all) ?_).symm
            intro r _ hr_not
            rw [Finset.mem_range] at hr_not
            rw [Nat.choose_eq_zero_of_lt (by omega : p < r), Nat.cast_zero, zero_mul]
          have hsub_p : (j' + 1) * p + e - p = j' * p + e := by
            rw [add_mul, one_mul]; omega
          rw [hsub_zero, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, hsub_p]
          have hsp : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
            ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          ring
      have hcast := congrArg (Int.cast (R := ZMod p)) hsum_z
      simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hcast
      by_cases hj0 : j = 0
      · simp only [hj0, ite_true, Int.cast_zero] at hcast ⊢; exact hcast
      · simp only [hj0, ite_false] at hcast ⊢; exact hcast
    rw [hdiv_vand]
    congr 1
    -- Evaluate the middle sum `∑_{r=1}^{min(p-1, jp+e)}` mod `p`: only `1 ≤ r ≤ e` survives
    have hsum_eval :
        ∑ r ∈ Finset.Icc 1 (min (p - 1) (j * p + e)),
          ((Nat.choose p r / p : ℕ) : ZMod p) *
            (zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e - r) : ZMod p) =
        ∑ r ∈ Finset.Icc 1 e,
          ((Nat.choose p r / p : ℕ) : ZMod p) *
            ((zChoose M j : ZMod p) * (Nat.choose s (e - r) : ZMod p)) := by
      have hsub : Finset.Icc 1 e ⊆ Finset.Icc 1 (min (p - 1) (j * p + e)) := by
        intro r hr
        rw [Finset.mem_Icc] at hr ⊢
        refine ⟨hr.1, le_min (by omega) (by omega)⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun r hr => ?_)
        rw [Finset.mem_Icc] at hr
        have harg : j * p + e - r = j * p + (e - r) := by omega
        rw [harg, zChoose_lucas_modP M j s (e - r) (lt_trans hse hep) (by omega)]
      · intro r hr hr_not
        rw [Finset.mem_Icc] at hr hr_not
        have hre : e < r := by omega
        cases j with
        | zero => omega
        | succ j' =>
          have harg : (j' + 1) * p + e - r = j' * p + (p + e - r) := by
            rw [add_mul, one_mul]; omega
          rw [harg, zChoose_lucas_modP M j' s (p + e - r) (lt_trans hse hep) (by omega),
            Nat.choose_eq_zero_of_lt (by omega : s < p + e - r), Nat.cast_zero, mul_zero, mul_zero]
    rw [hsum_eval, ← hCsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  -- Now prove `L_j(M) = M * zChoose (M - 1) j * Cval` by induction on `j`, then `Int.induction_on M`
  have hmain_Cval : ∀ (j : ℕ) (M : ℤ),
      ((zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) =
        (M : ZMod p) * (zChoose (M - 1) j : ZMod p) * Cval := by
    intro j
    induction j with
    | zero =>
      intro M
      induction M using Int.induction_on with
      | zero =>
        simp only [zero_mul, zero_add, Int.cast_zero]
        rw [zChoose_natCast, Nat.choose_eq_zero_of_lt hse, Nat.cast_zero, Int.zero_ediv,
          Int.cast_zero]
      | succ K ih =>
        have h := hstep 0 (K : ℤ)
        simp only [ite_true, add_zero] at h
        rw [h, ih]
        simp only [zChoose_zero_right, Int.cast_one, mul_one, one_mul]
        push_cast; ring
      | pred K ih =>
        have h := hstep 0 (-(K : ℤ) - 1)
        simp only [ite_true, add_zero, sub_add_cancel] at h
        rw [ih] at h
        simp only [zChoose_zero_right, Int.cast_one, mul_one, one_mul] at h ⊢
        push_cast at h ⊢
        linear_combination -h
    | succ j' ihj =>
      intro M
      have hpas_R : ∀ m : ℤ,
          ((m + 1 : ℤ) : ZMod p) * (zChoose m (j' + 1) : ZMod p) =
            (m : ZMod p) * (zChoose (m - 1) (j' + 1) : ZMod p) +
            (m : ZMod p) * (zChoose (m - 1) j' : ZMod p) +
            (zChoose m (j' + 1) : ZMod p) := by
        intro m
        have hp1 := zChoose_pascal (m - 1) j'
        rw [sub_add_cancel] at hp1
        have hc := congrArg (Int.cast (R := ZMod p)) hp1
        push_cast at hc ⊢
        linear_combination (m : ZMod p) * hc
      induction M using Int.induction_on with
      | zero =>
        simp only [zero_mul, zero_add, Int.cast_zero]
        rw [zChoose_natCast, Nat.choose_eq_zero_of_lt (by nlinarith : s < (j' + 1) * p + e),
          Nat.cast_zero, Int.zero_ediv, Int.cast_zero]
      | succ K ih =>
        have h := hstep (j' + 1) (K : ℤ)
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h
        rw [h, ih, ihj (K : ℤ)]
        have hp := hpas_R (K : ℤ)
        simp only [add_sub_cancel_right]
        linear_combination -hp * Cval
      | pred K ih =>
        have h := hstep (j' + 1) (-(K : ℤ) - 1)
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, sub_add_cancel] at h
        rw [ih, ihj (-(K : ℤ) - 1)] at h
        have hp := hpas_R (-(K : ℤ) - 1)
        rw [sub_add_cancel] at hp
        linear_combination -h + hp * Cval
  intro j M
  refine ⟨hdvd_all j M, ?_⟩
  rw [hmain_Cval j M, mul_assoc, hbase_mod]
  ring

/-- Higher-order finite-difference vanishing (§4 line 202 & §5 line 238):
    for any commutative ring `R` and any polynomial `P : Polynomial R` with `P.natDegree < N`
    (or `P = 0`), `∑_{y=0}^N (-1)^y * C(N, y) * P(y) = 0`. -/
theorem finite_diff_poly_eq_zero {R : Type*} [CommRing R] {N : ℕ}
    (P : Polynomial R) (hdeg : ∀ d, N ≤ d → P.coeff d = 0) :
    ∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y * (Nat.choose N y : R) * P.eval (y : R) = 0 := by
  -- First prove the monomial case `∑_{y=0}^N (-1)^y * C(N, y) * y^d = 0` for `d < N` by strong induction on `d`
  have hmono : ∀ d N : ℕ, d < N →
      ∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y * (Nat.choose N y : R) * (y : R) ^ d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro N hN
      cases d with
      | zero =>
        have hbin := add_pow (-1 : R) (1 : R) N
        rw [neg_add_cancel, zero_pow (by omega)] at hbin
        simpa [pow_zero, one_pow, mul_one] using hbin.symm
      | succ d' =>
        cases N with
        | zero => omega
        | succ N' =>
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d'), mul_zero, add_zero]
          have hstep :
              ∑ y ∈ Finset.range (N' + 1),
                (-1 : R) ^ (y + 1) * (Nat.choose (N' + 1) (y + 1) : R) * ((y + 1 : ℕ) : R) ^ (d' + 1) =
              -((N' + 1 : ℕ) : R) *
                ∑ y ∈ Finset.range (N' + 1),
                  (-1 : R) ^ y * (Nat.choose N' y : R) * ((y : R) + 1) ^ d' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have hnat : (y + 1) * Nat.choose (N' + 1) (y + 1) = (N' + 1) * Nat.choose N' y := by
              rw [mul_comm]; exact (Nat.add_one_mul_choose_eq N' y).symm
            have hcast : ((y + 1 : ℕ) : R) * (Nat.choose (N' + 1) (y + 1) : R) =
                ((N' + 1 : ℕ) : R) * (Nat.choose N' y : R) := by
              rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
            rw [pow_succ ((y + 1 : ℕ) : R) d', pow_succ (-1 : R) y]
            push_cast at hcast ⊢
            calc
              (-1 : R) ^ y * -1 * (Nat.choose (N' + 1) (y + 1) : R) *
                  (((y : R) + 1) ^ d' * ((y : R) + 1))
                  = -((-1 : R) ^ y * (((y : R) + 1) * (Nat.choose (N' + 1) (y + 1) : R)) *
                      ((y : R) + 1) ^ d') := by ring
              _ = -((-1 : R) ^ y * ((((N' : R) + 1) * (Nat.choose N' y : R))) *
                      ((y : R) + 1) ^ d') := by rw [hcast]
              _ = -((N' : R) + 1) * ((-1 : R) ^ y * (Nat.choose N' y : R) * ((y : R) + 1) ^ d') := by ring
          rw [hstep]
          have hexp :
              ∑ y ∈ Finset.range (N' + 1),
                (-1 : R) ^ y * (Nat.choose N' y : R) * ((y : R) + 1) ^ d' = 0 := by
            have hrw :
                ∑ y ∈ Finset.range (N' + 1),
                  (-1 : R) ^ y * (Nat.choose N' y : R) * ((y : R) + 1) ^ d' =
                ∑ k ∈ Finset.range (d' + 1), (Nat.choose d' k : R) *
                  ∑ y ∈ Finset.range (N' + 1),
                    (-1 : R) ^ y * (Nat.choose N' y : R) * (y : R) ^ k := by
              trans (∑ y ∈ Finset.range (N' + 1), ∑ k ∈ Finset.range (d' + 1),
                (Nat.choose d' k : R) * ((-1 : R) ^ y * (Nat.choose N' y : R) * (y : R) ^ k))
              · refine Finset.sum_congr rfl (fun y _ => ?_)
                rw [add_pow, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [one_pow, mul_one]; ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
            rw [hrw]
            refine Finset.sum_eq_zero (fun k hk => ?_)
            rw [Finset.mem_range] at hk
            rw [ih k (by omega) N' (by omega), mul_zero]
          rw [hexp, mul_zero]
  -- Expand `P.eval y = ∑_{d < N} P.coeff d * y^d`
  by_cases hN0 : N = 0
  · subst hN0
    have hP0 : P = 0 := by
      ext d
      rw [Polynomial.coeff_zero]
      exact hdeg d (Nat.zero_le d)
    rw [hP0]
    simp
  have hP_deg : P.natDegree < N := by
    by_cases hP0 : P = 0
    · rw [hP0, Polynomial.natDegree_zero]; omega
    · by_contra hle
      push Not at hle
      have hne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      exact hne (hdeg P.natDegree hle)
  have heval : ∀ x : R, P.eval x = ∑ d ∈ Finset.range N, P.coeff d * x ^ d := fun x =>
    Polynomial.eval_eq_sum_range' hP_deg x
  trans (∑ d ∈ Finset.range N, P.coeff d *
      ∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y * (Nat.choose N y : R) * (y : R) ^ d)
  · trans (∑ y ∈ Finset.range (N + 1), ∑ d ∈ Finset.range N,
        P.coeff d * ((-1 : R) ^ y * (Nat.choose N y : R) * (y : R) ^ d))
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [heval, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => (Finset.mul_sum _ _ _).symm)
  · refine Finset.sum_eq_zero (fun d hd => ?_)
    rw [Finset.mem_range] at hd
    rw [hmono d N hd, mul_zero]

/-- Exact block partition vanishing (§4 line 202 & §5 line 241 — certifies shared-block splits):
    if `C_i = 0` on `(3a, b - 3a)`, then `∑_{B⁻} C_i + ∑_{B⁺} C_i = ∑_B C_i`, so
    `M ∣ ∑_B C_i` and `M ∣ ∑_{B⁻} C_i` imply `M ∣ ∑_{B⁺} C_i`. -/
theorem block_partition_vanishing {C : ℕ → ℤ} {a b : ℕ} {M : ℤ}
    (hab : 3 * a < b - 3 * a)
    (hmid : ∀ i, 3 * a < i → i < b - 3 * a → C i = 0)
    (B : Finset ℕ) :
    (∑ i ∈ B.filter (· ≤ 3 * a), C i) + (∑ i ∈ B.filter (b - 3 * a ≤ ·), C i) = ∑ i ∈ B, C i ∧
    (M ∣ ∑ i ∈ B, C i → M ∣ ∑ i ∈ B.filter (· ≤ 3 * a), C i →
      M ∣ ∑ i ∈ B.filter (b - 3 * a ≤ ·), C i) := by
  have hdisj : Disjoint (B.filter (· ≤ 3 * a)) (B.filter (b - 3 * a ≤ ·)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_filter] at hi1 hi2
    omega
  have heq : (∑ i ∈ B.filter (· ≤ 3 * a), C i) + (∑ i ∈ B.filter (b - 3 * a ≤ ·), C i) =
      ∑ i ∈ B, C i := by
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    · intro i hi hnot
      have h1 : ¬ i ≤ 3 * a := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩))
      have h2 : ¬ b - 3 * a ≤ i := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩))
      exact hmid i (by omega) (by omega)
  refine ⟨heq, fun hB hL => ?_⟩
  have hr : ∑ i ∈ B.filter (b - 3 * a ≤ ·), C i =
      (∑ i ∈ B, C i) - ∑ i ∈ B.filter (· ≤ 3 * a), C i := by linarith
  rw [hr]
  exact dvd_sub hB hL

/-- Exact §5 binomial-factorial identity (eq. (231)):
    for `y ≤ v`, `z = v + ell`, `e - 1 = z + ell`,
    `C(v, y) * (z - y)! * (e - 1 - z + y)! = v! * (ell!)² * C(z - y, ell) * C(ell + y, ell)`. -/
theorem section5_binom_factorial_identity {v y z e ell : ℕ}
    (hyv : y ≤ v) (hz : z = v + ell) (he : e - 1 = z + ell) :
    Nat.choose v y * (z - y).factorial * (e - 1 - z + y).factorial =
      v.factorial * ell.factorial ^ 2 * Nat.choose (z - y) ell * Nat.choose (ell + y) ell := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hyv
  have h2 := Nat.choose_mul_factorial_mul_factorial (show ell ≤ z - y by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show ell ≤ ell + y by omega)
  have hsub1 : z - y - ell = v - y := by omega
  have hsub2 : ell + y - ell = y := by omega
  have heq_e : e - 1 - z + y = ell + y := by omega
  rw [hsub1] at h2
  rw [hsub2] at h3
  rw [heq_e]
  have hpos : 0 < y.factorial * (v - y).factorial :=
    Nat.mul_pos (Nat.factorial_pos y) (Nat.factorial_pos (v - y))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    Nat.choose v y * (z - y).factorial * (ell + y).factorial * (y.factorial * (v - y).factorial)
        = (Nat.choose v y * y.factorial * (v - y).factorial) *
            (z - y).factorial * (ell + y).factorial := by ring
    _ = v.factorial * (Nat.choose (z - y) ell * ell.factorial * (v - y).factorial) *
            (Nat.choose (ell + y) ell * ell.factorial * y.factorial) := by rw [h1, ← h2, ← h3]
    _ = v.factorial * ell.factorial ^ 2 * Nat.choose (z - y) ell * Nat.choose (ell + y) ell *
            (y.factorial * (v - y).factorial) := by ring

/-- Exact §5 upper-binomial congruence (eq. (232)):
    for prime `p`, `u < p`, `N = p - 1 - u`, `y ≤ N`,
    `C(u + y, u) ≡ (-1)^y * C(N, y) (mod p)`. -/
theorem section5_upper_binom_modP {p u y : ℕ} [hp : Fact p.Prime]
    (hu : u < p) (hy : y ≤ p - 1 - u) :
    (Nat.choose (u + y) u : ZMod p) = (-1 : ZMod p) ^ y * (Nat.choose (p - 1 - u) y : ZMod p) := by
  have hsym : Nat.choose (u + y) u = Nat.choose (u + y) y := by
    rw [← Nat.choose_symm_add, add_comm]
  rw [hsym]
  have hy_lt : y < p := by omega
  have hN_lt : p - 1 - u < p := by omega
  have h := choose_p_sub_one_sub_add_modP (p := p) (s := p - 1 - u) (e := y) hN_lt hy_lt hy
  have hrew : p - 1 - (p - 1 - u) + y = u + y := by omega
  rwa [hrew] at h


/-! ## Section 6: Large-Prime Harmonic Shift & Pairing Cancellation -/

/-- Exact §6 harmonic shift (§6, line 255): for prime `p` and `0 ≤ y ≤ v < p`,
    `(H_{p+y} - H_{p+v}) - (H_y - H_v)` is `p`-divisible in `ℤ_{(p)}`, i.e., there exists
    `q : ℚ` with `p ∤ q.den` such that `(H_{p+y} - H_{p+v}) - (H_y - H_v) = p * q`. -/
theorem section6_harmonic_shift_pDiv {p y v : ℕ} (hp : Nat.Prime p) (hyv : y ≤ v) (hvp : v < p) :
    ∃ q : ℚ, ¬ p ∣ q.den ∧
      (harmonicRat (p + y) - harmonicRat (p + v)) - (harmonicRat y - harmonicRat v) =
        (p : ℚ) * q := by
  have hdiff_sum : ∀ a b : ℕ, a ≤ b →
      harmonicRat b - harmonicRat a = ∑ t ∈ Finset.Icc (a + 1) b, (1 : ℚ) / (t : ℚ) := by
    intro a b hab
    have h1 := Finset.sum_range_add_sum_Ico (f := fun k : ℕ => (1 : ℚ) / ((k : ℚ) + 1)) hab
    have h2 : harmonicRat b - harmonicRat a =
        ∑ k ∈ Finset.Ico a b, (1 : ℚ) / ((k : ℚ) + 1) := by
      unfold harmonicRat; linarith
    rw [h2]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k1 _ k2 _ heq; omega
    · intro t ht; rw [Finset.mem_Icc] at ht
      exact ⟨t - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; push_cast; rfl
  have h1 := hdiff_sum (p + y) (p + v) (by omega)
  have h2 := hdiff_sum y v hyv
  have hshift :
      ∑ t ∈ Finset.Icc (p + y + 1) (p + v), (1 : ℚ) / (t : ℚ) =
        ∑ t ∈ Finset.Icc (y + 1) v, (1 : ℚ) / ((p : ℚ) + (t : ℚ)) := by
    refine (Finset.sum_bij (fun t _ => p + t) ?_ ?_ ?_ ?_).symm
    · intro t ht; rw [Finset.mem_Icc] at ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t1 _ t2 _ heq; omega
    · intro s hs; rw [Finset.mem_Icc] at hs
      exact ⟨s - p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t _; push_cast; rfl
  set q : ℚ := ∑ t ∈ Finset.Icc (y + 1) v, (1 : ℚ) / ((t : ℚ) * ((p : ℚ) + (t : ℚ)))
  refine ⟨q, ?_, ?_⟩
  · -- Each denominator `t * (p + t)` is coprime to `p` since `1 ≤ t ≤ v < p`
    have hndvd : ∀ s : Finset ℕ, (∀ t ∈ s, 1 ≤ t ∧ t < p) →
        ¬ p ∣ (∑ t ∈ s, (1 : ℚ) / ((t : ℚ) * ((p : ℚ) + (t : ℚ)))).den := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp [hp.not_dvd_one]
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha]
        intro hdvd
        have hmul := dvd_trans hdvd (Rat.add_den_dvd _ _)
        rcases hp.dvd_mul.mp hmul with h1 | h2
        · obtain ⟨ha1, hap⟩ := hs a (Finset.mem_insert_self a s')
          have hden_a : ((1 : ℚ) / ((a : ℚ) * ((p : ℚ) + (a : ℚ)))).den ∣ a * (p + a) := by
            have hq_eq : (1 : ℚ) / ((a : ℚ) * ((p : ℚ) + (a : ℚ))) =
                Rat.divInt 1 (a * (p + a)) := by
              rw [Rat.divInt_eq_div]; push_cast; rfl
            rw [hq_eq]
            exact Int.ofNat_dvd.mp (Rat.den_dvd 1 (a * (p + a)))
          have hp_mul := dvd_trans h1 hden_a
          rcases hp.dvd_mul.mp hp_mul with hpa | hppa
          · have := Nat.le_of_dvd (by omega) hpa; omega
          · have hpa : p ∣ a := (Nat.dvd_add_right (dvd_refl p)).mp hppa
            have := Nat.le_of_dvd (by omega) hpa; omega
        · exact ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)) h2
    exact hndvd _ (fun t ht => by rw [Finset.mem_Icc] at ht; omega)
  · have hcomb :
        (harmonicRat (p + y) - harmonicRat (p + v)) - (harmonicRat y - harmonicRat v) =
          (harmonicRat v - harmonicRat y) - (harmonicRat (p + v) - harmonicRat (p + y)) := by ring
    rw [hcomb, h1, h2, hshift, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [Finset.mem_Icc] at ht
    have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpt_ne : ((p : ℚ) + (t : ℚ)) ≠ 0 := by positivity
    field_simp [ht_ne, hpt_ne]
    ring

/-- Exact §6 pairing cancellation identity (§6, eqs. (257–259)). -/
theorem section6_pairing_cancel {R : Type*} [CommRing R] (v : ℕ) (C H : ℕ → R) :
    (∑ y ∈ Finset.range (v + 1), C y * H y) +
      (∑ y ∈ Finset.range (v + 1), (-C y) * (H y - H v)) =
      H v * ∑ y ∈ Finset.range (v + 1), C y := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => by ring)


/-! ## Section 7 & 8: Stirling Derivative Root, `|F'| < 24`, & Contour Decay Bound -/

/-- Exact §7 derivative polynomial identity & unique root `t_* = (√541 - 11) / 10 ∈ (1.2259, 1.2260)`. -/
theorem section7_derivative_poly_identity :
    (∀ t : ℝ, t ^ 2 * (t + 4) - (t - 1) * (t + 3) * (t + 7) = -5 * t ^ 2 - 11 * t + 21) ∧
    (let tstar : ℝ := (Real.sqrt 541 - 11) / 10;
     -5 * tstar ^ 2 - 11 * tstar + 21 = 0 ∧
     (12259 / 10000 : ℝ) < tstar ∧ tstar < (12260 / 10000 : ℝ)) := by
  refine ⟨fun t => by ring, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hsq : Real.sqrt 541 ^ 2 = 541 := Real.sq_sqrt (by norm_num)
    nlinarith
  · have h1 : (23259 / 1000 : ℝ) < Real.sqrt 541 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  · have h2 : Real.sqrt 541 < (23260 / 1000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- Exact §7 derivative bound (§7, line 286): for every `t ∈ [1.2259, 1.2261]`,
    `|2 log t - log (t - 1) - log (t + 3) + log (t + 4) - log (t + 7)| < 24`. -/
theorem section7_F_deriv_bound {t : ℝ}
    (ht1 : (12259 / 10000 : ℝ) ≤ t) (ht2 : t ≤ (12261 / 10000 : ℝ)) :
    |2 * Real.log t - Real.log (t - 1) - Real.log (t + 3) +
      Real.log (t + 4) - Real.log (t + 7)| < 24 := by
  have hexp4 : (9 : ℝ) < Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hlog_bd : ∀ u : ℝ, (1 / 5 : ℝ) < u → u < 9 → |Real.log u| < 4 := by
    intro u hu1 hu2
    have hu_pos : 0 < u := by linarith
    rw [abs_lt]
    constructor
    · rw [Real.lt_log_iff_exp_lt hu_pos, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hu_pos]
      have h5 : (5 : ℝ) < Real.exp 4 := by linarith
      have hu_inv : u⁻¹ < 5 := by
        rw [inv_lt_comm₀ hu_pos (by norm_num)]
        linarith
      linarith
    · rw [Real.log_lt_iff_lt_exp hu_pos]
      linarith
  have hb1 : |Real.log t| < 4 := hlog_bd t (by linarith) (by linarith)
  have hb2 : |Real.log (t - 1)| < 4 := hlog_bd (t - 1) (by linarith) (by linarith)
  have hb3 : |Real.log (t + 3)| < 4 := hlog_bd (t + 3) (by linarith) (by linarith)
  have hb4 : |Real.log (t + 4)| < 4 := hlog_bd (t + 4) (by linarith) (by linarith)
  have hb5 : |Real.log (t + 7)| < 4 := hlog_bd (t + 7) (by linarith) (by linarith)
  have h1 := abs_lt.mp hb1
  have h2 := abs_lt.mp hb2
  have h3 := abs_lt.mp hb3
  have h4 := abs_lt.mp hb4
  have h5 := abs_lt.mp hb5
  rw [abs_lt]
  constructor <;> linarith

/-- Exact §8 pointwise contour-decay bound along `Re z = -B + i y` (eqs. (305–307)):
    for `a ≥ 1` and `3a < B`, the squared modulus ratio satisfies
    `((∏_{j=1}^a ((B+j)² + y²)) / (∏_{i=0}^{3a} ((B-i)² + y²))²) * (1 + (y/B)²)² ≤
      (∏_{j=1}^a (B+j)²) / (∏_{i=0}^{3a} (B-i)²)²`,
    whose square root is precisely `|R(-B + iy)| ≤ |R(-B)| / (1 + (y / B)²)`. -/
theorem section8_contour_pointwise_bound {a : ℕ} {B y : ℝ}
    (ha : 1 ≤ a) (hB : 3 * (a : ℝ) < B) :
    ((∏ j ∈ Finset.Icc 1 a, ((B + (j : ℝ)) ^ 2 + y ^ 2)) /
      (∏ i ∈ Finset.range (3 * a + 1), ((B - (i : ℝ)) ^ 2 + y ^ 2)) ^ 2) *
      (1 + (y / B) ^ 2) ^ 2 ≤
    (∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) /
      (∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2 := by
  have hB_pos : 0 < B := by
    have : (0 : ℝ) ≤ 3 * (a : ℝ) := by positivity
    linarith
  have hc_ge1 : 1 ≤ 1 + (y / B) ^ 2 := by nlinarith [sq_nonneg (y / B)]
  have hc_pos : 0 < 1 + (y / B) ^ 2 := by linarith
  -- Numerator bound: each factor `(B + j)² + y² ≤ (B + j)² * (1 + (y / B)²)`
  have hnum :
      ∏ j ∈ Finset.Icc 1 a, ((B + (j : ℝ)) ^ 2 + y ^ 2) ≤
        (∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) * (1 + (y / B) ^ 2) ^ a := by
    have hpow : (1 + (y / B) ^ 2) ^ a = ∏ _j ∈ Finset.Icc 1 a, (1 + (y / B) ^ 2) := by
      rw [Finset.prod_const, Nat.card_Icc]; simp
    rw [hpow, ← Finset.prod_mul_distrib]
    gcongr with j hj
    rw [Finset.mem_Icc] at hj
    have hBj : B ≤ B + (j : ℝ) := by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
    have hsq : B ^ 2 ≤ (B + (j : ℝ)) ^ 2 := by nlinarith
    have hdiv : y ^ 2 ≤ (B + (j : ℝ)) ^ 2 * (y / B) ^ 2 := by
      have heq : (B + (j : ℝ)) ^ 2 * (y / B) ^ 2 = ((B + (j : ℝ)) ^ 2 / B ^ 2) * y ^ 2 := by
        field_simp [hB_pos.ne']
      rw [heq]
      have h1 : 1 ≤ (B + (j : ℝ)) ^ 2 / B ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hB_pos)]; exact hsq
      nlinarith [sq_nonneg y]
    linarith
  -- Denominator bound: each factor `(B - i)² * (1 + (y / B)²) ≤ (B - i)² + y²`
  have hden :
      (∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) * (1 + (y / B) ^ 2) ^ (3 * a + 1) ≤
        ∏ i ∈ Finset.range (3 * a + 1), ((B - (i : ℝ)) ^ 2 + y ^ 2) := by
    have hpow : (1 + (y / B) ^ 2) ^ (3 * a + 1) =
        ∏ _i ∈ Finset.range (3 * a + 1), (1 + (y / B) ^ 2) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_mul_distrib]
    gcongr with i hi
    rw [Finset.mem_range] at hi
    have hi_le : (i : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast (show i ≤ 3 * a by omega)
    have hBi_pos : 0 < B - (i : ℝ) := by linarith
    have hBi_le : B - (i : ℝ) ≤ B := by linarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
    have hsq : (B - (i : ℝ)) ^ 2 ≤ B ^ 2 := by nlinarith
    have hdiv : (B - (i : ℝ)) ^ 2 * (y / B) ^ 2 ≤ y ^ 2 := by
      have heq : (B - (i : ℝ)) ^ 2 * (y / B) ^ 2 = ((B - (i : ℝ)) ^ 2 / B ^ 2) * y ^ 2 := by
        field_simp [hB_pos.ne']
      rw [heq]
      have h1 : (B - (i : ℝ)) ^ 2 / B ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hB_pos)]; exact hsq
      nlinarith [sq_nonneg y]
    linarith
  have hden0_pos : 0 < ∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2 := by
    refine Finset.prod_pos (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have hi_le : (i : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast (show i ≤ 3 * a by omega)
    exact sq_pos_of_pos (by linarith)
  have hden1_pos : 0 < ∏ i ∈ Finset.range (3 * a + 1), ((B - (i : ℝ)) ^ 2 + y ^ 2) :=
    lt_of_lt_of_le (mul_pos hden0_pos (pow_pos hc_pos _)) hden
  have hden_sq :
      (∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2 *
          (1 + (y / B) ^ 2) ^ (6 * a + 2) ≤
        (∏ i ∈ Finset.range (3 * a + 1), ((B - (i : ℝ)) ^ 2 + y ^ 2)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hden 2
    rw [mul_pow, ← pow_mul] at h1
    simpa [show (3 * a + 1) * 2 = 6 * a + 2 by ring] using h1
  have hpow_le : (1 + (y / B) ^ 2) ^ (a + 2) ≤ (1 + (y / B) ^ 2) ^ (6 * a + 2) :=
    pow_le_pow_right₀ hc_ge1 (by omega)
  have hnum0_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2 :=
    Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hden1_pos) (sq_pos_of_pos hden0_pos)]
  calc
    (∏ j ∈ Finset.Icc 1 a, ((B + (j : ℝ)) ^ 2 + y ^ 2)) * (1 + (y / B) ^ 2) ^ 2 *
        (∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2
        ≤ ((∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) * (1 + (y / B) ^ 2) ^ a) *
            (1 + (y / B) ^ 2) ^ 2 *
            (∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2 := by
          gcongr
    _ = (∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) *
          ((∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2 *
            (1 + (y / B) ^ 2) ^ (a + 2)) := by rw [pow_add]; ring
    _ ≤ (∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) *
          ((∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2 *
            (1 + (y / B) ^ 2) ^ (6 * a + 2)) := by
          gcongr
    _ ≤ (∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) *
          (∏ i ∈ Finset.range (3 * a + 1), ((B - (i : ℝ)) ^ 2 + y ^ 2)) ^ 2 := by
          gcongr

end Erdos288.SingletonForm
