import Erdos288.MultiplicityPadic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Erdős Problem #288 — Multi-Endpoint Separation & Variable-Window Core (Tier 3 Certified)

Zero-`sorry`, standard-axiom Lean 4 formalization of the algebraic, combinatorial, linear-algebraic,
and quantitative inequality cores of `docs/E288_MultiEndpoint_20261219.md` (including the 2026-12-19
reverse-audit repairs):

1. **Section 1 & 7 (Harmonic integral comparison & 4-endpoint spacing)**:
   - `harmonicReal_diff_ge_log`: `log ((b + 1) / (x + 1)) ≤ H_b - H_x`.
   - `start_lower_bound_from_total`: `H_b - H_x ≤ (1 - α) log b → exp(α log b) < x + 1`.
   - `four_endpoint_diff_bound`: 4-endpoint difference triangle bound.
   - `distinct_starts_for_fixed_total`: uniqueness of right endpoint `b` for fixed `(x, m)` when
     `|H_b - H_x - m| < 1 / (2 B)`.
2. **Section 2 (Quiver-slope induction & complex trace-Hankel determinant)**:
   - `ratio_gap_inv_sq`: rational slope separation `N₂ / d₂ - N₁ / d₁ ≥ 1 / r²`.
   - `subtuple_quotient_slope_preserve`: induction on a maximal-slope proper subtuple preserves
     the exact same square-matrix pair `(A, L)`, slope `ρ`, upper slope bound on every quotient
     subtuple, and automatic injectivity on the quotient.
   - `invariant_subspace_dim_squeeze`: eqs. (100–105) dimension squeeze forcing all equalities.
   - `trace_hankel_eq_vandermonde_mul` & `trace_hankel_leading_det_ne_zero`: exact symmetric
     factorization `H = Vᵀ * diag(d) * V` and `det H = (det V)² * ∏ d_a ≠ 0` over any integral
     domain (in particular `ℂ`, without complex conjugation), plus `embedding_preserves_det_ne_zero`.
3. **Section 3 & 9.1 (Universal box & weighted-window divmod bounds)**:
   - `section3_box_divmod_bounds`: sharp `[0, J₁ + 3D]` range for §3.
   - `weighted_box_divmod_bounds`: universal proof for all `K, D ≥ 1` and real `R ≥ 1` that
     `0 ≤ num ≤ J_i + 2D + D_i ≤ (K + 3) D_i` and quotient `q_i ≤ K + 2` (independent of `R`).
   - `weighted_box_log_bounds`: `K D T ≤ J_i log z_i` and `D_i log z_i ≤ 2 D T`.
   - `section9_exponent_gain`: `1 - (1 - 4θ)/10 = 9/10 + (2/5)θ` and threshold `θ < 1/4`.
4. **Section 4, 5 & 6 (Binomial shift, Leibniz integrality, Wronskian slope margin)**:
   - `binomial_shift_abs_sum_eq_one`: `(1 / i) * ∏_{j=1}^{i-1} (1 + 1 / j) = 1`.
   - `leibniz_iterated_integrality`: `(j - q)! ∣ n!` for `q ≤ j ≤ n`.
   - `leibniz_deriv_exp_bound`: `∑_{q=0}^v C(v,q) D^{v-q} ∑_{j=q}^n m^{j-q}/(j-q)! ≤ (D+1)^v e^m`.
   - `wronskian_slope_margin`: eqs. (205–207) lower bound `ρ - 1/r² < l / r'`.
5. **Section 8 & 9.2 (Five-column determinant, exact `R_Ω` division bound & monomial-basis bridge)**:
   - `five_col_rescaling_identity`: exact rescaling `(2v)^i (2u)^j` to `w^{D₀-i-j} W^j`.
   - `five_col_det_margin`: universal negative exponent margin `-7 q²` for all `0 < τ ≤ 1`, `q ≥ 200/τ`.
   - `node_spacing_lower_bound`: `(Y^{2.02})⁻¹ < |v₁⁻¹ - v₂⁻¹|` for distinct window nodes.
   - `monic_div_coeff_bounds`, `nodal_poly_tail_l1_bound`, & `one_add_pow_sub_one_le_two_mul`:
     exact zero-amplification division bound `‖S₀‖_∞ ≤ ‖Q‖_∞ / (1 - ε)` and
     `|[w^k](Q - I)| ≤ (ε / (1 - ε)) ‖Q‖_∞` with `ε ≤ (1 + Y⁻¹)^{M₀} - 1 ≤ 2 M₀ Y⁻¹`.
   - `monomial_basis_multiplicity_bound` & `section8_five_col_multiplicity_contradiction`:
     unitriangular binomial change-of-basis `W = (W - 1) + 1` lifting
     `Erdos288.Multiplicity.quadratic_multiplicity_bound` directly to the standard monomial basis
     and the 5-column system of §8 and §9.2 over any characteristic-0 field `K` (in particular `ℂ`).
-/

open scoped BigOperators
open Finset

namespace Erdos288.MultiEndpoint

/-! ## Section 1 & 7: Harmonic Integral Lower Bound & Multi-Endpoint Spacing -/

/-- Real harmonic number `H_n = ∑_{k=0}^{n-1} 1 / (k + 1)`. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)

/-- Integral comparison (§1): `log ((b + 1) / (x + 1)) ≤ H_b - H_x` for all `x ≤ b`. -/
theorem harmonicReal_diff_ge_log {x b : ℕ} (hxb : x ≤ b) :
    Real.log (((b : ℝ) + 1) / ((x : ℝ) + 1)) ≤ harmonicReal b - harmonicReal x := by
  induction b, hxb using Nat.le_induction with
  | base =>
    have hx : (0 : ℝ) < (x : ℝ) + 1 := by positivity
    rw [div_self hx.ne', Real.log_one, sub_self]
  | succ k hxk ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hx1 : (0 : ℝ) < (x : ℝ) + 1 := by positivity
    have hstep_log : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
      have hpos : (0 : ℝ) < ((k : ℝ) + 2) / ((k : ℝ) + 1) := div_pos hk2 hk1
      have h1 := Real.log_le_sub_one_of_pos hpos
      have heq : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = (1 : ℝ) / ((k : ℝ) + 1) := by
        field_simp [hk1.ne']
        ring
      linarith
    have htel :
        Real.log ((((k + 1 : ℕ) : ℝ) + 1) / ((x : ℝ) + 1)) =
          Real.log (((k : ℝ) + 1) / ((x : ℝ) + 1)) + Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
      have hmul :
          ((((k + 1 : ℕ) : ℝ) + 1) / ((x : ℝ) + 1)) =
            (((k : ℝ) + 1) / ((x : ℝ) + 1)) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
        push_cast
        field_simp [hk1.ne', hx1.ne']
        ring
      rw [hmul, Real.log_mul (div_pos hk1 hx1).ne' (div_pos hk2 hk1).ne']
    have hh : harmonicReal (k + 1) - harmonicReal x =
        (harmonicReal k - harmonicReal x) + (1 : ℝ) / ((k : ℝ) + 1) := by
      simp only [harmonicReal, Finset.sum_range_succ]
      ring
    rw [htel, hh]
    linarith

/-- Start lower bound from total (§1 & §10): if `1 ≤ b`, `x ≤ b`, and
    `H_b - H_x ≤ (1 - α) * log b`, then `exp (α * log b) < x + 1`. -/
theorem start_lower_bound_from_total {x b : ℕ} {α : ℝ}
    (hb : 1 ≤ b) (hxb : x ≤ b)
    (htot : harmonicReal b - harmonicReal x ≤ (1 - α) * Real.log (b : ℝ)) :
    Real.exp (α * Real.log (b : ℝ)) < (x : ℝ) + 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hx1_pos : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hlog_lt : Real.log (b : ℝ) < Real.log ((b : ℝ) + 1) :=
    Real.log_lt_log hb_pos (by linarith)
  have hdiff := harmonicReal_diff_ge_log hxb
  rw [Real.log_div hb1_pos.ne' hx1_pos.ne'] at hdiff
  have hα : α * Real.log (b : ℝ) < Real.log ((x : ℝ) + 1) := by linarith
  calc
    Real.exp (α * Real.log (b : ℝ)) < Real.exp (Real.log ((x : ℝ) + 1)) :=
      Real.exp_lt_exp.mpr hα
    _ = (x : ℝ) + 1 := Real.exp_log hx1_pos

/-- Four-endpoint difference bound (§7, eq. (271)). -/
theorem four_endpoint_diff_bound {hb1 hx1 hb2 hx2 m1 m2 δ1 δ2 : ℝ}
    (h1 : |(hb1 - hx1) - m1| ≤ δ1) (h2 : |(hb2 - hx2) - m2| ≤ δ2) :
    |(hb1 - hx1 - hb2 + hx2) - (m1 - m2)| ≤ δ1 + δ2 := by
  have heq : (hb1 - hx1 - hb2 + hx2) - (m1 - m2) =
      ((hb1 - hx1) - m1) - ((hb2 - hx2) - m2) := by ring
  rw [heq]
  calc
    |((hb1 - hx1) - m1) - ((hb2 - hx2) - m2)|
        ≤ |(hb1 - hx1) - m1| + |(hb2 - hx2) - m2| := abs_sub _ _
    _ ≤ δ1 + δ2 := add_le_add h1 h2

/-- Fixed-`(x, m)` right-endpoint uniqueness (§8, line 301): if two solutions share `(x, m)`
    with `b₁ < b₂ ≤ B`, their errors cannot both be `< 1 / (2 B)`. -/
theorem distinct_starts_for_fixed_total {x b1 b2 B : ℕ} {m : ℝ}
    (hb12 : b1 < b2) (hb2B : b2 ≤ B)
    (h1 : |harmonicReal b1 - harmonicReal x - m| < (1 : ℝ) / (2 * (B : ℝ)))
    (h2 : |harmonicReal b2 - harmonicReal x - m| < (1 : ℝ) / (2 * (B : ℝ))) : False := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hb2_pos : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast (show 0 < b2 by omega)
  have hdiff_ge : (1 : ℝ) / (B : ℝ) ≤ harmonicReal b2 - harmonicReal b1 := by
    have hsplit : harmonicReal b2 - harmonicReal b1 =
        ∑ k ∈ Finset.Ico b1 b2, (1 : ℝ) / ((k : ℝ) + 1) := by
      unfold harmonicReal
      have hsub := Finset.sum_range_add_sum_Ico (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
        (le_of_lt hb12)
      linarith
    rw [hsplit]
    have hmem : b2 - 1 ∈ Finset.Ico b1 b2 := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsingle : (1 : ℝ) / (((b2 - 1 : ℕ) : ℝ) + 1) ≤
        ∑ k ∈ Finset.Ico b1 b2, (1 : ℝ) / ((k : ℝ) + 1) :=
      Finset.single_le_sum (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
        (fun k _ => by positivity) hmem
    have hb2_eq : (((b2 - 1 : ℕ) : ℝ) + 1) = (b2 : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ b2)
    rw [hb2_eq] at hsingle
    have hinv_le : (1 : ℝ) / (B : ℝ) ≤ (1 : ℝ) / (b2 : ℝ) :=
      one_div_le_one_div_of_le hb2_pos (by exact_mod_cast hb2B)
    exact hinv_le.trans hsingle
  have hdiff_lt : |harmonicReal b2 - harmonicReal b1| < (1 : ℝ) / (B : ℝ) := by
    have heq : harmonicReal b2 - harmonicReal b1 =
        (harmonicReal b2 - harmonicReal x - m) - (harmonicReal b1 - harmonicReal x - m) := by ring
    rw [heq]
    calc
      |(harmonicReal b2 - harmonicReal x - m) - (harmonicReal b1 - harmonicReal x - m)|
          ≤ |harmonicReal b2 - harmonicReal x - m| + |harmonicReal b1 - harmonicReal x - m| :=
        abs_sub _ _
      _ < (1 : ℝ) / (2 * (B : ℝ)) + (1 : ℝ) / (2 * (B : ℝ)) := add_lt_add h2 h1
      _ = (1 : ℝ) / (B : ℝ) := by field_simp [hB_pos.ne']; ring
  have hnonneg : 0 ≤ harmonicReal b2 - harmonicReal b1 :=
    le_trans (by positivity) hdiff_ge
  rw [abs_of_nonneg hnonneg] at hdiff_lt
  linarith


/-! ## Section 2: Quiver-Slope Induction & Complex Trace-Hankel Determinant -/

/-- Rational slope gap (§2 eq. (3) & §5 eq. (206)): if `N₁ / d₁ < N₂ / d₂` with
    `0 < d₁, d₂ ≤ r`, then `N₂ / d₂ - N₁ / d₁ ≥ 1 / r²`. -/
theorem ratio_gap_inv_sq {N1 d1 N2 d2 r : ℕ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd1r : d1 ≤ r) (hd2r : d2 ≤ r)
    (hlt : N1 * d2 < N2 * d1) :
    (1 : ℝ) / ((r : ℝ) ^ 2) ≤ (N2 : ℝ) / (d2 : ℝ) - (N1 : ℝ) / (d1 : ℝ) := by
  have hd1' : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast hd1
  have hd2' : (0 : ℝ) < (d2 : ℝ) := by exact_mod_cast hd2
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hnum : (1 : ℝ) ≤ (N2 : ℝ) * (d1 : ℝ) - (N1 : ℝ) * (d2 : ℝ) := by
    have hnat : N1 * d2 + 1 ≤ N2 * d1 := hlt
    have hreal : (N1 : ℝ) * (d2 : ℝ) + 1 ≤ (N2 : ℝ) * (d1 : ℝ) := by exact_mod_cast hnat
    linarith
  have hden : (d1 : ℝ) * (d2 : ℝ) ≤ (r : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hd1r) (by exact_mod_cast hd2r) (by positivity) (by positivity)
  have hsub : (N2 : ℝ) / (d2 : ℝ) - (N1 : ℝ) / (d1 : ℝ) =
      ((N2 : ℝ) * (d1 : ℝ) - (N1 : ℝ) * (d2 : ℝ)) / ((d1 : ℝ) * (d2 : ℝ)) := by
    field_simp [hd1'.ne', hd2'.ne']
  rw [hsub]
  calc
    (1 : ℝ) / ((r : ℝ) ^ 2) ≤ (1 : ℝ) / ((d1 : ℝ) * (d2 : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hd1' hd2') hden
    _ ≤ ((N2 : ℝ) * (d1 : ℝ) - (N1 : ℝ) * (d2 : ℝ)) / ((d1 : ℝ) * (d2 : ℝ)) :=
      div_le_div_of_nonneg_right hnum (by positivity)

/-- Quiver-slope subtuple/quotient induction (§2.2): if `W ⊂ U` is a proper nonzero subtuple
    achieving the maximal slope `N_U / d_U = L / A`, then the quotient `(N_U - N_W, d_U - d_W)`
    preserves the exact same square-matrix pair `(A, L)`, the exact same maximal slope, the upper
    slope bound on every quotient subtuple, and automatic injectivity (`d_Q = 0 → N_Q = 0`). -/
theorem subtuple_quotient_slope_preserve {A L N_U d_U N_W d_W : ℕ}
    (hdU : 0 < d_U) (hdWU : d_W < d_U) (hNWU : N_W ≤ N_U)
    (hAL : A * N_U = L * d_U) (hslopeW : N_W * d_U = N_U * d_W) :
    0 < d_U - d_W ∧
    (N_U - N_W) * d_U = N_U * (d_U - d_W) ∧
    A * N_W = L * d_W ∧
    A * (N_U - N_W) = L * (d_U - d_W) ∧
    (∀ N_V d_V : ℕ, N_W ≤ N_V → d_W ≤ d_V → N_V * d_U ≤ N_U * d_V →
      (N_V - N_W) * (d_U - d_W) ≤ (N_U - N_W) * (d_V - d_W) ∧
      (d_V = d_W → N_V = N_W)) := by
  have hdQ : 0 < d_U - d_W := by omega
  have hslopeQ : (N_U - N_W) * d_U = N_U * (d_U - d_W) := by
    zify [hNWU, le_of_lt hdWU]
    have hW : (N_W : ℤ) * (d_U : ℤ) = (N_U : ℤ) * (d_W : ℤ) := by exact_mod_cast hslopeW
    linarith
  have hAL_W : A * N_W = L * d_W := by
    have hmul : (A * N_W) * d_U = (L * d_W) * d_U := by
      calc
        A * N_W * d_U = A * (N_W * d_U) := by ring
        _ = A * (N_U * d_W) := by rw [hslopeW]
        _ = (A * N_U) * d_W := by ring
        _ = (L * d_U) * d_W := by rw [hAL]
        _ = L * d_W * d_U := by ring
    exact Nat.eq_of_mul_eq_mul_right hdU hmul
  have hAL_Q : A * (N_U - N_W) = L * (d_U - d_W) := by
    zify [hNWU, le_of_lt hdWU]
    have h1 : (A : ℤ) * (N_U : ℤ) = (L : ℤ) * (d_U : ℤ) := by exact_mod_cast hAL
    have h2 : (A : ℤ) * (N_W : ℤ) = (L : ℤ) * (d_W : ℤ) := by exact_mod_cast hAL_W
    linarith
  refine ⟨hdQ, hslopeQ, hAL_W, hAL_Q, ?_⟩
  intro N_V d_V hNWV hdWV hmaxV
  have hq_le : (N_V - N_W) * (d_U - d_W) ≤ (N_U - N_W) * (d_V - d_W) := by
    have hmul : ((N_V - N_W) * (d_U - d_W)) * d_U ≤ ((N_U - N_W) * (d_V - d_W)) * d_U := by
      zify [hNWV, hdWV, hNWU, le_of_lt hdWU]
      have h1 : (N_W : ℤ) * (d_U : ℤ) = (N_U : ℤ) * (d_W : ℤ) := by exact_mod_cast hslopeW
      have h2 : (N_V : ℤ) * (d_U : ℤ) ≤ (N_U : ℤ) * (d_V : ℤ) := by exact_mod_cast hmaxV
      have h3 : (0 : ℤ) ≤ (d_U : ℤ) - (d_W : ℤ) := by omega
      nlinarith
    exact Nat.le_of_mul_le_mul_right hmul hdU
  refine ⟨hq_le, ?_⟩
  intro hd_eq
  rw [hd_eq, Nat.sub_self, mul_zero] at hq_le
  have hzero : N_V - N_W = 0 := by
    rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hq_le) with h | h
    · exact h
    · omega
  omega

/-- Dimension squeeze for invariant subspaces (§2.3, eqs. (100–105)):
    `L * dimY ≤ dimW ≤ A * sumU ≤ L * dimY` forces every inequality to be an equality. -/
theorem invariant_subspace_dim_squeeze {A L dimY dimW sumU : ℕ}
    (h1 : L * dimY ≤ dimW) (h2 : dimW ≤ A * sumU) (h3 : A * sumU ≤ L * dimY) :
    L * dimY = dimW ∧ dimW = A * sumU ∧ A * sumU = L * dimY := by
  omega

/-- Leading `k × k` trace-Hankel matrix `H_{i,j} = ∑_{a} d_a * λ_a^{i+j}` over any commutative
    ring `R` (§2.3, line 111). -/
def traceHankel {R : Type*} [CommRing R] {k : ℕ} (lam mult : Fin k → R) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => ∑ a : Fin k, mult a * (lam a) ^ (i.val + j.val)

/-- Pure symmetric (non-Hermitian) Vandermonde factorization over any commutative ring `R`:
    `traceHankel lam mult = (vandermonde lam)ᵀ * diagonal mult * vandermonde lam`. -/
theorem trace_hankel_eq_vandermonde_mul {R : Type*} [CommRing R] {k : ℕ}
    (lam mult : Fin k → R) :
    traceHankel lam mult =
      (Matrix.vandermonde lam).transpose * Matrix.diagonal mult * Matrix.vandermonde lam := by
  ext i j
  simp only [traceHankel, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Matrix.vandermonde_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [pow_add]
  ring

/-- Leading `k × k` principal minor of the trace-Hankel matrix (§2.3, line 111):
    over ANY integral domain `R` (in particular `ℂ`, with no complex conjugation),
    `det (traceHankel lam mult) = (det (vandermonde lam))² * ∏ a, mult a`, which is nonzero
    whenever the `k` eigenvalues `lam` are pairwise distinct and every multiplicity `mult a ≠ 0`. -/
theorem trace_hankel_leading_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    {lam mult : Fin k → R} (hlam : Function.Injective lam) (hmult : ∀ a, mult a ≠ 0) :
    (traceHankel lam mult).det = (Matrix.vandermonde lam).det ^ 2 * ∏ a : Fin k, mult a ∧
    (traceHankel lam mult).det ≠ 0 := by
  have hdet_eq :
      (traceHankel lam mult).det = (Matrix.vandermonde lam).det ^ 2 * ∏ a : Fin k, mult a := by
    rw [trace_hankel_eq_vandermonde_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_diagonal]
    ring
  refine ⟨hdet_eq, ?_⟩
  rw [hdet_eq]
  have hv : (Matrix.vandermonde lam).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hlam
  have hm : (∏ a : Fin k, mult a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun a _ => hmult a)
  exact mul_ne_zero (pow_ne_zero 2 hv) hm

/-- Embedding invariance of minor nonvanishing (§2.3, line 111): any injective ring homomorphism
    `f : F →+* K` (such as a field embedding `F ↪ ℂ`) preserves `det ≠ 0` of every square matrix. -/
theorem embedding_preserves_det_ne_zero {F K : Type*} [CommRing F] [CommRing K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : F →+* K) (hf : Function.Injective f) (M : Matrix ι ι F) :
    (M.map f).det ≠ 0 ↔ M.det ≠ 0 := by
  change (f.mapMatrix M).det ≠ 0 ↔ M.det ≠ 0
  rw [← RingHom.map_det f M]
  exact not_congr (map_eq_zero_iff f hf)


/-! ## Section 3 & 9.1: Universal Box & Weighted-Window Divmod Bounds -/

/-- Tight exponent range in §3 (line 140): after clearing denominators by `M₁ = ∏ z_i^{J₁+D}`,
    every shifted coordinate lies in `[0, J₁ + 3D]` (sharpening the draft's `2J₁ + 3D`). -/
theorem section3_box_divmod_bounds {D J1 α lam s : ℕ} {eps : ℤ}
    (hα : α ≤ D) (hlam : lam ≤ D) (hs : s ≤ J1) (heps : eps = 1 ∨ eps = -1) :
    let num : ℤ := (α : ℤ) - (lam : ℤ) * eps - (s : ℤ) + (J1 : ℤ) + (D : ℤ)
    0 ≤ num ∧ num ≤ (J1 : ℤ) + 3 * (D : ℤ) := by
  dsimp only
  rcases heps with rfl | rfl <;> omega

/-- Universal sharp weighted-box divmod bounds (§9.1, line 347): for ALL `K : ℕ`, `D ≥ 1`, and
    real `R ≥ 1`, with `width = ⌈D * R⌉₊` and `cut = ⌈K * D * R⌉₊`, we have `D ≤ width`,
    `cut ≤ K * width`, every shifted exponent lies in `[0, cut + 2D + width]`, and the quotient
    modulo `width + 1` satisfies `q ≤ K + 2` (completely independent of `R` and `D`). -/
theorem weighted_box_divmod_bounds {K D α lam s : ℕ} {R : ℝ} {eps : ℤ}
    (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hα : α ≤ Nat.ceil ((D : ℝ) * R))
    (hlam : lam ≤ D)
    (hs : s ≤ Nat.ceil ((K : ℝ) * (D : ℝ) * R))
    (heps : eps = 1 ∨ eps = -1) :
    let width : ℕ := Nat.ceil ((D : ℝ) * R)
    let cut : ℕ := Nat.ceil ((K : ℝ) * (D : ℝ) * R)
    let num : ℤ := (α : ℤ) - (lam : ℤ) * eps - (s : ℤ) + (cut : ℤ) + (D : ℤ)
    D ≤ width ∧
    cut ≤ K * width ∧
    0 ≤ num ∧
    num ≤ (cut : ℤ) + 2 * (D : ℤ) + (width : ℤ) ∧
    num ≤ ((K + 3 : ℕ) : ℤ) * (width : ℤ) ∧
    num.toNat / (width + 1) ≤ K + 2 := by
  set width : ℕ := Nat.ceil ((D : ℝ) * R)
  set cut : ℕ := Nat.ceil ((K : ℝ) * (D : ℝ) * R)
  set num : ℤ := (α : ℤ) - (lam : ℤ) * eps - (s : ℤ) + (cut : ℤ) + (D : ℤ)
  have hD_le_DR : (D : ℝ) ≤ (D : ℝ) * R := by
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := by positivity
    nlinarith
  have hD_le_w : D ≤ width := by
    have h1 : (D : ℝ) ≤ (width : ℝ) := hD_le_DR.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hcut_le : cut ≤ K * width := by
    refine Nat.ceil_le.mpr ?_
    have h1 : (D : ℝ) * R ≤ (width : ℝ) := Nat.le_ceil _
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have hmul : (K : ℝ) * ((D : ℝ) * R) ≤ (K : ℝ) * (width : ℝ) :=
      mul_le_mul_of_nonneg_left h1 hK0
    push_cast
    linarith
  have h0_le : 0 ≤ num := by
    dsimp only [num]
    rcases heps with rfl | rfl <;> omega
  have hnum_le1 : num ≤ (cut : ℤ) + 2 * (D : ℤ) + (width : ℤ) := by
    dsimp only [num]
    rcases heps with rfl | rfl <;> omega
  have hnum_le2 : num ≤ ((K + 3 : ℕ) : ℤ) * (width : ℤ) := by
    have hcut_z : (cut : ℤ) ≤ (K : ℤ) * (width : ℤ) := by exact_mod_cast hcut_le
    have hD_z : (D : ℤ) ≤ (width : ℤ) := by exact_mod_cast hD_le_w
    push_cast
    linarith
  have hq_le : num.toNat / (width + 1) ≤ K + 2 := by
    have htoNat_lt : num.toNat < (K + 3) * (width + 1) := by
      have htoNat_le : num.toNat ≤ (K + 3) * width := by
        have h1 : (num.toNat : ℤ) = num := Int.toNat_of_nonneg h0_le
        have h2 : (num.toNat : ℤ) ≤ ((K + 3 : ℕ) : ℤ) * (width : ℤ) := by linarith
        exact_mod_cast h2
      have hK3_pos : 0 < K + 3 := by omega
      calc
        num.toNat ≤ (K + 3) * width := htoNat_le
        _ < (K + 3) * width + (K + 3) := by omega
        _ = (K + 3) * (width + 1) := by ring
    have hdiv_lt : num.toNat / (width + 1) < K + 3 :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos width)).mpr (by simpa [mul_comm] using htoNat_lt)
    omega
  exact ⟨hD_le_w, hcut_le, h0_le, hnum_le1, hnum_le2, hq_le⟩

/-- Variable-window truncation and box-side logarithm bounds (§9.1, line 347):
    with `R = T / lz` (`0 < lz ≤ T`, `D ≥ 1`), `J_i = ⌈K D R⌉₊` and `D_i = ⌈D R⌉₊` satisfy
    `K D T ≤ J_i * lz` and `D_i * lz ≤ 2 D T`. -/
theorem weighted_box_log_bounds {K D : ℕ} {T lz : ℝ}
    (hD : 1 ≤ D) (hlz_pos : 0 < lz) (hlz_le : lz ≤ T) :
    let R : ℝ := T / lz
    (K : ℝ) * (D : ℝ) * T ≤ (Nat.ceil ((K : ℝ) * (D : ℝ) * R) : ℝ) * lz ∧
    (Nat.ceil ((D : ℝ) * R) : ℝ) * lz ≤ 2 * (D : ℝ) * T := by
  dsimp only
  have hT_pos : 0 < T := lt_of_lt_of_le hlz_pos hlz_le
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  constructor
  · have h1 : (K : ℝ) * (D : ℝ) * (T / lz) ≤ (Nat.ceil ((K : ℝ) * (D : ℝ) * (T / lz)) : ℝ) :=
      Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 hlz_pos.le
    have heq : (K : ℝ) * (D : ℝ) * (T / lz) * lz = (K : ℝ) * (D : ℝ) * T := by
      field_simp [hlz_pos.ne']
    linarith
  · have hDR_nonneg : 0 ≤ (D : ℝ) * (T / lz) := by positivity
    have h1 : (Nat.ceil ((D : ℝ) * (T / lz)) : ℝ) < (D : ℝ) * (T / lz) + 1 :=
      Nat.ceil_lt_add_one hDR_nonneg
    have h2 : (Nat.ceil ((D : ℝ) * (T / lz)) : ℝ) * lz ≤ ((D : ℝ) * (T / lz) + 1) * lz :=
      mul_le_mul_of_nonneg_right h1.le hlz_pos.le
    have heq : ((D : ℝ) * (T / lz) + 1) * lz = (D : ℝ) * T + lz := by
      field_simp [hlz_pos.ne']
    have hT_le_DT : T ≤ (D : ℝ) * T := by nlinarith
    linarith

/-- Section 9 exponent gain identity and `θ < 1/4` threshold (§9, eq. (14)). -/
theorem section9_exponent_gain (θ : ℝ) :
    1 - (1 - 4 * θ) / 10 = 9 / 10 + (2 / 5) * θ ∧
    (0 < (1 - 4 * θ) / 10 ↔ θ < 1 / 4) := by
  constructor
  · ring
  · constructor <;> intro h <;> linarith


/-! ## Section 4, 5 & 6: Binomial Shift, Leibniz Integrality & Wronskian Order -/

/-- Exact `ℓ¹`-norm identity for the falling binomial factor `y/i * ∏_{j=1}^{i-1} (1 - y/j)`
    (§4, line 187): `(1 / i) * ∏_{j=1}^{i-1} (1 + 1 / j) = 1` for every `i ≥ 1`. -/
theorem binomial_shift_abs_sum_eq_one {i : ℕ} (hi : 1 ≤ i) :
    ((1 : ℝ) / (i : ℝ)) * (∏ j ∈ Finset.Ico 1 i, (1 + (1 : ℝ) / (j : ℝ))) = 1 := by
  have hprod : ∏ j ∈ Finset.Ico 1 i, (1 + (1 : ℝ) / (j : ℝ)) = (i : ℝ) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.prod_insert (by simp), ih]
      push_cast
      field_simp [hk_pos.ne']
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  rw [hprod]
  field_simp [hi_pos.ne']

/-- Factorial divisibility for iterated Leibniz derivatives (§5, eq. (218)):
    `(j - q)! ∣ n!` whenever `q ≤ j ≤ n`. -/
theorem leibniz_iterated_integrality {q j n : ℕ} (hjn : j ≤ n) :
    (j - q).factorial ∣ n.factorial :=
  Nat.factorial_dvd_factorial (by omega)

/-- Iterated Leibniz derivative bound by `(D + 1)^v * exp m` (§6, eq. (226)). -/
theorem leibniz_deriv_exp_bound (v n : ℕ) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m) :
    ∑ q ∈ Finset.range (v + 1),
      (Nat.choose v q : ℝ) * D ^ (v - q) *
        (∑ j ∈ Finset.Icc q n, m ^ (j - q) / ((j - q).factorial : ℝ)) ≤
      (D + 1) ^ v * Real.exp m := by
  have hinner : ∀ q : ℕ,
      ∑ j ∈ Finset.Icc q n, m ^ (j - q) / ((j - q).factorial : ℝ) ≤ Real.exp m := by
    intro q
    by_cases hqn : q ≤ n
    · have hreindex :
          ∑ j ∈ Finset.Icc q n, m ^ (j - q) / ((j - q).factorial : ℝ) =
            ∑ r ∈ Finset.range (n - q + 1), m ^ r / (r.factorial : ℝ) := by
        refine Finset.sum_bij (fun j _ => j - q) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_range]; omega
        · intro j1 hj1 j2 hj2 heq
          rw [Finset.mem_Icc] at hj1 hj2; omega
        · intro r hr
          rw [Finset.mem_range] at hr
          exact ⟨r + q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rfl
      rw [hreindex]
      exact Real.sum_le_exp_of_nonneg hm (n - q + 1)
    · have hemp : Finset.Icc q n = ∅ := Finset.Icc_eq_empty hqn
      rw [hemp, Finset.sum_empty]
      exact (Real.exp_pos m).le
  calc
    ∑ q ∈ Finset.range (v + 1),
        (Nat.choose v q : ℝ) * D ^ (v - q) *
          (∑ j ∈ Finset.Icc q n, m ^ (j - q) / ((j - q).factorial : ℝ))
        ≤ ∑ q ∈ Finset.range (v + 1),
            (Nat.choose v q : ℝ) * D ^ (v - q) * Real.exp m := by
      refine Finset.sum_le_sum (fun q _ => ?_)
      exact mul_le_mul_of_nonneg_left (hinner q) (by positivity)
    _ = (∑ q ∈ Finset.range (v + 1), (Nat.choose v q : ℝ) * D ^ (v - q)) * Real.exp m := by
      rw [Finset.sum_mul]
    _ = (D + 1) ^ v * Real.exp m := by
      congr 1
      rw [add_comm D 1, add_pow]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [one_pow, one_mul, mul_comm]

/-- Wronskian slope lower bound (§5, eqs. (205–207)):
    `r' * (u - l + 1) ≤ l * n` with `u ≥ (1 - η) ρ n - 1`, `η = 1 / (100 (D + 1) r²)`,
    `ρ ≤ D + 1`, and `(l + 1) * (2 r²) < n` forces `ρ - 1 / r² < l / r'`. -/
theorem wronskian_slope_margin {r' n r D l : ℕ} {u ρ : ℝ}
    (hr' : 0 < r') (hn : 0 < n) (hr : 0 < r)
    (hwr : (r' : ℝ) * (u - (l : ℝ) + 1) ≤ (l : ℝ) * (n : ℝ))
    (hu : (1 - (1 : ℝ) / (100 * ((D : ℝ) + 1) * (r : ℝ) ^ 2)) * ρ * (n : ℝ) - 1 ≤ u)
    (hρ_le : ρ ≤ (D : ℝ) + 1)
    (hn_big : ((l : ℝ) + 1) * (2 * (r : ℝ) ^ 2) < (n : ℝ)) :
    ρ - (1 : ℝ) / ((r : ℝ) ^ 2) < (l : ℝ) / (r' : ℝ) := by
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hstep1 : (u - (l : ℝ) + 1) / (n : ℝ) ≤ (l : ℝ) / (r' : ℝ) := by
    rw [div_le_div_iff₀ hn_pos hr'_pos]
    linarith
  have hηρ : ρ / (100 * ((D : ℝ) + 1) * (r : ℝ) ^ 2) ≤ (1 : ℝ) / (100 * (r : ℝ) ^ 2) := by
    have hden1 : (0 : ℝ) < 100 * ((D : ℝ) + 1) * (r : ℝ) ^ 2 := by positivity
    have hden2 : (0 : ℝ) < 100 * (r : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith
  have hln : ((l : ℝ) + 1) / (n : ℝ) < (1 : ℝ) / (2 * (r : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ hn_pos (by positivity)]
    linarith
  have hstep2 : ρ - ρ / (100 * ((D : ℝ) + 1) * (r : ℝ) ^ 2) - ((l : ℝ) + 1) / (n : ℝ) ≤
      (u - (l : ℝ) + 1) / (n : ℝ) := by
    have hnum :
        (ρ - ρ / (100 * ((D : ℝ) + 1) * (r : ℝ) ^ 2)) * (n : ℝ) - ((l : ℝ) + 1) ≤
          u - (l : ℝ) + 1 := by
      have heq : (1 - (1 : ℝ) / (100 * ((D : ℝ) + 1) * (r : ℝ) ^ 2)) * ρ * (n : ℝ) =
          (ρ - ρ / (100 * ((D : ℝ) + 1) * (r : ℝ) ^ 2)) * (n : ℝ) := by ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hn_pos.le
    have hrw :
        ((ρ - ρ / (100 * ((D : ℝ) + 1) * (r : ℝ) ^ 2)) * (n : ℝ) - ((l : ℝ) + 1)) / (n : ℝ) =
          ρ - ρ / (100 * ((D : ℝ) + 1) * (r : ℝ) ^ 2) - ((l : ℝ) + 1) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hmargin : (1 : ℝ) / (100 * (r : ℝ) ^ 2) + (1 : ℝ) / (2 * (r : ℝ) ^ 2) ≤
      (1 : ℝ) / ((r : ℝ) ^ 2) := by
    have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    have heq : (1 : ℝ) / (100 * (r : ℝ) ^ 2) + (1 : ℝ) / (2 * (r : ℝ) ^ 2) =
        (51 / 100 : ℝ) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
      field_simp [hr2.ne']
      ring
    rw [heq]
    have hinv_pos : (0 : ℝ) < (1 : ℝ) / ((r : ℝ) ^ 2) := by positivity
    linarith
  linarith


/-! ## Section 8 & 9.2: Five-Column Determinant, `R_Ω` Division Bound & Monomial-Basis Bridge -/

/-- Exact column-rescaling identity (§8, line 303):
    `(2 v)^i (2 u)^j = v^{D₀} * (2^{i+j} λ^{-j}) * (v⁻¹)^{D₀ - i - j} * (λ u v⁻¹)^j`. -/
theorem five_col_rescaling_identity {K : Type*} [Field K] {v u lam : K}
    (hv : v ≠ 0) (hlam : lam ≠ 0) {i j D0 : ℕ} (hij : i + j ≤ D0) :
    (2 * v) ^ i * (2 * u) ^ j =
      v ^ D0 * (2 ^ (i + j) * lam⁻¹ ^ j) * (v⁻¹) ^ (D0 - i - j) * (lam * u * v⁻¹) ^ j := by
  have hsplit : D0 = (D0 - i - j) + i + j := by omega
  have hvD : v ^ D0 = v ^ (D0 - i - j) * v ^ i * v ^ j := by
    rw [← pow_add, ← pow_add, ← hsplit]
  rw [hvD, pow_add, mul_pow, mul_pow, mul_pow, mul_pow]
  have hvv : v ^ (D0 - i - j) * (v⁻¹) ^ (D0 - i - j) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hv, one_pow]
  have hvj : v ^ j * (v⁻¹) ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hv, one_pow]
  have hll : lam⁻¹ ^ j * lam ^ j = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hlam, one_pow]
  calc
    2 ^ i * v ^ i * (2 ^ j * u ^ j)
        = (2 ^ i * 2 ^ j) * v ^ i * u ^ j * 1 * 1 * 1 := by ring
    _ = (2 ^ i * 2 ^ j) * v ^ i * u ^ j *
          (v ^ (D0 - i - j) * (v⁻¹) ^ (D0 - i - j)) * (v ^ j * (v⁻¹) ^ j) *
          (lam⁻¹ ^ j * lam ^ j) := by rw [hvv, hvj, hll]
    _ = v ^ (D0 - i - j) * v ^ i * v ^ j * (2 ^ i * 2 ^ j * lam⁻¹ ^ j) *
          (v⁻¹) ^ (D0 - i - j) * (lam ^ j * u ^ j * (v⁻¹) ^ j) := by ring

/-- Universal five-column determinant exponent margin (§8 eq. (306) & §9.2 item 2):
    for EVERY real `0 < τ ≤ 1` and EVERY integer `q ≥ 200 / τ`,
    `30 q / τ + 1.01 * 5 q (q + 3) + 7 q² < choose (5 q) 2`, leaving an explicit `-7 q² log Y`
    negative margin (covers both fixed `τ` in §8 and `τ_eff = τ / (2 L(S))` in §9.2). -/
theorem five_col_det_margin {τ : ℝ} {q : ℕ}
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (hq : 200 / τ ≤ (q : ℝ)) :
    30 * (q : ℝ) / τ + (101 / 100 : ℝ) * 5 * (q : ℝ) * ((q : ℝ) + 3) + 7 * (q : ℝ) ^ 2 <
      ((Nat.choose (5 * q) 2 : ℕ) : ℝ) := by
  have hq200 : (200 : ℝ) ≤ (q : ℝ) := by
    have h200 : (200 : ℝ) ≤ 200 / τ := by
      rw [le_div_iff₀ hτ_pos]
      linarith
    linarith
  have h1_tau : 30 * (q : ℝ) / τ ≤ (3 / 20 : ℝ) * (q : ℝ) ^ 2 := by
    have hmul : 200 ≤ (q : ℝ) * τ := (div_le_iff₀ hτ_pos).mp hq
    have h1 : 30 * (q : ℝ) ≤ (3 / 20 : ℝ) * (q : ℝ) ^ 2 * τ := by nlinarith
    exact (div_le_iff₀ hτ_pos).mpr h1
  have hch_nat : 2 * Nat.choose (5 * q) 2 = 5 * q * (5 * q - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ 5 * q * (5 * q - 1) := Nat.even_mul_pred_self (5 * q) |>.two_dvd
    exact Nat.mul_div_cancel' heven
  have hq1 : 1 ≤ 5 * q := by
    have : (200 : ℕ) ≤ q := by exact_mod_cast hq200
    omega
  have hch_real : ((Nat.choose (5 * q) 2 : ℕ) : ℝ) = (25 / 2 : ℝ) * (q : ℝ) ^ 2 - (5 / 2 : ℝ) * (q : ℝ) := by
    have h1 : (2 : ℝ) * ((Nat.choose (5 * q) 2 : ℕ) : ℝ) =
        (5 * (q : ℝ)) * (5 * (q : ℝ) - 1) := by
      have hcast : ((2 * Nat.choose (5 * q) 2 : ℕ) : ℝ) = ((5 * q * (5 * q - 1) : ℕ) : ℝ) := by
        exact_mod_cast hch_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1] at hcast
      push_cast at hcast ⊢
      linarith
    linarith
  rw [hch_real]
  nlinarith

/-- Window node spacing lower bound (§8 line 311 & §9.2 item 2): if `0 < v₁, v₂`, `1 ≤ |v₁ - v₂|`,
    and `v₁ * v₂ < Y202`, then `Y202⁻¹ < |v₁⁻¹ - v₂⁻¹|`. -/
theorem node_spacing_lower_bound {v1 v2 Y202 : ℝ}
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hsep : 1 ≤ |v1 - v2|) (hprod : v1 * v2 < Y202) :
    Y202⁻¹ < |v1⁻¹ - v2⁻¹| := by
  have hY : 0 < Y202 := lt_trans (mul_pos hv1 hv2) hprod
  have heq : |v1⁻¹ - v2⁻¹| = |v1 - v2| / (v1 * v2) := by
    have h1 : v1⁻¹ - v2⁻¹ = (v2 - v1) / (v1 * v2) := by
      field_simp [hv1.ne', hv2.ne']
    rw [h1, abs_div, abs_sub_comm, abs_of_pos (mul_pos hv1 hv2)]
  rw [heq, inv_eq_one_div]
  calc
    1 / Y202 < 1 / (v1 * v2) := one_div_lt_one_div_of_lt (mul_pos hv1 hv2) hprod
    _ ≤ |v1 - v2| / (v1 * v2) := div_le_div_of_nonneg_right hsep (mul_pos hv1 hv2).le

/-- Helper: express `(P * R).coeff n` as `∑ r ∈ range (n + 1), P.coeff (n - r) * R.coeff r`. -/
private lemma poly_coeff_mul_range {R : Type*} [Semiring R] (p q : Polynomial R) (n : ℕ) :
    (p * q).coeff n = ∑ r ∈ Finset.range (n + 1), p.coeff (n - r) * q.coeff r := by
  rw [Polynomial.coeff_mul]
  refine (Finset.sum_bij (fun r _ => (n - r, r)) ?_ ?_ ?_ ?_).symm
  · intro r hr
    rw [Finset.mem_range] at hr
    exact Finset.mem_antidiagonal.mpr (by omega)
  · intro r1 _ r2 _ heq
    exact (Prod.mk.inj heq).2
  · intro x hx
    have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    refine ⟨x.2, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext (by omega) rfl
  · intro r _; rfl

/-- Zero-amplification monic polynomial division bound (§9.2 item 2, GAP-2 repair):
    if `Q = S₀ * Ω + I` with `deg I < M₀`, `Ω = X^{M₀} + R_Ω` monic of degree `M₀`,
    `‖R_Ω‖₁ = ∑_{r < M₀} |Ω.coeff r| ≤ eps < 1`, and `‖Q‖_∞ ≤ B`, then:
    1. `‖S₀‖_∞ ≤ B / (1 - eps)` (completely independent of `deg Q`!), and
    2. for every `k < M₀`, `|Q.coeff k - I.coeff k| ≤ (eps / (1 - eps)) * B`. -/
theorem monic_div_coeff_bounds {Q S0 I Ω : Polynomial ℝ} {M0 : ℕ} {eps B : ℝ}
    (hdiv : Q = S0 * Ω + I)
    (hI : ∀ k, M0 ≤ k → I.coeff k = 0)
    (hΩ_monic : Ω.coeff M0 = 1)
    (hΩ_deg : ∀ k, M0 < k → Ω.coeff k = 0)
    (heps_lt : eps < 1)
    (hΩ_tail : ∑ r ∈ Finset.range M0, |Ω.coeff r| ≤ eps)
    (hB_nonneg : 0 ≤ B) (hQ : ∀ k, |Q.coeff k| ≤ B) :
    (∀ t, |S0.coeff t| ≤ B / (1 - eps)) ∧
    (∀ k < M0, |Q.coeff k - I.coeff k| ≤ (eps / (1 - eps)) * B) := by
  have h1e_pos : 0 < 1 - eps := by linarith
  have hB1e_nonneg : 0 ≤ B / (1 - eps) := div_nonneg hB_nonneg h1e_pos.le
  have hrec : ∀ t : ℕ,
      S0.coeff t =
        Q.coeff (t + M0) - ∑ r ∈ Finset.range M0, S0.coeff (t + M0 - r) * Ω.coeff r := by
    intro t
    have hq : Q.coeff (t + M0) = (S0 * Ω).coeff (t + M0) := by
      rw [hdiv, Polynomial.coeff_add, hI (t + M0) (by omega), add_zero]
    rw [hq, poly_coeff_mul_range]
    have hsub :
        ∑ r ∈ Finset.range (t + M0 + 1), S0.coeff (t + M0 - r) * Ω.coeff r =
          ∑ r ∈ Finset.range (M0 + 1), S0.coeff (t + M0 - r) * Ω.coeff r := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
      intro r _ hr_not
      rw [Finset.mem_range] at hr_not
      rw [hΩ_deg r (by omega), mul_zero]
    rw [hsub, Finset.sum_range_succ, Nat.add_sub_cancel, hΩ_monic, mul_one]
    ring
  have hS0 : ∀ t, |S0.coeff t| ≤ B / (1 - eps) := by
    set N := S0.natDegree
    suffices haux : ∀ d : ℕ, ∀ t : ℕ, N + 1 - t ≤ d → |S0.coeff t| ≤ B / (1 - eps) by
      intro t
      exact haux (N + 1 - t) t le_rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t htd
      by_cases htN : N < t
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt htN, abs_zero]
        exact hB1e_nonneg
      · rw [hrec t]
        have hsum_le :
            |∑ r ∈ Finset.range M0, S0.coeff (t + M0 - r) * Ω.coeff r| ≤
              (B / (1 - eps)) * eps := by
          calc
            |∑ r ∈ Finset.range M0, S0.coeff (t + M0 - r) * Ω.coeff r|
                ≤ ∑ r ∈ Finset.range M0, |S0.coeff (t + M0 - r) * Ω.coeff r| :=
              Finset.abs_sum_le_sum_abs _ _
            _ = ∑ r ∈ Finset.range M0, |S0.coeff (t + M0 - r)| * |Ω.coeff r| := by
              refine Finset.sum_congr rfl (fun r _ => abs_mul _ _)
            _ ≤ ∑ r ∈ Finset.range M0, (B / (1 - eps)) * |Ω.coeff r| := by
              refine Finset.sum_le_sum (fun r hr => ?_)
              rw [Finset.mem_range] at hr
              have hlt : N + 1 - (t + M0 - r) < d := by omega
              have hih := ih (N + 1 - (t + M0 - r)) hlt (t + M0 - r) le_rfl
              exact mul_le_mul_of_nonneg_right hih (abs_nonneg _)
            _ = (B / (1 - eps)) * ∑ r ∈ Finset.range M0, |Ω.coeff r| := by
              rw [← Finset.mul_sum]
            _ ≤ (B / (1 - eps)) * eps :=
              mul_le_mul_of_nonneg_left hΩ_tail hB1e_nonneg
        calc
          |Q.coeff (t + M0) - ∑ r ∈ Finset.range M0, S0.coeff (t + M0 - r) * Ω.coeff r|
              ≤ |Q.coeff (t + M0)| + |∑ r ∈ Finset.range M0, S0.coeff (t + M0 - r) * Ω.coeff r| :=
            abs_sub _ _
          _ ≤ B + (B / (1 - eps)) * eps := add_le_add (hQ (t + M0)) hsum_le
          _ = B / (1 - eps) := by field_simp [h1e_pos.ne']; ring
  refine ⟨hS0, ?_⟩
  intro k hk
  have hdiff : Q.coeff k - I.coeff k = (S0 * Ω).coeff k := by
    rw [hdiv, Polynomial.coeff_add]; ring
  rw [hdiff, poly_coeff_mul_range]
  calc
    |∑ r ∈ Finset.range (k + 1), S0.coeff (k - r) * Ω.coeff r|
        ≤ ∑ r ∈ Finset.range (k + 1), |S0.coeff (k - r) * Ω.coeff r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range (k + 1), |S0.coeff (k - r)| * |Ω.coeff r| := by
      refine Finset.sum_congr rfl (fun r _ => abs_mul _ _)
    _ ≤ ∑ r ∈ Finset.range (k + 1), (B / (1 - eps)) * |Ω.coeff r| := by
      refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hS0 (k - r)) (abs_nonneg _))
    _ = (B / (1 - eps)) * ∑ r ∈ Finset.range (k + 1), |Ω.coeff r| := by
      rw [← Finset.mul_sum]
    _ ≤ (B / (1 - eps)) * ∑ r ∈ Finset.range M0, |Ω.coeff r| := by
      refine mul_le_mul_of_nonneg_left ?_ hB1e_nonneg
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => abs_nonneg _)
    _ ≤ (B / (1 - eps)) * eps := mul_le_mul_of_nonneg_left hΩ_tail hB1e_nonneg
    _ = (eps / (1 - eps)) * B := by ring

/-- Helper induction step for `nodal_poly_tail_l1_bound` with an abstract polynomial `P`. -/
private lemma poly_mul_linear_tail_step (P : Polynomial ℝ) (m : ℕ) {a c : ℝ}
    (hc : 0 ≤ c) (ha : |a| ≤ c)
    (hpmonic : P.coeff m = 1) (hpdeg : ∀ k, m < k → P.coeff k = 0)
    (hptail : ∑ r ∈ Finset.range m, |P.coeff r| ≤ (1 + c) ^ m - 1) :
    (P * (Polynomial.X - Polynomial.C a)).coeff (m + 1) = 1 ∧
    (∀ k, m + 1 < k → (P * (Polynomial.X - Polynomial.C a)).coeff k = 0) ∧
    ∑ r ∈ Finset.range (m + 1), |(P * (Polynomial.X - Polynomial.C a)).coeff r| ≤
      (1 + c) ^ (m + 1) - 1 := by
  have hcoeff : ∀ k : ℕ,
      (P * (Polynomial.X - Polynomial.C a)).coeff k =
        (if k = 0 then 0 else P.coeff (k - 1)) - a * P.coeff k := by
    intro k
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
    cases k with
    | zero => simp [mul_comm]
    | succ k' => simp [mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff (m + 1)]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [hpmonic, hpdeg (m + 1) (by omega), mul_zero, sub_zero]
  · intro k hk
    rw [hcoeff k]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ite_false]
    rw [hpdeg (k - 1) (by omega), hpdeg k (by omega), mul_zero, sub_zero]
  · set Q : Polynomial ℝ := P * (Polynomial.X - Polynomial.C a)
    have hstep :
        ∑ r ∈ Finset.range (m + 2), |Q.coeff r| ≤
          (∑ r ∈ Finset.range (m + 2), if r = 0 then 0 else |P.coeff (r - 1)|) +
          (∑ r ∈ Finset.range (m + 2), |a| * |P.coeff r|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun r _ => ?_)
      have hr := hcoeff r
      change |Q.coeff r| ≤ _
      rw [show Q.coeff r = (if r = 0 then 0 else P.coeff (r - 1)) - a * P.coeff r from hr]
      have htri := abs_sub (if r = 0 then 0 else P.coeff (r - 1)) (a * P.coeff r)
      have h1 : |if r = 0 then 0 else P.coeff (r - 1)| =
          if r = 0 then 0 else |P.coeff (r - 1)| := by split_ifs <;> simp
      rw [h1, abs_mul] at htri
      exact htri
    have h1 :
        (∑ r ∈ Finset.range (m + 2), if r = 0 then 0 else |P.coeff (r - 1)|) =
          ∑ r ∈ Finset.range (m + 1), |P.coeff r| := by
      rw [Finset.sum_range_succ']
      simp
    have h2 :
        (∑ r ∈ Finset.range (m + 2), |a| * |P.coeff r|) =
          |a| * ∑ r ∈ Finset.range (m + 1), |P.coeff r| := by
      rw [Finset.sum_range_succ, hpdeg (m + 1) (by omega), abs_zero, mul_zero, add_zero,
        ← Finset.mul_sum]
    rw [h1, h2] at hstep
    have hnonneg : 0 ≤ ∑ r ∈ Finset.range (m + 1), |P.coeff r| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hprev_all : ∑ r ∈ Finset.range (m + 1), |P.coeff r| ≤ (1 + c) ^ m := by
      rw [Finset.sum_range_succ, hpmonic, abs_one]
      exact le_sub_iff_add_le.mp hptail
    have htop_eq : |Q.coeff (m + 1)| = 1 := by
      have hr := hcoeff (m + 1)
      change |Q.coeff (m + 1)| = 1
      rw [show Q.coeff (m + 1) =
        (if m + 1 = 0 then 0 else P.coeff (m + 1 - 1)) - a * P.coeff (m + 1) from hr]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hpmonic, hpdeg (m + 1) (by omega), mul_zero, sub_zero, abs_one]
    have hsplit :
        ∑ r ∈ Finset.range (m + 2), |Q.coeff r| =
          (∑ r ∈ Finset.range (m + 1), |Q.coeff r|) + 1 := by
      rw [Finset.sum_range_succ, htop_eq]
    rw [hsplit] at hstep
    generalize hS : ∑ r ∈ Finset.range (m + 1), |P.coeff r| = S at hstep hnonneg hprev_all
    generalize hT : ∑ r ∈ Finset.range (m + 1), |Q.coeff r| = T at hstep ⊢
    have h1a : 1 + |a| ≤ 1 + c := add_le_add (le_refl 1) ha
    have hmul1 : (1 + |a|) * S ≤ (1 + c) * S := mul_le_mul_of_nonneg_right h1a hnonneg
    have hmul2 : (1 + c) * S ≤ (1 + c) * (1 + c) ^ m :=
      mul_le_mul_of_nonneg_left hprev_all (by linarith)
    have hpow : (1 + c) * (1 + c) ^ m = (1 + c) ^ (m + 1) := (pow_succ' (1 + c) m).symm
    linarith

/-- Exact `ℓ¹`-tail bound for the monic nodal polynomial `Ω(X) = ∏_{i < M₀} (X - w_i)` (§9.2):
    if `|w_i| ≤ c` for all `i` (`0 ≤ c`), then `Ω` is monic of degree `M₀` and
    `∑_{r < M₀} |Ω.coeff r| ≤ (1 + c)^{M₀} - 1`. -/
theorem nodal_poly_tail_l1_bound :
    ∀ (M0 : ℕ) (w : Fin M0 → ℝ) {c : ℝ}, 0 ≤ c → (∀ i, |w i| ≤ c) →
      let Ω : Polynomial ℝ := ∏ i : Fin M0, (Polynomial.X - Polynomial.C (w i))
      Ω.coeff M0 = 1 ∧
      (∀ k, M0 < k → Ω.coeff k = 0) ∧
      ∑ r ∈ Finset.range M0, |Ω.coeff r| ≤ (1 + c) ^ M0 - 1 := by
  intro M0
  induction M0 with
  | zero =>
    intro w c _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.range_zero, Finset.sum_empty,
      pow_zero, sub_self, le_refl, and_true]
    refine ⟨by simp, fun k hk => ?_⟩
    rw [Polynomial.coeff_one]
    simp [Nat.ne_of_gt hk]
  | succ m ih =>
    intro w c hc hw
    have hprev := ih (fun i => w i.castSucc) hc (fun i => hw i.castSucc)
    dsimp only
    rw [Fin.prod_univ_castSucc]
    exact poly_mul_linear_tail_step _ m hc (hw (Fin.last m)) hprev.1 hprev.2.1 hprev.2.2

/-- Elementary algebraic inequality (§9.2 item 2):
    if `0 ≤ c` and `(m : ℝ) * c ≤ 1 / 2`, then `(1 + c)^m - 1 ≤ 2 * m * c`. -/
theorem one_add_pow_sub_one_le_two_mul {m : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hmc : (m : ℝ) * c ≤ 1 / 2) :
    (1 + c) ^ m - 1 ≤ 2 * (m : ℝ) * c := by
  cases m with
  | zero => simp
  | succ m' =>
    have hm1 : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m')
    have hc_le1 : c ≤ 1 := by nlinarith
    have hbern : ∀ k : ℕ, (k : ℝ) * c ≤ 1 → 1 - (k : ℝ) * c ≤ (1 - c) ^ k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev : 1 - (k : ℝ) * c ≤ (1 - c) ^ k := by
          apply ih
          push_cast at hk
          linarith
        have h1 : (1 - (k : ℝ) * c) * (1 - c) ≤ (1 - c) ^ k * (1 - c) :=
          mul_le_mul_of_nonneg_right hprev (by linarith)
        rw [pow_succ]
        push_cast
        nlinarith [sq_nonneg c]
    have hb : 1 - ((m' + 1 : ℕ) : ℝ) * c ≤ (1 - c) ^ (m' + 1) := hbern (m' + 1) (by linarith)
    have hprod : (1 + c) ^ (m' + 1) * (1 - ((m' + 1 : ℕ) : ℝ) * c) ≤ 1 := by
      calc
        (1 + c) ^ (m' + 1) * (1 - ((m' + 1 : ℕ) : ℝ) * c)
            ≤ (1 + c) ^ (m' + 1) * (1 - c) ^ (m' + 1) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (1 - c ^ 2) ^ (m' + 1) := by rw [← mul_pow]; congr 1; ring
        _ ≤ 1 ^ (m' + 1) := pow_le_pow_left₀ (by nlinarith) (by nlinarith) (m' + 1)
        _ = 1 := one_pow _
    have hmc_nonneg : 0 ≤ ((m' + 1 : ℕ) : ℝ) * c := by positivity
    have hpos : (1 / 2 : ℝ) ≤ 1 - ((m' + 1 : ℕ) : ℝ) * c := by linarith
    have hrhs_ge : (1 : ℝ) ≤ (1 + 2 * ((m' + 1 : ℕ) : ℝ) * c) * (1 - ((m' + 1 : ℕ) : ℝ) * c) := by
      nlinarith
    nlinarith

/-- Direct monomial-basis lifting of `Erdos288.Multiplicity.quadratic_multiplicity_bound`
    (§8 line 313 & §9.2 item 3): via the unitriangular binomial basis change
    `Φ(X)^j = ((Φ(X) - 1) + 1)^j`, every nonzero total-degree `≤ d` polynomial
    `P(X, Y) = ∑_{i+j ≤ d} p_{i,j} X^i Y^j` over any characteristic-0 field `K` (e.g. `ℂ`)
    has a nonzero `X^m` coefficient in `P(X, Φ(X))` at some `m ≤ 2 d²`. -/
theorem monomial_basis_multiplicity_bound {d : ℕ} (hd : 1 ≤ d)
    {K : Type*} [Field K] [CharZero K]
    (P : Erdos288.Multiplicity.Idx d → K) (hP : P ≠ 0) :
    ∃ m : ℕ, m ≤ 2 * d ^ 2 ∧
      (∑ v : Erdos288.Multiplicity.Idx d, P v *
        ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex v.val).1.val *
            Erdos288.Multiplicity.phiSeries ^ (ofLex v.val).2.val) : ℚ) : K)) ≠ 0 := by
  classical
  -- Construct transformed coefficients `Q (i, k) = ∑_{j=k}^{d-i} C(j, k) P (i, j)`
  let mkIdx : ∀ (i j : ℕ), i + j ≤ d → Erdos288.Multiplicity.Idx d :=
    fun i j hij => ⟨toLex (⟨i, by omega⟩, ⟨j, by omega⟩), by simpa using hij⟩
  let Q : Erdos288.Multiplicity.Idx d → K := fun u =>
    let i := (ofLex u.val).1.val
    let k := (ofLex u.val).2.val
    ∑ j ∈ Finset.Icc k (d - i),
      if h : i + j ≤ d then (Nat.choose j k : K) * P (mkIdx i j h) else 0
  -- Prove `Q ≠ 0` by picking an `i` with some nonzero `P (i, j)` and taking maximal such `j`
  have hQ_ne : Q ≠ 0 := by
    have hex : ∃ v : Erdos288.Multiplicity.Idx d, P v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hP (funext hall)
    obtain ⟨v0, hv0⟩ := hex
    set i0 := (ofLex v0.val).1.val
    set S : Finset ℕ :=
      (Finset.range (d - i0 + 1)).filter (fun j => ∃ h : i0 + j ≤ d, P (mkIdx i0 j h) ≠ 0)
    have hS_ne : S.Nonempty := by
      refine ⟨(ofLex v0.val).2.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
      · have := v0.property; omega
      · refine ⟨v0.property, ?_⟩
        have hmk : mkIdx i0 (ofLex v0.val).2.val v0.property = v0 := by
          apply Subtype.ext
          apply (Equiv.injective ofLex)
          ext <;> rfl
        rwa [hmk]
    set jmax := S.max' hS_ne
    have hjmax_mem : jmax ∈ S := Finset.max'_mem S hS_ne
    obtain ⟨_, hjmax_le, hPjmax⟩ := Finset.mem_filter.mp hjmax_mem
    intro hQ0
    have hval0 : Q (mkIdx i0 jmax hjmax_le) = 0 := congrFun hQ0 (mkIdx i0 jmax hjmax_le)
    have hsum_single :
        Q (mkIdx i0 jmax hjmax_le) = P (mkIdx i0 jmax hjmax_le) := by
      change (∑ j ∈ Finset.Icc jmax (d - i0),
          if h : i0 + j ≤ d then (Nat.choose j jmax : K) * P (mkIdx i0 j h) else 0) =
        P (mkIdx i0 jmax hjmax_le)
      rw [Finset.sum_eq_single jmax]
      · simp only [hjmax_le, dite_true, Nat.choose_self, Nat.cast_one, one_mul]
      · intro j hj hne
        rw [Finset.mem_Icc] at hj
        by_cases hij : i0 + j ≤ d
        · simp only [hij, dite_true]
          have hnot : j ∉ S := fun hmem =>
            not_lt_of_ge (Finset.le_max' S j hmem) (by omega)
          have hP0 : P (mkIdx i0 j hij) = 0 := by
            by_contra hne0
            apply hnot
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hij, hne0⟩
          rw [hP0, mul_zero]
        · simp only [hij, dite_false]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    exact hPjmax (hsum_single.symm.trans hval0)
  -- Apply `quadratic_multiplicity_bound` to `Q`
  obtain ⟨m, hm_le, _, hQ_sum_ne⟩ := Erdos288.Multiplicity.quadratic_multiplicity_bound hd Q hQ_ne
  refine ⟨m, hm_le, ?_⟩
  -- Prove the exact coefficient sum equality `∑_v P v * [X^m](X^i Φ^j) = ∑_u Q u * [X^m](X^i (Φ-1)^k)`
  suffices hsum_eq :
      (∑ v : Erdos288.Multiplicity.Idx d, P v *
        ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex v.val).1.val *
            Erdos288.Multiplicity.phiSeries ^ (ofLex v.val).2.val) : ℚ) : K)) =
      (∑ u : Erdos288.Multiplicity.Idx d, Q u *
        ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex u.val).1.val *
            (Erdos288.Multiplicity.phiSeries - 1) ^ (ofLex u.val).2.val) : ℚ) : K)) by
    rwa [hsum_eq]
  -- Expand `Φ^j = ∑_{k=0}^j C(j, k) (Φ - 1)^k` in each term on the LHS
  have hexpand : ∀ v : Erdos288.Multiplicity.Idx d,
      ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex v.val).1.val *
          Erdos288.Multiplicity.phiSeries ^ (ofLex v.val).2.val) : ℚ) : K) =
        ∑ k ∈ Finset.range ((ofLex v.val).2.val + 1),
          (Nat.choose (ofLex v.val).2.val k : K) *
            ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex v.val).1.val *
              (Erdos288.Multiplicity.phiSeries - 1) ^ k) : ℚ) : K) := by
    intro v
    set i := (ofLex v.val).1.val
    set j := (ofLex v.val).2.val
    have hpow : Erdos288.Multiplicity.phiSeries ^ j =
        ∑ k ∈ Finset.range (j + 1),
          (Nat.choose j k : PowerSeries ℚ) * (Erdos288.Multiplicity.phiSeries - 1) ^ k := by
      have hadd : Erdos288.Multiplicity.phiSeries = (Erdos288.Multiplicity.phiSeries - 1) + 1 := by
        ring
      conv_lhs => rw [hadd, add_pow]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [one_pow, mul_one, mul_comm]
    rw [hpow, Finset.mul_sum, map_sum]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hmul_const :
        PowerSeries.X ^ i * ((Nat.choose j k : PowerSeries ℚ) *
          (Erdos288.Multiplicity.phiSeries - 1) ^ k) =
        (Nat.choose j k : ℚ) • (PowerSeries.X ^ i * (Erdos288.Multiplicity.phiSeries - 1) ^ k) := by
      rw [Algebra.smul_def]
      change PowerSeries.X ^ i * ((Nat.choose j k : PowerSeries ℚ) *
        (Erdos288.Multiplicity.phiSeries - 1) ^ k) =
        (PowerSeries.C (Nat.choose j k : ℚ)) *
          (PowerSeries.X ^ i * (Erdos288.Multiplicity.phiSeries - 1) ^ k)
      have hC : PowerSeries.C (Nat.choose j k : ℚ) = (Nat.choose j k : PowerSeries ℚ) := by
        exact map_natCast PowerSeries.C (Nat.choose j k)
      rw [hC]
      ring
    rw [hmul_const, map_smul, smul_eq_mul]
    push_cast
    rfl
  -- Rewrite both sides as sums over pairs `(u, v)` with `u.1 = v.1` and `u.2 ≤ v.2`
  have hlhs :
      (∑ v : Erdos288.Multiplicity.Idx d, P v *
        ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex v.val).1.val *
            Erdos288.Multiplicity.phiSeries ^ (ofLex v.val).2.val) : ℚ) : K)) =
      ∑ v : Erdos288.Multiplicity.Idx d, ∑ u : Erdos288.Multiplicity.Idx d,
        if (ofLex u.val).1.val = (ofLex v.val).1.val ∧ (ofLex u.val).2.val ≤ (ofLex v.val).2.val
        then P v * (Nat.choose (ofLex v.val).2.val (ofLex u.val).2.val : K) *
          ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex u.val).1.val *
            (Erdos288.Multiplicity.phiSeries - 1) ^ (ofLex u.val).2.val) : ℚ) : K)
        else 0 := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [hexpand v, Finset.mul_sum]
    set i := (ofLex v.val).1.val
    set j := (ofLex v.val).2.val
    have hv_prop : i + j ≤ d := v.property
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk => mkIdx i k (by rw [Finset.mem_range] at hk; omega)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mkIdx]; omega⟩
    · intro k1 _ k2 _ heq
      have h := congrArg (fun x : Erdos288.Multiplicity.Idx d => (ofLex x.val).2.val) heq
      simpa [mkIdx] using h
    · intro u hu
      obtain ⟨_, hi_eq, hk_le⟩ := Finset.mem_filter.mp hu
      refine ⟨(ofLex u.val).2.val, Finset.mem_range.mpr (by omega), ?_⟩
      apply Subtype.ext
      apply (Equiv.injective ofLex)
      ext
      · simpa [mkIdx] using hi_eq.symm
      · simp [mkIdx]
    · intro k _
      simp only [mkIdx, ofLex_toLex]
      ring
  have hrhs :
      (∑ u : Erdos288.Multiplicity.Idx d, Q u *
        ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex u.val).1.val *
            (Erdos288.Multiplicity.phiSeries - 1) ^ (ofLex u.val).2.val) : ℚ) : K)) =
      ∑ u : Erdos288.Multiplicity.Idx d, ∑ v : Erdos288.Multiplicity.Idx d,
        if (ofLex u.val).1.val = (ofLex v.val).1.val ∧ (ofLex u.val).2.val ≤ (ofLex v.val).2.val
        then P v * (Nat.choose (ofLex v.val).2.val (ofLex u.val).2.val : K) *
          ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex u.val).1.val *
            (Erdos288.Multiplicity.phiSeries - 1) ^ (ofLex u.val).2.val) : ℚ) : K)
        else 0 := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    dsimp only [Q]
    rw [Finset.sum_mul]
    set i := (ofLex u.val).1.val
    set k := (ofLex u.val).2.val
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j hj => mkIdx i j (by rw [Finset.mem_Icc] at hj; omega)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mkIdx]; omega⟩
    · intro j1 _ j2 _ heq
      have h := congrArg (fun x : Erdos288.Multiplicity.Idx d => (ofLex x.val).2.val) heq
      simpa [mkIdx] using h
    · intro v hv
      obtain ⟨_, hi_eq, hk_le⟩ := Finset.mem_filter.mp hv
      have hv_prop : (ofLex v.val).1.val + (ofLex v.val).2.val ≤ d := v.property
      refine ⟨(ofLex v.val).2.val, Finset.mem_Icc.mpr ⟨hk_le, by omega⟩, ?_⟩
      apply Subtype.ext
      apply (Equiv.injective ofLex)
      ext
      · simpa [mkIdx] using hi_eq
      · simp [mkIdx]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hij : i + j ≤ d := by omega
      simp only [hij, dite_true, mkIdx, ofLex_toLex]
      ring
  rw [hlhs, hrhs, Finset.sum_comm]

/-- Direct §8 & §9.2 five-column multiplicity contradiction: for every `q ≥ 1`, `D₀ = q + 3`,
    `M₀ = 3 D₀² + 5 q + 1`, and every nonzero five-column linear combination `c : Fin q → Fin 5 → K`
    over a characteristic-0 field `K` (e.g. `ℂ`), there exists `m ≤ 2 D₀² < M₀` such that the `X^m`
    coefficient of `∑_{i < q} ∑_{j < 5} c_{i,j} X^{D₀ - i - j} Φ(X)^j` is nonzero. -/
theorem section8_five_col_multiplicity_contradiction {q : ℕ} (hq : 1 ≤ q)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin q → Fin 5 → K) (hc : c ≠ 0) :
    let D0 := q + 3
    let M0 := 3 * D0 ^ 2 + 5 * q + 1
    ∃ m : ℕ, m ≤ 2 * D0 ^ 2 ∧ m < M0 ∧
      (∑ i : Fin q, ∑ j : Fin 5, c i j *
        ((PowerSeries.coeff m (PowerSeries.X ^ (D0 - i.val - j.val) *
            Erdos288.Multiplicity.phiSeries ^ j.val) : ℚ) : K)) ≠ 0 := by
  classical
  set D0 := q + 3
  set M0 := 3 * D0 ^ 2 + 5 * q + 1
  have hD0 : 1 ≤ D0 := by omega
  let P : Erdos288.Multiplicity.Idx D0 → K := fun v =>
    let a := (ofLex v.val).1.val
    let b := (ofLex v.val).2.val
    if hb : b < 5 then
      if hi : D0 - (a + b) < q then
        c ⟨D0 - (a + b), hi⟩ ⟨b, hb⟩
      else 0
    else 0
  have hP_ne : P ≠ 0 := by
    have hex : ∃ i : Fin q, ∃ j : Fin 5, c i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (funext fun i => funext fun j => hall i j)
    obtain ⟨i0, j0, hij0⟩ := hex
    intro hP0
    have ha_le : D0 - i0.val - j0.val + j0.val ≤ D0 := by omega
    let v0 : Erdos288.Multiplicity.Idx D0 :=
      ⟨toLex (⟨D0 - i0.val - j0.val, by omega⟩, ⟨j0.val, by omega⟩), by simpa using ha_le⟩
    have hv0 : P v0 = 0 := congrFun hP0 v0
    have hval : P v0 = c i0 j0 := by
      change (if hb : j0.val < 5 then
          if hi : D0 - (D0 - i0.val - j0.val + j0.val) < q then
            c ⟨D0 - (D0 - i0.val - j0.val + j0.val), hi⟩ ⟨j0.val, hb⟩
          else 0
        else 0) = c i0 j0
      have heq : D0 - (D0 - i0.val - j0.val + j0.val) = i0.val := by omega
      have hi' : D0 - (D0 - i0.val - j0.val + j0.val) < q := by omega
      simp only [j0.isLt, hi', dite_true]
      congr 1
      exact Fin.ext heq
    exact hij0 (hval.symm.trans hv0)
  obtain ⟨m, hm_le, hm_ne⟩ := monomial_basis_multiplicity_bound hD0 P hP_ne
  refine ⟨m, hm_le, by nlinarith, ?_⟩
  suffices hsum :
      (∑ i : Fin q, ∑ j : Fin 5, c i j *
        ((PowerSeries.coeff m (PowerSeries.X ^ (D0 - i.val - j.val) *
            Erdos288.Multiplicity.phiSeries ^ j.val) : ℚ) : K)) =
      (∑ v : Erdos288.Multiplicity.Idx D0, P v *
        ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex v.val).1.val *
            Erdos288.Multiplicity.phiSeries ^ (ofLex v.val).2.val) : ℚ) : K)) by
    rwa [hsum]
  -- Embed `Fin q × Fin 5` into `Idx D0` via `(i, j) ↦ (D0 - i - j, j)`
  rw [← Fintype.sum_prod_type']
  let emb : Fin q × Fin 5 → Erdos288.Multiplicity.Idx D0 := fun p =>
    ⟨toLex (⟨D0 - p.1.val - p.2.val, by omega⟩, ⟨p.2.val, by omega⟩), by
      simp only [ofLex_toLex]; omega⟩
  have hemb_inj : Function.Injective emb := by
    intro p1 p2 heq
    have h1 := congrArg (fun x : Erdos288.Multiplicity.Idx D0 => (ofLex x.val).1.val) heq
    have h2 := congrArg (fun x : Erdos288.Multiplicity.Idx D0 => (ofLex x.val).2.val) heq
    simp only [emb, ofLex_toLex] at h1 h2
    ext
    · omega
    · exact h2
  have hP_emb : ∀ p : Fin q × Fin 5, P (emb p) = c p.1 p.2 := by
    intro p
    change (if hb : p.2.val < 5 then
        if hi : D0 - (D0 - p.1.val - p.2.val + p.2.val) < q then
          c ⟨D0 - (D0 - p.1.val - p.2.val + p.2.val), hi⟩ ⟨p.2.val, hb⟩
        else 0
      else 0) = c p.1 p.2
    have heq : D0 - (D0 - p.1.val - p.2.val + p.2.val) = p.1.val := by omega
    have hi' : D0 - (D0 - p.1.val - p.2.val + p.2.val) < q := by omega
    simp only [p.2.isLt, hi', dite_true]
    congr 1
    exact Fin.ext heq
  have hP_out : ∀ v : Erdos288.Multiplicity.Idx D0,
      v ∉ Finset.univ.image emb → P v = 0 := by
    intro v hv_not
    dsimp only [P]
    split_ifs with hb hi
    · exfalso
      apply hv_not
      refine Finset.mem_image.mpr ⟨(⟨D0 - ((ofLex v.val).1.val + (ofLex v.val).2.val), hi⟩,
        ⟨(ofLex v.val).2.val, hb⟩), Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      apply (Equiv.injective ofLex)
      have hv_prop : (ofLex v.val).1.val + (ofLex v.val).2.val ≤ D0 := v.property
      ext
      · simp only [emb, ofLex_toLex]; omega
      · simp only [emb, ofLex_toLex]
    · rfl
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun p1 _ p2 _ h => hemb_inj h)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hP_emb p]
    rfl
  · intro v _ hv_not
    rw [hP_out v hv_not, zero_mul]

end Erdos288.MultiEndpoint
