import Mathlib

/-!
# E288-R1 Analytic, Algebraic, and Quantitative Core Lemmas (Sections 1 and 2)

This module provides zero-`sorry`, standard-axiom Lean 4 proofs of the key
quantitative algebraic, combinatorial, derivation, and inequality cores used
in Sections 1 (J) and 2 (C2) of `E288_R1_Preprint_Final.md` and in the
effective-constants proof `E288_R1_Effective_Constants.md`:

* `J_pole_factorial_bound_nat` & `J_pole_factorial_bound`:
  `(J-1)! / (2J)^(J-1) ≤ (ν-1)! (J-ν)! / ν^(J-1)` for `1 ≤ ν ≤ J`.
* `J_sorted_grid_lagrange_denom`: sorted-grid Lagrange denominator lower bound
  `δ^(d₀) * i! * (d₀ - i)! ≤ ∏_{j ≠ i} |u_i - u_j|`.
* `J_factorial_cancellation`: `d₀^d₀ / (i! * (d₀ - i)!) ≤ (2 * exp 1)^d₀`.
* `J_wronskian_derivation_rule`: exact formal Leibniz derivation identity
  `∂^[v] (a * g^j) = (op j)^[v] a * g^j` for any derivation ring with `∂ g = U * g`.
* `J_effective_gap_ladder`: quantitative 5-step gap ladder used to eliminate
  subsequence extraction in Effective §1.2.
* `C2_column_s_sum`: `2 * ∑_{i<d} ∑_{j<5} (d + 3 - i - j) = 5 * d * (d + 3)`.
* `C2_error_column_min_order`: `choose(5d, 2) ≤ h * K + choose(5d - h, 2)`.
* `C2_determinant_margin`: strict negative determinant exponent margin `< -0.13`.
* `C2_interp_margin`: Lagrange interpolation exponent bound `-10MR + 2.02Mℓ ≤ -3MR`.
-/

namespace Erdos288.Review

/-! ## Section 1 (J): Pole factorial bound, Lagrange grid bound, Wronskian rule, and gap ladder -/

/-- Natural-number form of the §1.1 pole factorial inequality:
`(J - 1)! * ν^(J - 1) ≤ (ν - 1)! * (J - ν)! * (2 * J)^(J - 1)` for `1 ≤ ν ≤ J`. -/
theorem J_pole_factorial_bound_nat {ν J : ℕ} (hν : 1 ≤ ν) (hνJ : ν ≤ J) :
    Nat.factorial (J - 1) * ν ^ (J - 1) ≤
      Nat.factorial (ν - 1) * Nat.factorial (J - ν) * (2 * J) ^ (J - 1) := by
  have hsub : J - 1 - (ν - 1) = J - ν := by omega
  have hch_eq : Nat.choose (J - 1) (ν - 1) * (Nat.factorial (ν - 1) * Nat.factorial (J - ν)) =
      Nat.factorial (J - 1) := by
    rw [← hsub, ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hch_le : Nat.choose (J - 1) (ν - 1) ≤ 2 ^ (J - 1) := by
    calc
      Nat.choose (J - 1) (ν - 1) ≤ ∑ k ∈ Finset.range (J - 1 + 1), Nat.choose (J - 1) k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (J - 1) := Nat.sum_range_choose (J - 1)
  have hν_le : ν ^ (J - 1) ≤ J ^ (J - 1) := Nat.pow_le_pow_left hνJ (J - 1)
  have hmul : Nat.choose (J - 1) (ν - 1) * ν ^ (J - 1) ≤ (2 * J) ^ (J - 1) := by
    rw [mul_pow]
    exact Nat.mul_le_mul hch_le hν_le
  calc
    Nat.factorial (J - 1) * ν ^ (J - 1)
        = (Nat.choose (J - 1) (ν - 1) * (Nat.factorial (ν - 1) * Nat.factorial (J - ν))) *
            ν ^ (J - 1) := by rw [hch_eq]
    _ = (Nat.factorial (ν - 1) * Nat.factorial (J - ν)) *
            (Nat.choose (J - 1) (ν - 1) * ν ^ (J - 1)) := by ring
    _ ≤ (Nat.factorial (ν - 1) * Nat.factorial (J - ν)) * (2 * J) ^ (J - 1) :=
          Nat.mul_le_mul_left _ hmul

/-- Real-valued form of the §1.1 pole factorial inequality:
`(J - 1)! / (2J)^(J - 1) ≤ (ν - 1)! (J - ν)! / ν^(J - 1)` for `1 ≤ ν ≤ J`. -/
theorem J_pole_factorial_bound {ν J : ℕ} (hν : 1 ≤ ν) (hνJ : ν ≤ J) :
    (Nat.factorial (J - 1) : ℝ) / ((2 * J : ℕ) : ℝ) ^ (J - 1) ≤
      ((Nat.factorial (ν - 1) : ℝ) * (Nat.factorial (J - ν) : ℝ)) / (ν : ℝ) ^ (J - 1) := by
  have hνpos : (0 : ℝ) < (ν : ℝ) ^ (J - 1) := by positivity
  have h2Jpos : (0 : ℝ) < ((2 * J : ℕ) : ℝ) ^ (J - 1) := by
    have : 0 < 2 * J := by omega
    positivity
  rw [div_le_div_iff₀ h2Jpos hνpos]
  exact_mod_cast J_pole_factorial_bound_nat hν hνJ

/-- Sorted-grid Lagrange denominator lower bound (§1): if consecutive points satisfy
`δ ≤ u(k+1) - u(k)` (`0 < δ`), then `δ^(d₀) * i! * (d₀ - i)! ≤ ∏_{j ≠ i} |u_i - u_j|`. -/
theorem J_sorted_grid_lagrange_denom {d₀ : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Fin (d₀ + 1) → ℝ)
    (hstep : ∀ k : ℕ, (hk : k + 1 ≤ d₀) → δ ≤ u ⟨k + 1, by omega⟩ - u ⟨k, by omega⟩)
    (i : Fin (d₀ + 1)) :
    δ ^ d₀ * (Nat.factorial i.val : ℝ) * (Nat.factorial (d₀ - i.val) : ℝ) ≤
      ∏ j ∈ Finset.univ.erase i, |u i - u j| := by
  have hgap : ∀ a b : ℕ, (ha : a ≤ b) → (hb : b ≤ d₀) →
      ((b - a : ℕ) : ℝ) * δ ≤ u ⟨b, by omega⟩ - u ⟨a, by omega⟩ := by
    intro a b ha hb
    induction b, ha using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      have hk := ih (by omega)
      have hs := hstep k hb
      have hsub : ((k + 1 - a : ℕ) : ℝ) = ((k - a : ℕ) : ℝ) + 1 := by
        rw [show k + 1 - a = (k - a) + 1 by omega]
        push_cast
        ring
      rw [hsub]
      linarith
  have hdist : ∀ j : Fin (d₀ + 1),
      ((Nat.dist i.val j.val : ℕ) : ℝ) * δ ≤ |u i - u j| := by
    intro j
    rcases le_total i.val j.val with hij | hji
    · have hg := hgap i.val j.val hij (Nat.lt_succ_iff.mp j.isLt)
      have hdist_eq : Nat.dist i.val j.val = j.val - i.val := Nat.dist_eq_sub_of_le hij
      rw [hdist_eq]
      have hpos : 0 ≤ u j - u i := by
        have h1 : (0 : ℝ) ≤ ((j.val - i.val : ℕ) : ℝ) * δ := by positivity
        simpa using le_trans h1 hg
      rw [abs_sub_comm, abs_of_nonneg hpos]
      simpa using hg
    · have hg := hgap j.val i.val hji (Nat.lt_succ_iff.mp i.isLt)
      have hdist_eq : Nat.dist i.val j.val = i.val - j.val := Nat.dist_eq_sub_of_le_right hji
      rw [hdist_eq]
      have hpos : 0 ≤ u i - u j := by
        have h1 : (0 : ℝ) ≤ ((i.val - j.val : ℕ) : ℝ) * δ := by positivity
        simpa using le_trans h1 hg
      rw [abs_of_nonneg hpos]
      simpa using hg
  have hprod_ge : ∏ j ∈ Finset.univ.erase i, (((Nat.dist i.val j.val : ℕ) : ℝ) * δ) ≤
      ∏ j ∈ Finset.univ.erase i, |u i - u j| := by
    have hgen : ∀ s : Finset (Fin (d₀ + 1)),
        ∏ j ∈ s, (((Nat.dist i.val j.val : ℕ) : ℝ) * δ) ≤ ∏ j ∈ s, |u i - u j| := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hdist a) ih (Finset.prod_nonneg (fun _ _ => by positivity)) (abs_nonneg _)
    exact hgen _
  have hcard : (Finset.univ.erase i : Finset (Fin (d₀ + 1))).card = d₀ := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hsplit_prod : ∏ j ∈ Finset.univ.erase i, (((Nat.dist i.val j.val : ℕ) : ℝ) * δ) =
      δ ^ d₀ * (∏ j ∈ Finset.univ.erase i, (Nat.dist i.val j.val : ℕ) : ℕ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, mul_comm, Nat.cast_prod]
  have hnat_prod : ∏ j ∈ Finset.univ.erase i, Nat.dist i.val j.val =
      Nat.factorial i.val * Nat.factorial (d₀ - i.val) := by
    have hdisj : Disjoint ((Finset.univ.erase i).filter (fun j : Fin (d₀ + 1) => j.val < i.val))
        ((Finset.univ.erase i).filter (fun j : Fin (d₀ + 1) => i.val < j.val)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      omega
    have hunion : (Finset.univ.erase i) =
        ((Finset.univ.erase i).filter (fun j : Fin (d₀ + 1) => j.val < i.val)) ∪
        ((Finset.univ.erase i).filter (fun j : Fin (d₀ + 1) => i.val < j.val)) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · intro hne
        have hne' : j.val ≠ i.val := fun h => hne (Fin.ext h)
        omega
      · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
    rw [hunion, Finset.prod_union hdisj]
    have hleft : ∏ j ∈ (Finset.univ.erase i).filter (fun j : Fin (d₀ + 1) => j.val < i.val),
        Nat.dist i.val j.val = Nat.factorial i.val := by
      have hbij : ∏ j ∈ (Finset.univ.erase i).filter (fun j : Fin (d₀ + 1) => j.val < i.val),
          Nat.dist i.val j.val = ∏ k ∈ Finset.Icc 1 i.val, k := by
        apply Finset.prod_bij (fun j _ => i.val - j.val)
        · intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_Icc]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨⟨i.val - k, by omega⟩, ?_, by dsimp; omega⟩
          rw [Finset.mem_filter, Finset.mem_erase]
          refine ⟨⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
            by dsimp; omega⟩
        · intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          exact Nat.dist_eq_sub_of_le_right (le_of_lt hlt)
      rw [hbij]
      clear hbij
      induction i.val with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, mul_comm]
    have hright : ∏ j ∈ (Finset.univ.erase i).filter (fun j : Fin (d₀ + 1) => i.val < j.val),
        Nat.dist i.val j.val = Nat.factorial (d₀ - i.val) := by
      have hbij : ∏ j ∈ (Finset.univ.erase i).filter (fun j : Fin (d₀ + 1) => i.val < j.val),
          Nat.dist i.val j.val = ∏ k ∈ Finset.Icc 1 (d₀ - i.val), k := by
        apply Finset.prod_bij (fun j _ => j.val - i.val)
        · intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          have hjle := Nat.lt_succ_iff.mp j.isLt
          rw [Finset.mem_Icc]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨⟨i.val + k, by omega⟩, ?_, by dsimp; omega⟩
          rw [Finset.mem_filter, Finset.mem_erase]
          refine ⟨⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
            by dsimp; omega⟩
        · intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          exact Nat.dist_eq_sub_of_le (le_of_lt hlt)
      rw [hbij]
      clear hbij
      induction (d₀ - i.val) with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, mul_comm]
    rw [hleft, hright]
  rw [hsplit_prod, hnat_prod] at hprod_ge
  push_cast at hprod_ge
  linarith [hprod_ge, show δ ^ d₀ * (Nat.factorial i.val : ℝ) * (Nat.factorial (d₀ - i.val) : ℝ) =
    δ ^ d₀ * ((Nat.factorial i.val : ℝ) * (Nat.factorial (d₀ - i.val) : ℝ)) by ring]

/-- Factorial cancellation in §1 Lagrange bound:
`d₀^d₀ / (i! * (d₀ - i)!) ≤ (2 * exp 1)^d₀` for all `i ≤ d₀`. -/
theorem J_factorial_cancellation {d₀ i : ℕ} (hi : i ≤ d₀) :
    (d₀ : ℝ) ^ d₀ / ((Nat.factorial i : ℝ) * (Nat.factorial (d₀ - i) : ℝ)) ≤
      (2 * Real.exp 1) ^ d₀ := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial d₀ : ℝ) := by positivity
  have hi_pos : (0 : ℝ) < (Nat.factorial i : ℝ) * (Nat.factorial (d₀ - i) : ℝ) := by positivity
  have hexp_term : (d₀ : ℝ) ^ d₀ / (Nat.factorial d₀ : ℝ) ≤ Real.exp (d₀ : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (d₀ : ℝ) by positivity) (d₀ + 1)
    have hmem : d₀ ∈ Finset.range (d₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d₀)
    exact le_trans (Finset.single_le_sum
      (f := fun k => (d₀ : ℝ) ^ k / (Nat.factorial k : ℝ))
      (fun k _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) hmem) hsum
  have hch_eq : (Nat.choose d₀ i : ℝ) * ((Nat.factorial i : ℝ) * (Nat.factorial (d₀ - i) : ℝ)) =
      (Nat.factorial d₀ : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hi
    exact_mod_cast (by simpa [mul_assoc] using h)
  have hch_le : (Nat.choose d₀ i : ℝ) ≤ (2 : ℝ) ^ d₀ := by
    have h : Nat.choose d₀ i ≤ 2 ^ d₀ := by
      calc
        Nat.choose d₀ i ≤ ∑ k ∈ Finset.range (d₀ + 1), Nat.choose d₀ k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ d₀ := Nat.sum_range_choose d₀
    exact_mod_cast h
  have hexp_pow : Real.exp (d₀ : ℝ) = (Real.exp 1) ^ d₀ := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [mul_pow, ← hexp_pow]
  have hrewrite : (d₀ : ℝ) ^ d₀ / ((Nat.factorial i : ℝ) * (Nat.factorial (d₀ - i) : ℝ)) =
      ((d₀ : ℝ) ^ d₀ / (Nat.factorial d₀ : ℝ)) * (Nat.choose d₀ i : ℝ) := by
    field_simp [hfac_pos.ne', hi_pos.ne']
    rw [← hch_eq]
    ring
  rw [hrewrite, mul_comm (2 ^ d₀ : ℝ)]
  exact mul_le_mul hexp_term hch_le (by positivity) (Real.exp_pos _).le

/-- Exact algebraic Wronskian differential-operator identity in §1.2:
for any commutative ring `R` with an additive derivation `D` satisfying the Leibniz rule
and `D g = U * g`, we have `D^[v] (a * g^j) = ((fun x => D x + j * U * x)^[v] a) * g^j`. -/
theorem J_wronskian_derivation_rule {R : Type*} [CommRing R]
    (D : R → R)
    (hleib : ∀ x y, D (x * y) = D x * y + x * D y)
    {g U : R} (hg : D g = U * g) (j : ℕ) :
    ∀ v : ℕ, ∀ a : R,
      D^[v] (a * g ^ j) = ((fun x => D x + (j : R) * U * x)^[v] a) * g ^ j := by
  have hpow : ∀ n : ℕ, D (g ^ n) = (n : R) * U * g ^ n := by
    intro n
    induction n with
    | zero =>
      have h1 : D 1 = D 1 + D 1 := by
        simpa using hleib 1 1
      have hD1 : D 1 = 0 := by
        have := congrArg (fun t => t - D 1) h1
        have h0 : (0 : R) = D 1 := by simpa using this
        exact h0.symm
      simp [hD1]
    | succ n ih =>
      rw [pow_succ, hleib, ih, hg]
      push_cast
      ring
  intro v
  induction v with
  | zero =>
    intro a; simp
  | succ v ih =>
    intro a
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih a, hleib, hpow j]
    ring

/-- Quantitative 5-step gap ladder used to eliminate subsequence extraction in Effective §1.2.
Given `x : Fin 5 → ℝ` with `max x = 1` (witnessed by `x i₀ = 1`) and any threshold sequence
`τ : ℕ → ℝ` with `τ 1 = 1` and `0 < τ (r + 1) ≤ τ r`, there exists a nonempty subset
`I ⊆ Finset.univ` (`r = I.card ∈ {1..5}`) such that every `j ∈ I` has `τ r ≤ x j`
and every `j ∉ I` has `x j < τ (r + 1)`. -/
theorem J_effective_gap_ladder (x : Fin 5 → ℝ) (i₀ : Fin 5) (hi₀ : x i₀ = 1)
    (τ : ℕ → ℝ) (hτ1 : τ 1 = 1)
    (hτ_anti : ∀ r, 1 ≤ r → r < 5 → τ (r + 1) ≤ τ r) :
    ∃ I : Finset (Fin 5), 1 ≤ I.card ∧
      (∀ j ∈ I, τ I.card ≤ x j) ∧
      (∀ j ∉ I, x j < τ (I.card + 1)) := by
  classical
  let S : ℕ → Finset (Fin 5) := fun r => Finset.univ.filter (fun j => τ r ≤ x j)
  have hS1 : 1 ≤ (S 1).card := by
    apply Finset.one_le_card.mpr
    refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hτ1, hi₀]
  have hS_mono : ∀ r, 1 ≤ r → r < 5 → S r ⊆ S (r + 1) := by
    intro r hr1 hr5 j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, le_trans (hτ_anti r hr1 hr5) hj.2⟩
  have hcard_le5 : ∀ r, (S r).card ≤ 5 := fun r =>
    le_trans (Finset.card_le_univ _) (by simp)
  have hA_nonempty : ((Finset.Icc 1 5).filter (fun r => r ≤ (S r).card)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, hS1⟩⟩
  set A := (Finset.Icc 1 5).filter (fun r => r ≤ (S r).card) with hA
  set r := A.max' hA_nonempty with hr_def
  have hr_mem : r ∈ A := Finset.max'_mem A hA_nonempty
  have hr_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1
  have hr_le_card : r ≤ (S r).card := (Finset.mem_filter.mp hr_mem).2
  have hcard_eq_r : (S r).card = r := by
    by_contra hne
    have hgt : r + 1 ≤ (S r).card := by omega
    have hr_lt5 : r < 5 := by
      have := hcard_le5 r
      omega
    have hSr1 : r + 1 ≤ (S (r + 1)).card :=
      le_trans hgt (Finset.card_le_card (hS_mono r hr_bounds.1 hr_lt5))
    have hr1_mem : r + 1 ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hSr1⟩
    have hmax := Finset.le_max' A (r + 1) hr1_mem
    omega
  refine ⟨S r, by omega, ?_, ?_⟩
  · intro j hj
    rw [hcard_eq_r]
    exact (Finset.mem_filter.mp hj).2
  · intro j hj
    rw [hcard_eq_r]
    by_cases hr5 : r = 5
    · have huniv : S r = Finset.univ := Finset.eq_univ_of_card (S r) (by
        rw [hcard_eq_r, hr5]; simp)
      exact absurd (huniv ▸ Finset.mem_univ j) hj
    · have hr_lt5 : r < 5 := by omega
      by_contra hge
      push Not at hge
      have hj_in : j ∈ S (r + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hssub : S r ⊂ S (r + 1) := by
        rw [Finset.ssubset_iff_of_subset (hS_mono r hr_bounds.1 hr_lt5)]
        exact ⟨j, hj_in, hj⟩
      have hlt_card : (S r).card < (S (r + 1)).card := Finset.card_lt_card hssub
      have hr1_mem : r + 1 ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hmax := Finset.le_max' A (r + 1) hr1_mem
      omega

/-! ## Section 2 (C2): Exact column exponent sum, error-column minimum order, and margins -/

/-- Exact column-exponent sum in §2.2:
`2 * ∑_{0 ≤ i < d} ∑_{0 ≤ j ≤ 4} (d + 3 - i - j) = 5 * d * (d + 3)`. -/
theorem C2_column_s_sum (d : ℕ) :
    2 * ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range 5, (d + 3 - i - j) = 5 * d * (d + 3) := by
  have hinner : ∀ i < d, 2 * ∑ j ∈ Finset.range 5, (d + 3 - i - j) = 10 * (d - i) + 10 := by
    intro i hi
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  rw [Finset.mul_sum]
  have hsum : ∑ i ∈ Finset.range d, (2 * ∑ j ∈ Finset.range 5, (d + 3 - i - j)) =
      ∑ i ∈ Finset.range d, (10 * (d - i) + 10) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hinner i (Finset.mem_range.mp hi)
  rw [hsum]
  clear hinner hsum
  induction d with
  | zero => simp
  | succ n ih =>
    have hshift : ∑ i ∈ Finset.range (n + 1), (10 * (n + 1 - i) + 10) =
        (10 * (n + 1) + 10) + ∑ i ∈ Finset.range n, (10 * (n - i) + 10) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hshift, ih]
    ring

/-- Minimum `r`-exponent when `h` columns are errors in §2.2:
`choose(5d, 2) ≤ h * K + choose(5d - h, 2)` whenever `h ≤ 5d ≤ K`. -/
theorem C2_error_column_min_order {d h K : ℕ} (hh : h ≤ 5 * d) (hK : 5 * d ≤ K) :
    Nat.choose (5 * d) 2 ≤ h * K + Nat.choose (5 * d - h) 2 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have h1 : 5 * d * (5 * d - 1) ≤ 2 * (h * K) + (5 * d - h) * (5 * d - h - 1) := by
    have hKmul : 5 * d * h ≤ h * K := by
      calc 5 * d * h = h * (5 * d) := mul_comm _ _
        _ ≤ h * K := Nat.mul_le_mul_left h hK
    rcases eq_or_lt_of_le (Nat.zero_le (5 * d - h)) with h0 | hpos
    · have heq : h = 5 * d := by omega
      subst heq
      simp only [Nat.sub_self, zero_mul, add_zero]
      have : 5 * d * (5 * d - 1) ≤ 5 * d * (5 * d) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      nlinarith
    · have hsq : (5 * d - h) * (5 * d - h - 1) + 2 * (5 * d * h) ≥ 5 * d * (5 * d - 1) := by
        zify [hh, show 1 ≤ 5 * d by omega, show 1 ≤ 5 * d - h by omega]
        nlinarith
      omega
  have heven1 : 2 ∣ 5 * d * (5 * d - 1) := Nat.even_mul_pred_self (5 * d) |>.two_dvd
  have heven2 : 2 ∣ (5 * d - h) * (5 * d - h - 1) := Nat.even_mul_pred_self (5 * d - h) |>.two_dvd
  omega

/-- Strict negative normalized determinant exponent margin in §2.2:
`2k/(dℓ) + 0.51(1 + 3/d) - (2 - 2/d)(R/ℓ) < -0.13`. -/
theorem C2_determinant_margin {k l d R : ℝ}
    (hl : 0 < l) (hk : 0 ≤ k) (hd : 200 * (1 + k / l) ≤ d) (hR : l / 3 ≤ R) :
    2 * k / (d * l) + (51 / 100 : ℝ) * (1 + 3 / d) - (2 - 2 / d) * (R / l) < -(13 / 100 : ℝ) := by
  have hd200 : (200 : ℝ) ≤ d := by
    have : 0 ≤ k / l := div_nonneg hk hl.le
    linarith
  have hdpos : 0 < d := by linarith
  have h1 : 2 * k / (d * l) ≤ 1 / 100 := by
    rw [div_le_iff₀ (mul_pos hdpos hl)]
    have h2 : 200 * k ≤ d * l := by
      have hmul := mul_le_mul_of_nonneg_right hd hl.le
      rw [mul_add, mul_one, add_mul, mul_assoc, div_mul_cancel₀ _ hl.ne'] at hmul
      linarith
    linarith
  have h2 : (51 / 100 : ℝ) * (1 + 3 / d) ≤ (51 / 100 : ℝ) * (1 + 3 / 200) := by
    have : 3 / d ≤ 3 / 200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd200
    linarith
  have h3 : (1 / 3 : ℝ) ≤ R / l := by
    rw [le_div_iff₀ hl]
    linarith
  have h4 : (2 - 2 / 200 : ℝ) ≤ 2 - 2 / d := by
    have : 2 / d ≤ 2 / 200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd200
    linarith
  have h5 : (2 - 2 / 200 : ℝ) * (1 / 3 : ℝ) ≤ (2 - 2 / d) * (R / l) :=
    mul_le_mul h4 h3 (by norm_num) (by linarith)
  linarith

/-- Lagrange interpolation exponent margin in §2.3:
`-10 M R + 2.02 M ℓ ≤ -3 M R` whenever `ℓ ≤ 3 R` and `0 ≤ M, 0 ≤ R`. -/
theorem C2_interp_margin {M R l : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hl : l ≤ 3 * R) :
    -10 * M * R + (202 / 100 : ℝ) * M * l ≤ -3 * M * R := by
  have h1 : (202 / 100 : ℝ) * M * l ≤ (202 / 100 : ℝ) * M * (3 * R) := by
    have hcoef : 0 ≤ (202 / 100 : ℝ) * M := by positivity
    exact mul_le_mul_of_nonneg_left hl hcoef
  nlinarith

end Erdos288.Review
