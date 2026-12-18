import Erdos288.IntervalPowerDen
import Erdos288.SolPrimeSquare
import Erdos288.PrimeBandGrowth
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# E288-R1 Core Machine-Verified Arithmetic, Combinatorial, and Interval Theorems

This module provides zero-`sorry`, standard-axiom Lean 4 proofs of the core
exact arithmetic, divisibility, moment-construction, interval-classification,
and prime-obstruction theorems underlying Sections S, 4, 5, and 6 of
`E288_R1_Preprint_Final.md`.

What is proved here (100% machine-checked):
* §S: `S_common_den_both_signs`, `S1_choose_dvd_lcm`, `S1_lcm_dvd_lcm_den`,
  `S1_full_chain`, `S_signed_prime_square` (both signs, excluding `y_p = p`),
  `S_moment_shift`, and `S_moment_pigeonhole` (pigeonhole + Vandermonde + shift).
* §4: `interval_harmonic_int_iff_singleton_one` (2-adic uniqueness),
  `C4_left_pair_classification` (all 6 relative arrangements of two left intervals),
  and `C4_duplicates_le_choose_two`.
* §5: `C5_D_dvd_M`, `C5_M_dvd_D_choose`, `C5_subtraction_integrality`,
  `C5_half_band_prime_prod_dvd_den`, `C5_elementary_den_lower_bound` (2^b < Q^6),
  `C5_uniform_log_ineq`, and `C5_floor_step_strict`.
* §6: `C6_singleton_m_eq_one`, `C6_singleton_le_b_prime_obstruction`,
  `C6_singleton_le_b_start_bound`, `C6_overlap_odd_prime_obstruction`,
  and `C6_overlap_start_bound`.

Note: Asymptotic theorems requiring PNT, Erdős–Niven Theorem 2, the digamma
asymptotic remainder (DLMF 5.11(ii)), or Hermite's transcendence theorem are
NOT assumed as custom axioms here.
-/

namespace Erdos288.Review

/-! ## Helper: interval sums and `H` -/

lemma intervalSum_eq_H {x b : ℕ} :
    intervalSum x b = H (x + 1) b := by
  unfold intervalSum H
  congr 1
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

lemma intervalSum_add_adjacent {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalSum a b + intervalSum b c = intervalSum a c := by
  unfold intervalSum
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (Finset.mem_Ioc.mp hn1).2
    have h2 := (Finset.mem_Ioc.mp hn2).1
    omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext n
  simp only [Finset.mem_union, Finset.mem_Ioc]
  omega

lemma shortIntervalLcm_ne_zero (d L : ℕ) :
    shortIntervalLcm d L ≠ 0 := by
  unfold shortIntervalLcm
  rw [Finset.lcm_ne_zero_iff]
  intro x hx
  have hx1 := (Finset.mem_Icc.mp hx).1
  change x ≠ 0
  omega

lemma D_ne_zero (n : ℕ) : D n ≠ 0 := by
  unfold D
  exact Nat.lcmUpto_ne_zero n

lemma D_dvd_D_of_le {m n : ℕ} (hmn : m ≤ n) : D m ∣ D n := by
  unfold D Nat.lcmUpto
  apply Finset.lcm_dvd (f := id)
  intro x hx
  have hx' := Finset.mem_Icc.mp hx
  exact Finset.dvd_lcm (s := Finset.Icc 1 n) (f := id) (Finset.mem_Icc.mpr ⟨hx'.1, le_trans hx'.2 hmn⟩)

/-! ## Section S: Common denominator, (S1) divisibility chain, signed prime-square, and moments -/

/-- For both signs `σ = ±1`, if `H_b - H_x + σ(H_d - H_{c-1}) = k ∈ ℤ`, then the two
interval sums have the exact same reduced denominator. -/
theorem S_common_den_both_signs {x b c d : ℕ} {σ k : ℤ}
    (hσ : IsSign σ)
    (heq : intervalSum x b + (σ : ℚ) * intervalSum (c - 1) d = (k : ℚ)) :
    (intervalSum x b).den = (intervalSum (c - 1) d).den := by
  rcases hσ with rfl | rfl
  · have h1 : intervalSum (c - 1) d = -intervalSum x b + (k : ℚ) := by
      push_cast at heq
      linarith
    rw [h1, Rat.add_intCast_den, Rat.den_neg_eq_den]
  · have h1 : intervalSum (c - 1) d = intervalSum x b + ((-k : ℤ) : ℚ) := by
      push_cast at heq ⊢
      linarith
    rw [h1, Rat.add_intCast_den]

/-- First divisibility in (S1): `choose d L ∣ lcm(d - L + 1, ..., d)` for all `1 ≤ L ≤ d`. -/
theorem S1_choose_dvd_lcm {d L : ℕ} (hL : 1 ≤ L) (hLd : L ≤ d) :
    Nat.choose d L ∣ shortIntervalLcm d L := by
  have hCne : Nat.choose d L ≠ 0 := Nat.choose_ne_zero hLd
  have hMne : shortIntervalLcm d L ≠ 0 := shortIntervalLcm_ne_zero d L
  rw [← Nat.factorization_prime_le_iff_dvd hCne hMne]
  intro p hp
  set e := (shortIntervalLcm d L).factorization p with he
  have hMfac : e = (Finset.Icc (d - L + 1) d).sup (fun x => x.factorization p) := by
    rw [he]
    exact factorization_shortIntervalLcm hL hLd
  set B := Nat.log p d + 1 with hB
  set F := (Finset.Ico 1 B).filter (fun j => p ^ j ≤ L % p ^ j + (d - L) % p ^ j) with hF
  have hch : (Nat.choose d L).factorization p = F.card := by
    have h := Nat.factorization_choose (p := p) (n := d) (k := L) (b := B)
      hp hLd (by rw [hB]; exact Nat.lt_succ_self _)
    simpa [F] using h
  have hsub : F ⊆ Finset.Ico 1 (e + 1) := by
    intro j hj
    rw [hF, Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨⟨hj1, _⟩, hcarry⟩ := hj
    set q := p ^ j with hq
    have hqpos : 0 < q := pow_pos hp.pos j
    have hr1 : (d - L) % q < q := Nat.mod_lt (d - L) hqpos
    have hr2 : L % q < q := Nat.mod_lt L hqpos
    have hdiv1 : q * ((d - L) / q) + (d - L) % q = d - L := Nat.div_add_mod (d - L) q
    have hr2_le : L % q ≤ L := Nat.mod_le L q
    set x := q * ((d - L) / q + 1) with hx
    have hx_eq : x = (d - L) + (q - (d - L) % q) := by
      rw [hx, mul_add, mul_one]
      omega
    have hx_mem : x ∈ Finset.Icc (d - L + 1) d := by
      rw [Finset.mem_Icc]
      omega
    have hx_ne : x ≠ 0 := by
      have := (Finset.mem_Icc.mp hx_mem).1
      omega
    have hqdvd : p ^ j ∣ x := ⟨(d - L) / q + 1, hx⟩
    have hj_le_x : j ≤ x.factorization p :=
      (hp.pow_dvd_iff_le_factorization hx_ne).mp hqdvd
    have hx_le_e : x.factorization p ≤ e := by
      rw [hMfac]
      exact Finset.le_sup (f := fun n => n.factorization p) hx_mem
    rw [Finset.mem_Ico]
    omega
  rw [hch]
  calc
    F.card ≤ (Finset.Ico 1 (e + 1)).card := Finset.card_le_card hsub
    _ = e := by rw [Nat.card_Ico]; omega

/-- Second divisibility in (S1): `lcm(d - L + 1, ..., d) ∣ lcm(D_{L-1}, den(H_d - H_{d-L}))`. -/
theorem S1_lcm_dvd_lcm_den {d L : ℕ} (hL : 1 ≤ L) (hLd : L ≤ d) :
    shortIntervalLcm d L ∣ Nat.lcm (D (L - 1)) (intervalSum (d - L) d).den := by
  have hMne : shortIntervalLcm d L ≠ 0 := shortIntervalLcm_ne_zero d L
  have hDne : D (L - 1) ≠ 0 := D_ne_zero (L - 1)
  have hQne : (intervalSum (d - L) d).den ≠ 0 := Rat.den_nz _
  have hRne : Nat.lcm (D (L - 1)) (intervalSum (d - L) d).den ≠ 0 := Nat.lcm_ne_zero hDne hQne
  rw [← Nat.factorization_prime_le_iff_dvd hMne hRne]
  intro p hp
  rw [Nat.factorization_lcm hDne hQne, Finsupp.sup_apply]
  have hnon : (Finset.Icc (d - L + 1) d).Nonempty := ⟨d, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  rw [factorization_shortIntervalLcm hL hLd]
  apply Finset.sup_le
  intro y hy
  set e := y.factorization p with he
  rcases Nat.eq_zero_or_pos e with he0 | hepos
  · omega
  · by_cases hpe : p ^ e ≤ L - 1
    · apply le_max_of_le_left
      have hdvd : p ^ e ∣ D (L - 1) := by
        unfold D Nat.lcmUpto
        exact Finset.dvd_lcm (s := Finset.Icc 1 (L - 1)) (f := id)
          (Finset.mem_Icc.mpr ⟨pow_pos hp.pos e, hpe⟩)
      exact (hp.pow_dvd_iff_le_factorization hDne).mp hdvd
    · apply le_max_of_le_right
      have hLle : L ≤ p ^ e := by omega
      have hy_bounds := Finset.mem_Icc.mp hy
      have hy_ne : y ≠ 0 := by omega
      have hyIoc : y ∈ Finset.Ioc (d - L) (d - L + L) := by
        rw [Finset.mem_Ioc]
        omega
      have hydvd : p ^ e ∣ y := (hp.pow_dvd_iff_le_factorization hy_ne).mpr le_rfl
      have huniq : ∃! z, z ∈ Finset.Ioc (d - L) (d - L + L) ∧ p ^ e ∣ z := by
        refine ⟨y, ⟨hyIoc, hydvd⟩, ?_⟩
        intro z ⟨hzI, hzdvd⟩
        by_contra hzy
        have hz_bounds := Finset.mem_Ioc.mp hzI
        rcases lt_or_gt_of_ne hzy with hlt | hgt
        · have hpos : 0 < y - z := by omega
          have hle := Nat.le_of_dvd hpos (Nat.dvd_sub hydvd hzdvd)
          omega
        · have hpos : 0 < z - y := by omega
          have hle := Nat.le_of_dvd hpos (Nat.dvd_sub hzdvd hydvd)
          omega
      have hden : p ^ e ∣ (intervalSum (d - L) (d - L + L)).den :=
        primePow_dvd_intervalSum_den_of_unique hp hepos huniq
      have hd_eq : d - L + L = d := by omega
      rw [hd_eq] at hden
      exact (hp.pow_dvd_iff_le_factorization hQne).mp hden

/-- Complete (S1) divisibility chain for both signs `σ = ±1`. -/
theorem S1_full_chain {x b c d : ℕ} {σ k : ℤ}
    (hxb : x < b) (hbc : b < c) (hcd : c ≤ d)
    (hσ : IsSign σ)
    (heq : intervalSum x b + (σ : ℚ) * intervalSum (c - 1) d = (k : ℚ)) :
    let L := d - c + 1
    let Q := (intervalSum x b).den
    Nat.choose d L ∣ shortIntervalLcm d L ∧
    shortIntervalLcm d L ∣ Nat.lcm (D (L - 1)) Q ∧
    Nat.lcm (D (L - 1)) Q ∣ D (max (L - 1) b) := by
  intro L Q
  have hL : 1 ≤ L := by omega
  have hLd : L ≤ d := by omega
  have hsub : d - L = c - 1 := by omega
  have hQeq : Q = (intervalSum (d - L) d).den := by
    rw [hsub]
    exact S_common_den_both_signs hσ heq
  refine ⟨S1_choose_dvd_lcm hL hLd, ?_, ?_⟩
  · rw [hQeq]
    exact S1_lcm_dvd_lcm_den hL hLd
  · apply Nat.lcm_dvd
    · exact D_dvd_D_of_le (le_max_left _ _)
    · exact dvd_trans (den_intervalSum_dvd_D (le_of_lt hxb)) (D_dvd_D_of_le (le_max_right _ _))

/-- Local cross-multiplication lemma for the minus sign: if `1/p - 1/y = w` with `p ∣ y`,
`p < y`, and `¬ p ∣ w.den`, then `p^2 ∣ y - p`. -/
lemma p_square_dvd_sub_of_two_unique
    {x b B L p y : ℕ} {k : ℤ}
    (hp : p.Prime)
    (hpI : p ∈ Finset.Ioc x b)
    (hyI : y ∈ Finset.Ioc B (B + L))
    (hpy : p ∣ y)
    (hpylt : p < y)
    (hLuniq : ∀ z ∈ Finset.Ioc x b, p ∣ z → z = p)
    (hUuniq : ∀ z ∈ Finset.Ioc B (B + L), p ∣ z → z = y)
    (hsign : intervalSum x b - intervalSum B (B + L) = (k : ℚ)) :
    p ^ 2 ∣ (y - p) := by
  set L' : ℚ := ∑ n ∈ (Finset.Ioc x b).erase p, (n : ℚ)⁻¹ with hL'def
  set U' : ℚ := ∑ n ∈ (Finset.Ioc B (B + L)).erase y, (n : ℚ)⁻¹ with hU'def
  have hL'not : ¬ p ∣ L'.den := by rw [hL'def]; exact erased_sum_den_not_dvd hp hLuniq
  have hU'not : ¬ p ∣ U'.den := by rw [hU'def]; exact erased_sum_den_not_dvd hp hUuniq
  have hLsplit : intervalSum x b = (p : ℚ)⁻¹ + L' := by
    rw [intervalSum, hL'def, ← Finset.sum_erase_add (Finset.Ioc x b) (fun n : ℕ => (n : ℚ)⁻¹) hpI]
    ring
  have hUsplit : intervalSum B (B + L) = (y : ℚ)⁻¹ + U' := by
    rw [intervalSum, hU'def, ← Finset.sum_erase_add (Finset.Ioc B (B + L)) (fun n : ℕ => (n : ℚ)⁻¹) hyI]
    ring
  let w : ℚ := (p : ℚ)⁻¹ - (y : ℚ)⁻¹
  have hweq : w = (-L' + U') + (k : ℚ) := by
    rw [hLsplit, hUsplit] at hsign
    dsimp [w]
    linarith
  have hwden : ¬ p ∣ w.den := by
    rw [hweq]
    exact not_dvd_den_add_intCast k (not_dvd_den_add hp (not_dvd_den_neg hL'not) hU'not)
  have hwfrac : w = ((y - p : ℕ) : ℚ) / ((p * y : ℕ) : ℚ) := by
    dsimp [w]
    have hppos : (p : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hp.pos)
    have hypos : (y : ℚ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
    rw [Nat.cast_sub (le_of_lt hpylt)]
    push_cast
    field_simp [hppos, hypos]
  exact p_square_dvd_of_rat_eq_frac hp (by omega) hpy hwden hwfrac

/-- Signed half-band prime-square congruence for BOTH signs `σ = ±1` (including exclusion
of `y_p = p` under `σ = -1`, giving `k_p ≥ 1` in both signs). -/
theorem S_signed_prime_square {x b c d p : ℕ} {σ k : ℤ}
    (h2x : 2 * x < b) (hbc : b < c) (hcd : c ≤ d)
    (hp : p.Prime) (hpb : p ≤ b) (hbp : b < 2 * p)
    (hLp : d - c + 1 < p)
    (hσ : IsSign σ)
    (heq : intervalSum x b + (σ : ℚ) * intervalSum (c - 1) d = (k : ℚ)) :
    ∃ y kp : ℕ, y ∈ Finset.Ioc (c - 1) d ∧
      p ∣ y ∧ ¬ (p ^ 2 ∣ y) ∧ p < y ∧ 1 ≤ kp ∧
      (∀ z ∈ Finset.Ioc (c - 1) d, p ∣ z → z = y) ∧
      ((σ = 1 ∧ y + p = kp * p ^ 2) ∨ (σ = -1 ∧ y - p = kp * p ^ 2)) := by
  have hxb : x < b := by omega
  have hpI : p ∈ Finset.Ioc x b := Finset.mem_Ioc.mpr ⟨by omega, hpb⟩
  have hLuniq : ∀ z ∈ Finset.Ioc x b, p ∣ z → z = p := by
    intro z hz hzdvd
    obtain ⟨m, rfl⟩ := hzdvd
    have hzb := Finset.mem_Ioc.mp hz
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      subst this; simp at hzb
    have hm2 : m < 2 := by
      have : p * m < p * 2 := by omega
      exact (Nat.mul_lt_mul_left hp.pos).mp this
    have : m = 1 := by omega
    simp [this]
  have hpDvdQ : p ∣ (intervalSum x b).den := by
    have huniq : ∃! z, z ∈ Finset.Ioc x (x + (b - x)) ∧ p ^ 1 ∣ z := by
      refine ⟨p, ⟨by simpa [show x + (b - x) = b by omega] using hpI, by simp⟩, ?_⟩
      intro z ⟨hzI, hzdvd⟩
      exact hLuniq z (by simpa [show x + (b - x) = b by omega] using hzI) (by simpa using hzdvd)
    have h := primePow_dvd_intervalSum_den_of_unique hp (by decide : 1 ≤ 1) huniq
    simpa [show x + (b - x) = b by omega] using h
  have hpDvdR : p ∣ (intervalSum (c - 1) d).den := by
    rw [← S_common_den_both_signs hσ heq]
    exact hpDvdQ
  have hex : ∃ y, y ∈ Finset.Ioc (c - 1) d ∧ p ∣ y := by
    by_contra hnot
    have hnone : ∀ n ∈ Finset.Ioc (c - 1) d, ¬ p ^ 1 ∣ n := by
      intro n hn hpn
      exact hnot ⟨n, hn, by simpa using hpn⟩
    have hnd := not_dvd_den_sum hp (by decide : 1 ≤ 1) (Finset.Ioc (c - 1) d) hnone
    exact hnd (by simpa [intervalSum] using hpDvdR)
  obtain ⟨y, hyI, hpy⟩ := hex
  have hy_bounds := Finset.mem_Ioc.mp hyI
  have hpylt : p < y := by omega
  have hUuniq : ∀ z ∈ Finset.Ioc (c - 1) d, p ∣ z → z = y := by
    intro z hzI hpz
    by_contra hzy
    have hz_bounds := Finset.mem_Ioc.mp hzI
    rcases lt_or_gt_of_ne hzy with hlt | hgt
    · have hle := Nat.le_of_dvd (by omega : 0 < y - z) (Nat.dvd_sub hpy hpz)
      omega
    · have hle := Nat.le_of_dvd (by omega : 0 < z - y) (Nat.dvd_sub hpz hpy)
      omega
  have hp2_not_y : ¬ p ^ 2 ∣ y := by
    intro hp2y
    have hcd_eq : c - 1 + (d - c + 1) = d := by omega
    have huniq2 : ∃! z, z ∈ Finset.Ioc (c - 1) (c - 1 + (d - c + 1)) ∧ p ^ 2 ∣ z := by
      refine ⟨y, ⟨by rwa [hcd_eq], hp2y⟩, ?_⟩
      intro z ⟨hzI, hp2z⟩
      have hpz : p ∣ z := dvd_trans ⟨p, by ring⟩ hp2z
      exact hUuniq z (by rwa [hcd_eq] at hzI) hpz
    have hp2R : p ^ 2 ∣ (intervalSum (c - 1) d).den := by
      simpa [hcd_eq] using primePow_dvd_intervalSum_den_of_unique hp (by decide : 1 ≤ 2) huniq2
    have hp2L : p ^ 2 ∣ (intervalSum x b).den := by
      rwa [S_common_den_both_signs hσ heq]
    have hp2D : p ^ 2 ∣ D b := dvd_trans hp2L (den_intervalSum_dvd_D (le_of_lt hxb))
    have hle := pow_le_of_dvd_D hp (by decide : 1 ≤ 2) hp2D
    have hp2 := hp.two_le
    nlinarith
  have hcd_eq : c - 1 + (d - c + 1) = d := by omega
  rcases hσ with rfl | rfl
  · have hsign : intervalSum x b - (k : ℚ) = -intervalSum (c - 1) (c - 1 + (d - c + 1)) := by
      rw [hcd_eq]
      push_cast at heq
      linarith
    have hsq := p_square_dvd_add_of_two_unique hp hpI (by rwa [hcd_eq]) hpy (by omega)
      hLuniq (fun z hz => hUuniq z (by rwa [hcd_eq] at hz)) hsign
    obtain ⟨kp, hkp⟩ := hsq
    have hkp1 : 1 ≤ kp := by
      by_contra h0
      have : kp = 0 := by omega
      subst this; simp at hkp; omega
    exact ⟨y, kp, hyI, hpy, hp2_not_y, hpylt, hkp1, hUuniq, Or.inl ⟨rfl, by rw [hkp, mul_comm]⟩⟩
  · have hsign : intervalSum x b - intervalSum (c - 1) (c - 1 + (d - c + 1)) = (k : ℚ) := by
      rw [hcd_eq]
      push_cast at heq
      linarith
    have hsq := p_square_dvd_sub_of_two_unique hp hpI (by rwa [hcd_eq]) hpy hpylt
      hLuniq (fun z hz => hUuniq z (by rwa [hcd_eq] at hz)) hsign
    obtain ⟨kp, hkp⟩ := hsq
    have hkp1 : 1 ≤ kp := by
      by_contra h0
      have : kp = 0 := by omega
      subst this; simp at hkp; omega
    exact ⟨y, kp, hyI, hpy, hp2_not_y, hpylt, hkp1, hUuniq, Or.inr ⟨rfl, by rw [hkp, mul_comm]⟩⟩

/-- Exact moment-shift identity in §S (covering both `j = r` and `j > r`, including `z_i = 0`). -/
theorem S_moment_shift {n r j : ℕ} (hrj : r ≤ j)
    (z : Fin n → ℕ) (b : Fin n → ℤ)
    (hzero : ∀ m < j, ∑ i : Fin n, b i * (z i : ℤ) ^ m = 0)
    (hnz : ∑ i : Fin n, b i * (z i : ℤ) ^ j ≠ 0) :
    let a : Fin n → ℤ := fun i => b i * (z i : ℤ) ^ (j - r)
    (∀ m < r, ∑ i : Fin n, a i * (z i : ℤ) ^ m = 0) ∧
    (∑ i : Fin n, a i * (z i : ℤ) ^ r ≠ 0) := by
  intro a
  have hshift : ∀ m : ℕ, ∑ i : Fin n, a i * (z i : ℤ) ^ m =
      ∑ i : Fin n, b i * (z i : ℤ) ^ (m + (j - r)) := by
    intro m
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [a]
    rw [mul_assoc, ← pow_add, add_comm (j - r) m]
  constructor
  · intro m hm
    rw [hshift m]
    exact hzero (m + (j - r)) (by omega)
  · rw [hshift r, show r + (j - r) = j by omega]
    exact hnz

/-- Pigeonhole + Vandermonde + shift construction in §S: for `r ≥ 1`, `3r < M₀`,
and `2r` distinct `z_i < M₀`, there exist integers `a_i` with `|a_i| ≤ M₀^(3r)`,
vanishing first `r` moments, and nonzero `r`-th moment. -/
theorem S_moment_pigeonhole {r M₀ : ℕ} (hr : 1 ≤ r) (hM : 3 * r < M₀)
    (z : Fin (2 * r) → ℕ) (hz_inj : Function.Injective z) (hz_lt : ∀ i, z i < M₀) :
    ∃ a : Fin (2 * r) → ℤ,
      (∀ i, |a i| ≤ (M₀ : ℤ) ^ (3 * r)) ∧
      (∀ m < r, ∑ i : Fin (2 * r), a i * (z i : ℤ) ^ m = 0) ∧
      (∑ i : Fin (2 * r), a i * (z i : ℤ) ^ r ≠ 0) := by
  set H := M₀ ^ (2 * r) with hH
  have hMpos : 0 < M₀ := by omega
  have hHpos : 0 < H := pow_pos hMpos (2 * r)
  let Bnd : Fin r → ℕ := fun l => 2 * r * H * M₀ ^ (l : ℕ) + 1
  let φ : (Fin (2 * r) → Fin (H + 1)) → (∀ l : Fin r, Fin (Bnd l)) :=
    fun v l => ⟨∑ i : Fin (2 * r), (v i : ℕ) * z i ^ (l : ℕ), by
      have hle : ∑ i : Fin (2 * r), (v i : ℕ) * z i ^ (l : ℕ) ≤
          ∑ _i : Fin (2 * r), H * M₀ ^ (l : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        have hv : (v i : ℕ) ≤ H := Nat.lt_succ_iff.mp (v i).isLt
        have hzpow : z i ^ (l : ℕ) ≤ M₀ ^ (l : ℕ) := Nat.pow_le_pow_left (le_of_lt (hz_lt i)) _
        exact Nat.mul_le_mul hv hzpow
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      dsimp [Bnd]
      rw [← mul_assoc] at hle
      omega⟩
  have hcard_lt : Fintype.card (∀ l : Fin r, Fin (Bnd l)) <
      Fintype.card (Fin (2 * r) → Fin (H + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have hprod_le : ∏ l : Fin r, Bnd l ≤ ∏ l : Fin r, (3 * r * H * M₀ ^ (l : ℕ)) := by
      have hgen : ∀ s : Finset (Fin r),
          ∏ l ∈ s, Bnd l ≤ ∏ l ∈ s, (3 * r * H * M₀ ^ (l : ℕ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h1 : 1 ≤ r * H * M₀ ^ (a : ℕ) :=
            Nat.mul_pos (Nat.mul_pos hr hHpos) (pow_pos hMpos _)
          have h2 : 2 * r * H * M₀ ^ (a : ℕ) + r * H * M₀ ^ (a : ℕ) =
              3 * r * H * M₀ ^ (a : ℕ) := by ring
          have ha_le : Bnd a ≤ 3 * r * H * M₀ ^ (a : ℕ) := by dsimp [Bnd]; omega
          exact Nat.mul_le_mul ha_le ih
      exact hgen Finset.univ
    have hfactor : ∏ l : Fin r, (3 * r * H * M₀ ^ (l : ℕ)) =
        (3 * r * H) ^ r * M₀ ^ (∑ l : Fin r, (l : ℕ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
    have hsum_le : ∑ l : Fin r, (l : ℕ) ≤ r * r := by
      calc
        ∑ l : Fin r, (l : ℕ) ≤ ∑ _l : Fin r, r :=
          Finset.sum_le_sum (fun l _ => le_of_lt l.isLt)
        _ = r * r := by simp
    have hlt_pow : (3 * r * H) ^ r * M₀ ^ (∑ l : Fin r, (l : ℕ)) < H ^ (2 * r) := by
      have h3r : (3 * r) ^ r < M₀ ^ r := Nat.pow_lt_pow_left hM (by omega)
      have hH2 : H ^ (2 * r) = H ^ r * H ^ r := by
        rw [← pow_add, two_mul]
      have hHr : H ^ r = M₀ ^ (2 * r * r) := by
        rw [hH, ← pow_mul]
      have hpow_le : M₀ ^ r * M₀ ^ (∑ l : Fin r, (l : ℕ)) ≤ M₀ ^ (2 * r * r) := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right hMpos
        nlinarith
      calc
        (3 * r * H) ^ r * M₀ ^ (∑ l : Fin r, (l : ℕ))
            = H ^ r * ((3 * r) ^ r * M₀ ^ (∑ l : Fin r, (l : ℕ))) := by
              rw [mul_pow]; ring
        _ < H ^ r * (M₀ ^ r * M₀ ^ (∑ l : Fin r, (l : ℕ))) := by
              apply Nat.mul_lt_mul_of_pos_left
              · exact Nat.mul_lt_mul_of_pos_right h3r (pow_pos hMpos _)
              · exact pow_pos hHpos r
        _ ≤ H ^ r * M₀ ^ (2 * r * r) := Nat.mul_le_mul_left _ hpow_le
        _ = H ^ (2 * r) := by rw [hH2, hHr]
    have hHH1 : H ^ (2 * r) < (H + 1) ^ (2 * r) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self H) (by omega)
    calc
      ∏ l : Fin r, Bnd l ≤ (3 * r * H) ^ r * M₀ ^ (∑ l : Fin r, (l : ℕ)) := by
        rw [← hfactor]; exact hprod_le
      _ < H ^ (2 * r) := hlt_pow
      _ < (H + 1) ^ (2 * r) := hHH1
  obtain ⟨v₁, v₂, hne, heq_phi⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  let b : Fin (2 * r) → ℤ := fun i => (v₁ i : ℤ) - (v₂ i : ℤ)
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hne
    funext i
    have hi : b i = 0 := congrFun hb0 i
    dsimp [b] at hi
    exact Fin.ext (by omega)
  have hb_abs : ∀ i, |b i| ≤ (H : ℤ) := by
    intro i
    have h1 : (v₁ i : ℤ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.mp (v₁ i).isLt
    have h2 : (v₂ i : ℤ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.mp (v₂ i).isLt
    have h10 : (0 : ℤ) ≤ v₁ i := Int.natCast_nonneg _
    have h20 : (0 : ℤ) ≤ v₂ i := Int.natCast_nonneg _
    dsimp [b]
    rw [abs_le]
    omega
  have hb_zero_r : ∀ m < r, ∑ i : Fin (2 * r), b i * (z i : ℤ) ^ m = 0 := by
    intro m hm
    have hphi := congrArg (fun f => (f ⟨m, hm⟩ : ℕ)) heq_phi
    dsimp [φ] at hphi
    have hphiZ : (∑ i : Fin (2 * r), ((v₁ i : ℕ) * z i ^ m : ℤ)) =
        ∑ i : Fin (2 * r), ((v₂ i : ℕ) * z i ^ m : ℤ) := by
      exact_mod_cast hphi
    have hsub : ∑ i : Fin (2 * r), b i * (z i : ℤ) ^ m =
        (∑ i : Fin (2 * r), (v₁ i : ℤ) * (z i : ℤ) ^ m) -
        (∑ i : Fin (2 * r), (v₂ i : ℤ) * (z i : ℤ) ^ m) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      dsimp [b]
      ring
    rw [hsub]
    linarith
  have hex_nz : ∃ m : ℕ, m < 2 * r ∧ ∑ i : Fin (2 * r), b i * (z i : ℤ) ^ m ≠ 0 := by
    by_contra hall
    push Not at hall
    let zQ : Fin (2 * r) → ℚ := fun i => (z i : ℚ)
    let bQ : Fin (2 * r) → ℚ := fun i => (b i : ℚ)
    have hVdet : (Matrix.vandermonde zQ).det ≠ 0 := by
      rw [Matrix.det_vandermonde_ne_zero_iff]
      intro i₁ i₂ h
      apply hz_inj
      dsimp [zQ] at h
      exact_mod_cast h
    have hmul : (Matrix.transpose (Matrix.vandermonde zQ)).mulVec bQ = 0 := by
      funext m
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply]
      have hm := hall m.val m.isLt
      have hmQ : (∑ i : Fin (2 * r), (b i : ℚ) * (z i : ℚ) ^ (m : ℕ)) = 0 := by
        exact_mod_cast hm
      simpa [zQ, bQ, mul_comm] using hmQ
    have hdetT : (Matrix.transpose (Matrix.vandermonde zQ)).det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hVdet
    have hbQ0 : bQ = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
    apply hb_ne
    funext i
    have hi := congrFun hbQ0 i
    dsimp [bQ] at hi
    exact_mod_cast hi
  classical
  let j := Nat.find hex_nz
  have hj_spec := Nat.find_spec hex_nz
  have hj_lt : j < 2 * r := hj_spec.1
  have hj_nz : ∑ i : Fin (2 * r), b i * (z i : ℤ) ^ j ≠ 0 := hj_spec.2
  have hj_min : ∀ m < j, ∑ i : Fin (2 * r), b i * (z i : ℤ) ^ m = 0 := by
    intro m hm
    by_contra hmnz
    have hmlt : m < 2 * r := lt_trans hm hj_lt
    exact Nat.find_min hex_nz hm ⟨hmlt, hmnz⟩
  have hrj : r ≤ j := by
    by_contra hlt
    have hjr : j < r := by omega
    exact hj_nz (hb_zero_r j hjr)
  have hshift := S_moment_shift hrj z b hj_min hj_nz
  refine ⟨fun i => b i * (z i : ℤ) ^ (j - r), ?_, hshift.1, hshift.2⟩
  intro i
  rw [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg _)]
  have hzpow : (z i : ℤ) ^ (j - r) ≤ (M₀ : ℤ) ^ r := by
    calc
      (z i : ℤ) ^ (j - r) ≤ (M₀ : ℤ) ^ (j - r) :=
        pow_le_pow_left₀ (Int.natCast_nonneg _) (by exact_mod_cast le_of_lt (hz_lt i)) _
      _ ≤ (M₀ : ℤ) ^ r :=
        pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ M₀ by omega)) (by omega)
  calc
    |b i| * (z i : ℤ) ^ (j - r) ≤ (H : ℤ) * (M₀ : ℤ) ^ r :=
      mul_le_mul (hb_abs i) hzpow (pow_nonneg (Int.natCast_nonneg _) _) (Int.natCast_nonneg _)
    _ = (M₀ : ℤ) ^ (3 * r) := by
      rw [hH]
      push_cast
      rw [← pow_add]
      congr 1
      omega

/-! ## Section 4: 2-adic non-integrality and complete 6-case left-interval classification -/

/-- A nonempty harmonic interval `[a, b]` has integral sum iff `a = b = 1` (2-adic uniqueness). -/
theorem interval_harmonic_int_iff_singleton_one {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∃ k : ℤ, H a b = (k : ℚ)) ↔ a = 1 ∧ b = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have hnon : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
    obtain ⟨y, hyI, hymax⟩ := Finset.exists_max_image (Finset.Icc a b) (fun n => n.factorization 2) hnon
    set v := y.factorization 2 with hv
    have hy_bounds := Finset.mem_Icc.mp hyI
    have hyne : y ≠ 0 := by omega
    have hp2 : Nat.Prime 2 := Nat.prime_two
    have h2vy : 2 ^ v ∣ y := (hp2.pow_dvd_iff_le_factorization hyne).mpr le_rfl
    have huniq : ∀ z ∈ Finset.Icc a b, 2 ^ v ∣ z → z = y := by
      intro z hzI h2vz
      by_contra hzy
      have hz_bounds := Finset.mem_Icc.mp hzI
      have hzne : z ≠ 0 := by omega
      obtain ⟨uy, huy⟩ := h2vy
      obtain ⟨uz, huz⟩ := h2vz
      have huy_odd : uy % 2 = 1 := by
        by_contra heven
        have h2uy : 2 ∣ uy := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨q, hq⟩ := h2uy
        have hdvd : 2 ^ (v + 1) ∣ y := ⟨q, by rw [huy, hq, pow_succ]; ring⟩
        have hle := (hp2.pow_dvd_iff_le_factorization hyne).mp hdvd
        omega
      have huz_odd : uz % 2 = 1 := by
        by_contra heven
        have h2uz : 2 ∣ uz := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨q, hq⟩ := h2uz
        have hdvd : 2 ^ (v + 1) ∣ z := ⟨q, by rw [huz, hq, pow_succ]; ring⟩
        have hle := (hp2.pow_dvd_iff_le_factorization hzne).mp hdvd
        have hzm := hymax z hzI
        omega
      have h2pos : 0 < 2 ^ v := pow_pos (by decide : 0 < 2) v
      rcases lt_or_gt_of_ne hzy with hlt | hgt
      · have hult : uz < uy := by nlinarith
        have hmid_lt : uz + 1 < uy := by omega
        set w := 2 ^ v * (uz + 1)
        have hwI : w ∈ Finset.Icc a b := by
          rw [Finset.mem_Icc]
          dsimp [w]
          constructor <;> nlinarith
        have h2mid : 2 ∣ uz + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨q, hq⟩ := h2mid
        have h2vw : 2 ^ (v + 1) ∣ w := ⟨q, by dsimp [w]; rw [hq, pow_succ]; ring⟩
        have hwne : w ≠ 0 := by dsimp [w]; nlinarith
        have hle := (hp2.pow_dvd_iff_le_factorization hwne).mp h2vw
        have hwm := hymax w hwI
        omega
      · have hult : uy < uz := by nlinarith
        have hmid_lt : uy + 1 < uz := by omega
        set w := 2 ^ v * (uy + 1)
        have hwI : w ∈ Finset.Icc a b := by
          rw [Finset.mem_Icc]
          dsimp [w]
          constructor <;> nlinarith
        have h2mid : 2 ∣ uy + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨q, hq⟩ := h2mid
        have h2vw : 2 ^ (v + 1) ∣ w := ⟨q, by dsimp [w]; rw [hq, pow_succ]; ring⟩
        have hwne : w ≠ 0 := by dsimp [w]; nlinarith
        have hle := (hp2.pow_dvd_iff_le_factorization hwne).mp h2vw
        have hwm := hymax w hwI
        omega
    rcases Nat.eq_zero_or_pos v with hv0 | hvpos
    · have haeqb : a = b := by
        by_contra hne
        have hlt : a < b := by omega
        have haI : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
        have ha1I : a + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 : a.factorization 2 = 0 := by have := hymax a haI; omega
        have h2 : (a + 1).factorization 2 = 0 := by have := hymax (a + 1) ha1I; omega
        have ha_nd : ¬ 2 ∣ a := by
          intro hd
          have := (hp2.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hd : 2 ^ 1 ∣ a)
          omega
        have ha1_nd : ¬ 2 ∣ (a + 1) := by
          intro hd
          have := (hp2.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hd : 2 ^ 1 ∣ (a + 1))
          omega
        omega
      subst haeqb
      have hH : H a a = (a : ℚ)⁻¹ := by simp [H]
      rw [hH] at hk
      have hden : ((a : ℚ)⁻¹).den = 1 := by rw [hk]; simp
      rw [den_inv_natCast (by omega)] at hden
      exact ⟨hden, hden⟩
    · have hIeq : intervalSum (a - 1) (a - 1 + (b - a + 1)) = H a b := by
        rw [intervalSum_eq_H, show a - 1 + 1 = a by omega, show a - 1 + (b - a + 1) = b by omega]
      have huniq' : ∃! z, z ∈ Finset.Ioc (a - 1) (a - 1 + (b - a + 1)) ∧ 2 ^ v ∣ z := by
        refine ⟨y, ⟨by rw [Finset.mem_Ioc]; omega, h2vy⟩, ?_⟩
        intro z ⟨hzI, h2vz⟩
        have hz_b := Finset.mem_Ioc.mp hzI
        exact huniq z (Finset.mem_Icc.mpr (by omega)) h2vz
      have hdvd := primePow_dvd_intervalSum_den_of_unique hp2 hvpos huniq'
      rw [hIeq, hk, Rat.den_intCast] at hdvd
      have h2v : 2 ≤ 2 ^ v := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide : 0 < 2) hvpos
      have hle := Nat.le_of_dvd Nat.one_pos hdvd
      omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, by simp [H]⟩

/-- Section 4 complete classification of two distinct left intervals `(x₁,b₁] ≠ (x₂,b₂]`
with integral harmonic difference (exhausting same-start, same-end, disjoint, adjacent,
proper crossing, and strict nesting). -/
theorem C4_left_pair_classification {x₁ b₁ x₂ b₂ X : ℕ} {k : ℤ}
    (hx₁ : x₁ < b₁) (hb₁ : b₁ ≤ X) (hx₂ : x₂ < b₂) (hb₂ : b₂ ≤ X)
    (hne : (x₁, b₁) ≠ (x₂, b₂))
    (hdiff : intervalSum x₁ b₁ - intervalSum x₂ b₂ = (k : ℚ)) :
    (∃ b, 2 ≤ b ∧ b ≤ X ∧ (((x₁, b₁) = (0, b) ∧ (x₂, b₂) = (1, b)) ∨
        ((x₁, b₁) = (1, b) ∧ (x₂, b₂) = (0, b)))) ∨
    (∃ s t u v : ℕ, ∃ σ m : ℤ, s < t ∧ t ≤ u ∧ u < v ∧ v ≤ X ∧ IsSign σ ∧
      intervalSum s t + (σ : ℚ) * intervalSum u v = (m : ℚ) ∧
      ((σ = -1 ∧ (((x₁, b₁) = (s, t) ∧ (x₂, b₂) = (u, v)) ∨
                  ((x₁, b₁) = (u, v) ∧ (x₂, b₂) = (s, t)))) ∨
       (t < u ∧ σ = -1 ∧ (((x₁, b₁) = (s, u) ∧ (x₂, b₂) = (t, v)) ∨
                          ((x₁, b₁) = (t, v) ∧ (x₂, b₂) = (s, u)))) ∨
       (t < u ∧ σ = 1 ∧ (((x₁, b₁) = (s, v) ∧ (x₂, b₂) = (t, u)) ∨
                         ((x₁, b₁) = (t, u) ∧ (x₂, b₂) = (s, v)))))) := by
  have haux : ∀ {a₁ c₁ a₂ c₂ : ℕ} {r : ℤ},
      a₁ < c₁ → c₁ ≤ X → a₂ < c₂ → c₂ ≤ X → a₁ ≤ a₂ → (a₁, c₁) ≠ (a₂, c₂) →
      intervalSum a₁ c₁ - intervalSum a₂ c₂ = (r : ℚ) →
      (∃ b, 2 ≤ b ∧ b ≤ X ∧ a₁ = 0 ∧ c₁ = b ∧ a₂ = 1 ∧ c₂ = b) ∨
      (∃ s t u v : ℕ, ∃ σ m : ℤ, s < t ∧ t ≤ u ∧ u < v ∧ v ≤ X ∧ IsSign σ ∧
        intervalSum s t + (σ : ℚ) * intervalSum u v = (m : ℚ) ∧
        ((σ = -1 ∧ a₁ = s ∧ c₁ = t ∧ a₂ = u ∧ c₂ = v) ∨
         (t < u ∧ σ = -1 ∧ a₁ = s ∧ c₁ = u ∧ a₂ = t ∧ c₂ = v) ∨
         (t < u ∧ σ = 1 ∧ a₁ = s ∧ c₁ = v ∧ a₂ = t ∧ c₂ = u))) := by
    intro a₁ c₁ a₂ c₂ r ha₁ hc₁ ha₂ hc₂ hle hne' hr
    rcases eq_or_lt_of_le hle with rfl | halt
    · -- Same start `a₁ = a₂`: impossible because single piece `(c₁, c₂]` or `(c₂, c₁]` cannot be `(0, 1]`
      have hcne : c₁ ≠ c₂ := fun h => hne' (by simp [h])
      rcases lt_or_gt_of_ne hcne with hclt | hcgt
      · have hsplit := intervalSum_add_adjacent (le_of_lt ha₁) (le_of_lt hclt)
        have hint : ∃ m : ℤ, H (c₁ + 1) c₂ = (m : ℚ) := ⟨-r, by
          rw [← intervalSum_eq_H]; push_cast; linarith⟩
        have h11 := (interval_harmonic_int_iff_singleton_one (by omega) (by omega)).mp hint
        omega
      · have hsplit := intervalSum_add_adjacent (le_of_lt ha₂) (le_of_lt hcgt)
        have hint : ∃ m : ℤ, H (c₂ + 1) c₁ = (m : ℚ) := ⟨r, by
          rw [← intervalSum_eq_H]; linarith⟩
        have h11 := (interval_harmonic_int_iff_singleton_one (by omega) (by omega)).mp hint
        omega
    · -- `a₁ < a₂`
      by_cases hdisj : c₁ ≤ a₂
      · -- Disjoint (including adjacent `c₁ = a₂`)
        right
        refine ⟨a₁, c₁, a₂, c₂, -1, r, ha₁, hdisj, ha₂, hc₂, Or.inr rfl, ?_, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
        push_cast; linarith
      · -- Overlapping: `a₁ < a₂ < c₁`
        rcases lt_trichotomy c₁ c₂ with hc12 | rfl | hc21
        · -- Proper crossing: `a₁ < a₂ < c₁ < c₂`
          right
          have h1 := intervalSum_add_adjacent (le_of_lt halt) (by omega : a₂ ≤ c₁)
          have h2 := intervalSum_add_adjacent (by omega : a₂ ≤ c₁) (le_of_lt hc12)
          refine ⟨a₁, a₂, c₁, c₂, -1, r, halt, by omega, hc12, hc₂, Or.inr rfl, ?_,
            Or.inr (Or.inl ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩)⟩
          push_cast; linarith
        · -- Same end: `a₁ < a₂ < c₁ = c₂`
          left
          have h1 := intervalSum_add_adjacent (le_of_lt halt) (le_of_lt ha₂)
          have hint : ∃ m : ℤ, H (a₁ + 1) a₂ = (m : ℚ) := ⟨r, by
            rw [← intervalSum_eq_H]; linarith⟩
          have h11 := (interval_harmonic_int_iff_singleton_one (by omega) (by omega)).mp hint
          exact ⟨c₁, by omega, hc₁, by omega, rfl, by omega, rfl⟩
        · -- Strict nesting: `a₁ < a₂ < c₂ < c₁`
          right
          have h1 := intervalSum_add_adjacent (le_of_lt halt) (le_of_lt ha₂)
          have h2 := intervalSum_add_adjacent (by omega : a₁ ≤ c₂) (le_of_lt hc21)
          refine ⟨a₁, a₂, c₂, c₁, 1, r, halt, le_of_lt ha₂, hc21, hc₁, Or.inl rfl, ?_,
            Or.inr (Or.inr ⟨ha₂, rfl, rfl, rfl, rfl, rfl⟩)⟩
          push_cast; linarith
  rcases le_total x₁ x₂ with h12 | h21
  · rcases haux hx₁ hb₁ hx₂ hb₂ h12 hne hdiff with
        ⟨b, hb2, hbX, hx1e, hb1e, hx2e, hb2e⟩ |
        ⟨s, t, u, v, σ, m, hst, htu, huv, hvX, hσ, hm, hrec⟩
    · exact Or.inl ⟨b, hb2, hbX, Or.inl ⟨by simp [hx1e, hb1e], by simp [hx2e, hb2e]⟩⟩
    · right
      refine ⟨s, t, u, v, σ, m, hst, htu, huv, hvX, hσ, hm, ?_⟩
      rcases hrec with ⟨h1, e1, e2, e3, e4⟩ | ⟨h1, h2, e1, e2, e3, e4⟩ | ⟨h1, h2, e1, e2, e3, e4⟩
      · exact Or.inl ⟨h1, Or.inl ⟨by simp [e1, e2], by simp [e3, e4]⟩⟩
      · exact Or.inr (Or.inl ⟨h1, h2, Or.inl ⟨by simp [e1, e2], by simp [e3, e4]⟩⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, Or.inl ⟨by simp [e1, e2], by simp [e3, e4]⟩⟩)
  · have hdiff' : intervalSum x₂ b₂ - intervalSum x₁ b₁ = ((-k : ℤ) : ℚ) := by
      push_cast; linarith
    rcases haux hx₂ hb₂ hx₁ hb₁ h21 (Ne.symm hne) hdiff' with
        ⟨b, hb2, hbX, hx2e, hb2e, hx1e, hb1e⟩ |
        ⟨s, t, u, v, σ, m, hst, htu, huv, hvX, hσ, hm, hrec⟩
    · exact Or.inl ⟨b, hb2, hbX, Or.inr ⟨by simp [hx1e, hb1e], by simp [hx2e, hb2e]⟩⟩
    · right
      refine ⟨s, t, u, v, σ, m, hst, htu, huv, hvX, hσ, hm, ?_⟩
      rcases hrec with ⟨h1, e1, e2, e3, e4⟩ | ⟨h1, h2, e1, e2, e3, e4⟩ | ⟨h1, h2, e1, e2, e3, e4⟩
      · exact Or.inl ⟨h1, Or.inr ⟨by simp [e3, e4], by simp [e1, e2]⟩⟩
      · exact Or.inr (Or.inl ⟨h1, h2, Or.inr ⟨by simp [e3, e4], by simp [e1, e2]⟩⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, Or.inr ⟨by simp [e3, e4], by simp [e1, e2]⟩⟩)

/-- Duplicates inequality in §4: `∑ (m_I - 1) ≤ ∑ choose(m_I, 2)`. -/
theorem C4_duplicates_le_choose_two {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 1 ≤ m i) :
    ∑ i ∈ s, (m i - 1) ≤ ∑ i ∈ s, Nat.choose (m i) 2 := by
  apply Finset.sum_le_sum
  intro i hi
  have h1 := hm i hi
  rw [Nat.choose_two_right]
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h]
  · have h2 : 2 ≤ m i := h
    have : 2 * (m i - 1) ≤ m i * (m i - 1) := Nat.mul_le_mul_right (m i - 1) h2
    omega

/-! ## Section 5: Half-band primes, `D_h ∣ M ∣ D_h * choose(b+h, h)`, integrality, and uniform bounds -/

/-- Every integer `1 ≤ m ≤ h` has a multiple in `{b+1, ..., b+h}`, so `D_h ∣ M`. -/
theorem C5_D_dvd_M (b h : ℕ) : D h ∣ shortIntervalLcm (b + h) h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [D, Nat.lcmUpto]
  · unfold D Nat.lcmUpto shortIntervalLcm
    apply Finset.lcm_dvd (f := id)
    intro m hm
    have hm_b := Finset.mem_Icc.mp hm
    have hmpos : 0 < m := by omega
    set t := m * (b / m + 1)
    have hdiv := Nat.div_add_mod b m
    have hmod := Nat.mod_lt b hmpos
    have ht_mem : t ∈ Finset.Icc (b + h - h + 1) (b + h) := by
      rw [Finset.mem_Icc]
      dsimp [t]
      rw [mul_add, mul_one]
      omega
    have hmdvd : m ∣ t := ⟨b / m + 1, rfl⟩
    exact dvd_trans hmdvd (Finset.dvd_lcm (s := Finset.Icc (b + h - h + 1) (b + h)) (f := id) ht_mem)

/-- `M ∣ D_h * choose(b+h, h)` (direct specialization of `short_interval_lcm_dvd`). -/
theorem C5_M_dvd_D_choose (b h : ℕ) :
    shortIntervalLcm (b + h) h ∣ D h * Nat.choose (b + h) h :=
  short_interval_lcm_dvd (b + h) h (Nat.le_add_left h b)

/-- Subtraction integrality in §5: if `b ≤ b' ≤ b + h` and `x, x' ≤ h`, then `M (δ - δ') ∈ ℤ`. -/
theorem C5_subtraction_integrality {x b x' b' h : ℕ} {δ δ' : ℚ} {k k' : ℤ}
    (hxb : x ≤ b) (hx'b' : x' ≤ b')
    (hbb' : b ≤ b') (hb'h : b' ≤ b + h) (hxh : x ≤ h) (hx'h : x' ≤ h)
    (heq : intervalSum x b + δ = (k : ℚ))
    (heq' : intervalSum x' b' + δ' = (k' : ℚ)) :
    ∃ z : ℤ, (shortIntervalLcm (b + h) h : ℚ) * (δ - δ') = (z : ℚ) := by
  set M := shortIntervalLcm (b + h) h
  have hmul_int : ∀ s : Finset ℕ, (∀ n ∈ s, n ∣ M) →
      ∃ z : ℤ, (M : ℚ) * (∑ n ∈ s, (n : ℚ)⁻¹) = (z : ℚ) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert n s hn ih =>
      obtain ⟨z₁, hz₁⟩ := ih (fun m hm => hs m (Finset.mem_insert_of_mem hm))
      obtain ⟨q, hq⟩ := hs n (Finset.mem_insert_self n s)
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · refine ⟨z₁, ?_⟩
        rw [Finset.sum_insert hn, mul_add, hz₁]
        simp
      · refine ⟨(q : ℤ) + z₁, ?_⟩
        rw [Finset.sum_insert hn, mul_add, hz₁, hq]
        have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hnpos)
        push_cast
        field_simp [hnQ]
  have h1 : ∃ z₁ : ℤ, (M : ℚ) * intervalSum b b' = (z₁ : ℚ) := by
    apply hmul_int
    intro n hn
    have hnb := Finset.mem_Ioc.mp hn
    exact Finset.dvd_lcm (s := Finset.Icc (b + h - h + 1) (b + h)) (f := id)
      (Finset.mem_Icc.mpr (by omega))
  have h2 : ∃ z₂ : ℤ, (M : ℚ) * intervalSum 0 x = (z₂ : ℚ) := by
    apply hmul_int
    intro n hn
    have hnb := Finset.mem_Ioc.mp hn
    have hd : n ∣ D h := Finset.dvd_lcm (s := Finset.Icc 1 h) (f := id)
      (Finset.mem_Icc.mpr (by omega))
    exact dvd_trans hd (C5_D_dvd_M b h)
  have h3 : ∃ z₃ : ℤ, (M : ℚ) * intervalSum 0 x' = (z₃ : ℚ) := by
    apply hmul_int
    intro n hn
    have hnb := Finset.mem_Ioc.mp hn
    have hd : n ∣ D h := Finset.dvd_lcm (s := Finset.Icc 1 h) (f := id)
      (Finset.mem_Icc.mpr (by omega))
    exact dvd_trans hd (C5_D_dvd_M b h)
  obtain ⟨z₁, hz₁⟩ := h1
  obtain ⟨z₂, hz₂⟩ := h2
  obtain ⟨z₃, hz₃⟩ := h3
  have hs1 := intervalSum_add_adjacent (Nat.zero_le x) hxb
  have hs2 := intervalSum_add_adjacent (Nat.zero_le x') hx'b'
  have hs3 := intervalSum_add_adjacent (Nat.zero_le b) hbb'
  refine ⟨(M : ℤ) * (k - k') + z₁ + z₂ - z₃, ?_⟩
  have hdiff : δ - δ' = ((k : ℚ) - (k' : ℚ)) + intervalSum b b' + intervalSum 0 x - intervalSum 0 x' := by
    linarith
  rw [hdiff]
  push_cast
  linarith

/-- Half-band prime product divides the reduced denominator `Q` whenever `2x < b`. -/
theorem C5_half_band_prime_prod_dvd_den {x b : ℕ} (h2x : 2 * x < b) :
    primeBandProduct b ∣ (intervalSum x b).den := by
  have hQne : (intervalSum x b).den ≠ 0 := Rat.den_nz _
  unfold primeBandProduct
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hpI := Finset.mem_Ioc.mp hp_mem.1
    have hp_prime := hp_mem.2
    have huniq : ∃! z, z ∈ Finset.Ioc x (x + (b - x)) ∧ p ^ 1 ∣ z := by
      refine ⟨p, ⟨by rw [Finset.mem_Ioc]; omega, by simp⟩, ?_⟩
      intro z ⟨hzI, hzdvd⟩
      have hzb := Finset.mem_Ioc.mp hzI
      obtain ⟨m, rfl⟩ := (by simpa using hzdvd : p ∣ z)
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hzb
        omega
      have hm2 : m < 2 := by
        have : p * m < p * 2 := by omega
        exact (Nat.mul_lt_mul_left hp_prime.pos).mp this
      have : m = 1 := by omega
      simp [this]
    have h := primePow_dvd_intervalSum_den_of_unique hp_prime (by decide : 1 ≤ 1) huniq
    simpa [show x + (b - x) = b by omega] using h

/-- Completely elementary (PNT-free!) denominator lower bound for §5: `2^b < Q^6` for `b ≥ 1024`. -/
theorem C5_elementary_den_lower_bound {x b : ℕ} (hb : 1024 ≤ b) (h2x : 2 * x < b) :
    2 ^ b < (intervalSum x b).den ^ 6 := by
  have hdvd := C5_half_band_prime_prod_dvd_den h2x
  have hle : primeBandProduct b ≤ (intervalSum x b).den :=
    Nat.le_of_dvd (Rat.den_pos _) hdvd
  exact lt_of_lt_of_le (two_pow_lt_primeBandProduct_pow_six b hb) (Nat.pow_le_pow_left hle 6)

/-- Uniform logarithmic inequality in §5: `log(1 + U log(2U) / η) ≤ 2 log(2U) + log(1/η)`
for all real `U ≥ 1` and `0 < η < 1/2`. -/
theorem C5_uniform_log_ineq {U η : ℝ} (hU : 1 ≤ U) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    Real.log (1 + U * Real.log (2 * U) / η) ≤ 2 * Real.log (2 * U) + Real.log (1 / η) := by
  have h2U_pos : 0 < 2 * U := by linarith
  have h2U_ge2 : 2 ≤ 2 * U := by linarith
  have hlog_nonneg : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (2 * U) ≤ 2 * U := by
    have h := Real.log_le_sub_one_of_pos h2U_pos
    linarith
  have harg_pos : 0 < 1 + U * Real.log (2 * U) / η := by positivity
  have hrhs_eq : 2 * Real.log (2 * U) + Real.log (1 / η) = Real.log ((2 * U) ^ 2 / η) := by
    rw [Real.log_div one_ne_zero hη0.ne', Real.log_one, Real.log_div (by positivity) hη0.ne',
      Real.log_pow]
    push_cast
    ring
  rw [hrhs_eq]
  apply Real.log_le_log harg_pos
  have hmul : η + U * Real.log (2 * U) ≤ (2 * U) ^ 2 := by
    have h1 : U * Real.log (2 * U) ≤ U * (2 * U) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith)
    nlinarith
  rw [le_div_iff₀ hη0, add_mul, div_mul_cancel₀ _ hη0.ne', one_mul]
  exact hmul

/-- Floor step with zero rounding loss in §5: `b' > b + ⌊h₀⌋` implies `b' > b + h₀`. -/
theorem C5_floor_step_strict {b b' : ℕ} {h₀ : ℝ}
    (hgt : b + Nat.floor h₀ < b') : (b : ℝ) + h₀ < (b' : ℝ) := by
  have h1 : b + Nat.floor h₀ + 1 ≤ b' := hgt
  have h2 : (b : ℝ) + (Nat.floor h₀ : ℝ) + 1 ≤ (b' : ℝ) := by exact_mod_cast h1
  have h3 : h₀ < (Nat.floor h₀ : ℝ) + 1 := Nat.lt_floor_add_one h₀
  linarith

/-! ## Section 6: Unrestricted-position singleton & overlapping two-interval obstructions -/

/-- Helper integral comparison: for `1 ≤ a ≤ b`, `(H a b : ℝ) ≤ log(b / (a - 1))` when `2 ≤ a`. -/
lemma harmonic_interval_le_log {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((H a b : ℚ) : ℝ) ≤ Real.log ((b : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
  have hstep : ∀ n : ℕ, 2 ≤ n → ((n : ℝ)⁻¹) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast (show 0 < n - 1 by omega)
    rw [← Real.log_div hn_pos.ne' hn1_pos.ne']
    have hdiv : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - (n : ℝ)⁻¹ := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self hn_pos.ne', one_div]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [hdiv] at hlog
    have hinv : Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) = -Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    rw [hdiv] at hinv
    linarith
  have htele : ∑ n ∈ Finset.Icc a b, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
      Real.log (b : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := by
    induction b, hab using Nat.le_induction with
    | base =>
      simp
    | succ k hka ih =>
      rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hsum_le : ∑ n ∈ Finset.Icc a b, ((n : ℝ)⁻¹) ≤
      ∑ n ∈ Finset.Icc a b, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) := by
    apply Finset.sum_le_sum
    intro n hn
    exact hstep n (by have := (Finset.mem_Icc.mp hn).1; omega)
  have hcast : ((H a b : ℚ) : ℝ) = ∑ n ∈ Finset.Icc a b, ((n : ℝ)⁻¹) := by
    unfold H
    push_cast
    rfl
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - 1 by omega)
  rw [hcast, Real.log_div hb_pos.ne' ha1_pos.ne', ← htele]
  exact hsum_le

/-- From `H a b ≥ 1/2` (`1 ≤ a ≤ b`), conclude `a - 1 ≤ exp(-1/2) * b` (including `a = 1`). -/
lemma start_bound_of_harmonic_ge_half {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hge : (1 / 2 : ℚ) ≤ H a b) :
    ((a - 1 : ℕ) : ℝ) ≤ Real.exp (-1 / 2) * (b : ℝ) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · simp
    positivity
  · have hlog := harmonic_interval_le_log (by omega) hab
    have hgeR : (1 / 2 : ℝ) ≤ ((H a b : ℚ) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hge
    have hle : (1 / 2 : ℝ) ≤ Real.log ((b : ℝ) / ((a - 1 : ℕ) : ℝ)) := le_trans hgeR hlog
    have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - 1 by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_log (div_pos hb_pos ha1_pos), le_div_iff₀ ha1_pos] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-1 / 2)).le
    rw [← mul_assoc, ← Real.exp_add] at hmul
    norm_num at hmul
    linarith

/-- §6 Case `m = 1`: `H a b + 1 ∈ ℤ` iff `a = b = 1`. -/
theorem C6_singleton_m_eq_one {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∃ k : ℤ, H a b + 1 = (k : ℚ)) ↔ a = 1 ∧ b = 1 := by
  rw [← interval_harmonic_int_iff_singleton_one ha hab]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - 1, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by push_cast; linarith⟩

/-- §6 Case `2 ≤ m ≤ b` start bound: `a - 1 ≤ exp(-1/2) * b`. -/
theorem C6_singleton_le_b_start_bound {a b m : ℕ} {k : ℤ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hm2 : 2 ≤ m)
    (heq : H a b + (m : ℚ)⁻¹ = (k : ℚ)) :
    ((a - 1 : ℕ) : ℝ) ≤ Real.exp (-1 / 2) * (b : ℝ) := by
  have hHpos : (0 : ℚ) < H a b := by
    unfold H
    apply Finset.sum_pos
    · intro n hn
      have hna := (Finset.mem_Icc.mp hn).1
      have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    · exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hmpos : (0 : ℚ) < (m : ℚ)⁻¹ := by positivity
  have hk1 : (1 : ℤ) ≤ k := by
    have hkpos : (0 : ℚ) < (k : ℚ) := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast hkpos
    omega
  have hmle : (m : ℚ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hm2)
  have hge : (1 / 2 : ℚ) ≤ H a b := by
    have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
    linarith
  exact start_bound_of_harmonic_ge_half ha hab hge

/-- §6 Case `2 ≤ m ≤ b` prime obstruction: no prime `p ∈ [a, b]` with `b < 2p` and `p ≠ m`
can exist. -/
theorem C6_singleton_le_b_prime_obstruction {a b m p : ℕ} {k : ℤ}
    (ha : 1 ≤ a) (hm1 : 1 ≤ m) (hmb : m ≤ b)
    (hp : p.Prime) (hap : a ≤ p) (hpb : p ≤ b) (hbp : b < 2 * p) (hpm : p ≠ m)
    (heq : H a b + (m : ℚ)⁻¹ = (k : ℚ)) : False := by
  have hpI : p ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hap, hpb⟩
  have huniq : ∀ n ∈ Finset.Icc a b, p ∣ n → n = p := by
    intro n hn hpn
    obtain ⟨q, rfl⟩ := hpn
    have hnb := Finset.mem_Icc.mp hn
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hnb
      omega
    have hq2 : q < 2 := (Nat.mul_lt_mul_left hp.pos).mp (by omega : p * q < p * 2)
    have : q = 1 := by omega
    simp [this]
  set S' : ℚ := ∑ n ∈ (Finset.Icc a b).erase p, (n : ℚ)⁻¹ with hS'def
  have hS'not : ¬ p ∣ S'.den := by
    rw [hS'def]
    exact erased_sum_den_not_dvd hp huniq
  have hsplit : H a b = (p : ℚ)⁻¹ + S' := by
    unfold H
    rw [hS'def, ← Finset.sum_erase_add (Finset.Icc a b) (fun n : ℕ => (n : ℚ)⁻¹) hpI]
    ring
  have hpm_ndvd : ¬ p ∣ m := by
    intro hd
    obtain ⟨q, rfl⟩ := hd
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hm1
      omega
    have hq2 : q < 2 := (Nat.mul_lt_mul_left hp.pos).mp (by omega : p * q < p * 2)
    have : q = 1 := by omega
    exact hpm (by simp [this])
  have hm_not : ¬ p ∣ ((m : ℚ)⁻¹).den := by
    rw [den_inv_natCast (by omega)]
    exact hpm_ndvd
  have hp_eq : (p : ℚ)⁻¹ = (-S' - (m : ℚ)⁻¹) + (k : ℚ) := by linarith
  have hnot : ¬ p ∣ ((p : ℚ)⁻¹).den := by
    rw [hp_eq]
    exact not_dvd_den_add_intCast k (not_dvd_den_sub hp (not_dvd_den_neg hS'not) hm_not)
  rw [den_inv_natCast hp.ne_zero] at hnot
  exact hnot (dvd_refl p)

/-- §6 Overlapping two-interval start bound: if `[a₁,b₁]` and `[a₂,b₂]` overlap with union
`[r,s]` and `H a₁ b₁ + H a₂ b₂ = k ∈ ℤ`, then `r - 1 ≤ exp(-1/2) * s`. -/
theorem C6_overlap_start_bound {a₁ b₁ a₂ b₂ : ℕ} {k : ℤ}
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂)
    (heq : H a₁ b₁ + H a₂ b₂ = (k : ℚ)) :
    let r := min a₁ a₂
    let s := max b₁ b₂
    ((r - 1 : ℕ) : ℝ) ≤ Real.exp (-1 / 2) * (s : ℝ) := by
  intro r s
  have hr : 1 ≤ r := le_min ha₁ ha₂
  have hrs : r ≤ s := le_trans (min_le_left _ _) (le_trans hab₁ (le_max_left _ _))
  have hsub1 : H a₁ b₁ ≤ H r s := by
    unfold H
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have hnb := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨le_trans (min_le_left _ _) hnb.1, le_trans hnb.2 (le_max_left _ _)⟩
    · intro n _ _; positivity
  have hsub2 : H a₂ b₂ ≤ H r s := by
    unfold H
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have hnb := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨le_trans (min_le_right _ _) hnb.1, le_trans hnb.2 (le_max_right _ _)⟩
    · intro n _ _; positivity
  have hpos1 : (0 : ℚ) < H a₁ b₁ := by
    unfold H
    exact Finset.sum_pos (fun n hn => by
      have hna := (Finset.mem_Icc.mp hn).1
      have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
      positivity)
      ⟨a₁, Finset.mem_Icc.mpr ⟨le_rfl, hab₁⟩⟩
  have hpos2 : (0 : ℚ) < H a₂ b₂ := by
    unfold H
    exact Finset.sum_pos (fun n hn => by
      have hna := (Finset.mem_Icc.mp hn).1
      have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
      positivity)
      ⟨a₂, Finset.mem_Icc.mpr ⟨le_rfl, hab₂⟩⟩
  have hk1 : (1 : ℤ) ≤ k := by
    have : (0 : ℚ) < (k : ℚ) := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast this
    omega
  have hge : (1 / 2 : ℚ) ≤ H r s := by
    have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
    linarith
  exact start_bound_of_harmonic_ge_half hr hrs hge

/-- §6 Overlapping two-interval odd-prime obstruction: no odd prime `p ∈ [r, s]` with `s < 2p`
can exist when `[a₁,b₁] ∩ [a₂,b₂] ≠ ∅` and `H a₁ b₁ + H a₂ b₂ = k ∈ ℤ`. -/
theorem C6_overlap_odd_prime_obstruction {a₁ b₁ a₂ b₂ p : ℕ} {k : ℤ}
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂)
    (hov : max a₁ a₂ ≤ min b₁ b₂)
    (hp : p.Prime) (hp_odd : p ≠ 2)
    (hrp : min a₁ a₂ ≤ p) (hps : p ≤ max b₁ b₂) (hsp : max b₁ b₂ < 2 * p)
    (heq : H a₁ b₁ + H a₂ b₂ = (k : ℚ)) : False := by
  have hmem_union : p ∈ Finset.Icc a₁ b₁ ∨ p ∈ Finset.Icc a₂ b₂ := by
    simp only [Finset.mem_Icc]
    omega
  have huniq : ∀ {u v : ℕ}, 1 ≤ u → v ≤ max b₁ b₂ → ∀ n ∈ Finset.Icc u v, p ∣ n → n = p := by
    intro u v hu hv n hn hpn
    obtain ⟨q, rfl⟩ := hpn
    have hnb := Finset.mem_Icc.mp hn
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hnb
      omega
    have hq2 : q < 2 := (Nat.mul_lt_mul_left hp.pos).mp (by omega : p * q < p * 2)
    have : q = 1 := by omega
    simp [this]
  have hsplit_gen : ∀ {u v : ℕ}, 1 ≤ u → v ≤ max b₁ b₂ →
      (p ∈ Finset.Icc u v → H u v = (p : ℚ)⁻¹ + ∑ n ∈ (Finset.Icc u v).erase p, (n : ℚ)⁻¹) ∧
      (¬ p ∈ Finset.Icc u v → ¬ p ∣ (H u v).den) := by
    intro u v hu hv
    constructor
    · intro hpI
      unfold H
      rw [← Finset.sum_erase_add (Finset.Icc u v) (fun n : ℕ => (n : ℚ)⁻¹) hpI]
      ring
    · intro hnotI
      unfold H
      have := not_dvd_den_sum hp (by decide : 1 ≤ 1) (Finset.Icc u v) (fun n hn hpn => by
        have hnp := huniq hu hv n hn (by simpa using hpn)
        exact hnotI (hnp ▸ hn))
      simpa using this
  have hS1 := hsplit_gen ha₁ (le_max_left b₁ b₂)
  have hS2 := hsplit_gen ha₂ (le_max_right b₁ b₂)
  by_cases h1 : p ∈ Finset.Icc a₁ b₁ <;> by_cases h2 : p ∈ Finset.Icc a₂ b₂
  · -- Occurs TWICE: `2 / p` has denominator `p` since `p` is an odd prime
    have hE1 : ¬ p ∣ (∑ n ∈ (Finset.Icc a₁ b₁).erase p, (n : ℚ)⁻¹).den :=
      erased_sum_den_not_dvd hp (huniq ha₁ (le_max_left b₁ b₂))
    have hE2 : ¬ p ∣ (∑ n ∈ (Finset.Icc a₂ b₂).erase p, (n : ℚ)⁻¹).den :=
      erased_sum_den_not_dvd hp (huniq ha₂ (le_max_right b₁ b₂))
    have h2p : (2 : ℚ) / (p : ℚ) =
        (-(∑ n ∈ (Finset.Icc a₁ b₁).erase p, (n : ℚ)⁻¹) -
          (∑ n ∈ (Finset.Icc a₂ b₂).erase p, (n : ℚ)⁻¹)) + (k : ℚ) := by
      rw [hS1.1 h1, hS2.1 h2] at heq
      ring_nf at heq ⊢
      linarith
    have hnot : ¬ p ∣ ((2 : ℚ) / (p : ℚ)).den := by
      rw [h2p]
      exact not_dvd_den_add_intCast k (not_dvd_den_sub hp (not_dvd_den_neg hE1) hE2)
    have hcop : Nat.Coprime ((2 : ℤ)).natAbs ((p : ℤ)).natAbs := by
      have hnd : ¬ p ∣ 2 := fun hd => by
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        have := hp.two_le
        omega
      exact (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hden2p : ((2 : ℚ) / (p : ℚ)).den = p := by
      have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have h := Rat.den_div_eq_of_coprime (a := (2 : ℤ)) (b := (p : ℤ)) hpZ hcop
      have hcast : ((2 : ℤ) : ℚ) / ((p : ℤ) : ℚ) = (2 : ℚ) / (p : ℚ) := by push_cast; rfl
      rw [← hcast]
      simpa using h
    rw [hden2p] at hnot
    exact hnot (dvd_refl p)
  · -- Occurs ONCE (in first interval only)
    have hE1 : ¬ p ∣ (∑ n ∈ (Finset.Icc a₁ b₁).erase p, (n : ℚ)⁻¹).den :=
      erased_sum_den_not_dvd hp (huniq ha₁ (le_max_left b₁ b₂))
    have hE2 : ¬ p ∣ (H a₂ b₂).den := hS2.2 h2
    have h1p : (p : ℚ)⁻¹ = (-(∑ n ∈ (Finset.Icc a₁ b₁).erase p, (n : ℚ)⁻¹) - H a₂ b₂) + (k : ℚ) := by
      rw [hS1.1 h1] at heq; linarith
    have hnot : ¬ p ∣ ((p : ℚ)⁻¹).den := by
      rw [h1p]
      exact not_dvd_den_add_intCast k (not_dvd_den_sub hp (not_dvd_den_neg hE1) hE2)
    rw [den_inv_natCast hp.ne_zero] at hnot
    exact hnot (dvd_refl p)
  · -- Occurs ONCE (in second interval only)
    have hE1 : ¬ p ∣ (H a₁ b₁).den := hS1.2 h1
    have hE2 : ¬ p ∣ (∑ n ∈ (Finset.Icc a₂ b₂).erase p, (n : ℚ)⁻¹).den :=
      erased_sum_den_not_dvd hp (huniq ha₂ (le_max_right b₁ b₂))
    have h1p : (p : ℚ)⁻¹ = (-H a₁ b₁ - ∑ n ∈ (Finset.Icc a₂ b₂).erase p, (n : ℚ)⁻¹) + (k : ℚ) := by
      rw [hS2.1 h2] at heq; linarith
    have hnot : ¬ p ∣ ((p : ℚ)⁻¹).den := by
      rw [h1p]
      exact not_dvd_den_add_intCast k (not_dvd_den_sub hp (not_dvd_den_neg hE1) hE2)
    rw [den_inv_natCast hp.ne_zero] at hnot
    exact hnot (dvd_refl p)
  · -- Impossible since `p ∈ [a₁,b₁] ∪ [a₂,b₂]`
    rcases hmem_union with h | h
    · exact h1 h
    · exact h2 h

end Erdos288.Review
