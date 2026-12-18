import Erdos288.ZeroRExclusion

/- Erdős #288 · D13 sign of `r` and left-endpoint doubling (2026-12-15).

From D12 (`r ≠ 0`), positivity and the upper bound
`I(B,B+h) < 1/8`, one gets `1 ≤ r`; hence `I(u,v) > 7/8`.
If `2u ≥ v`, the elementary rational bound
`I(u,v) ≤ 3/4 - 1/(4(v-u)) < 7/8` gives a contradiction, so `2u < v`.
-/

namespace Erdos288.Review

/-- A rational pointwise quadratic upper bound for `1/(ℓ+j)`. -/
private lemma inv_le_quadratic {ℓ j : Nat} (hjpos : 0 < j) (hjle : j ≤ ℓ) :
    (((ℓ + j : Nat) : ℚ)⁻¹) ≤
      ((2 * ℓ - j : Nat) : ℚ) / ((2 * ℓ ^ 2 : Nat) : ℚ) := by
  have hℓpos : 0 < ℓ := lt_of_lt_of_le hjpos hjle
  have hden1 : (0 : ℚ) < ((ℓ + j : Nat) : ℚ) := by positivity
  have hden2 : (0 : ℚ) < ((2 * ℓ ^ 2 : Nat) : ℚ) := by positivity
  rw [← one_div]
  rw [div_le_div_iff₀ hden1 hden2]
  have hcast : ((2 * ℓ - j : Nat) : ℚ) = 2 * (ℓ : ℚ) - (j : ℚ) := by
    rw [Nat.cast_sub (by omega : j ≤ 2 * ℓ)]
    push_cast
    ring
  have hden2' : ((2 * ℓ ^ 2 : Nat) : ℚ) = 2 * (ℓ : ℚ) ^ 2 := by
    push_cast
    ring
  rw [hcast, hden2', Nat.cast_add]
  have hleQ : (j : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hjle
  have hjnonneg : (0 : ℚ) ≤ (j : ℚ) := by positivity
  nlinarith

/-- Sum over `Ioc 0 ℓ` reindexed by `j = i+1`. -/
private lemma sum_Ioc_zero_eq_sum_range (ℓ : Nat) (f : Nat → ℚ) :
    (∑ j ∈ Finset.Ioc 0 ℓ, f j) = ∑ i ∈ Finset.range ℓ, f (i + 1) := by
  have hset : Finset.Ioc 0 ℓ = (Finset.range ℓ).image (fun i => i + 1) := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      obtain ⟨h0, hle⟩ := h
      refine ⟨j - 1, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hset, Finset.sum_image]
  intro a ha b hb hab
  exact Nat.succ.inj hab

/-- The exact quadratic band sum:
`∑_{j=1}^ℓ (2ℓ-j)/(2ℓ²) = 3/4 - 1/(4ℓ)`. -/
private lemma sum_band_quadratic (ℓ : Nat) (hℓ : 0 < ℓ) :
    (∑ j ∈ Finset.Ioc 0 ℓ,
        (((2 * ℓ - j : Nat) : ℚ) / ((2 * ℓ ^ 2 : Nat) : ℚ))) =
      3 / 4 - 1 / (4 * (ℓ : ℚ)) := by
  rw [← Finset.sum_div, sum_Ioc_zero_eq_sum_range]
  have hterm : ∀ i ∈ Finset.range ℓ,
      (((2 * ℓ - (i + 1) : Nat) : ℚ)) = (2 * (ℓ : ℚ) - 1) - (i : ℚ) := by
    intro i hi
    have hi' : i < ℓ := Finset.mem_range.mp hi
    have hle : i + 1 ≤ 2 * ℓ := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsumi_nat : ∑ i ∈ Finset.range ℓ, i = ℓ * (ℓ - 1) / 2 := by
    rw [Finset.sum_range_id]
  have hsumi : (∑ i ∈ Finset.range ℓ, (i : ℚ)) =
      ((ℓ * (ℓ - 1) / 2 : Nat) : ℚ) := by
    have hcast := congrArg (fun n : Nat => (n : ℚ)) hsumi_nat
    simpa [Nat.cast_sum] using hcast
  rw [hsumi]
  have hden : ((2 * ℓ ^ 2 : Nat) : ℚ) = 2 * (ℓ : ℚ) ^ 2 := by
    push_cast
    ring
  have hdivcast : ((ℓ * (ℓ - 1) / 2 : Nat) : ℚ) =
      ((ℓ : ℚ) * ((ℓ : ℚ) - 1)) / 2 := by
    have hdvd : 2 ∣ ℓ * (ℓ - 1) := (Nat.even_mul_pred_self ℓ).two_dvd
    rw [Nat.cast_div hdvd (by norm_num : (2 : ℚ) ≠ 0)]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]
    ring
  rw [hden, hdivcast]
  have hℓQ : (ℓ : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hℓ)
  field_simp [hℓQ]
  ring

/-- Under `4h < v`, `512v ≤ B`, the upper short sum is below `1/8`. -/
private lemma upperSum_lt_eighth {B h v Y : Nat}
    (hh : 0 < h) (hY1 : 512 * v ≤ Y) (hY2 : Y ≤ B) (h4h : 4 * h < v) :
    intervalSum B (B + h) < (1 / 8 : ℚ) := by
  have hBv : 512 * v ≤ B := le_trans hY1 hY2
  have hbounds := (intervalSum_bounds (a := B) (b := B + h) (by omega)).2
  have hsub : (B + h) - B = h := by omega
  have hup : intervalSum B (B + h) ≤ (h : ℚ) / ((B + 1 : Nat) : ℚ) := by
    simpa [hsub] using hbounds
  have h8h : 8 * h < B + 1 := by omega
  have hfrac_lt : (h : ℚ) / ((B + 1 : Nat) : ℚ) < (1 / 8 : ℚ) := by
    have hpos : (0 : ℚ) < ((B + 1 : Nat) : ℚ) := by positivity
    rw [div_lt_iff₀ hpos]
    have h8hQ : (8 : ℚ) * (h : ℚ) < ((B + 1 : Nat) : ℚ) := by
      exact_mod_cast h8h
    linarith
  exact lt_of_le_of_lt hup hfrac_lt

/-- D13 part 1: the integer shift is positive. -/
theorem one_le_r_of_sign {u v B h Y : Nat} {r : ℤ}
    (huv : u < v) (hh : 0 < h)
    (hY1 : 512 * v ≤ Y) (hY2 : Y ≤ B) (hB2Y : B + h < 2 * Y)
    (hsign : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          intervalSum B (B + h)) ∨
       (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          -intervalSum B (B + h))) :
    1 ≤ r := by
  have h4h : 4 * h < v :=
    (two_point_compression (r := r) huv hh hY1 hY2 hB2Y hsign).1
  have hUpos : 0 < intervalSum B (B + h) := intervalSum_pos (by omega)
  have hU_lt : intervalSum B (B + h) < (1 / 8 : ℚ) :=
    upperSum_lt_eighth hh hY1 hY2 h4h
  have hLpos : 0 < intervalSum 0 v - intervalSum 0 u := by
    rw [prefix_diff_eq_intervalSum (le_of_lt huv)]
    exact intervalSum_pos huv
  have h_gt : (-1 / 8 : ℚ) < (r : ℚ) := by
    rcases hsign with hpos | hneg
    · linarith [hLpos, hU_lt, hpos]
    · linarith [hLpos, hUpos, hneg]
  have hrne : r ≠ 0 := r_ne_zero_of_sign huv hh hY1 hY2 hB2Y hsign
  have hr_nonneg : 0 ≤ r := by
    by_contra hnot
    have hrle : r ≤ -1 := by omega
    have hrleQ : (r : ℚ) ≤ -1 := by exact_mod_cast hrle
    linarith
  have hrpos : 0 < r := by
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · omega
    · exact hgt
  omega

/-- D13 part 2: the left endpoint is separated by a factor of two. -/
theorem two_mul_u_lt_v_of_sign {u v B h Y : Nat} {r : ℤ}
    (huv : u < v) (hh : 0 < h)
    (hY1 : 512 * v ≤ Y) (hY2 : Y ≤ B) (hB2Y : B + h < 2 * Y)
    (hsign : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          intervalSum B (B + h)) ∨
       (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          -intervalSum B (B + h))) :
    2 * u < v := by
  have hr1 : 1 ≤ r :=
    one_le_r_of_sign huv hh hY1 hY2 hB2Y hsign
  have h4h : 4 * h < v :=
    (two_point_compression (r := r) huv hh hY1 hY2 hB2Y hsign).1
  have hUpos : 0 < intervalSum B (B + h) := intervalSum_pos (by omega)
  have hU_lt : intervalSum B (B + h) < (1 / 8 : ℚ) :=
    upperSum_lt_eighth hh hY1 hY2 h4h
  have hLp_gt : (7 / 8 : ℚ) < intervalSum 0 v - intervalSum 0 u := by
    have hrQ : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr1
    rcases hsign with hpos | hneg
    · linarith [hpos, hrQ, hUpos]
    · linarith [hneg, hrQ, hU_lt]
  have hIgt : (7 / 8 : ℚ) < intervalSum u v := by
    rw [← prefix_diff_eq_intervalSum (le_of_lt huv)]
    exact hLp_gt
  by_contra hnot
  have hv_le : v ≤ 2 * u := by omega
  let ℓ : Nat := v - u
  have hℓpos : 0 < ℓ := by omega
  have hu_ge : ℓ ≤ u := by omega
  have hIoc : Finset.Ioc u v = (Finset.Ioc 0 ℓ).image (fun j => u + j) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨hxu, hxv⟩ := hx
      refine ⟨x - u, ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · omega
    · rintro ⟨j, hj, rfl⟩
      constructor <;> omega
  have hsum_eq : intervalSum u v =
      ∑ j ∈ Finset.Ioc 0 ℓ, ((u + j : Nat) : ℚ)⁻¹ := by
    unfold intervalSum
    rw [hIoc, Finset.sum_image]
    intro a ha b hb hab
    change u + a = u + b at hab
    omega
  have hsum1 : (∑ j ∈ Finset.Ioc 0 ℓ, ((u + j : Nat) : ℚ)⁻¹) ≤
      ∑ j ∈ Finset.Ioc 0 ℓ, ((ℓ + j : Nat) : ℚ)⁻¹ := by
    apply Finset.sum_le_sum
    intro j hj
    have hjI := Finset.mem_Ioc.mp hj
    have hpos : (0 : ℚ) < ((ℓ + j : Nat) : ℚ) := by positivity
    have hle : ((ℓ + j : Nat) : ℚ) ≤ ((u + j : Nat) : ℚ) := by
      have h : ℓ + j ≤ u + j := by omega
      exact_mod_cast h
    have h := one_div_le_one_div_of_le hpos hle
    simpa [one_div] using h
  have hsum2 : (∑ j ∈ Finset.Ioc 0 ℓ, ((ℓ + j : Nat) : ℚ)⁻¹) ≤
      ∑ j ∈ Finset.Ioc 0 ℓ,
        (((2 * ℓ - j : Nat) : ℚ) / ((2 * ℓ ^ 2 : Nat) : ℚ)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjI := Finset.mem_Ioc.mp hj
    exact inv_le_quadratic hjI.1 hjI.2
  have hI_le : intervalSum u v ≤ 3 / 4 - 1 / (4 * (ℓ : ℚ)) := by
    calc
      intervalSum u v = ∑ j ∈ Finset.Ioc 0 ℓ, ((u + j : Nat) : ℚ)⁻¹ := hsum_eq
      _ ≤ ∑ j ∈ Finset.Ioc 0 ℓ, ((ℓ + j : Nat) : ℚ)⁻¹ := hsum1
      _ ≤ ∑ j ∈ Finset.Ioc 0 ℓ,
            (((2 * ℓ - j : Nat) : ℚ) / ((2 * ℓ ^ 2 : Nat) : ℚ)) := hsum2
      _ = 3 / 4 - 1 / (4 * (ℓ : ℚ)) := sum_band_quadratic ℓ hℓpos
  have hlt78 : 3 / 4 - 1 / (4 * (ℓ : ℚ)) < (7 / 8 : ℚ) := by
    have hℓQ : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast hℓpos
    have hposinv : 0 < 1 / (4 * (ℓ : ℚ)) := by positivity
    linarith
  have hI_lt : intervalSum u v < (7 / 8 : ℚ) := lt_of_le_of_lt hI_le hlt78
  linarith

/-- D13 total new target: `1 ≤ r` and `2u < v`. -/
theorem one_le_r_and_two_mul_u_lt_v {u v B h Y : Nat} {r : ℤ}
    (huv : u < v) (hh : 0 < h)
    (hY1 : 512 * v ≤ Y) (hY2 : Y ≤ B) (hB2Y : B + h < 2 * Y)
    (hsign : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          intervalSum B (B + h)) ∨
       (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          -intervalSum B (B + h))) :
    1 ≤ r ∧ 2 * u < v := by
  exact ⟨one_le_r_of_sign huv hh hY1 hY2 hB2Y hsign,
    two_mul_u_lt_v_of_sign huv hh hY1 hY2 hB2Y hsign⟩

/-- Combined wrapper: the D13 target together with the old D10 conclusion
`4h < v` and `∀ y ∈ (B,B+h], y ∣ D v`. -/
theorem two_point_compression_left {u v B h Y : Nat} {r : ℤ}
    (huv : u < v) (hh : 0 < h)
    (hY1 : 512 * v ≤ Y) (hY2 : Y ≤ B) (hB2Y : B + h < 2 * Y)
    (hsign : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          intervalSum B (B + h)) ∨
       (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          -intervalSum B (B + h))) :
    1 ≤ r ∧ 2 * u < v ∧
      (4 * h < v ∧ ∀ y ∈ Finset.Ioc B (B + h), y ∣ D v) := by
  have hnew := one_le_r_and_two_mul_u_lt_v huv hh hY1 hY2 hB2Y hsign
  have hold := two_point_compression (r := r) huv hh hY1 hY2 hB2Y hsign
  exact ⟨hnew.1, hnew.2, hold⟩

end Erdos288.Review
