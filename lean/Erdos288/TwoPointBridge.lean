import Erdos288.TwoPointCompression
import Erdos288.IntervalPowerDen
import Erdos288.HeightBound

/- Erdős #288 · D10 closing the two-point compression bridge (2026-12-15).

The total target takes the signed harmonic identity
`(H_v - H_u) - r = ±(H_{B+h} - H_B)` (with `r` an integer), together with
`u < v`, `0 < h`, `512v ≤ Y ≤ B`, and `B+h < 2Y`.  It proves
`4h < v` and `∀ y ∈ (B, B+h], y ∣ D v`.

The reduction uses:
* lower prefix denominator `∣ D v`;
* denominator invariance under subtracting an integer and negating;
* D08 (unique prime powers and `D(max v h)` divisibility);
* D09 (`h < 2v`);
* D07's short-interval/binomial wrapper and two-point spacing lemma.
-/

namespace Erdos288.Review

/-- If `B > 256h`, then `Nat.choose (B+h) h > 256^h`. -/
private lemma choose_gt_256_pow_of_gt {B h : Nat} (hh : 0 < h) (hB : 256 * h < B) :
    256 ^ h < Nat.choose (B + h) h := by
  have hfacpos : 0 < h.factorial := Nat.factorial_pos h
  have hq : ((((B + h) + 1 - h : Nat) : ℚ) ^ h) ≤
      (Nat.choose (B + h) h : ℚ) * (h.factorial : ℚ) := by
    have hpow := Nat.pow_le_choose (α := ℚ) (r := h) (n := B + h)
    have hf : (0 : ℚ) < (h.factorial : ℚ) := by exact_mod_cast hfacpos
    rwa [div_le_iff₀ hf] at hpow
  have hnat : ((B + h) + 1 - h) ^ h ≤ Nat.choose (B + h) h * h.factorial := by
    exact_mod_cast hq
  have hsub : (B + h) + 1 - h = B + 1 := by omega
  have hnat' : (B + 1) ^ h ≤ Nat.choose (B + h) h * h.factorial := by
    simpa [hsub] using hnat
  have hB1 : 256 * h < B + 1 := by omega
  have hpowlt : (256 * h) ^ h < (B + 1) ^ h :=
    Nat.pow_lt_pow_left hB1 hh.ne'
  have hpow_eq : (256 * h) ^ h = 256 ^ h * h ^ h := by rw [mul_pow]
  have h2 : 256 ^ h * h ^ h < (B + 1) ^ h := by
    rwa [hpow_eq] at hpowlt
  have hfacle : h.factorial ≤ h ^ h := Nat.factorial_le_pow h
  have h1 : 256 ^ h * h.factorial ≤ 256 ^ h * h ^ h :=
    Nat.mul_le_mul_left (256 ^ h) hfacle
  have h3 : 256 ^ h * h.factorial < Nat.choose (B + h) h * h.factorial :=
    lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hnat')
  exact Nat.lt_of_mul_lt_mul_right h3

/-- The sign identity reduces the upper denominator divisibility to the lower
prefix denominator, which always divides `D v`. -/
theorem upper_den_dvd_D_of_sign {u v B h : Nat} {r : ℤ}
    (huv : u < v)
    (hsign : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          intervalSum B (B + h)) ∨
       (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          -intervalSum B (B + h))) :
    (intervalSum B (B + h)).den ∣ D v := by
  have hprefixD : (intervalSum 0 v - intervalSum 0 u).den ∣ D v := by
    refine dvd_trans (Rat.sub_den_dvd_lcm (intervalSum 0 v) (intervalSum 0 u)) ?_
    refine Nat.lcm_dvd_iff.mpr ⟨?_, ?_⟩
    · exact den_intervalSum_dvd_D (Nat.zero_le v)
    · refine dvd_trans (den_intervalSum_dvd_D (Nat.zero_le u)) ?_
      unfold D
      exact Nat.lcmUpto_dvd_lcmUpto (le_of_lt huv)
  have hPden : (intervalSum 0 v - intervalSum 0 u - (r : ℚ)).den =
      (intervalSum 0 v - intervalSum 0 u).den :=
    Rat.sub_intCast_den (intervalSum 0 v - intervalSum 0 u) r
  rcases hsign with hpos | hneg
  · rw [← hpos, hPden]
    exact hprefixD
  · have hUden : (intervalSum B (B + h)).den =
        (intervalSum 0 v - intervalSum 0 u - (r : ℚ)).den := by
      rw [hneg]
      exact (Rat.den_neg_eq_den (intervalSum B (B + h))).symm
    rw [hUden, hPden]
    exact hprefixD

/-- D10.1: under the upper denominator divisibility condition, the
short-interval wrapper yields `C(B+h,h) ≤ 4^(max v h)`. -/
theorem choose_le_four_pow_max_of_den_dvd_D {B h v : Nat}
    (hh : 0 < h)
    (hdvdDen : (intervalSum B (B + h)).den ∣ D v) :
    Nat.choose (B + h) h ≤ 4 ^ max v h := by
  have hdvd_max := interval_dvd_D_max_of_den_dvd_D hdvdDen
  have hIcc : Finset.Icc ((B + h) - h + 1) (B + h) =
      Finset.Ioc B (B + h) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  refine choose_le_four_pow_of_shortInterval_dvd_D (B := B + h) (h := h)
    (v := max v h) hh (by omega) ?_
  intro x hx
  rw [hIcc] at hx
  exact hdvd_max x hx

/-- D10.2: if additionally `h < 2v` and `512v ≤ B`, then `h < v`. -/
theorem h_lt_v_of_den_dvd_D {B h v : Nat}
    (hh : 0 < h) (hBv : 512 * v ≤ B) (hh2v : h < 2 * v)
    (hdvdDen : (intervalSum B (B + h)).den ∣ D v) :
    h < v := by
  by_contra hnot
  have hvle : v ≤ h := by omega
  have hchoose := choose_le_four_pow_max_of_den_dvd_D hh hdvdDen
  have hmax : max v h = h := Nat.max_eq_right hvle
  rw [hmax] at hchoose
  have hB256 : 256 * h < B := by omega
  have hchoose_gt : 256 ^ h < Nat.choose (B + h) h :=
    choose_gt_256_pow_of_gt hh hB256
  have h4le : 4 ^ h ≤ 256 ^ h :=
    Nat.pow_le_pow_left (by norm_num : 4 ≤ 256) h
  omega

/-- Conditional closing lemma: under the upper denominator divisibility
condition, `h < 2v`, and `512v ≤ B`, one gets both `4h < v` and the
short-interval divisibility into `D v`. -/
theorem four_mul_lt_and_dvd_of_den_dvd_D {B h v : Nat}
    (hh : 0 < h) (hBv : 512 * v ≤ B) (hh2v : h < 2 * v)
    (hdvdDen : (intervalSum B (B + h)).den ∣ D v) :
    4 * h < v ∧ ∀ y ∈ Finset.Ioc B (B + h), y ∣ D v := by
  have hhv : h < v := h_lt_v_of_den_dvd_D hh hBv hh2v hdvdDen
  have hmax : max v h = v := Nat.max_eq_left (le_of_lt hhv)
  have hdvd_max := interval_dvd_D_max_of_den_dvd_D hdvdDen
  have hdvd_v : ∀ y ∈ Finset.Ioc B (B + h), y ∣ D v := by
    intro y hy
    have := hdvd_max y hy
    simpa [hmax] using this
  have hchoose_max := choose_le_four_pow_max_of_den_dvd_D hh hdvdDen
  have hchoose : Nat.choose (B + h) h ≤ 4 ^ v := by
    simpa [hmax] using hchoose_max
  have hfour : 4 * h < v :=
    four_mul_lt_of_choose_le_four_pow (Y := B) (B := B + h)
      hh hhv hBv (by omega : B ≤ B + h) hchoose
  exact ⟨hfour, hdvd_v⟩

/-- Total D10 target: from the signed harmonic identity for an integer `r`,
derive `4h < v` and `∀ y ∈ (B, B+h], y ∣ D v`. -/
theorem two_point_compression {u v B h Y : Nat} {r : ℤ}
    (huv : u < v) (hh : 0 < h)
    (hY1 : 512 * v ≤ Y) (hY2 : Y ≤ B) (hB2Y : B + h < 2 * Y)
    (hsign : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          intervalSum B (B + h)) ∨
       (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          -intervalSum B (B + h))) :
    4 * h < v ∧ ∀ y ∈ Finset.Ioc B (B + h), y ∣ D v := by
  have hUdenDv : (intervalSum B (B + h)).den ∣ D v :=
    upper_den_dvd_D_of_sign huv hsign
  have hD09 : h < 2 * v :=
    h_lt_two_mul_v_of_den_dvd_D (B := B) hh (by omega : 1 ≤ v) hUdenDv
  have hBv : 512 * v ≤ B := le_trans hY1 hY2
  have _ := hB2Y
  exact four_mul_lt_and_dvd_of_den_dvd_D (B := B) (h := h) (v := v)
    hh hBv hD09 hUdenDv

end Erdos288.Review
