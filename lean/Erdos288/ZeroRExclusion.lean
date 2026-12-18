import Erdos288.BandDenLcm
import Erdos288.TwoPointBridge
import Erdos288.TripleCompressionAux
import Erdos288.ElementaryGrowth

/- Erdős #288 · D12 excluding the integer shift `r = 0` (2026-12-15).

Under the D10 signed-identity hypotheses, the integer `r` cannot vanish.
The proof uses the rational interval-sum estimates to get `v-u < h`, then
compares two binomial bounds:
`C(B+h,h) ≥ 512^h C(v,h)` and
`C(B+h,h) ≤ 16^h C(v,h)`, impossible for `h > 0`.
-/

namespace Erdos288.Review

/-- Prefix sum difference is the interval sum. -/
theorem prefix_diff_eq_intervalSum {u v : Nat} (huv : u ≤ v) :
    intervalSum 0 v - intervalSum 0 u = intervalSum u v := by
  unfold intervalSum
  have hsplit : Finset.Ioc 0 v = Finset.Ioc 0 u ∪ Finset.Ioc u v := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ioc 0 u) (Finset.Ioc u v) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_Ioc] at hx hy
    omega
  rw [hsplit, Finset.sum_union hdisj]
  ring

/-- A nonempty interval sum of positive reciprocals is positive. -/
theorem intervalSum_pos {a b : Nat} (hab : a < b) : 0 < intervalSum a b := by
  unfold intervalSum
  apply Finset.sum_pos
  · intro n hn
    have hnpos : 0 < n := by
      have h := (Finset.mem_Ioc.mp hn).1
      omega
    have hQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
    exact inv_pos.mpr hQ
  · refine ⟨a + 1, ?_⟩
    exact Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self a, by omega⟩

/-- Elementary rational bounds for an interval reciprocal sum:
`(b-a)/b ≤ intervalSum a b ≤ (b-a)/(a+1)` for `a < b`. -/
theorem intervalSum_bounds {a b : Nat} (hab : a < b) :
    ((b - a : Nat) : ℚ) / (b : ℚ) ≤ intervalSum a b ∧
      intervalSum a b ≤ ((b - a : Nat) : ℚ) / ((a + 1 : Nat) : ℚ) := by
  have hcard : (Finset.Ioc a b).card = b - a := by
    have hIoc : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hIoc, Nat.card_Ico]
    omega
  constructor
  · have hsumconst : (∑ n ∈ Finset.Ioc a b, ((b : ℚ)⁻¹)) =
        ((b - a : Nat) : ℚ) / (b : ℚ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
    have hstep : (∑ n ∈ Finset.Ioc a b, ((b : ℚ)⁻¹)) ≤
        ∑ n ∈ Finset.Ioc a b, ((n : ℚ)⁻¹) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnle : n ≤ b := (Finset.mem_Ioc.mp hn).2
      have hnpos : 0 < n := by
        have h := (Finset.mem_Ioc.mp hn).1
        omega
      have hposQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
      have hleQ : (n : ℚ) ≤ (b : ℚ) := by exact_mod_cast hnle
      have h := one_div_le_one_div_of_le hposQ hleQ
      simpa [one_div] using h
    calc
      ((b - a : Nat) : ℚ) / (b : ℚ) =
          ∑ n ∈ Finset.Ioc a b, ((b : ℚ)⁻¹) := hsumconst.symm
      _ ≤ ∑ n ∈ Finset.Ioc a b, ((n : ℚ)⁻¹) := hstep
      _ = intervalSum a b := rfl
  · have hsumconst : (∑ n ∈ Finset.Ioc a b, (((a + 1 : Nat) : ℚ)⁻¹)) =
        ((b - a : Nat) : ℚ) / ((a + 1 : Nat) : ℚ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
    have hstep : (∑ n ∈ Finset.Ioc a b, ((n : ℚ)⁻¹)) ≤
        ∑ n ∈ Finset.Ioc a b, (((a + 1 : Nat) : ℚ)⁻¹) := by
      apply Finset.sum_le_sum
      intro n hn
      have hle : a + 1 ≤ n := by
        have h := (Finset.mem_Ioc.mp hn).1
        omega
      have hposQ : (0 : ℚ) < ((a + 1 : Nat) : ℚ) := by positivity
      have hleQ : ((a + 1 : Nat) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hle
      have h := one_div_le_one_div_of_le hposQ hleQ
      simpa [one_div] using h
    calc
      intervalSum a b = ∑ n ∈ Finset.Ioc a b, ((n : ℚ)⁻¹) := rfl
      _ ≤ ∑ n ∈ Finset.Ioc a b, (((a + 1 : Nat) : ℚ)⁻¹) := hstep
      _ = ((b - a : Nat) : ℚ) / ((a + 1 : Nat) : ℚ) := hsumconst

/-- The binomial coefficient `C(n,k)` increases with `k` while `2k ≤ n`. -/
private lemma choose_le_choose_of_le_half {n k l : Nat} (hkl : k ≤ l)
    (hl : 2 * l ≤ n) :
    Nat.choose n k ≤ Nat.choose n l := by
  have hstep : ∀ m, 2 * (m + 1) ≤ n →
      Nat.choose n m ≤ Nat.choose n (m + 1) := by
    intro m hm
    have h := Nat.choose_succ_right_eq n m
    have hle : m + 1 ≤ n - m := by omega
    have hpos : 0 < m + 1 := by omega
    have h1 : Nat.choose n m * (m + 1) ≤ Nat.choose n m * (n - m) :=
      Nat.mul_le_mul_left (Nat.choose n m) hle
    rw [← h] at h1
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have hmain : ∀ m, k ≤ m → 2 * m ≤ n → Nat.choose n k ≤ Nat.choose n m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        intro _
        exact le_rfl
    | succ m hm ih =>
        intro hmle
        have hprev : 2 * m ≤ n := by omega
        exact le_trans (ih hprev) (hstep m (by omega))
  exact hmain l hkl hl

/-- Pure integer comparison: `C(B+h,h) > 256^h`-type lower bound under
`512v ≤ B`, specialized to the exact `512^h C(v,h)` form. -/
private lemma choose_ge_512_pow {B h v : Nat} (hBv : 512 * v ≤ B) :
    512 ^ h * Nat.choose v h ≤ Nat.choose (B + h) h := by
  have hprod : ∀ i ∈ Finset.range h, 512 * (v - i) ≤ (B + h) - i := by
    intro i hi
    have hi' : i < h := Finset.mem_range.mp hi
    have hvi : v - i ≤ v := Nat.sub_le _ _
    have h1 : 512 * (v - i) ≤ 512 * v := Nat.mul_le_mul_left 512 hvi
    have h3 : B ≤ B + h - i := by omega
    omega
  have hprod_le : (∏ i ∈ Finset.range h, 512 * (v - i)) ≤
      ∏ i ∈ Finset.range h, ((B + h) - i) :=
    Finset.prod_le_prod hprod
  have hdesc : 512 ^ h * v.descFactorial h ≤ (B + h).descFactorial h := by
    calc
      512 ^ h * v.descFactorial h =
          512 ^ h * ∏ i ∈ Finset.range h, (v - i) := by
            rw [Nat.descFactorial_eq_prod_range]
      _ = (∏ i ∈ Finset.range h, (512 : Nat)) *
            ∏ i ∈ Finset.range h, (v - i) := by
            rw [Finset.prod_const, Finset.card_range]
      _ = ∏ i ∈ Finset.range h, 512 * (v - i) :=
            (Finset.prod_mul_distrib).symm
      _ ≤ ∏ i ∈ Finset.range h, ((B + h) - i) := hprod_le
      _ = (B + h).descFactorial h := by
            rw [Nat.descFactorial_eq_prod_range]
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hdesc' : h.factorial * (512 ^ h * Nat.choose v h) ≤
      h.factorial * Nat.choose (B + h) h := by
    calc
      h.factorial * (512 ^ h * Nat.choose v h) =
          512 ^ h * (h.factorial * Nat.choose v h) := by ring
      _ ≤ h.factorial * Nat.choose (B + h) h := hdesc
  exact Nat.le_of_mul_le_mul_left hdesc' (Nat.factorial_pos h)

/-- Pure combinatorial contradiction: `C(B+h,h) ≤ 16^h C(v,h)` is impossible
when `512v ≤ B` and `0 < h < v`. -/
theorem no_binomial_chain {B h v : Nat} (hh : 0 < h) (hBv : 512 * v ≤ B)
    (hhv : h < v)
    (hupper : Nat.choose (B + h) h ≤ 16 ^ h * Nat.choose v h) : False := by
  have hlow : 512 ^ h * Nat.choose v h ≤ Nat.choose (B + h) h :=
    choose_ge_512_pow hBv
  have hle : 512 ^ h * Nat.choose v h ≤ 16 ^ h * Nat.choose v h :=
    le_trans hlow hupper
  have hCpos : 0 < Nat.choose v h := Nat.choose_pos (le_of_lt hhv)
  have hle' : Nat.choose v h * 512 ^ h ≤ Nat.choose v h * 16 ^ h := by
    simpa [Nat.mul_comm] using hle
  have hpow : 512 ^ h ≤ 16 ^ h :=
    Nat.le_of_mul_le_mul_left hle' hCpos
  have hlt : 16 ^ h < 512 ^ h :=
    Nat.pow_lt_pow_left (by norm_num : 16 < 512) hh.ne'
  omega

/-- D12: the integer `r` in the signed identity cannot be zero. -/
theorem r_ne_zero_of_sign {u v B h Y : Nat} {r : ℤ}
    (huv : u < v) (hh : 0 < h)
    (hY1 : 512 * v ≤ Y) (hY2 : Y ≤ B) (hB2Y : B + h < 2 * Y)
    (hsign : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          intervalSum B (B + h)) ∨
       (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          -intervalSum B (B + h))) :
    r ≠ 0 := by
  intro hr0
  have h4h : 4 * h < v :=
    (two_point_compression (r := r) huv hh hY1 hY2 hB2Y hsign).1
  have hBv : 512 * v ≤ B := le_trans hY1 hY2
  have hpre := prefix_diff_eq_intervalSum (u := u) (v := v) (le_of_lt huv)
  have hLpos : 0 < intervalSum 0 v - intervalSum 0 u := by
    rw [hpre]
    exact intervalSum_pos huv
  have hUpos : 0 < intervalSum B (B + h) := intervalSum_pos (by omega)
  have hIeq : intervalSum u v = intervalSum B (B + h) := by
    have hsign' := hsign
    rw [hr0] at hsign'
    rcases hsign' with hpos | hneg
    · have hpos' : intervalSum 0 v - intervalSum 0 u =
          intervalSum B (B + h) := by simpa using hpos
      rw [hpre] at hpos'
      exact hpos'
    · have hneg' : intervalSum 0 v - intervalSum 0 u =
          -intervalSum B (B + h) := by simpa using hneg
      linarith
  let ℓ : Nat := v - u
  have hℓpos : 0 < ℓ := by omega
  have hbounds_lower := (intervalSum_bounds (a := u) (b := v) huv).1
  have hlow : (ℓ : ℚ) / (v : ℚ) ≤ intervalSum u v := by
    simpa [ℓ] using hbounds_lower
  have hbounds_upper := (intervalSum_bounds (a := B) (b := B + h) (by omega)).2
  have hsub : (B + h) - B = h := by omega
  have hup : intervalSum B (B + h) ≤ (h : ℚ) / ((B + 1 : Nat) : ℚ) := by
    simpa [hsub] using hbounds_upper
  have hfrac_le : (ℓ : ℚ) / (v : ℚ) ≤
      (h : ℚ) / ((B + 1 : Nat) : ℚ) := by
    calc
      (ℓ : ℚ) / (v : ℚ) ≤ intervalSum u v := hlow
      _ = intervalSum B (B + h) := hIeq
      _ ≤ (h : ℚ) / ((B + 1 : Nat) : ℚ) := hup
  have hvposN : 0 < v := by omega
  have hvposQ : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hvposN
  have hB1posQ : (0 : ℚ) < ((B + 1 : Nat) : ℚ) := by positivity
  have hcross : (ℓ : ℚ) * ((B + 1 : Nat) : ℚ) ≤ (h : ℚ) * (v : ℚ) :=
    (div_le_div_iff₀ hvposQ hB1posQ).mp hfrac_le
  have hv_lt_B1 : v < B + 1 := by omega
  have hv_lt_B1Q : (v : ℚ) < ((B + 1 : Nat) : ℚ) := by exact_mod_cast hv_lt_B1
  have hℓposQ : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast hℓpos
  have hℓv_lt : (ℓ : ℚ) * (v : ℚ) <
      (ℓ : ℚ) * ((B + 1 : Nat) : ℚ) :=
    mul_lt_mul_of_pos_left hv_lt_B1Q hℓposQ
  have hℓhQ : (ℓ : ℚ) < (h : ℚ) := by
    have htmp : (ℓ : ℚ) * (v : ℚ) < (h : ℚ) * (v : ℚ) :=
      lt_of_lt_of_le hℓv_lt hcross
    exact (mul_lt_mul_iff_of_pos_right hvposQ).mp htmp
  have hℓh : ℓ < h := by exact_mod_cast hℓhQ
  have hhv : h < v := by omega
  have h2h : 2 * h ≤ v := by omega
  have hchoose_mono : Nat.choose v ℓ ≤ Nat.choose v h :=
    choose_le_choose_of_le_half (le_of_lt hℓh) h2h
  have hMpos : 0 < shortIntervalLcm (B + h) h := by
    apply Nat.pos_of_ne_zero
    unfold shortIntervalLcm
    intro hzero
    rw [Finset.lcm_eq_zero_iff] at hzero
    obtain ⟨x, hx, hx0⟩ := hzero
    have hxI := Finset.mem_Icc.mp hx
    have hxpos : 0 < x := by omega
    exact (Nat.ne_of_gt hxpos) hx0
  have hC_le_M : Nat.choose (B + h) h ≤ shortIntervalLcm (B + h) h :=
    Nat.le_of_dvd hMpos
      (choose_dvd_shortIntervalLcm hh (by omega : h ≤ B + h))
  have hDpos : 0 < D h := by
    unfold D
    exact Nat.lcmUpto_pos h
  have hdenpos : 0 < (intervalSum B (B + h)).den :=
    (intervalSum B (B + h)).den_pos
  have hprodpos : 0 < D h * (intervalSum B (B + h)).den :=
    Nat.mul_pos hDpos hdenpos
  have hM_le : shortIntervalLcm (B + h) h ≤
      D h * (intervalSum B (B + h)).den :=
    Nat.le_of_dvd hprodpos shortIntervalLcm_dvd_D_mul_den
  have hden_le : (intervalSum B (B + h)).den ≤
      D ℓ * Nat.choose v ℓ := by
    have hdenDvd : (intervalSum u v).den ∣ D ℓ * Nat.choose v ℓ := by
      refine dvd_trans (den_intervalSum_dvd u v (le_of_lt huv)) ?_
      exact short_interval_lcm_dvd v ℓ (by omega)
    have hℓle : ℓ ≤ v := by omega
    have hprodpos' : 0 < D ℓ * Nat.choose v ℓ :=
      Nat.mul_pos (by unfold D; exact Nat.lcmUpto_pos ℓ)
        (Nat.choose_pos hℓle)
    have := Nat.le_of_dvd hprodpos' hdenDvd
    rw [← hIeq]
    exact this
  have hDh : D h ≤ 4 ^ h := by
    unfold D
    exact lcmUpto_le_four_pow h
  have hDl : D ℓ ≤ 4 ^ h := by
    have hDℓ4 : D ℓ ≤ 4 ^ ℓ := by
      unfold D
      exact lcmUpto_le_four_pow ℓ
    have h4 : 4 ^ ℓ ≤ 4 ^ h :=
      Nat.pow_le_pow_right (by norm_num : 0 < 4) (le_of_lt hℓh)
    exact le_trans hDℓ4 h4
  have h16 : 4 ^ h * 4 ^ h = 16 ^ h := by
    rw [← pow_add]
    have htwo : h + h = 2 * h := by omega
    rw [htwo, pow_mul]
    norm_num
  have hupper : Nat.choose (B + h) h ≤ 16 ^ h * Nat.choose v h := by
    calc
      Nat.choose (B + h) h ≤ shortIntervalLcm (B + h) h := hC_le_M
      _ ≤ D h * (intervalSum B (B + h)).den := hM_le
      _ ≤ D h * (D ℓ * Nat.choose v ℓ) :=
        Nat.mul_le_mul_left (D h) hden_le
      _ = (D h * D ℓ) * Nat.choose v ℓ := by ring
      _ ≤ (4 ^ h * 4 ^ h) * Nat.choose v h := by
        exact Nat.mul_le_mul (Nat.mul_le_mul hDh hDl) hchoose_mono
      _ = 16 ^ h * Nat.choose v h := by rw [h16]
  exact no_binomial_chain hh hBv hhv hupper

end Erdos288.Review
