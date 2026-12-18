import Erdos288.HalfBound
import Erdos288.ZeroRExclusion

/- Erdős #288 · D17 reducing an original `Sol` with `256L < c` to the
half-band conditions (2026-12-16).

The Sol equation is rewritten as
`I(0,b)-I(0,a-1)-k = -I(c-1,c-1+L)`.
The D10 denominator bridge then bounds `C((c-1)+L,L)` by
`4^(max b L)`, while `256L < c` gives the opposite lower bound
`4^(4L) < C(...)`.  This yields `4L < b`, and `half_of_sol_of_max4` then
gives `2a ≤ b`.
-/

namespace Erdos288.Review

/-- `H a b` is the interval sum over `(a-1,b]` when `a ≥ 1`. -/
theorem H_eq_intervalSum {a b : Nat} (ha : 1 ≤ a) :
    H a b = intervalSum (a - 1) b := by
  unfold H intervalSum
  have hset : Finset.Icc a b = Finset.Ioc (a - 1) b := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset]

/-- `J c L` is the interval sum over `(c-1,c-1+L]`. -/
theorem J_eq_intervalSum {c L : Nat} (hc : 1 ≤ c) :
    J c L = intervalSum (c - 1) (c - 1 + L) := by
  unfold J intervalSum
  have hset : (Finset.range L).image (fun j => c + j) =
      Finset.Ioc (c - 1) (c - 1 + L) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro h
      obtain ⟨hlt, hle⟩ := h
      refine ⟨n - c, ?_, ?_⟩
      · omega
      · omega
  rw [← hset, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [Nat.cast_add]
  · intro a ha b hb hab
    change c + a = c + b at hab
    omega

/-- Reusable signed prefix-difference identity for D18. -/
theorem sol_prefix_neg_interval {a b c L : Nat} {k : ℤ} (s : Sol a b c L k) :
    intervalSum 0 b - intervalSum 0 (a - 1) - (k : ℚ) =
      -intervalSum (c - 1) (c - 1 + L) := by
  have ha : 1 ≤ a := s.ha
  have hc1 : 1 ≤ c := by
    have h1 := s.ha
    have h2 := s.hab
    have h3 := s.hbc
    omega
  have hab : a ≤ b := s.hab
  have hprefixH : intervalSum 0 b - intervalSum 0 (a - 1) = H a b := by
    rw [prefix_diff_eq_intervalSum (u := a - 1) (v := b) (by omega)]
    exact (H_eq_intervalSum ha).symm
  have hUJ : intervalSum (c - 1) (c - 1 + L) = J c L :=
    (J_eq_intervalSum hc1).symm
  have hsum : intervalSum 0 b - intervalSum 0 (a - 1) +
      intervalSum (c - 1) (c - 1 + L) = (k : ℚ) := by
    rw [hprefixH, hUJ]
    exact s.eqn
  linarith

/-- If `256h < B+1`, then `256^h < C(B+h,h)` (the boundary `B+1` case
needed when `B = c-1`). -/
theorem choose_gt_256_pow_of_lt_succ {B h : Nat} (hh : 0 < h)
    (hB : 256 * h < B + 1) :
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
  have hpowlt : (256 * h) ^ h < (B + 1) ^ h :=
    Nat.pow_lt_pow_left hB hh.ne'
  have hpow_eq : (256 * h) ^ h = 256 ^ h * h ^ h := by rw [mul_pow]
  have h2 : 256 ^ h * h ^ h < (B + 1) ^ h := by
    rwa [hpow_eq] at hpowlt
  have hfacle : h.factorial ≤ h ^ h := Nat.factorial_le_pow h
  have h1 : 256 ^ h * h.factorial ≤ 256 ^ h * h ^ h :=
    Nat.mul_le_mul_left (256 ^ h) hfacle
  have h3 : 256 ^ h * h.factorial < Nat.choose (B + h) h * h.factorial :=
    lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hnat')
  exact Nat.lt_of_mul_lt_mul_right h3

/-- D17: under `Sol` and the explicit boundary `256L < c`, both the band
height bound `4L < b` and the half bound `2a ≤ b` hold. -/
theorem sol_band_reduction {a b c L : Nat} {k : ℤ}
    (s : Sol a b c L k) (hc : 256 * L < c) :
    4 * L < b ∧ 2 * a ≤ b := by
  have ha : 1 ≤ a := s.ha
  have hL : 1 ≤ L := s.hL
  have hLpos : 0 < L := by omega
  have hxb : a - 1 < b := by
    have h1 := s.ha
    have h2 := s.hab
    omega
  have hsign : (intervalSum 0 b - intervalSum 0 (a - 1) - (k : ℚ) =
        intervalSum (c - 1) (c - 1 + L)) ∨
      (intervalSum 0 b - intervalSum 0 (a - 1) - (k : ℚ) =
        -intervalSum (c - 1) (c - 1 + L)) :=
    Or.inr (sol_prefix_neg_interval s)
  have hdenDvd : (intervalSum (c - 1) (c - 1 + L)).den ∣ D b :=
    upper_den_dvd_D_of_sign hxb hsign
  have hchooseLe : Nat.choose ((c - 1) + L) L ≤ 4 ^ max b L :=
    choose_le_four_pow_max_of_den_dvd_D hLpos hdenDvd
  have hB1 : (c - 1) + 1 = c := by
    have h1 := s.hbc
    have h2 := s.ha
    have h3 := s.hab
    omega
  have hBlt : 256 * L < (c - 1) + 1 := by
    rw [hB1]
    exact hc
  have hchooseGt : 256 ^ L < Nat.choose ((c - 1) + L) L :=
    choose_gt_256_pow_of_lt_succ hLpos hBlt
  have h256 : 4 ^ (4 * L) = 256 ^ L := by
    calc
      4 ^ (4 * L) = (4 ^ 4) ^ L := pow_mul 4 4 L
      _ = 256 ^ L := by norm_num
  have h4L_lt_max : 4 * L < max b L := by
    by_contra hnot
    have hle : max b L ≤ 4 * L := by omega
    have hpowle : 4 ^ (max b L) ≤ 4 ^ (4 * L) :=
      Nat.pow_le_pow_right (by norm_num : 0 < 4) hle
    have hpowle256 : 4 ^ (max b L) ≤ 256 ^ L := by
      rw [h256] at hpowle
      exact hpowle
    have hC := hchooseLe
    have hG := hchooseGt
    omega
  have hL_lt_b : L < b := by
    by_contra hnot
    have hbL : b ≤ L := by omega
    have hmaxL : max b L = L := max_eq_right hbL
    rw [hmaxL] at h4L_lt_max
    omega
  have hmaxb : max b L = b := max_eq_left (le_of_lt hL_lt_b)
  have h4L_lt_b : 4 * L < b := by
    rw [hmaxb] at h4L_lt_max
    exact h4L_lt_max
  have hthreshold : max 4 (4 * L) ≤ b := by
    apply max_le_iff.mpr
    constructor <;> omega
  exact ⟨h4L_lt_b, half_of_sol_of_max4 s hthreshold⟩

end Erdos288.Review
