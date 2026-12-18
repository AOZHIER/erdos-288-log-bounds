import Erdos288.TripleCompressionAux
import Erdos288.ElementaryGrowth

/- Erdős #288 · D07 two-point compression combinatorial part (2026-12-15).

`four_mul_lt_of_choose_le_four_pow`: if `0 < h < v`, `512v ≤ Y ≤ B`, and
`Nat.choose B h ≤ 4^v`, then `4h < v`.

The proof uses the standard lower bound
`(B + 1 - h)^h / h! ≤ Nat.choose B h` in `ℚ`, together with
`B + 1 - h ≥ 256v`, `h! < v^h`, and `512v ≤ B`; no natural-number division
is used in the final comparison. -/

namespace Erdos288.Review

/-- D07: the two-point combinatorial spacing implication. -/
theorem four_mul_lt_of_choose_le_four_pow {h v Y B : Nat}
    (hh : 0 < h) (hhv : h < v) (hY : 512 * v ≤ Y) (hYB : Y ≤ B)
    (hchoose : Nat.choose B h ≤ 4 ^ v) :
    4 * h < v := by
  by_contra hnot
  have hv4 : v ≤ 4 * h := by omega
  have hBv : 512 * v ≤ B := le_trans hY hYB
  have hbase : 256 * v ≤ B + 1 - h := by omega
  have hfacpos : 0 < h.factorial := Nat.factorial_pos h
  have hlower : (256 * v) ^ h ≤ Nat.choose B h * h.factorial := by
    have hq : (((B + 1 - h : Nat) : ℚ) ^ h) ≤
        (Nat.choose B h : ℚ) * (h.factorial : ℚ) := by
      have hpow := Nat.pow_le_choose (α := ℚ) (r := h) (n := B)
      have hf : (0 : ℚ) < (h.factorial : ℚ) := by exact_mod_cast hfacpos
      rwa [div_le_iff₀ hf] at hpow
    have hnat : (B + 1 - h) ^ h ≤ Nat.choose B h * h.factorial := by
      exact_mod_cast hq
    exact le_trans (Nat.pow_le_pow_left hbase h) hnat
  have hfac_lt : h.factorial < v ^ h := by
    have hfle : h.factorial ≤ h ^ h := Nat.factorial_le_pow h
    have hpowlt : h ^ h < v ^ h := Nat.pow_lt_pow_left hhv hh.ne'
    exact lt_of_le_of_lt hfle hpowlt
  have hstrict : 256 ^ h * h.factorial < (256 * v) ^ h := by
    calc
      256 ^ h * h.factorial < 256 ^ h * v ^ h :=
        Nat.mul_lt_mul_of_pos_left hfac_lt (pow_pos (by norm_num : 0 < 256) h)
      _ = (256 * v) ^ h := by rw [mul_pow]
  have hCgt : 256 ^ h < Nat.choose B h := by
    have hltprod : 256 ^ h * h.factorial < Nat.choose B h * h.factorial :=
      lt_of_lt_of_le hstrict hlower
    exact Nat.lt_of_mul_lt_mul_right hltprod
  have h4v : 4 ^ v ≤ 256 ^ h := by
    calc
      4 ^ v ≤ 4 ^ (4 * h) :=
        Nat.pow_le_pow_right (by norm_num : 0 < 4) hv4
      _ = (4 ^ 4) ^ h := by rw [pow_mul]
      _ = 256 ^ h := by norm_num
  have : 4 ^ v < Nat.choose B h := lt_of_le_of_lt h4v hCgt
  omega

/-- If every integer in the short interval `{B-h+1, ..., B}` divides `D v`,
then `Nat.choose B h ≤ 4^v`. -/
theorem choose_le_four_pow_of_shortInterval_dvd_D {B h v : Nat}
    (hh : 0 < h) (hB : h ≤ B)
    (hdvd : ∀ x ∈ Finset.Icc (B - h + 1) B, x ∣ D v) :
    Nat.choose B h ≤ 4 ^ v := by
  have hL : shortIntervalLcm B h ∣ D v := by
    unfold shortIntervalLcm
    refine Finset.lcm_dvd (f := id) ?_
    intro x hx
    exact hdvd x hx
  have hC : Nat.choose B h ∣ shortIntervalLcm B h :=
    choose_dvd_shortIntervalLcm hh hB
  have hCle : Nat.choose B h ≤ D v :=
    Nat.le_of_dvd (by unfold D; exact Nat.lcmUpto_pos v) (dvd_trans hC hL)
  have hDle : D v ≤ 4 ^ v := by
    unfold D
    exact lcmUpto_le_four_pow v
  exact le_trans hCle hDle

end Erdos288.Review
