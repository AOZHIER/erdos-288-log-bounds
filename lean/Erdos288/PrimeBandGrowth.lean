import Erdos288.ElementaryGrowth
import Erdos288.PrimePowerSplit

/- Erdős #288 · D06 prime-band lower bound (2026-12-15).

`two_pow_lt_primeBandProduct_pow_six`:
for every `n ≥ 1024`,
  `2^n < (primeBandProduct n)^6`.

The proof is entirely over natural-number powers.  From D05 and
`n < (n/100 + 1)^3`, `pStar n` divides
`primeBandProduct n * D(sqrt n)^2 * D(n/100)>`.  The lcm bounds
`D t ≤ 4^t`, the square-root bound `32 sqrt n ≤ n`, and
`n + 1 ≤ 2^(n/64)` reduce the estimate to the integer exponent comparison
`6 * (n/64 + 2(n/3) + 2(n/16) + 2(n/100)) < 5n`.
-/

namespace Erdos288.Review

private lemma four_pow_eq_two_pow (s : Nat) : (4 : Nat) ^ s = 2 ^ (2 * s) := by
  rw [show (4 : Nat) = 2 ^ 2 by norm_num]
  exact (pow_mul 2 2 s).symm

private lemma sixty_four_mul_succ_le_two_pow (q : Nat) (hq : 16 ≤ q) :
    64 * (q + 1) ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
      have h : 64 * (q + 2) ≤ 2 * (64 * (q + 1)) := by omega
      calc
        64 * (q + 2) ≤ 2 * (64 * (q + 1)) := h
        _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (q + 1) := by rw [pow_succ]; ring

private lemma add_one_le_two_pow_div_64 (n : Nat) (hn : 1024 ≤ n) :
    n + 1 ≤ 2 ^ (n / 64) := by
  have hq : 16 ≤ n / 64 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 64)]
    omega
  have hdm := Nat.div_add_mod n 64
  have hmod := Nat.mod_lt n (by norm_num : 0 < 64)
  have hle : n + 1 ≤ 64 * (n / 64 + 1) := by omega
  exact le_trans hle (sixty_four_mul_succ_le_two_pow (n / 64) hq)

private lemma lt_cube_div100 (n : Nat) (hn : 1024 ≤ n) :
    n < (n / 100 + 1) ^ 3 := by
  have hq : 10 ≤ n / 100 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 100)]
    omega
  have ht : 11 ≤ n / 100 + 1 := by omega
  have hdm := Nat.div_add_mod n 100
  have hmod := Nat.mod_lt n (by norm_num : 0 < 100)
  have htn : n < 100 * (n / 100 + 1) := by omega
  have ht2 : 100 ≤ (n / 100 + 1) ^ 2 := by
    have h121 : (11 : Nat) ^ 2 ≤ (n / 100 + 1) ^ 2 :=
      Nat.pow_le_pow_left ht 2
    have h100 : (100 : Nat) ≤ 11 ^ 2 := by norm_num
    exact le_trans h100 h121
  have h100t : 100 * (n / 100 + 1) ≤ (n / 100 + 1) ^ 3 := by
    calc
      100 * (n / 100 + 1) ≤ (n / 100 + 1) ^ 2 * (n / 100 + 1) :=
        Nat.mul_le_mul_right (n / 100 + 1) ht2
      _ = (n / 100 + 1) ^ 3 := by ring
  exact lt_of_lt_of_le htn h100t

/-- D06: for `n ≥ 1024`, `2^n < (primeBandProduct n)^6`. -/
theorem two_pow_lt_primeBandProduct_pow_six (n : Nat) (hn : 1024 ≤ n) :
    2 ^ n < (primeBandProduct n) ^ 6 := by
  have hr : n < (n / 100 + 1) ^ 3 := lt_cube_div100 n hn
  have hDsplit : pStar n ∣
      primeBandProduct n * (D (Nat.sqrt n)) ^ 2 * D (n / 100) :=
    pStar_dvd_primeBandProduct_mul hr
  have hPBpos : 0 < primeBandProduct n := by
    unfold primeBandProduct
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  have hDpos : ∀ t : Nat, 0 < D t := fun t => by
    unfold D
    exact Nat.lcmUpto_pos t
  have hXpos : 0 < primeBandProduct n * (D (Nat.sqrt n)) ^ 2 * D (n / 100) :=
    Nat.mul_pos (Nat.mul_pos hPBpos (pow_pos (hDpos _) 2)) (hDpos _)
  have hpStar_le : pStar n ≤
      primeBandProduct n * (D (Nat.sqrt n)) ^ 2 * D (n / 100) :=
    Nat.le_of_dvd hXpos hDsplit
  have hDsqrt : D (Nat.sqrt n) ≤ 4 ^ Nat.sqrt n := by
    unfold D
    exact lcmUpto_le_four_pow _
  have hDr : D (n / 100) ≤ 4 ^ (n / 100) := by
    unfold D
    exact lcmUpto_le_four_pow _
  have hsqrt_le : 2 * Nat.sqrt n ≤ n / 16 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 16)]
    have h32 := thirty_two_mul_sqrt_le hn
    calc
      (2 * Nat.sqrt n) * 16 = 32 * Nat.sqrt n := by ring
      _ ≤ n := h32
  have hDsq : (D (Nat.sqrt n)) ^ 2 ≤ 2 ^ (2 * (n / 16)) := by
    calc
      (D (Nat.sqrt n)) ^ 2 ≤ (4 ^ Nat.sqrt n) ^ 2 :=
        Nat.pow_le_pow_left hDsqrt 2
      _ = (2 ^ (2 * Nat.sqrt n)) ^ 2 := by rw [four_pow_eq_two_pow]
      _ = 2 ^ ((2 * Nat.sqrt n) * 2) :=
        (pow_mul 2 (2 * Nat.sqrt n) 2).symm
      _ = 2 ^ (4 * Nat.sqrt n) := by congr 1; ring
      _ ≤ 2 ^ (2 * (n / 16)) := by
        exact Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
  have hDr2 : D (n / 100) ≤ 2 ^ (2 * (n / 100)) := by
    calc
      D (n / 100) ≤ 4 ^ (n / 100) := hDr
      _ = 2 ^ (2 * (n / 100)) := four_pow_eq_two_pow _
  have hpStar_upper : pStar n ≤
      primeBandProduct n * 2 ^ (2 * (n / 16)) * 2 ^ (2 * (n / 100)) := by
    calc
      pStar n ≤ primeBandProduct n * (D (Nat.sqrt n)) ^ 2 * D (n / 100) :=
        hpStar_le
      _ ≤ (primeBandProduct n * 2 ^ (2 * (n / 16))) * 2 ^ (2 * (n / 100)) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hDsq) hDr2
  have hn1 : n + 1 ≤ 2 ^ (n / 64) := add_one_le_two_pow_div_64 n hn
  set E : Nat := n / 64 + 2 * (n / 3) + 2 * (n / 16) + 2 * (n / 100) with hE
  have h6E : 6 * E < 5 * n := by
    rw [hE]
    have h64 : 64 * (n / 64) ≤ n := by
      have := Nat.div_mul_le_self n 64
      simpa [Nat.mul_comm] using this
    have h3 : 3 * (n / 3) ≤ n := by
      have := Nat.div_mul_le_self n 3
      simpa [Nat.mul_comm] using this
    have h16 : 16 * (n / 16) ≤ n := by
      have := Nat.div_mul_le_self n 16
      simpa [Nat.mul_comm] using this
    have h100 : 100 * (n / 100) ≤ n := by
      have := Nat.div_mul_le_self n 100
      simpa [Nat.mul_comm] using this
    omega
  have hE_le_n : E ≤ n := by omega
  have hbound : 2 ^ n ≤ primeBandProduct n * 2 ^ E := by
    calc
      2 ^ n ≤ (n + 1) * 4 ^ (n / 3) * pStar n := head_growth n
      _ ≤ 2 ^ (n / 64) * 4 ^ (n / 3) * pStar n := by
        have h := Nat.mul_le_mul_right (4 ^ (n / 3) * pStar n) hn1
        simpa [Nat.mul_assoc] using h
      _ = 2 ^ (n / 64) * 2 ^ (2 * (n / 3)) * pStar n := by
        rw [four_pow_eq_two_pow]
      _ ≤ 2 ^ (n / 64) * 2 ^ (2 * (n / 3)) *
          (primeBandProduct n * 2 ^ (2 * (n / 16)) * 2 ^ (2 * (n / 100))) := by
        have h := Nat.mul_le_mul_left (2 ^ (n / 64) * 2 ^ (2 * (n / 3)))
          hpStar_upper
        simpa [Nat.mul_assoc] using h
      _ = primeBandProduct n * 2 ^ E := by
        rw [hE]
        calc
          (2 ^ (n / 64) * 2 ^ (2 * (n / 3))) *
              (primeBandProduct n * 2 ^ (2 * (n / 16)) * 2 ^ (2 * (n / 100)))
              = primeBandProduct n *
                  (2 ^ (n / 64) * 2 ^ (2 * (n / 3)) *
                    (2 ^ (2 * (n / 16)) * 2 ^ (2 * (n / 100)))) := by ring
          _ = primeBandProduct n *
                (2 ^ (n / 64 + 2 * (n / 3)) *
                  (2 ^ (2 * (n / 16) + 2 * (n / 100)))) := by
            rw [← pow_add, ← pow_add]
          _ = primeBandProduct n * 2 ^ E := by
            rw [hE]
            have hpow : 2 ^ (n / 64 + 2 * (n / 3)) *
                  2 ^ (2 * (n / 16) + 2 * (n / 100))
                = 2 ^ (n / 64 + 2 * (n / 3) +
                    2 * (n / 16) + 2 * (n / 100)) := by
              rw [← pow_add]
              congr 1
              ring
            rw [hpow]
  have h2E : 2 ^ (n - E) ≤ primeBandProduct n := by
    have hEq : 2 ^ n = 2 ^ E * 2 ^ (n - E) := by
      rw [← pow_add]
      congr 1
      omega
    have h := hbound
    rw [hEq] at h
    have h' : 2 ^ E * 2 ^ (n - E) ≤ 2 ^ E * primeBandProduct n := by
      calc
        2 ^ E * 2 ^ (n - E) ≤ primeBandProduct n * 2 ^ E := h
        _ = 2 ^ E * primeBandProduct n := by ring
    exact Nat.le_of_mul_le_mul_left h' (by positivity)
  have hnexp : n < 6 * (n - E) := by omega
  calc
    2 ^ n < 2 ^ (6 * (n - E)) :=
      Nat.pow_lt_pow_right (by norm_num : 1 < 2) hnexp
    _ = (2 ^ (n - E)) ^ 6 := by
      calc
        2 ^ (6 * (n - E)) = 2 ^ ((n - E) * 6) := by rw [Nat.mul_comm]
        _ = (2 ^ (n - E)) ^ 6 := pow_mul 2 (n - E) 6
    _ ≤ (primeBandProduct n) ^ 6 := Nat.pow_le_pow_left h2E 6

end Erdos288.Review
