import Erdos288.UniquePMultiple

/- Erdős #288 · D15 removing the unique p-term and cross-multiplying
(2026-12-15).

If a finite set of positive integers has a unique `p`-multiple, then after
deleting that term the reduced denominator of the reciprocal sum is not
divisible by `p`.  Adding/subtracting such rationals, negating, and adding
an integer preserve this property.  Cross multiplication in `ℚ` then gives
the prime-square divisibilities in the two sign branches.
-/

namespace Erdos288.Review

/-- Removing the unique `p`-multiple from a finite set leaves a reciprocal
sum whose reduced denominator is not divisible by `p`. -/
theorem erased_sum_den_not_dvd {s : Finset Nat} {p z : Nat}
    (hp : p.Prime)
    (huniq : ∀ n ∈ s, p ∣ n → n = z) :
    ¬ p ∣ (∑ n ∈ s.erase z, (n : ℚ)⁻¹).den := by
  have h := not_dvd_den_sum hp (by norm_num : 1 ≤ 1) (s.erase z) ?_
  · simpa using h
  · intro n hn hpn
    have hns : n ∈ s := Finset.mem_of_mem_erase hn
    have hnne : n ≠ z := (Finset.mem_erase.mp hn).1
    have hpn' : p ∣ n := by simpa using hpn
    exact hnne (huniq n hns hpn')

/-- Negating a rational preserves not having `p` in the reduced denominator. -/
theorem not_dvd_den_neg {p : Nat} {q : ℚ} (h : ¬ p ∣ q.den) :
    ¬ p ∣ (-q).den := by
  rwa [Rat.den_neg_eq_den]

/-- Adding two rationals whose denominators avoid `p` also avoids `p`. -/
theorem not_dvd_den_add {p : Nat} (hp : p.Prime) {q s : ℚ}
    (hq : ¬ p ∣ q.den) (hs : ¬ p ∣ s.den) :
    ¬ p ∣ (q + s).den := by
  intro h
  have h1 : p ^ 1 ∣ q.den.lcm s.den := by
    have hp1 : p ^ 1 ∣ (q + s).den := by simpa using h
    exact dvd_trans hp1 (Rat.add_den_dvd_lcm q s)
  rcases prime_pow_dvd_lcm hp h1 with hq' | hs'
  · exact hq (by simpa using hq')
  · exact hs (by simpa using hs')

/-- Subtracting two rationals whose denominators avoid `p` also avoids `p`. -/
theorem not_dvd_den_sub {p : Nat} (hp : p.Prime) {q s : ℚ}
    (hq : ¬ p ∣ q.den) (hs : ¬ p ∣ s.den) :
    ¬ p ∣ (q - s).den := by
  intro h
  have h1 : p ^ 1 ∣ q.den.lcm s.den := by
    have hp1 : p ^ 1 ∣ (q - s).den := by simpa using h
    exact dvd_trans hp1 (Rat.sub_den_dvd_lcm q s)
  rcases prime_pow_dvd_lcm hp h1 with hq' | hs'
  · exact hq (by simpa using hq')
  · exact hs (by simpa using hs')

/-- Adding an integer preserves the denominator. -/
theorem not_dvd_den_add_intCast {p : Nat} {q : ℚ} (r : ℤ)
    (h : ¬ p ∣ q.den) : ¬ p ∣ (q + (r : ℚ)).den := by
  rwa [Rat.add_intCast_den]

/-- D15 rational cross-multiplication lemma: if `w = a/(p y)`, `p ∣ y`, and
the reduced denominator of `w` is not divisible by `p`, then `p^2 ∣ a`. -/
theorem p_square_dvd_of_rat_eq_frac {p y a : Nat} {w : ℚ}
    (hp : p.Prime) (hy0 : 0 < y) (hpy : p ∣ y)
    (hden : ¬ p ∣ w.den)
    (hw : w = (a : ℚ) / ((p * y : Nat) : ℚ)) :
    p ^ 2 ∣ a := by
  have hden0 : ((p * y : Nat) : ℚ) ≠ 0 := by
    have hpos : 0 < p * y := Nat.mul_pos hp.pos hy0
    exact_mod_cast (ne_of_gt hpos)
  have hDsub : (w.den : ℚ) * ((a : ℚ) / ((p * y : Nat) : ℚ)) = (w.num : ℚ) := by
    rw [← hw]
    exact Rat.den_mul_eq_num w
  have hD := hDsub
  field_simp [hden0] at hD
  have hDq : (w.den : ℚ) * (a : ℚ) =
      (w.num : ℚ) * ((p * y : Nat) : ℚ) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hD
  have hDint : (w.den : ℤ) * (a : ℤ) =
      w.num * ((p * y : Nat) : ℤ) := by
    exact_mod_cast hDq
  obtain ⟨k, hk⟩ := hpy
  have hp2_rhs : ((p ^ 2 : Nat) : ℤ) ∣
      w.num * ((p * y : Nat) : ℤ) := by
    refine ⟨w.num * (k : ℤ), ?_⟩
    rw [hk]
    push_cast
    ring
  have hp2_lhs : ((p ^ 2 : Nat) : ℤ) ∣ (w.den : ℤ) * (a : ℤ) := by
    rw [hDint]
    exact hp2_rhs
  have hp2_prod_nat : p ^ 2 ∣ w.den * a := by
    apply Int.natCast_dvd_natCast.mp
    simpa [Nat.cast_mul] using hp2_lhs
  have hcop : Nat.Coprime (p ^ 2) w.den :=
    (hp.coprime_pow_of_not_dvd hden).symm
  have hprod : p ^ 2 ∣ a * w.den := by
    simpa [Nat.mul_comm] using hp2_prod_nat
  exact hcop.dvd_of_dvd_mul_right hprod

/-- D15 positive sign: `p^2 ∣ y - p`. -/
theorem p_square_dvd_y_sub_p_of_pos_sign
    {u v B h Y p y : Nat} {r : ℤ}
    (huv : u < v) (hh : 0 < h)
    (hY1 : 512 * v ≤ Y) (hY2 : Y ≤ B) (hB2Y : B + h < 2 * Y)
    (hp : p.Prime) (hpv : p ≤ v) (hv2p : v < 2 * p)
    (hyI : y ∈ Finset.Ioc B (B + h)) (hpy : p ∣ y)
    (hsign : intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
      intervalSum B (B + h)) :
    p ^ 2 ∣ (y - p) := by
  have hsign' : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
        intervalSum B (B + h)) ∨
      (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
        -intervalSum B (B + h)) := Or.inl hsign
  have hD13 := two_point_compression_left (r := r) huv hh hY1 hY2 hB2Y hsign'
  have h2u : 2 * u < v := hD13.2.1
  have h4h : 4 * h < v := hD13.2.2.1
  have hBv : 512 * v ≤ B := le_trans hY1 hY2
  have hy_gt_B : B < y := (Finset.mem_Ioc.mp hyI).1
  have hy_gt_p : p < y := by omega
  have hyposN : 0 < y := by omega
  have hp_lt_h : h < p := by omega
  have hp_mem : p ∈ Finset.Ioc u v :=
    Finset.mem_Ioc.mpr ⟨by omega, hpv⟩
  rcases lower_existsUnique_p_multiple hp h2u hpv hv2p with ⟨z0, hz0, hzuniq⟩
  have hz0p : z0 = p := by
    exact (hzuniq p ⟨hp_mem, by simp⟩).symm
  have hlower_unique : ∀ n ∈ Finset.Ioc u v, p ∣ n → n = p := by
    intro n hn hpn
    have hpn1 : p ^ 1 ∣ n := by simpa using hpn
    exact (hzuniq n ⟨hn, hpn1⟩).trans hz0p
  have hUunique : ∀ n ∈ Finset.Ioc B (B + h), p ∣ n → n = y := by
    intro n hn hpn
    by_contra hny
    exact atMostOne_multiple_of_interval hp_lt_h hyI hn hpy hpn hny
  set L' : ℚ := ∑ n ∈ (Finset.Ioc u v).erase p, (n : ℚ)⁻¹ with hL'def
  set U' : ℚ := ∑ n ∈ (Finset.Ioc B (B + h)).erase y, (n : ℚ)⁻¹ with hU'def
  have hL'not : ¬ p ∣ L'.den := by
    rw [hL'def]
    exact erased_sum_den_not_dvd hp hlower_unique
  have hU'not : ¬ p ∣ U'.den := by
    rw [hU'def]
    exact erased_sum_den_not_dvd hp hUunique
  have hLsplit : intervalSum u v = (p : ℚ)⁻¹ + L' := by
    rw [intervalSum, hL'def]
    rw [← Finset.sum_erase_add (Finset.Ioc u v)
      (fun n : Nat => (n : ℚ)⁻¹) hp_mem]
    ring
  have hUsplit : intervalSum B (B + h) = (y : ℚ)⁻¹ + U' := by
    rw [intervalSum, hU'def]
    rw [← Finset.sum_erase_add (Finset.Ioc B (B + h))
      (fun n : Nat => (n : ℚ)⁻¹) hyI]
    ring
  let w : ℚ := (p : ℚ)⁻¹ - (y : ℚ)⁻¹
  have hweq : w = U' - L' + (r : ℚ) := by
    have hpre := prefix_diff_eq_intervalSum (le_of_lt huv)
    have hsign2 := hsign
    rw [hpre, hLsplit, hUsplit] at hsign2
    dsimp [w]
    linarith
  have hnot : ¬ p ∣ (U' - L' + (r : ℚ)).den := by
    exact not_dvd_den_add_intCast r (not_dvd_den_sub hp hU'not hL'not)
  have hwden : ¬ p ∣ w.den := by
    rw [hweq]
    exact hnot
  have hwfrac : w = ((y - p : Nat) : ℚ) / ((p * y : Nat) : ℚ) := by
    have hyge : p ≤ y := le_of_lt hy_gt_p
    have hcast : ((y - p : Nat) : ℚ) = (y : ℚ) - (p : ℚ) := by
      rw [Nat.cast_sub hyge]
    dsimp [w]
    rw [hcast]
    have hppos : (p : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hp.pos)
    have hypos : (y : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hyposN)
    push_cast
    field_simp [hppos, hypos]
  exact p_square_dvd_of_rat_eq_frac hp hyposN hpy hwden hwfrac

/-- D15 negative sign: `p^2 ∣ y + p`. -/
theorem p_square_dvd_y_add_p_of_neg_sign
    {u v B h Y p y : Nat} {r : ℤ}
    (huv : u < v) (hh : 0 < h)
    (hY1 : 512 * v ≤ Y) (hY2 : Y ≤ B) (hB2Y : B + h < 2 * Y)
    (hp : p.Prime) (hpv : p ≤ v) (hv2p : v < 2 * p)
    (hyI : y ∈ Finset.Ioc B (B + h)) (hpy : p ∣ y)
    (hsign : intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
      -intervalSum B (B + h)) :
    p ^ 2 ∣ (y + p) := by
  have hsign' : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
        intervalSum B (B + h)) ∨
      (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
        -intervalSum B (B + h)) := Or.inr hsign
  have hD13 := two_point_compression_left (r := r) huv hh hY1 hY2 hB2Y hsign'
  have h2u : 2 * u < v := hD13.2.1
  have h4h : 4 * h < v := hD13.2.2.1
  have hBv : 512 * v ≤ B := le_trans hY1 hY2
  have hy_gt_B : B < y := (Finset.mem_Ioc.mp hyI).1
  have hy_gt_p : p < y := by omega
  have hyposN : 0 < y := by omega
  have hp_lt_h : h < p := by omega
  have hp_mem : p ∈ Finset.Ioc u v :=
    Finset.mem_Ioc.mpr ⟨by omega, hpv⟩
  rcases lower_existsUnique_p_multiple hp h2u hpv hv2p with ⟨z0, hz0, hzuniq⟩
  have hz0p : z0 = p := by
    exact (hzuniq p ⟨hp_mem, by simp⟩).symm
  have hlower_unique : ∀ n ∈ Finset.Ioc u v, p ∣ n → n = p := by
    intro n hn hpn
    have hpn1 : p ^ 1 ∣ n := by simpa using hpn
    exact (hzuniq n ⟨hn, hpn1⟩).trans hz0p
  have hUunique : ∀ n ∈ Finset.Ioc B (B + h), p ∣ n → n = y := by
    intro n hn hpn
    by_contra hny
    exact atMostOne_multiple_of_interval hp_lt_h hyI hn hpy hpn hny
  set L' : ℚ := ∑ n ∈ (Finset.Ioc u v).erase p, (n : ℚ)⁻¹ with hL'def
  set U' : ℚ := ∑ n ∈ (Finset.Ioc B (B + h)).erase y, (n : ℚ)⁻¹ with hU'def
  have hL'not : ¬ p ∣ L'.den := by
    rw [hL'def]
    exact erased_sum_den_not_dvd hp hlower_unique
  have hU'not : ¬ p ∣ U'.den := by
    rw [hU'def]
    exact erased_sum_den_not_dvd hp hUunique
  have hLsplit : intervalSum u v = (p : ℚ)⁻¹ + L' := by
    rw [intervalSum, hL'def]
    rw [← Finset.sum_erase_add (Finset.Ioc u v)
      (fun n : Nat => (n : ℚ)⁻¹) hp_mem]
    ring
  have hUsplit : intervalSum B (B + h) = (y : ℚ)⁻¹ + U' := by
    rw [intervalSum, hU'def]
    rw [← Finset.sum_erase_add (Finset.Ioc B (B + h))
      (fun n : Nat => (n : ℚ)⁻¹) hyI]
    ring
  let w : ℚ := (p : ℚ)⁻¹ + (y : ℚ)⁻¹
  have hweq : w = -U' - L' + (r : ℚ) := by
    have hpre := prefix_diff_eq_intervalSum (le_of_lt huv)
    have hsign2 := hsign
    rw [hpre, hLsplit, hUsplit] at hsign2
    dsimp [w]
    linarith
  have hnot : ¬ p ∣ (-U' - L' + (r : ℚ)).den := by
    exact not_dvd_den_add_intCast r
      (not_dvd_den_sub hp (not_dvd_den_neg hU'not) hL'not)
  have hwden : ¬ p ∣ w.den := by
    rw [hweq]
    exact hnot
  have hwfrac : w = ((y + p : Nat) : ℚ) / ((p * y : Nat) : ℚ) := by
    dsimp [w]
    have hppos : (p : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hp.pos)
    have hypos : (y : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hyposN)
    push_cast
    field_simp [hppos, hypos]
  exact p_square_dvd_of_rat_eq_frac hp hyposN hpy hwden hwfrac

end Erdos288.Review
