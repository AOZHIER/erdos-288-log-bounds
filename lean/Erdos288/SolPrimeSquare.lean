import Erdos288.SolBandReduction
import Erdos288.PrimeSquareCross

/- Erdős #288 · D18 prime-square congruence for the original `Sol`
(2026-12-16).

From D17 and the explicit `256L < c`, the lower interval `(a-1,b]` has
unique `p`-multiple `p`, the upper interval `(c-1,c-1+L]` has a unique
`p`-multiple `y`, and the negative-sign Sol identity gives
`p^2 ∣ y + p`.  The conclusion keeps `y + p = m p^2` without introducing
natural-number subtraction.
-/

namespace Erdos288.Review

/-- Local D15 cross-multiplication form: two unique `p`-multiples and the
negative interval identity imply `p^2 ∣ y+p`, without D16's height `Y`. -/
theorem p_square_dvd_add_of_two_unique
    {x b B L p y : Nat} {k : ℤ}
    (hp : p.Prime)
    (hpI : p ∈ Finset.Ioc x b)
    (hyI : y ∈ Finset.Ioc B (B + L))
    (hpy : p ∣ y)
    (hypos : 0 < y)
    (hLuniq : ∀ z ∈ Finset.Ioc x b, p ∣ z → z = p)
    (hUuniq : ∀ z ∈ Finset.Ioc B (B + L), p ∣ z → z = y)
    (hsign : intervalSum x b - (k : ℚ) = -intervalSum B (B + L)) :
    p ^ 2 ∣ (y + p) := by
  set L' : ℚ := ∑ n ∈ (Finset.Ioc x b).erase p, (n : ℚ)⁻¹ with hL'def
  set U' : ℚ := ∑ n ∈ (Finset.Ioc B (B + L)).erase y, (n : ℚ)⁻¹ with hU'def
  have hL'not : ¬ p ∣ L'.den := by
    rw [hL'def]
    exact erased_sum_den_not_dvd hp hLuniq
  have hU'not : ¬ p ∣ U'.den := by
    rw [hU'def]
    exact erased_sum_den_not_dvd hp hUuniq
  have hLsplit : intervalSum x b = (p : ℚ)⁻¹ + L' := by
    rw [intervalSum, hL'def]
    rw [← Finset.sum_erase_add (Finset.Ioc x b)
      (fun n : Nat => (n : ℚ)⁻¹) hpI]
    ring
  have hUsplit : intervalSum B (B + L) = (y : ℚ)⁻¹ + U' := by
    rw [intervalSum, hU'def]
    rw [← Finset.sum_erase_add (Finset.Ioc B (B + L))
      (fun n : Nat => (n : ℚ)⁻¹) hyI]
    ring
  let w : ℚ := (p : ℚ)⁻¹ + (y : ℚ)⁻¹
  have hweq : w = -L' - U' + (k : ℚ) := by
    have hsign2 := hsign
    rw [hLsplit, hUsplit] at hsign2
    dsimp [w]
    linarith
  have hnot : ¬ p ∣ (-L' - U' + (k : ℚ)).den := by
    exact not_dvd_den_add_intCast k
      (not_dvd_den_sub hp (not_dvd_den_neg hL'not) hU'not)
  have hwden : ¬ p ∣ w.den := by
    rw [hweq]
    exact hnot
  have hwfrac : w = ((y + p : Nat) : ℚ) / ((p * y : Nat) : ℚ) := by
    dsimp [w]
    have hppos : (p : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hp.pos)
    have hyposQ : (y : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hypos)
    push_cast
    field_simp [hppos, hyposQ]
  exact p_square_dvd_of_rat_eq_frac hp hypos hpy hwden hwfrac

/-- D18: for an original `Sol` with `256L < c` and a half-band prime
`p` (`p ≤ b < 2p`), the right interval has a unique `p`-multiple `y`
and `y+p = m p^2` with `m ≥ 1`. -/
theorem sol_prime_square {a b c L p : Nat} {k : ℤ}
    (s : Sol a b c L k) (hc : 256 * L < c)
    (hp : p.Prime) (hpb : p ≤ b) (hbp : b < 2 * p) :
    ∃ y m : Nat, y ∈ Finset.Ioc (c - 1) (c - 1 + L) ∧
      p ∣ y ∧ p < y ∧ 1 ≤ m ∧ y + p = m * p ^ 2 ∧
      (∀ z ∈ Finset.Ioc (c - 1) (c - 1 + L), p ∣ z → z = y) := by
  have hred := sol_band_reduction s hc
  have h4Lb : 4 * L < b := hred.1
  have h2ab : 2 * a ≤ b := hred.2
  have ha1 : 1 ≤ a := s.ha
  have hLpos : 0 < L := by
    have := s.hL
    omega
  have h2x : 2 * (a - 1) < b := by omega
  have hxb : a - 1 < b := by omega
  have hLp : L < p := by omega
  have hpDvdUpper : p ∣ (intervalSum (c - 1) (c - 1 + L)).den :=
    p_dvd_upper_den_of_sign (u := a - 1) (v := b) (B := c - 1) (h := L)
      hxb h2x hp hpb hbp (Or.inr (sol_prefix_neg_interval s))
  have hpre := prefix_diff_eq_intervalSum (u := a - 1) (v := b) (by omega)
  have hsignLocal : intervalSum (a - 1) b - (k : ℚ) =
      -intervalSum (c - 1) (c - 1 + L) := by
    have h := sol_prefix_neg_interval s
    rw [hpre] at h
    exact h
  have hex : ∃ y, y ∈ Finset.Ioc (c - 1) (c - 1 + L) ∧ p ∣ y := by
    by_contra hnot
    have hnone : ∀ n ∈ Finset.Ioc (c - 1) (c - 1 + L), ¬ p ∣ n := by
      intro n hn hpn
      exact hnot ⟨n, hn, hpn⟩
    have hnotden : ¬ p ∣ (intervalSum (c - 1) (c - 1 + L)).den := by
      have hsum := not_dvd_den_sum hp (by norm_num : 1 ≤ 1)
        (Finset.Ioc (c - 1) (c - 1 + L))
        (fun n hn hpn => hnone n hn (by simpa using hpn))
      simpa [intervalSum] using hsum
    exact hnotden hpDvdUpper
  obtain ⟨y, hyI, hpy⟩ := hex
  have hypos : 0 < y := by
    have hBy := (Finset.mem_Ioc.mp hyI).1
    omega
  have hUunique : ∀ z ∈ Finset.Ioc (c - 1) (c - 1 + L), p ∣ z → z = y := by
    intro z hzI hpz
    by_contra hzy
    exact atMostOne_multiple_of_interval hLp hyI hzI hpy hpz hzy
  have hlowUniqueEx := lower_existsUnique_p_multiple (u := a - 1) (v := b)
    hp h2x hpb hbp
  rcases hlowUniqueEx with ⟨z0, hz0, hzuniq⟩
  have hpI : p ∈ Finset.Ioc (a - 1) b :=
    Finset.mem_Ioc.mpr ⟨by omega, hpb⟩
  have hz0p : z0 = p := by
    exact (hzuniq p ⟨hpI, by simp⟩).symm
  have hLunique : ∀ z ∈ Finset.Ioc (a - 1) b, p ∣ z → z = p := by
    intro z hzI hpz
    have hpz1 : p ^ 1 ∣ z := by simpa using hpz
    exact (hzuniq z ⟨hzI, hpz1⟩).trans hz0p
  have hsquare : p ^ 2 ∣ (y + p) :=
    p_square_dvd_add_of_two_unique hp hpI hyI hpy hypos
      hLunique hUunique hsignLocal
  obtain ⟨m, hm⟩ := hsquare
  have hyp_pos : 0 < y + p := by omega
  have hmpos : 0 < m := by
    by_contra hnot
    have hm0 : m = 0 := by omega
    have : y + p = 0 := by rw [hm, hm0]; simp
    omega
  have hrep : y + p = m * p ^ 2 := by
    rw [hm]
    ring
  have hB_ge_b : b ≤ c - 1 := by
    have := s.hbc
    omega
  have hp_lt_y : p < y := by
    have hBy := (Finset.mem_Ioc.mp hyI).1
    omega
  refine ⟨y, m, hyI, hpy, hp_lt_y, by omega, hrep, ?_⟩
  intro z hzI hpz
  exact hUunique z hzI hpz

end Erdos288.Review
