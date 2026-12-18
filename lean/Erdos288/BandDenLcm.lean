import Erdos288.IntervalPowerDen

/- Erdős #288 · D11 short-interval lcm versus D_h and the interval
denominator (2026-12-15).

For `0 < h`,
`shortIntervalLcm (B+h) h = lcm(B+1, ..., B+h)` divides
`lcm (D h) (den (intervalSum B (B+h)))`, and hence also
`D h * den (intervalSum B (B+h))`.

The proof splits a prime power `p^k` dividing an interval element `y`:
if `p^k ≤ h` it already divides `D h`; if `p^k > h`, it has a unique
multiple in the interval, and D08.1 gives divisibility of the denominator.
-/

namespace Erdos288.Review

private lemma prime_pow_dvd_D_of_le {p k h : Nat} (hp : Nat.Prime p)
    (hle : p ^ k ≤ h) : p ^ k ∣ D h := by
  unfold D Nat.lcmUpto
  have hmem : p ^ k ∈ Finset.Icc 1 h := by
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_pow k p hp.pos, hle⟩
  exact Finset.dvd_lcm (s := Finset.Icc 1 h) (f := id) hmem

private lemma unique_multiple_of_interval_of_lt {B h q y z : Nat}
    (hqh : h < q)
    (hy : y ∈ Finset.Ioc B (B + h)) (hz : z ∈ Finset.Ioc B (B + h))
    (hqy : q ∣ y) (hqz : q ∣ z) (hzy : z ≠ y) : False := by
  have hyB := (Finset.mem_Ioc.mp hy).1
  have hyH := (Finset.mem_Ioc.mp hy).2
  have hzB := (Finset.mem_Ioc.mp hz).1
  have hzH := (Finset.mem_Ioc.mp hz).2
  rcases lt_or_gt_of_ne hzy with hlt | hgt
  · have hdiffpos : 0 < y - z := by omega
    have hdiffdvd : q ∣ y - z := Nat.dvd_sub hqy hqz
    have hle := Nat.le_of_dvd hdiffpos hdiffdvd
    have hltq : y - z < q := by omega
    omega
  · have hdiffpos : 0 < z - y := by omega
    have hdiffdvd : q ∣ z - y := Nat.dvd_sub hqz hqy
    have hle := Nat.le_of_dvd hdiffpos hdiffdvd
    have hltq : z - y < q := by omega
    omega

/-- D11 strong form: the short-interval lcm divides
`lcm (D h) (den (intervalSum B (B+h)))`. -/
theorem shortIntervalLcm_dvd_lcm_D_den {B h : Nat} :
    shortIntervalLcm (B + h) h ∣
      (D h).lcm (intervalSum B (B + h)).den := by
  have hIcc : Finset.Icc ((B + h) - h + 1) (B + h) =
      Finset.Ioc B (B + h) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  unfold shortIntervalLcm
  refine Finset.lcm_dvd (f := id) ?_
  intro y hy
  have hyIoc : y ∈ Finset.Ioc B (B + h) := by
    rw [← hIcc]
    exact hy
  change y ∣ (D h).lcm (intervalSum B (B + h)).den
  rw [Nat.dvd_iff_prime_pow_dvd_dvd
    ((D h).lcm (intervalSum B (B + h)).den) y]
  intro p k hp hpkd
  by_cases hk0 : k = 0
  · subst k
    simp
  · have hk1 : 1 ≤ k := by omega
    by_cases hle : p ^ k ≤ h
    · have hDk : p ^ k ∣ D h := prime_pow_dvd_D_of_le hp hle
      exact dvd_trans hDk (Nat.dvd_lcm_left _ _)
    · have hlt : h < p ^ k := by omega
      have huniq : ∃! z, z ∈ Finset.Ioc B (B + h) ∧ p ^ k ∣ z := by
        refine ⟨y, ⟨hyIoc, hpkd⟩, ?_⟩
        intro z hz
        by_contra hzy
        exact unique_multiple_of_interval_of_lt hlt hyIoc hz.1 hpkd hz.2 hzy
      have hdenpow : p ^ k ∣ (intervalSum B (B + h)).den :=
        primePow_dvd_intervalSum_den_of_unique hp hk1 huniq
      exact dvd_trans hdenpow (Nat.dvd_lcm_right _ _)

/-- D11 product form:
`M(B,h) = shortIntervalLcm (B+h) h` divides `D h * den (intervalSum B (B+h))`. -/
theorem shortIntervalLcm_dvd_D_mul_den {B h : Nat} :
    shortIntervalLcm (B + h) h ∣
      D h * (intervalSum B (B + h)).den := by
  have hD : D h ∣ D h * (intervalSum B (B + h)).den :=
    ⟨(intervalSum B (B + h)).den, rfl⟩
  have hden : (intervalSum B (B + h)).den ∣
      D h * (intervalSum B (B + h)).den :=
    ⟨D h, by ring⟩
  exact dvd_trans shortIntervalLcm_dvd_lcm_D_den
    (Nat.lcm_dvd_iff.mpr ⟨hD, hden⟩)

end Erdos288.Review
