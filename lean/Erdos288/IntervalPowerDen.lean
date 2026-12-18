import Erdos288.PrimePowerDen
import Erdos288.MultiplicityAux

/- Erdős #288 · D08 unique prime-power multiples and short-interval
denominators (2026-12-15).

If a prime power `p^a` has exactly one multiple in `(B, B+h]`, then that
prime power survives in the reduced denominator of
`intervalSum B (B+h)`.  Consequently, if this denominator divides `D v`,
every integer in `(B, B+h]` divides `D (max v h)`.

The uniqueness proof for D08.2 uses the fact that two distinct multiples of
`p^a` in an interval of length `h < p^a` would have a nonzero difference
strictly less than `p^a`.
-/

namespace Erdos288.Review

/-- If `p^a ∣ D v` with `a ≥ 1`, then `p^a ≤ v`. -/
theorem pow_le_of_dvd_D {p a v : Nat} (hp : Nat.Prime p) (ha : 1 ≤ a)
    (h : p ^ a ∣ D v) : p ^ a ≤ v := by
  have hDne : D v ≠ 0 := by
    unfold D
    exact Nat.lcmUpto_ne_zero v
  have hle : a ≤ (D v).factorization p :=
    (hp.pow_dvd_iff_le_factorization hDne).mp h
  have hfac : (D v).factorization p = Nat.log p v := by
    unfold D
    exact Nat.factorization_lcmUpto v hp
  have hlog : a ≤ Nat.log p v := by simpa [hfac] using hle
  have hv : v ≠ 0 := by
    intro hv0
    subst v
    have hlog0 : Nat.log p 0 = 0 := by simp
    omega
  have hpowle : p ^ a ≤ p ^ Nat.log p v := Nat.pow_le_pow_right hp.pos hlog
  have hlogpow : p ^ Nat.log p v ≤ v := Nat.pow_log_le_self p hv
  exact le_trans hpowle hlogpow

/-- The denominator of `intervalSum u v` divides `D v` when `u ≤ v`. -/
theorem den_intervalSum_dvd_D {u v : Nat} (huv : u ≤ v) :
    (intervalSum u v).den ∣ D v := by
  refine dvd_trans (den_intervalSum_dvd u v huv) ?_
  unfold shortIntervalLcm D Nat.lcmUpto
  refine Finset.lcm_dvd (f := id) ?_
  intro x hx
  have hx1 : 1 ≤ x := by
    have h := (Finset.mem_Icc.mp hx).1
    omega
  have hxv : x ≤ v := (Finset.mem_Icc.mp hx).2
  exact Finset.dvd_lcm (s := Finset.Icc 1 v) (f := id)
    (Finset.mem_Icc.mpr ⟨hx1, hxv⟩)

/-- The D08.1 prime-power denominator lemma.  The unique multiple may itself
contain a higher power of `p`. -/
theorem primePow_dvd_intervalSum_den_of_unique {B h p a : Nat}
    (hp : Nat.Prime p) (ha : 1 ≤ a)
    (huniq : ∃! z, z ∈ Finset.Ioc B (B + h) ∧ p ^ a ∣ z) :
    p ^ a ∣ (intervalSum B (B + h)).den := by
  classical
  obtain ⟨y, hy, hyuniq⟩ := huniq
  have hyI : y ∈ Finset.Ioc B (B + h) := hy.1
  have hydiv : p ^ a ∣ y := hy.2
  have hyne : y ≠ 0 := by
    have hBy := (Finset.mem_Ioc.mp hyI).1
    omega
  set S : ℚ := ∑ n ∈ (Finset.Ioc B (B + h)).erase y, (n : ℚ)⁻¹ with hSdef
  have hSnot : ¬ p ^ a ∣ S.den := by
    rw [hSdef]
    refine not_dvd_den_sum hp ha _ ?_
    intro n hn hqdn
    have hnI : n ∈ Finset.Ioc B (B + h) := Finset.mem_of_mem_erase hn
    have hne : n ≠ y := (Finset.mem_erase.mp hn).1
    exact hne (hyuniq n ⟨hnI, hqdn⟩)
  have hsum : intervalSum B (B + h) = (y : ℚ)⁻¹ + S := by
    rw [intervalSum, hSdef]
    rw [← Finset.sum_erase_add (Finset.Ioc B (B + h))
      (fun n : Nat => (n : ℚ)⁻¹) hyI]
    ring
  have hone : (y : ℚ)⁻¹ = intervalSum B (B + h) - S := by
    rw [hsum]
    ring
  have hdeninv : ((y : ℚ)⁻¹).den = y := den_inv_natCast hyne
  have hdvd_lcm : y ∣ (intervalSum B (B + h)).den.lcm S.den := by
    have h := Rat.sub_den_dvd_lcm (intervalSum B (B + h)) S
    rw [← hone, hdeninv] at h
    exact h
  have hq_lcm : p ^ a ∣ (intervalSum B (B + h)).den.lcm S.den :=
    dvd_trans hydiv hdvd_lcm
  rcases prime_pow_dvd_lcm hp hq_lcm with h | h
  · exact h
  · exact absurd h hSnot

/-- In an interval of length `h < q`, there is at most one multiple of `q`. -/
private lemma unique_multiple_of_interval {B h q y z : Nat}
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

/-- D08.2: if the reduced denominator of the upper short-interval sum divides
`D v`, every integer in `(B, B+h]` divides `D (max v h)`. -/
theorem interval_dvd_D_max_of_den_dvd_D {B h v : Nat}
    (hdvdDen : (intervalSum B (B + h)).den ∣ D v) :
    ∀ y ∈ Finset.Ioc B (B + h), y ∣ D (max v h) := by
  intro y hy
  have hyne : y ≠ 0 := by
    have hBy := (Finset.mem_Ioc.mp hy).1
    omega
  set m : Nat := max v h with hm
  have hDmne : D m ≠ 0 := by
    unfold D
    exact Nat.lcmUpto_ne_zero m
  rw [← Nat.factorization_prime_le_iff_dvd hyne hDmne]
  intro p hp
  have hDfac : (D m).factorization p = Nat.log p m := by
    unfold D
    exact Nat.factorization_lcmUpto m hp
  rw [hDfac]
  by_contra hnot
  have hloglt : Nat.log p m < y.factorization p := by omega
  set a : Nat := y.factorization p with ha
  have hpa_gt_m : m < p ^ a := by
    have hlt := Nat.lt_pow_succ_log_self hp.one_lt m
    have hlepow : p ^ (Nat.log p m).succ ≤ p ^ a :=
      Nat.pow_le_pow_right hp.pos (by omega)
    exact lt_of_lt_of_le hlt hlepow
  have hpa_gt_h : h < p ^ a :=
    lt_of_le_of_lt (le_max_right v h) hpa_gt_m
  have hydiv : p ^ a ∣ y := by
    have h := (hp.pow_dvd_iff_le_factorization hyne).mpr le_rfl
    simpa [ha] using h
  have huniq : ∃! z, z ∈ Finset.Ioc B (B + h) ∧ p ^ a ∣ z := by
    refine ⟨y, ⟨hy, hydiv⟩, ?_⟩
    intro z hz
    by_contra hzy
    exact unique_multiple_of_interval hpa_gt_h hy hz.1 hydiv hz.2 hzy
  have hq_den : p ^ a ∣ (intervalSum B (B + h)).den :=
    primePow_dvd_intervalSum_den_of_unique hp (by omega) huniq
  have hq_Dv : p ^ a ∣ D v := dvd_trans hq_den hdvdDen
  have hle_v : p ^ a ≤ v := pow_le_of_dvd_D hp (by omega) hq_Dv
  have hv_lt_pa : v < p ^ a := lt_of_le_of_lt (le_max_left v h) hpa_gt_m
  omega

end Erdos288.Review
