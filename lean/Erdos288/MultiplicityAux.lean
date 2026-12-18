import Erdos288.Basic
import Erdos288.ShortInterval

/- Erdős #288 · D03 denominator common-factor tools (2026-12-15).

This module is independent of the six public declarations and is not imported
by `Erdos288.lean`.

Contents:
* `den_intervalSum_dvd`: the denominator of the unit-fraction sum over an
  interval divides the lcm of the integers in that interval;
* `gcd_shortIntervalLcm_dvd`: the gcd of two adjacent interval lcms divides
  `D_{w-u}`;
* `gcd_den_intervalSums_dvd`: the requested common-denominator gcd bound for
  two adjacent unit-fraction sums;
* `abc_dvd_n_mul_m_sq`: a pure natural-number gcd/multiplicity lemma;
* wrappers for the standard Mathlib facts that adding/subtracting an integer
  or negating a rational does not change its reduced denominator.
-/

namespace Erdos288.Review

/-- `intervalSum u v = ∑_{n=u+1}^{v} 1/n` (empty when `v ≤ u`). -/
def intervalSum (u v : Nat) : ℚ :=
  ∑ n ∈ Finset.Ioc u v, (n : ℚ)⁻¹

lemma Icc_adjacent_eq_Ioc (u v : Nat) (huv : u ≤ v) :
    Finset.Icc (v - (v - u) + 1) v = Finset.Ioc u v := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

lemma den_inv_natCast_eq (n : Nat) (hn : n ≠ 0) : ((n : ℚ)⁻¹).den = n := by
  rw [Rat.den_inv_of_ne_zero (by exact_mod_cast hn)]
  simp

/-- Denominator of a unit-fraction interval sum divides the interval lcm. -/
lemma den_intervalSum_dvd (u v : Nat) (huv : u ≤ v) :
    (intervalSum u v).den ∣ shortIntervalLcm v (v - u) := by
  have hI := Icc_adjacent_eq_Ioc u v huv
  have hlcm : (Finset.Ioc u v).lcm (fun n : Nat => ((n : ℚ)⁻¹).den) =
      (Finset.Ioc u v).lcm id := by
    apply Finset.lcm_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    exact den_inv_natCast_eq n hn0
  have h := Finset.Rat.den_sum_dvd_lcm_den (Finset.Ioc u v) (fun n : Nat => (n : ℚ)⁻¹)
  rw [hlcm] at h
  unfold intervalSum
  rw [shortIntervalLcm, hI]
  exact h

lemma gcd_ne_zero_of_left {a b : Nat} (ha : a ≠ 0) : Nat.gcd a b ≠ 0 := by
  intro h
  have hd := Nat.gcd_dvd_left a b
  rw [h] at hd
  exact ha (Nat.zero_dvd.mp hd)

/-- Common-factor version for two adjacent interval lcms. -/
lemma gcd_shortIntervalLcm_dvd {u v w : Nat} (huv : u ≤ v) (hvw : v ≤ w) :
    Nat.gcd (shortIntervalLcm v (v - u)) (shortIntervalLcm w (w - v)) ∣ D (w - u) := by
  rcases Nat.eq_or_lt_of_le huv with rfl | huvlt
  · simp [shortIntervalLcm]
  rcases Nat.eq_or_lt_of_le hvw with rfl | hvwlt
  · simp [shortIntervalLcm]
  have hm1 : 1 ≤ v - u := by omega
  have hm1n : v - u ≤ v := by omega
  have hm2 : 1 ≤ w - v := by omega
  have hm2n : w - v ≤ w := by omega
  set L1 := shortIntervalLcm v (v - u) with hL1
  set L2 := shortIntervalLcm w (w - v) with hL2
  have hL1ne : L1 ≠ 0 := by
    rw [hL1]
    unfold shortIntervalLcm
    rw [Finset.lcm_ne_zero_iff]
    intro x hx
    have hx1 : 1 ≤ x := by
      have := (Finset.mem_Icc.mp hx).1
      omega
    change x ≠ 0
    omega
  have hL2ne : L2 ≠ 0 := by
    rw [hL2]
    unfold shortIntervalLcm
    rw [Finset.lcm_ne_zero_iff]
    intro x hx
    have hx1 : 1 ≤ x := by
      have := (Finset.mem_Icc.mp hx).1
      omega
    change x ≠ 0
    omega
  have hDne : D (w - u) ≠ 0 := by
    unfold D
    exact Nat.lcmUpto_ne_zero (w - u)
  have hgne : Nat.gcd L1 L2 ≠ 0 := gcd_ne_zero_of_left hL1ne
  rw [← Nat.factorization_prime_le_iff_dvd hgne hDne]
  intro p hp
  have hnon1 : (Finset.Icc (v - (v - u) + 1) v).Nonempty := by
    rw [Icc_adjacent_eq_Ioc u v huv]
    exact ⟨v, Finset.mem_Ioc.mpr ⟨huvlt, le_rfl⟩⟩
  have hnon2 : (Finset.Icc (w - (w - v) + 1) w).Nonempty := by
    rw [Icc_adjacent_eq_Ioc v w hvw]
    exact ⟨w, Finset.mem_Ioc.mpr ⟨hvwlt, le_rfl⟩⟩
  obtain ⟨x, hxmem, hxsup⟩ :=
    Finset.exists_mem_eq_sup (Finset.Icc (v - (v - u) + 1) v) hnon1
      (fun x => x.factorization p)
  obtain ⟨y, hymem, hysup⟩ :=
    Finset.exists_mem_eq_sup (Finset.Icc (w - (w - v) + 1) w) hnon2
      (fun y => y.factorization p)
  have hxIoc : x ∈ Finset.Ioc u v := by
    rwa [Icc_adjacent_eq_Ioc u v huv] at hxmem
  have hyIoc : y ∈ Finset.Ioc v w := by
    rwa [Icc_adjacent_eq_Ioc v w hvw] at hymem
  have hL1fac : L1.factorization p =
      (Finset.Icc (v - (v - u) + 1) v).sup (fun x => x.factorization p) := by
    rw [hL1]
    exact factorization_shortIntervalLcm hm1 hm1n
  have hL2fac : L2.factorization p =
      (Finset.Icc (w - (w - v) + 1) w).sup (fun y => y.factorization p) := by
    rw [hL2]
    exact factorization_shortIntervalLcm hm2 hm2n
  set e := min (L1.factorization p) (L2.factorization p) with he
  have he1 : e ≤ L1.factorization p := min_le_left _ _
  have he2 : e ≤ L2.factorization p := min_le_right _ _
  have hx_e : e ≤ x.factorization p := by
    rw [hL1fac, hxsup] at he1
    exact he1
  have hy_e : e ≤ y.factorization p := by
    rw [hL2fac, hysup] at he2
    exact he2
  have hx_pos : 0 < x := by
    have := (Finset.mem_Ioc.mp hxIoc).1
    omega
  have hy_pos : 0 < y := by
    have := (Finset.mem_Ioc.mp hyIoc).1
    omega
  have hxne : x ≠ 0 := by omega
  have hyne : y ≠ 0 := by omega
  have hqdx : p ^ e ∣ x := (hp.pow_dvd_iff_le_factorization hxne).mpr hx_e
  have hqdy : p ^ e ∣ y := (hp.pow_dvd_iff_le_factorization hyne).mpr hy_e
  have hqdyx : p ^ e ∣ y - x := Nat.dvd_sub hqdy hqdx
  have hdiffpos : 0 < y - x := by
    have hxv : x ≤ v := (Finset.mem_Ioc.mp hxIoc).2
    have hvy : v < y := (Finset.mem_Ioc.mp hyIoc).1
    omega
  have hpowle : p ^ e ≤ y - x := Nat.le_of_dvd hdiffpos hqdyx
  have hdiffle : y - x ≤ w - u := by
    have hux : u < x := (Finset.mem_Ioc.mp hxIoc).1
    have hxv : x ≤ v := (Finset.mem_Ioc.mp hxIoc).2
    have hvy : v < y := (Finset.mem_Ioc.mp hyIoc).1
    have hyw : y ≤ w := (Finset.mem_Ioc.mp hyIoc).2
    omega
  have hlog : e ≤ Nat.log p (w - u) :=
    Nat.le_log_of_pow_le hp.one_lt (le_trans hpowle hdiffle)
  rw [Nat.factorization_gcd hL1ne hL2ne]
  rw [Finsupp.inf_apply]
  unfold D
  rw [Nat.factorization_lcmUpto (w - u) hp]
  exact hlog

/-- Requested common-denominator gcd bound for two adjacent intervals. -/
theorem gcd_den_intervalSums_dvd {u v w : Nat} (huv : u ≤ v) (hvw : v ≤ w) :
    Nat.gcd (intervalSum u v).den (intervalSum v w).den ∣ D (w - u) := by
  have hA : (intervalSum u v).den ∣ shortIntervalLcm v (v - u) :=
    den_intervalSum_dvd u v huv
  have hB : (intervalSum v w).den ∣ shortIntervalLcm w (w - v) :=
    den_intervalSum_dvd v w hvw
  have hg : Nat.gcd (intervalSum u v).den (intervalSum v w).den ∣
      Nat.gcd (shortIntervalLcm v (v - u)) (shortIntervalLcm w (w - v)) :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hA)
      (dvd_trans (Nat.gcd_dvd_right _ _) hB)
  exact hg.trans (gcd_shortIntervalLcm_dvd huv hvw)

/-- Auxiliary three-variable inequality for `abc_dvd_n_mul_m_sq`. -/
lemma sum_three_le_of_le_of_min {a b c m n : Nat}
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m)
    (hmin : Nat.min (Nat.min a b) c ≤ n) :
    a + b + c ≤ n + m + m := by
  by_cases hab : a ≤ b
  · by_cases hac : a ≤ c
    · have hma : Nat.min (Nat.min a b) c = a := by
        apply le_antisymm
        · exact le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
        · exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨le_rfl, hab⟩, hac⟩
      rw [hma] at hmin
      omega
    · have hca : c ≤ a := le_of_lt (lt_of_not_ge hac)
      have hma : Nat.min (Nat.min a b) c = c := by
        apply le_antisymm
        · exact Nat.min_le_right _ _
        · exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hca, le_trans hca hab⟩, le_rfl⟩
      rw [hma] at hmin
      omega
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    by_cases hbc : b ≤ c
    · have hmb : Nat.min (Nat.min a b) c = b := by
        apply le_antisymm
        · exact le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
        · exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hba, le_rfl⟩, hbc⟩
      rw [hmb] at hmin
      omega
    · have hcb : c ≤ b := le_of_lt (lt_of_not_ge hbc)
      have hmc : Nat.min (Nat.min a b) c = c := by
        apply le_antisymm
        · exact Nat.min_le_right _ _
        · exact Nat.le_min.mpr
            ⟨Nat.le_min.mpr ⟨le_trans hcb hba, hcb⟩, le_rfl⟩
      rw [hmc] at hmin
      omega

/-- Pure natural-number gcd/multiplicity lemma:
if `A, B, C ∣ M` and `gcd (gcd A B) C ∣ N`, then `A * B * C ∣ N * M^2`. -/
theorem abc_dvd_n_mul_m_sq {A B C M N : Nat}
    (hA : A ∣ M) (hB : B ∣ M) (hC : C ∣ M)
    (hN : Nat.gcd (Nat.gcd A B) C ∣ N) :
    A * B * C ∣ N * M * M := by
  by_cases hM0 : M = 0
  · subst hM0
    simp
  by_cases hN0 : N = 0
  · subst hN0
    simp
  have hAne : A ≠ 0 := by
    intro h
    rw [h] at hA
    exact hM0 (Nat.zero_dvd.mp hA)
  have hBne : B ≠ 0 := by
    intro h
    rw [h] at hB
    exact hM0 (Nat.zero_dvd.mp hB)
  have hCne : C ≠ 0 := by
    intro h
    rw [h] at hC
    exact hM0 (Nat.zero_dvd.mp hC)
  have hMne : M ≠ 0 := by omega
  have hNne : N ≠ 0 := by omega
  have hABne : Nat.gcd A B ≠ 0 := gcd_ne_zero_of_left hAne
  have hGne : Nat.gcd (Nat.gcd A B) C ≠ 0 := gcd_ne_zero_of_left hABne
  have hABCne : A * B * C ≠ 0 :=
    mul_ne_zero (mul_ne_zero hAne hBne) hCne
  have hNMMne : N * M * M ≠ 0 :=
    mul_ne_zero (mul_ne_zero hNne hMne) hMne
  rw [← Nat.factorization_prime_le_iff_dvd hABCne hNMMne]
  intro p hp
  have hLfac : (A * B * C).factorization p =
      A.factorization p + B.factorization p + C.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero hAne hBne) hCne,
        Nat.factorization_mul hAne hBne]
    simp
  have hRfac : (N * M * M).factorization p =
      N.factorization p + M.factorization p + M.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero hNne hMne) hMne,
        Nat.factorization_mul hNne hMne]
    simp
  have ha : A.factorization p ≤ M.factorization p :=
    Nat.factorization_le_factorization_of_dvd_right (a := p) hA hAne hMne
  have hb : B.factorization p ≤ M.factorization p :=
    Nat.factorization_le_factorization_of_dvd_right (a := p) hB hBne hMne
  have hc : C.factorization p ≤ M.factorization p :=
    Nat.factorization_le_factorization_of_dvd_right (a := p) hC hCne hMne
  have hNfac : (Nat.gcd (Nat.gcd A B) C).factorization p ≤ N.factorization p :=
    Nat.factorization_le_factorization_of_dvd_right (a := p) hN hGne hNne
  have hABfac : (Nat.gcd A B).factorization p =
      Nat.min (A.factorization p) (B.factorization p) := by
    rw [Nat.factorization_gcd hAne hBne]
    rw [Finsupp.inf_apply]
  have hGfac : (Nat.gcd (Nat.gcd A B) C).factorization p =
      Nat.min (Nat.min (A.factorization p) (B.factorization p)) (C.factorization p) := by
    rw [Nat.factorization_gcd hABne hCne]
    rw [Finsupp.inf_apply, hABfac]
  rw [hLfac, hRfac]
  apply sum_three_le_of_le_of_min ha hb hc
  rwa [hGfac] at hNfac

/-! ### Denominator invariance under integer shifts and negation

These are thin wrappers around standard Mathlib theorems (preferred over
reproving them). -/

theorem rat_add_int_den (q : ℚ) (n : ℤ) : (q + (n : ℚ)).den = q.den :=
  Rat.add_intCast_den q n

theorem rat_int_add_den (q : ℚ) (n : ℤ) : ((n : ℚ) + q).den = q.den :=
  Rat.intCast_add_den n q

theorem rat_sub_int_den (q : ℚ) (n : ℤ) : (q - (n : ℚ)).den = q.den :=
  Rat.sub_intCast_den q n

theorem rat_int_sub_den (q : ℚ) (n : ℤ) : ((n : ℚ) - q).den = q.den :=
  Rat.intCast_sub_den n q

theorem rat_neg_den (q : ℚ) : (-q).den = q.den :=
  Rat.den_neg_eq_den q

end Erdos288.Review
