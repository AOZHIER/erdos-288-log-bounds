import Erdos288.IntervalPowerDen

/- Erdős #288 · D09 height bound without the prime number theorem
(2026-12-15).

If the denominator of the upper short-interval sum divides `D v`, then
`h < 2v`.

The proof takes a maximal power of two `Q = 2^a` dividing some element of
`(B, B+h]`.  Its multiple in the interval is unique (two distinct multiples
would give an even multiple of `Q` in between, contradicting maximality),
so D08 gives `Q ∣ D v`, hence `Q ≤ v`.  An interval of length `h` contains a
multiple of `q = 2^(log₂ h)`, so `h < 2q ≤ 2Q ≤ 2v`.
-/

namespace Erdos288.Review

/-- Any interval `(B, B+q]` contains a multiple of `q` when `q > 0`. -/
private lemma exists_multiple_in_Ioc_add {B q : Nat} (hq : 0 < q) :
    ∃ m, m ∈ Finset.Ioc B (B + q) ∧ q ∣ m := by
  refine ⟨q * (B / q + 1), ?_, ⟨B / q + 1, rfl⟩⟩
  rw [Finset.mem_Ioc]
  constructor
  · have hdm := Nat.div_add_mod B q
    have hmod := Nat.mod_lt B hq
    have h1 : q * (B / q) + B % q < q * (B / q) + q := by omega
    have h2 : B = q * (B / q) + B % q := hdm.symm
    have h3 : q * (B / q + 1) = q * (B / q) + q := by ring
    calc
      B = q * (B / q) + B % q := h2
      _ < q * (B / q) + q := h1
      _ = q * (B / q + 1) := h3.symm
  · have hdiv : (B / q) * q ≤ B := Nat.div_mul_le_self B q
    have hcomm : q * (B / q) ≤ B := by simpa [Nat.mul_comm] using hdiv
    have h3 : q * (B / q + 1) = q * (B / q) + q := by ring
    omega

/-- A multiple of `2 * 2^a` in the interval contradicts maximality of `a`. -/
private lemma not_two_mul_two_pow_dvd_of_max {B h a w : Nat}
    (hmax : ∀ w ∈ Finset.Ioc B (B + h), w.factorization 2 ≤ a)
    (hw : w ∈ Finset.Ioc B (B + h)) (hdvd : 2 * 2 ^ a ∣ w) : False := by
  have hwne : w ≠ 0 := by
    have hB := (Finset.mem_Ioc.mp hw).1
    omega
  have h2p : Nat.Prime 2 := by norm_num
  have h2Q : 2 * 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ]; ring
  have hdvd' : 2 ^ (a + 1) ∣ w := by rwa [h2Q] at hdvd
  have hle : a + 1 ≤ w.factorization 2 :=
    (h2p.pow_dvd_iff_le_factorization hwne).mp hdvd'
  have hmaxw := hmax w hw
  omega

/-- There is at most one multiple of `2^a` in `(B, B+h]` when `a` is the
maximal `2`-adic valuation occurring in the interval. -/
private lemma max_two_power_multiple_unique {B h a y z : Nat}
    (hmax : ∀ w ∈ Finset.Ioc B (B + h), w.factorization 2 ≤ a)
    (hy : y ∈ Finset.Ioc B (B + h)) (hz : z ∈ Finset.Ioc B (B + h))
    (hydiv : 2 ^ a ∣ y) (hzdiv : 2 ^ a ∣ z) (hzy : z ≠ y) : False := by
  obtain ⟨u, hz_eq⟩ := hzdiv
  obtain ⟨v, hy_eq⟩ := hydiv
  have hQpos : 0 < 2 ^ a := pow_pos (by norm_num : 0 < 2) a
  have huv_ne : u ≠ v := by
    intro huv
    apply hzy
    rw [hz_eq, hy_eq, huv]
  rcases Nat.even_or_odd' u with ⟨ku, hku | hku⟩
  · have h2Qdvd_z : 2 * 2 ^ a ∣ z := by
      refine ⟨ku, ?_⟩
      rw [hz_eq, hku]
      ring
    exact not_two_mul_two_pow_dvd_of_max hmax hz h2Qdvd_z
  · rcases Nat.even_or_odd' v with ⟨kv, hkv | hkv⟩
    · have h2Qdvd_y : 2 * 2 ^ a ∣ y := by
        refine ⟨kv, ?_⟩
        rw [hy_eq, hkv]
        ring
      exact not_two_mul_two_pow_dvd_of_max hmax hy h2Qdvd_y
    · rcases lt_or_gt_of_ne huv_ne with huv | hvu
      · have huv1 : u + 1 < v := by omega
        have hz_lt_c : z < 2 ^ a * (u + 1) := by
          rw [hz_eq]
          exact (Nat.mul_lt_mul_left hQpos).mpr (Nat.lt_succ_self u)
        have hc_lt_y : 2 ^ a * (u + 1) < y := by
          rw [hy_eq]
          exact (Nat.mul_lt_mul_left hQpos).mpr huv1
        have hcI : 2 ^ a * (u + 1) ∈ Finset.Ioc B (B + h) := by
          have hzI := Finset.mem_Ioc.mp hz
          have hyI := Finset.mem_Ioc.mp hy
          exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have h2Qdvd_c : 2 * 2 ^ a ∣ 2 ^ a * (u + 1) := by
          refine ⟨ku + 1, ?_⟩
          rw [hku]
          ring
        exact not_two_mul_two_pow_dvd_of_max hmax hcI h2Qdvd_c
      · have hvu1 : v + 1 < u := by omega
        have hy_lt_c : y < 2 ^ a * (v + 1) := by
          rw [hy_eq]
          exact (Nat.mul_lt_mul_left hQpos).mpr (Nat.lt_succ_self v)
        have hc_lt_z : 2 ^ a * (v + 1) < z := by
          rw [hz_eq]
          exact (Nat.mul_lt_mul_left hQpos).mpr hvu1
        have hcI : 2 ^ a * (v + 1) ∈ Finset.Ioc B (B + h) := by
          have hzI := Finset.mem_Ioc.mp hz
          have hyI := Finset.mem_Ioc.mp hy
          exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have h2Qdvd_c : 2 * 2 ^ a ∣ 2 ^ a * (v + 1) := by
          refine ⟨kv + 1, ?_⟩
          rw [hkv]
          ring
        exact not_two_mul_two_pow_dvd_of_max hmax hcI h2Qdvd_c

/-- D09: if the upper short-interval denominator divides `D v` and `v ≥ 1`,
then `h < 2v`. -/
theorem h_lt_two_mul_v_of_den_dvd_D {B h v : Nat}
    (hh : 0 < h) (hv : 1 ≤ v)
    (hdvdDen : (intervalSum B (B + h)).den ∣ D v) :
    h < 2 * v := by
  have hEne : (Finset.Ioc B (B + h)).Nonempty := by
    refine ⟨B + 1, ?_⟩
    exact Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self B, by omega⟩
  set a : Nat := (Finset.Ioc B (B + h)).sup (fun y => y.factorization 2) with ha
  set Q : Nat := 2 ^ a with hQ
  obtain ⟨y0, hy0, hy0sup⟩ :=
    Finset.exists_mem_eq_sup (Finset.Ioc B (B + h)) hEne
      (fun y => y.factorization 2)
  have ha_eq : a = y0.factorization 2 := by
    rw [ha]
    exact hy0sup
  have hmax : ∀ w ∈ Finset.Ioc B (B + h), w.factorization 2 ≤ a := by
    intro w hw
    have hle : (fun y : Nat => y.factorization 2) w ≤
        (Finset.Ioc B (B + h)).sup (fun y => y.factorization 2) :=
      Finset.le_sup (f := fun y : Nat => y.factorization 2) hw
    simpa [ha] using hle
  have hy0ne : y0 ≠ 0 := by
    have hB := (Finset.mem_Ioc.mp hy0).1
    omega
  have hQeq : Q = 2 ^ (y0.factorization 2) := by
    rw [hQ, ha_eq]
  have hQ_dvd_y0 : Q ∣ y0 := by
    have h2dvd : 2 ^ (y0.factorization 2) ∣ y0 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hy0ne).mpr le_rfl
    simpa [hQeq] using h2dvd
  have hy0div : 2 ^ a ∣ y0 := by simpa [hQ] using hQ_dvd_y0
  have hq : 2 ^ Nat.log 2 h ≤ h := Nat.pow_log_le_self 2 hh.ne'
  have hlt2q : h < 2 * (2 ^ Nat.log 2 h) := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) h
    calc
      h < 2 ^ (Nat.log 2 h).succ := hlt
      _ = 2 * (2 ^ Nat.log 2 h) := by rw [pow_succ]; ring
  have hqpos : 0 < 2 ^ Nat.log 2 h := by positivity
  obtain ⟨m, hmI, hqm⟩ :=
    exists_multiple_in_Ioc_add (B := B) (q := 2 ^ Nat.log 2 h) hqpos
  have hmE : m ∈ Finset.Ioc B (B + h) := by
    have hmI' := Finset.mem_Ioc.mp hmI
    exact Finset.mem_Ioc.mpr ⟨hmI'.1, by omega⟩
  have hmne : m ≠ 0 := by
    have hmI' := Finset.mem_Ioc.mp hmI
    omega
  have hlog_le_fac : Nat.log 2 h ≤ m.factorization 2 := by
    have hpowdvd : 2 ^ Nat.log 2 h ∣ m := hqm
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hmne).mp hpowdvd
  have hlog_le_a : Nat.log 2 h ≤ a := by
    have hle : m.factorization 2 ≤ a := hmax m hmE
    exact le_trans hlog_le_fac hle
  have hq_le_Q : 2 ^ Nat.log 2 h ≤ Q := by
    rw [hQ]
    exact Nat.pow_le_pow_right (by norm_num : 0 < 2) hlog_le_a
  have hlt2Q : h < 2 * Q :=
    lt_of_lt_of_le hlt2q (Nat.mul_le_mul_left 2 hq_le_Q)
  have huniq : ∀ z, z ∈ Finset.Ioc B (B + h) ∧ Q ∣ z → z = y0 := by
    intro z hz
    by_contra hzy
    have hQz : Q ∣ z := hz.2
    have hzdiv : 2 ^ a ∣ z := by simpa [hQ] using hQz
    exact max_two_power_multiple_unique hmax hy0 hz.1 hy0div hzdiv hzy
  have hQ_le_v : Q ≤ v := by
    by_cases hQ1 : Q = 1
    · rw [hQ1]
      exact hv
    · have ha_pos : 1 ≤ a := by
        by_contra hnot
        have ha0 : a = 0 := by omega
        rw [ha0] at hQ
        simp at hQ
        exact hQ1 hQ
      have huniq' : ∃! z, z ∈ Finset.Ioc B (B + h) ∧ 2 ^ a ∣ z := by
        refine ⟨y0, ⟨hy0, hy0div⟩, ?_⟩
        intro z hz
        have hzQ : Q ∣ z := by simpa [hQ] using hz.2
        have := huniq z ⟨hz.1, hzQ⟩
        exact this
      have hpow_den : 2 ^ a ∣ (intervalSum B (B + h)).den :=
        primePow_dvd_intervalSum_den_of_unique (p := 2) (a := a)
          (by norm_num) ha_pos huniq'
      have hpow_Dv : 2 ^ a ∣ D v := dvd_trans hpow_den hdvdDen
      have hpow_le : 2 ^ a ≤ v :=
        pow_le_of_dvd_D (p := 2) (a := a) (by norm_num) ha_pos hpow_Dv
      simpa [hQ] using hpow_le
  exact lt_of_lt_of_le hlt2Q (Nat.mul_le_mul_left 2 hQ_le_v)

end Erdos288.Review
