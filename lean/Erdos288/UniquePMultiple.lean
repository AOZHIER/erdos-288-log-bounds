import Erdos288.TwoPointLeft

/- Erdős #288 · D14 unique p-multiple in the upper short interval
(2026-12-15).

For a prime `p` with `p ≤ v < 2p` and the D13 signed identity, the lower
interval `(u,v]` has unique `p`-multiple `p`, so `p` divides the lower
denominator; subtracting an integer and changing sign preserve the reduced
denominator, hence `p` also divides the upper denominator.  The upper
interval `(B,B+h]` must contain a `p`-multiple (otherwise its denominator
would avoid `p`), and uniqueness follows from `h < p`.
-/

namespace Erdos288.Review

/-- In an interval of length `h < q`, there is at most one multiple of `q`. -/
theorem atMostOne_multiple_of_interval {B h q y z : Nat}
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

/-- D14 lower-interval uniqueness: under `2u < v`, `p ≤ v < 2p`, the unique
`p`-multiple in `(u,v]` is `p` (written as a `p^1`-multiple for D08.1). -/
theorem lower_existsUnique_p_multiple {u v p : Nat}
    (hp : p.Prime) (h2u : 2 * u < v) (hpv : p ≤ v) (hv2p : v < 2 * p) :
    ∃! z, z ∈ Finset.Ioc u v ∧ p ^ 1 ∣ z := by
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_Ioc.mpr ⟨by omega, hpv⟩
  · simp
  · intro z hz
    have hzI : z ∈ Finset.Ioc u v := hz.1
    have hpz1 : p ^ 1 ∣ z := hz.2
    have hpz : p ∣ z := by simpa using hpz1
    have hzu := (Finset.mem_Ioc.mp hzI).1
    have hzv := (Finset.mem_Ioc.mp hzI).2
    have hzpos : 0 < z := by omega
    obtain ⟨k, hk⟩ := hpz
    have hkne : k ≠ 0 := by
      intro hk0
      have hz0 : z = 0 := by rw [hk, hk0]; simp
      omega
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hkne
    have hzlt2p : z < 2 * p := lt_of_le_of_lt hzv hv2p
    have hpk : p * k < p * 2 := by
      calc
        p * k = z := hk.symm
        _ < 2 * p := hzlt2p
        _ = p * 2 := by ring
    have hklt : k < 2 := (Nat.mul_lt_mul_left hp.pos).mp hpk
    have hk1 : k = 1 := by omega
    rw [hk, hk1, mul_one]

/-- D14 lower denominator: `p` divides the reduced denominator of
`intervalSum u v`. -/
theorem p_dvd_lower_interval_den {u v p : Nat}
    (hp : p.Prime) (h2u : 2 * u < v) (hpv : p ≤ v) (hv2p : v < 2 * p) :
    p ∣ (intervalSum u v).den := by
  have huniq := lower_existsUnique_p_multiple hp h2u hpv hv2p
  have hvu : u + (v - u) = v := by omega
  have huniq' : ∃! z, z ∈ Finset.Ioc u (u + (v - u)) ∧ p ^ 1 ∣ z := by
    simpa [hvu] using huniq
  have h := primePow_dvd_intervalSum_den_of_unique (B := u) (h := v - u)
    (p := p) (a := 1) hp (by norm_num) huniq'
  simpa [hvu] using h

/-- D14 upper denominator transfer: under the signed identity, `p` divides the
upper short-interval reduced denominator. -/
theorem p_dvd_upper_den_of_sign {u v B h p : Nat} {r : ℤ}
    (huv : u < v) (h2u : 2 * u < v)
    (hp : p.Prime) (hpv : p ≤ v) (hv2p : v < 2 * p)
    (hsign : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          intervalSum B (B + h)) ∨
       (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          -intervalSum B (B + h))) :
    p ∣ (intervalSum B (B + h)).den := by
  have hlowp : p ∣ (intervalSum u v).den :=
    p_dvd_lower_interval_den hp h2u hpv hv2p
  have hpre := prefix_diff_eq_intervalSum (le_of_lt huv)
  have hPden : (intervalSum 0 v - intervalSum 0 u - (r : ℚ)).den =
      (intervalSum u v).den := by
    rw [Rat.sub_intCast_den, hpre]
  have hUden : (intervalSum B (B + h)).den = (intervalSum u v).den := by
    rcases hsign with hpos | hneg
    · have hEq : (intervalSum B (B + h)).den =
          (intervalSum 0 v - intervalSum 0 u - (r : ℚ)).den := by
        rw [← hpos]
      calc
        (intervalSum B (B + h)).den =
            (intervalSum 0 v - intervalSum 0 u - (r : ℚ)).den := hEq
        _ = (intervalSum u v).den := hPden
    · have hEq : (intervalSum B (B + h)).den =
          (intervalSum 0 v - intervalSum 0 u - (r : ℚ)).den := by
        rw [hneg]
        exact (Rat.den_neg_eq_den (intervalSum B (B + h))).symm
      calc
        (intervalSum B (B + h)).den =
            (intervalSum 0 v - intervalSum 0 u - (r : ℚ)).den := hEq
        _ = (intervalSum u v).den := hPden
  rw [hUden]
  exact hlowp

/-- D14 upper-interval existence and uniqueness of the `p`-multiple. -/
theorem upper_existsUnique_p_multiple_of_sign {u v B h Y p : Nat} {r : ℤ}
    (huv : u < v) (hh : 0 < h)
    (hY1 : 512 * v ≤ Y) (hY2 : Y ≤ B) (hB2Y : B + h < 2 * Y)
    (hp : p.Prime) (hpv : p ≤ v) (hv2p : v < 2 * p)
    (hsign : (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          intervalSum B (B + h)) ∨
       (intervalSum 0 v - intervalSum 0 u - (r : ℚ) =
          -intervalSum B (B + h))) :
    ∃! y, y ∈ Finset.Ioc B (B + h) ∧ p ∣ y := by
  have hD13 := two_point_compression_left (r := r) huv hh hY1 hY2 hB2Y hsign
  have h2u : 2 * u < v := hD13.2.1
  have h4h : 4 * h < v := hD13.2.2.1
  have hUpden : p ∣ (intervalSum B (B + h)).den :=
    p_dvd_upper_den_of_sign huv h2u hp hpv hv2p hsign
  have hp_lt_h : h < p := by omega
  have hex : ∃ y, y ∈ Finset.Ioc B (B + h) ∧ p ∣ y := by
    by_contra hnot
    have hnone : ∀ n ∈ Finset.Ioc B (B + h), ¬ p ∣ n := by
      intro n hn hpn
      exact hnot ⟨n, hn, hpn⟩
    have hnotden : ¬ p ∣ (intervalSum B (B + h)).den := by
      have hsum := not_dvd_den_sum hp (by norm_num : 1 ≤ 1)
        (Finset.Ioc B (B + h))
        (fun n hn hpn => hnone n hn (by simpa using hpn))
      simpa [intervalSum] using hsum
    exact hnotden hUpden
  obtain ⟨y, hyI, hpy⟩ := hex
  refine ⟨y, ⟨hyI, hpy⟩, ?_⟩
  intro z hz
  by_contra hzy
  exact atMostOne_multiple_of_interval hp_lt_h hyI hz.1 hpy hz.2 hzy

end Erdos288.Review
