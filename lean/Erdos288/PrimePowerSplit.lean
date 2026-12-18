import Erdos288.Basic
import Erdos288.ShortInterval

/- Erdős #288 · D05 elementary prime-power splitting tools (2026-12-15).

Elementary lemmas A–D:
A. `le_two_mul_div_two_add_div_three`: `2*(a/2) + a/3 ≥ a` for `a ≥ 2`.
B. `thirty_two_mul_sqrt_le`: `32 * sqrt n ≤ n` for `n ≥ 1024`.
C. `succ_pow_64_le_two_pow`: `(n+1)^64 ≤ 2^n` for `n ≥ 1024`.
D. `prime_pow_dvd_sqrt_sq_mul_cube`: for prime `p`, `a ≥ 2`, `p^a ≤ n`, and
   `n < (r+1)^3`, one has
   `p^a ∣ D (Nat.sqrt n)^2 * D r`.
-/

namespace Erdos288.Review

/-- A. For `a ≥ 2`, `a ≤ 2*(a/2) + a/3`. -/
theorem le_two_mul_div_two_add_div_three {a : Nat} (ha : 2 ≤ a) :
    a ≤ 2 * (a / 2) + a / 3 := by
  have hdm : a = 2 * (a / 2) + a % 2 := by
    have h := Nat.div_add_mod a 2
    omega
  have hmod : a % 2 ≤ 1 := by
    have h := Nat.mod_lt a (by norm_num : 0 < 2)
    omega
  have hrem : a % 2 ≤ a / 3 := by
    by_cases ha2 : a = 2
    · subst a
      norm_num
    · have ha3 : 3 ≤ a := by omega
      have hdiv : 1 ≤ a / 3 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
        omega
      omega
  calc
    a = 2 * (a / 2) + a % 2 := hdm
    _ ≤ 2 * (a / 2) + a / 3 := Nat.add_le_add_left hrem _

/-- B. For `n ≥ 1024`, `32 * Nat.sqrt n ≤ n`. -/
theorem thirty_two_mul_sqrt_le {n : Nat} (hn : 1024 ≤ n) :
    32 * Nat.sqrt n ≤ n := by
  have h32 : 32 ≤ Nat.sqrt n := by
    by_contra hnot
    have hlt : Nat.sqrt n < 32 := by omega
    have h1 : n < (Nat.sqrt n + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one, pow_two] using Nat.lt_succ_sqrt n
    have hle : Nat.sqrt n + 1 ≤ 32 := by omega
    have h2 : (Nat.sqrt n + 1) ^ 2 ≤ 32 ^ 2 := Nat.pow_le_pow_left hle 2
    have h1024 : (32 : Nat) ^ 2 = 1024 := by norm_num
    omega
  have hsq := Nat.sqrt_le n
  have hmul : 32 * Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n :=
    Nat.mul_le_mul_right (Nat.sqrt n) h32
  exact le_trans hmul hsq

private lemma nat_power_bound_aux (q r : Nat) (hq : 16 ≤ q) (hr : r < 64) :
    64 * q + r + 65 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base =>
      have hpow : (2 : Nat) ^ 16 = 65536 := by norm_num
      omega
  | succ q hq ih =>
      have h64 : 64 ≤ 2 ^ q := by
        have h16 : (2 : Nat) ^ 16 ≤ 2 ^ q :=
          Nat.pow_le_pow_right (by norm_num : 0 < 2) hq
        have hpow : (2 : Nat) ^ 16 = 65536 := by norm_num
        omega
      calc
        64 * (q + 1) + r + 65 = (64 * q + r + 65) + 64 := by ring
        _ ≤ 2 ^ q + 64 := by omega
        _ ≤ 2 ^ q + 2 ^ q := by omega
        _ = 2 ^ (q + 1) := by rw [pow_succ]; ring

/-- C. For `n ≥ 1024`, `(n+1)^64 ≤ 2^n`. -/
theorem succ_pow_64_le_two_pow {n : Nat} (hn : 1024 ≤ n) :
    (n + 1) ^ 64 ≤ 2 ^ n := by
  have hq : 16 ≤ n / 64 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 64)]
    omega
  have hr : n % 64 < 64 := Nat.mod_lt n (by norm_num)
  have hdm : n = 64 * (n / 64) + n % 64 := by
    have h := Nat.div_add_mod n 64
    omega
  have hbound : n + 65 ≤ 2 ^ (n / 64) := by
    have h := nat_power_bound_aux (n / 64) (n % 64) hq hr
    rw [← hdm] at h
    exact h
  have hn1 : n + 1 ≤ 2 ^ (n / 64) := le_trans (by omega) hbound
  have hpow := Nat.pow_le_pow_left hn1 64
  calc
    (n + 1) ^ 64 ≤ (2 ^ (n / 64)) ^ 64 := hpow
    _ = 2 ^ ((n / 64) * 64) := by
      exact (pow_mul 2 (n / 64) 64).symm
    _ ≤ 2 ^ n := by
      refine Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_
      have hdiv := Nat.div_mul_le_self n 64
      omega

private lemma prime_pow_dvd_D {p e n : Nat} (hp : Nat.Prime p) (hle : p ^ e ≤ n) :
    p ^ e ∣ D n := by
  unfold D Nat.lcmUpto
  have hmem : p ^ e ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_pow e p hp.pos, hle⟩
  exact Finset.dvd_lcm (s := Finset.Icc 1 n) (f := id) hmem

private lemma le_sqrt_of_sq_le {x n : Nat} (h : x ^ 2 ≤ n) : x ≤ Nat.sqrt n := by
  by_contra hnot
  have hlt : Nat.sqrt n < x := by omega
  have hle : Nat.sqrt n + 1 ≤ x := by omega
  have h1 : (Nat.sqrt n + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hle 2
  have h2 : n < (Nat.sqrt n + 1) ^ 2 := by
    simpa [Nat.succ_eq_add_one, pow_two] using Nat.lt_succ_sqrt n
  omega

/-- D. A prime power `p^a ≤ n` with `a ≥ 2` is supported by the square of
the square-root lcm and the cube-root lcm.  `r` is used as an integer cube
root parameter through the upper condition `n < (r+1)^3`. -/
theorem prime_pow_dvd_sqrt_sq_mul_cube {p a n r : Nat}
    (hp : Nat.Prime p) (ha : 2 ≤ a) (hq : p ^ a ≤ n)
    (hr : n < (r + 1) ^ 3) :
    p ^ a ∣ (D (Nat.sqrt n)) ^ 2 * D r := by
  have hdm : a = 2 * (a / 2) + a % 2 := by
    have h := Nat.div_add_mod a 2
    omega
  have hmod := Nat.mod_lt a (by norm_num : 0 < 2)
  by_cases hpar : a % 2 = 0
  · have haeven : a = 2 * (a / 2) := by omega
    have hpow : (p ^ (a / 2)) ^ 2 = p ^ a := by
      calc
        (p ^ (a / 2)) ^ 2 = p ^ ((a / 2) * 2) :=
          (pow_mul p (a / 2) 2).symm
        _ = p ^ (2 * (a / 2)) := by
          congr 1
          ring
        _ = p ^ a := by rw [← haeven]
    have hroot : p ^ (a / 2) ≤ Nat.sqrt n := by
      apply le_sqrt_of_sq_le
      rw [hpow]
      exact hq
    have hD : p ^ (a / 2) ∣ D (Nat.sqrt n) := prime_pow_dvd_D hp hroot
    have hsq : (p ^ (a / 2)) ^ 2 ∣ (D (Nat.sqrt n)) ^ 2 :=
      pow_dvd_pow_of_dvd hD 2
    rw [hpow] at hsq
    exact dvd_mul_of_dvd_left hsq (D r)
  · have haodd : a = 2 * (a / 2) + 1 := by omega
    have hsq_eq : (p ^ (a / 2)) ^ 2 = p ^ (2 * (a / 2)) := by
      calc
        (p ^ (a / 2)) ^ 2 = p ^ ((a / 2) * 2) :=
          (pow_mul p (a / 2) 2).symm
        _ = p ^ (2 * (a / 2)) := by
          congr 1
          ring
    have hroot : p ^ (a / 2) ≤ Nat.sqrt n := by
      apply le_sqrt_of_sq_le
      calc
        (p ^ (a / 2)) ^ 2 = p ^ (2 * (a / 2)) := hsq_eq
        _ ≤ p ^ a := by
          exact Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ n := hq
    have hD : p ^ (a / 2) ∣ D (Nat.sqrt n) := prime_pow_dvd_D hp hroot
    have hsqb : (p ^ (a / 2)) ^ 2 ∣ (D (Nat.sqrt n)) ^ 2 :=
      pow_dvd_pow_of_dvd hD 2
    have hsq : p ^ (2 * (a / 2)) ∣ (D (Nat.sqrt n)) ^ 2 := by
      simpa [hsq_eq] using hsqb
    have ha3 : 3 ≤ a := by omega
    have hp3pow : p ^ 3 ≤ p ^ a :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hp3n : p ^ 3 ≤ n := le_trans hp3pow hq
    have hp_lt : p < r + 1 := by
      have hlt : p ^ 3 < (r + 1) ^ 3 := lt_of_le_of_lt hp3n hr
      exact (Nat.pow_lt_pow_iff_left (by norm_num : (3 : Nat) ≠ 0)).mp hlt
    have hpr : p ≤ r := by omega
    have hpdr : p ∣ D r := by
      simpa using prime_pow_dvd_D (e := 1) hp (by simpa using hpr)
    have hprod : p ^ (2 * (a / 2)) * p
        ∣ (D (Nat.sqrt n)) ^ 2 * D r :=
      mul_dvd_mul hsq hpdr
    have hpa : p ^ a = p ^ (2 * (a / 2)) * p := by
      conv_lhs => rw [haodd]
      rw [pow_succ]
    rw [hpa]
    exact hprod

private lemma two_mul_pow_le_pow_of_lt {p ka kb : Nat}
    (hp : Nat.Prime p) (hlt : ka < kb) :
    2 * p ^ ka ≤ p ^ kb := by
  calc
    2 * p ^ ka = p ^ ka * 2 := by ring
    _ ≤ p ^ ka * p := Nat.mul_le_mul_left _ hp.two_le
    _ = p ^ (ka + 1) := by rw [pow_succ]
    _ ≤ p ^ kb := Nat.pow_le_pow_right hp.pos (by omega)

private lemma lt_two_mul_of_div_two_lt {n a : Nat} (h : n / 2 < a) :
    n < 2 * a := by
  have hdm := Nat.div_add_mod n 2
  have hmod := Nat.mod_lt n (by norm_num : 0 < 2)
  omega

private lemma coprime_primePow_of_band {n a b : Nat}
    (ha_low : n / 2 < a) (ha_high : a ≤ n)
    (hb_low : n / 2 < b) (hb_high : b ≤ n)
    (hap : IsPrimePow a) (hbp : IsPrimePow b) (hne : a ≠ b) :
    Nat.Coprime a b := by
  by_contra hnot
  obtain ⟨p, hp, hpa_dvd, hpb_dvd⟩ := (Nat.Prime.not_coprime_iff_dvd).mp hnot
  obtain ⟨pa, ka, hpa, _hka, haeq⟩ := (isPrimePow_nat_iff a).mp hap
  obtain ⟨pb, kb, hpb, _hkb, hbeq⟩ := (isPrimePow_nat_iff b).mp hbp
  have hpa_dvd' : p ∣ pa ^ ka := by simpa [haeq] using hpa_dvd
  have hpb_dvd' : p ∣ pb ^ kb := by simpa [hbeq] using hpb_dvd
  have hppa : p ∣ pa := hp.dvd_of_dvd_pow hpa_dvd'
  have hppb : p ∣ pb := hp.dvd_of_dvd_pow hpb_dvd'
  have hpa_p : p = pa := (Nat.prime_dvd_prime_iff_eq hp hpa).mp hppa
  have hpb_p : p = pb := (Nat.prime_dvd_prime_iff_eq hp hpb).mp hppb
  have hpa_p' : pa = p := hpa_p.symm
  have hpb_p' : pb = p := hpb_p.symm
  subst pa
  subst pb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpowlt : p ^ ka < p ^ kb := by
      calc
        p ^ ka = a := haeq
        _ < b := hlt
        _ = p ^ kb := hbeq.symm
    have hka_lt : ka < kb := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpowlt
    have h2ab : 2 * a ≤ b := by
      calc
        2 * a = 2 * p ^ ka := by rw [← haeq]
        _ ≤ p ^ kb := two_mul_pow_le_pow_of_lt hp hka_lt
        _ = b := hbeq
    have hb_lt : b < 2 * a :=
      lt_of_le_of_lt hb_high (lt_two_mul_of_div_two_lt ha_low)
    omega
  · have hpowlt : p ^ kb < p ^ ka := by
      calc
        p ^ kb = b := hbeq
        _ < a := hgt
        _ = p ^ ka := haeq.symm
    have hkb_lt : kb < ka := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpowlt
    have h2ba : 2 * b ≤ a := by
      calc
        2 * b = 2 * p ^ kb := by rw [← hbeq]
        _ ≤ p ^ ka := two_mul_pow_le_pow_of_lt hp hkb_lt
        _ = a := haeq
    have ha_lt : a < 2 * b :=
      lt_of_le_of_lt ha_high (lt_two_mul_of_div_two_lt hb_low)
    omega

/-- Product of primes in the prime band `(n/2, n]`. -/
def primeBandProduct (n : Nat) : Nat :=
  ∏ p ∈ (Finset.Ioc (n / 2) n).filter Nat.Prime, p

/-- E (exploratory): `pStar n` is supported by the prime band, the square of the
square-root lcm, and the cube-root lcm. -/
theorem pStar_dvd_primeBandProduct_mul {n r : Nat}
    (hr : n < (r + 1) ^ 3) :
    pStar n ∣ primeBandProduct n * (D (Nat.sqrt n)) ^ 2 * D r := by
  classical
  let S : Finset Nat := (Finset.Ioc (n / 2) n).filter IsPrimePow
  let B : Finset Nat := (Finset.Ioc (n / 2) n).filter Nat.Prime
  have hS : pStar n = S.prod id := by
    unfold pStar
    rfl
  have hB : primeBandProduct n = B.prod id := by
    rfl
  have hdvd : ∀ q ∈ S, q ∣ primeBandProduct n * (D (Nat.sqrt n)) ^ 2 * D r := by
    intro q hq
    have hq_filter : q ∈ (Finset.Ioc (n / 2) n).filter IsPrimePow := by
      simpa [S] using hq
    have hqband := (Finset.mem_filter.mp hq_filter).1
    have hqpp := (Finset.mem_filter.mp hq_filter).2
    have hq_low := (Finset.mem_Ioc.mp hqband).1
    have hq_high := (Finset.mem_Ioc.mp hqband).2
    obtain ⟨p, a, hp, _hapos, hqeq⟩ := (isPrimePow_nat_iff q).mp hqpp
    by_cases ha1 : a = 1
    · have hqprime : Nat.Prime q := by
        rw [← hqeq, ha1, pow_one]
        exact hp
      have hqB : q ∈ B := by
        simpa [B] using (Finset.mem_filter.mpr ⟨hqband, hqprime⟩)
      have hqBprod : q ∣ primeBandProduct n := by
        rw [hB]
        exact Finset.dvd_prod_of_mem (f := id) hqB
      have h1 : q ∣ primeBandProduct n * (D (Nat.sqrt n)) ^ 2 :=
        dvd_mul_of_dvd_left hqBprod _
      exact dvd_mul_of_dvd_left h1 _
    · have ha2 : 2 ≤ a := by omega
      have hq_dvd : q ∣ (D (Nat.sqrt n)) ^ 2 * D r := by
        have hdiv := prime_pow_dvd_sqrt_sq_mul_cube (p := p) (a := a) (n := n)
          (r := r) hp ha2 (by simpa [hqeq] using hq_high) hr
        simpa [hqeq] using hdiv
      have h2 : q ∣ primeBandProduct n * ((D (Nat.sqrt n)) ^ 2 * D r) :=
        dvd_mul_of_dvd_right hq_dvd _
      simpa [mul_assoc] using h2
  have hpair : (S : Set Nat).Pairwise (Nat.Coprime.onFun id) := by
    intro a ha b hb hne
    have ha' : a ∈ (Finset.Ioc (n / 2) n).filter IsPrimePow := by
      simpa [S] using ha
    have hb' : b ∈ (Finset.Ioc (n / 2) n).filter IsPrimePow := by
      simpa [S] using hb
    have ha_band := (Finset.mem_filter.mp ha').1
    have hb_band := (Finset.mem_filter.mp hb').1
    have ha_low := (Finset.mem_Ioc.mp ha_band).1
    have ha_high := (Finset.mem_Ioc.mp ha_band).2
    have hb_low := (Finset.mem_Ioc.mp hb_band).1
    have hb_high := (Finset.mem_Ioc.mp hb_band).2
    have ha_pp := (Finset.mem_filter.mp ha').2
    have hb_pp := (Finset.mem_filter.mp hb').2
    exact coprime_primePow_of_band ha_low ha_high hb_low hb_high ha_pp hb_pp hne
  have hlcmprod : S.lcm id = S.prod id := Finset.lcm_eq_prod (f := id) hpair
  have hlcm_dvd : S.lcm id ∣ primeBandProduct n * (D (Nat.sqrt n)) ^ 2 * D r :=
    Finset.lcm_dvd (f := id) hdvd
  rw [hS, ← hlcmprod]
  exact hlcm_dvd

end Erdos288.Review
