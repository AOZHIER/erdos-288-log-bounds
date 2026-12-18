import Erdos288.Basic

/- Erdős 288, evening of 2026-12-14: the single prime-power denominator lemma.

If `q = p^e` is a prime power sitting in the upper half `(b/2, b]` of the
summation interval and `2a ≤ b`, then `q` survives in the least denominator
of `H a b`.  Reason: `q` is the only multiple of `q` in `[a,b]`, and all other
terms have denominators coprime to `q` in the relevant sense, so the sum
without `q` cannot contribute the full `p^e`.

Nothing here depends on `Sol`, on growth bounds, or on new axioms. -/

namespace Erdos288.Review

/-- A prime power dividing `lcm u v` divides one of `u`, `v`. -/
theorem prime_pow_dvd_lcm {p e u v : ℕ} (hp : Nat.Prime p) :
    p ^ e ∣ Nat.lcm u v → p ^ e ∣ u ∨ p ^ e ∣ v := by
  intro h
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · exact Or.inl (dvd_zero _)
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · exact Or.inr (dvd_zero _)
  have hfac : (Nat.lcm u v).factorization = u.factorization ⊔ v.factorization :=
    Nat.factorization_lcm hu.ne' hv.ne'
  have hle : e ≤ (Nat.lcm u v).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hu.ne' hv.ne')).mp h
  rw [hfac, Finsupp.sup_apply] at hle
  rcases le_max_iff.mp hle with h' | h'
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization hu.ne').mpr h')
  · exact Or.inr ((hp.pow_dvd_iff_le_factorization hv.ne').mpr h')

/-- The denominator of `(n : ℚ)⁻¹` is `n` for `n ≠ 0`. -/
theorem den_inv_natCast {n : ℕ} (hn : n ≠ 0) : ((n : ℚ)⁻¹).den = n := by
  have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcop : Nat.Coprime ((1 : ℤ)).natAbs ((n : ℤ)).natAbs := by simp
  have h := Rat.den_div_eq_of_coprime (a := (1 : ℤ)) (b := (n : ℤ)) hpos hcop
  have h2 : ((1 : ℤ) : ℚ) / ((n : ℤ) : ℚ) = (n : ℚ)⁻¹ := by
    push_cast
    rw [one_div]
  rw [← h2]
  exact_mod_cast h

/-- A sum of terms whose individual denominators avoid `p^e` also avoids `p^e`. -/
theorem not_dvd_den_sum {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) (s : Finset ℕ)
    (h : ∀ n ∈ s, ¬ (p ^ e ∣ n)) :
    ¬ (p ^ e ∣ (∑ n ∈ s, (n : ℚ)⁻¹).den) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hpe : 2 ≤ p ^ e := by
      have hp2 : 2 ≤ p := hp.two_le
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    simp only [Finset.sum_empty, Rat.den_zero]
    intro hdvd
    exact absurd hdvd (Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega))
  | insert n s hn ih =>
    rw [Finset.sum_insert hn]
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact h 0 (Finset.mem_insert_self 0 s) (dvd_zero _)
    intro hdvd
    have hdvd_lcm : p ^ e ∣ ((n : ℚ)⁻¹).den.lcm (∑ m ∈ s, (m : ℚ)⁻¹).den :=
      dvd_trans hdvd (Rat.add_den_dvd_lcm _ _)
    rcases prime_pow_dvd_lcm hp hdvd_lcm with h1 | h1
    · rw [den_inv_natCast hn0] at h1
      exact h n (Finset.mem_insert_self n s) h1
    · exact ih (fun m hm => h m (Finset.mem_insert_of_mem hm)) h1

/-- A prime power in the upper half of the interval survives in the denominator. -/
theorem primePow_dvd_H_den {a b q : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b)
    (hq1 : b / 2 < q) (hq2 : q ≤ b) (hq : IsPrimePow q) :
    q ∣ (H a b).den := by
  obtain ⟨p, e, hp, he, hpe⟩ := hq
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
  rw [← hpe] at hq1 hq2 ⊢
  have hb2q : b < 2 * p ^ e := by omega
  have haq : a ≤ p ^ e := by omega
  have hmem : p ^ e ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨haq, hq2⟩
  set S : ℚ := ∑ n ∈ (Finset.Icc a b).erase (p ^ e), (n : ℚ)⁻¹ with hSdef
  have hSnot : ¬ (p ^ e ∣ S.den) := by
    rw [hSdef]
    refine not_dvd_den_sum hp' he _ ?_
    intro n hn hdvd
    rw [Finset.mem_erase, Finset.mem_Icc] at hn
    obtain ⟨hne, hna, hnb⟩ := hn
    obtain ⟨m, hm⟩ := hdvd
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h
      · rw [h0, mul_zero] at hm
        omega
      · exact h
    have hmlt : m < 2 := by
      have h1 : p ^ e * m < p ^ e * 2 := by
        rw [← hm]
        omega
      exact (Nat.mul_lt_mul_left (Nat.pow_pos hp'.pos)).mp h1
    have hm1 : m = 1 := by omega
    exact hne (by rw [hm, hm1, mul_one])
  have hH : H a b = (p ^ e : ℚ)⁻¹ + S := by
    rw [H, hSdef, ← Finset.sum_erase_add (Finset.Icc a b) (fun n => (n : ℚ)⁻¹) hmem]
    push_cast
    ring
  have hone : (p ^ e : ℚ)⁻¹ = H a b - S := by
    rw [hH]
    ring
  have hdeninv : ((p ^ e : ℚ)⁻¹).den = p ^ e := by
    have h := den_inv_natCast (pow_ne_zero e hp'.ne_zero)
    rw [show (p ^ e : ℚ) = ((p ^ e : ℕ) : ℚ) by push_cast; ring]
    exact h
  have hdvd_lcm : p ^ e ∣ (H a b).den.lcm S.den := by
    have h := Rat.sub_den_dvd_lcm (H a b) S
    rw [← hone, hdeninv] at h
    exact h
  rcases prime_pow_dvd_lcm hp' hdvd_lcm with h1 | h1
  · exact h1
  · exact absurd h1 hSnot

/-- A product of pairwise coprime divisors of `n` divides `n`. -/
theorem prod_dvd_of_pairwise_coprime {s : Finset ℕ} {n : ℕ}
    (hcop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime x y)
    (hdiv : ∀ x ∈ s, x ∣ n) : (∏ x ∈ s, x) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hxdiv : x ∣ n := hdiv x (Finset.mem_insert_self x s)
    have hsdiv : (∏ y ∈ s, y) ∣ n :=
      ih (fun u hu v hv huv =>
          hcop u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) huv)
        (fun y hy => hdiv y (Finset.mem_insert_of_mem hy))
    have hc : Nat.Coprime x (∏ y ∈ s, y) := by
      apply Nat.Coprime.prod_right
      intro y hy
      exact hcop x (Finset.mem_insert_self x s) y (Finset.mem_insert_of_mem hy)
        (by rintro rfl; exact hx hy)
    exact hc.mul_dvd_of_dvd_of_dvd hxdiv hsdiv

/-- Two distinct prime powers in `(b/2, b]` are coprime. -/
theorem pairwise_coprime_primePow_Ioc {b : ℕ} :
    ∀ x ∈ (Finset.Ioc (b / 2) b).filter IsPrimePow,
      ∀ y ∈ (Finset.Ioc (b / 2) b).filter IsPrimePow, x ≠ y → Nat.Coprime x y := by
  intro x hx y hy hxy
  obtain ⟨hxI, hxP⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyI, hyP⟩ := Finset.mem_filter.mp hy
  obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ioc.mp hxI
  obtain ⟨hylo, hyhi⟩ := Finset.mem_Ioc.mp hyI
  obtain ⟨p, i, hp, hi, rfl⟩ := hxP
  obtain ⟨r, j, hr, hj, rfl⟩ := hyP
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
  have hr' : Nat.Prime r := Nat.prime_iff.mpr hr
  by_cases hpr : p = r
  · subst hpr
    exfalso
    have hne : i ≠ j := by
      intro hij
      apply hxy
      rw [hij]
    have hbij : b < 2 * p ^ i := by omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : p ^ j = p ^ i * p ^ (j - i) := by
        rw [← pow_add]
        congr 1
        omega
      have h2 : 2 ≤ p ^ (j - i) := by
        have hpos : 0 < j - i := by omega
        calc 2 ≤ p := hp'.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (j - i) := Nat.pow_le_pow_right hp'.pos hpos
      have hge : 2 * p ^ i ≤ p ^ j := by
        rw [hpow, mul_comm]
        exact Nat.mul_le_mul_left _ h2
      omega
    · have hpow : p ^ i = p ^ j * p ^ (i - j) := by
        rw [← pow_add]
        congr 1
        omega
      have h2 : 2 ≤ p ^ (i - j) := by
        have hpos : 0 < i - j := by omega
        calc 2 ≤ p := hp'.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (i - j) := Nat.pow_le_pow_right hp'.pos hpos
      have hge : 2 * p ^ j ≤ p ^ i := by
        rw [hpow, mul_comm]
        exact Nat.mul_le_mul_left _ h2
      omega
  · exact Nat.coprime_pow_primes i j hp' hr' hpr

/-- Every prime power in `(b/2, b]` survives in the denominator of `H a b`. -/
theorem pStar_dvd_H_den {a b : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b) :
    pStar b ∣ (H a b).den := by
  classical
  unfold pStar
  refine prod_dvd_of_pairwise_coprime ?_ ?_
  · intro x hx y hy hxy
    exact pairwise_coprime_primePow_Ioc x hx y hy hxy
  · intro x hx
    obtain ⟨hxI, hxP⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ioc.mp hxI
    exact primePow_dvd_H_den ha hab hxlo hxhi hxP

/-- Denominator of a sum divides the product of the two denominators. -/
theorem den_add_dvd_mul (x y : ℚ) : (x + y).den ∣ x.den * y.den := by
  refine dvd_trans (Rat.add_den_dvd_lcm x y) ?_
  rw [Nat.lcm_dvd_iff]
  exact ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩

/-- The denominator of `J c L` divides the product of the right block. -/
theorem den_sum_inv_dvd_prodTail {c : ℕ} (hc : 1 ≤ c) (L : ℕ) :
    (J c L).den ∣ prodTail c L := by
  induction L with
  | zero => simp [J, prodTail]
  | succ L ih =>
    rw [J, Finset.sum_range_succ, prodTail, Finset.prod_range_succ]
    have hterm : (((c : ℚ) + (L : ℚ))⁻¹).den = c + L := by
      have hne : c + L ≠ 0 := by omega
      have hcast : (c : ℚ) + (L : ℚ) = ((c + L : ℕ) : ℚ) := by push_cast; ring
      rw [hcast]
      exact den_inv_natCast hne
    refine dvd_trans (den_add_dvd_mul _ _) ?_
    rw [hterm]
    exact Nat.mul_dvd_mul ih (dvd_refl _)

/-- Any solution has `den H a b ∣ prodTail c L`; no half-interval hypothesis. -/
theorem H_den_dvd_prodTail {a b c L : ℕ} {k : ℤ} (s : Sol a b c L k) :
    (H a b).den ∣ prodTail c L := by
  have hc : 1 ≤ c := by
    have h1 := s.ha
    have h2 := s.hab
    have h3 := s.hbc
    omega
  have hH : H a b = (k : ℚ) - J c L := by
    have := s.eqn
    linarith
  have hden : (H a b).den = (J c L).den := by
    rw [hH, Rat.intCast_sub_den]
  rw [hden]
  exact den_sum_inv_dvd_prodTail hc L

end Erdos288.Review
