import Erdos288.Basic

set_option exponentiation.threshold 700

/- Erdős 288 · B2 auxiliary lemmas (late evening, 2026-12-14).

We prove `elementary_growth`'s two clauses from:

* `two_pow_le_mul_middle : 2^n ≤ (n+1) * choose n (n/2)`;
* `lcmUpto_mul_middle_dvd : lcmUpto n ∣ lcmUpto ((n+1)/2) * choose n (n/2)`,
  which gives `lcmUpto n ≤ 4^n` by strong induction;
* `middle_choose_dvd_lcmUpto_mul_pStar : choose n (n/2) ∣ lcmUpto (n/3) * pStar n`,
  proved prime by prime with the carry description of `choose`'s valuation;
* the second clause follows from the first by a step-three induction with base
  points 2049, 2050, 2051 (the exponent `b - 2*(b/3)` grows by one each step).

The G1 document (L1–L15) was not attached; all lemmas below are derived from
the statements in `TASK_dsh.md` / the reference material and carry no G1
numbering. -/

namespace Erdos288.Review

/-- `pStar` is nonzero (and positive). -/
theorem pStar_ne_zero (b : ℕ) : pStar b ≠ 0 := by
  classical
  unfold pStar
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro q hq
  obtain ⟨p, e, hp, he, rfl⟩ := (Finset.mem_filter.mp hq).2
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
  exact pow_ne_zero e hp'.ne_zero

theorem pStar_pos (b : ℕ) : 0 < pStar b := Nat.pos_of_ne_zero (pStar_ne_zero b)

/-- The sum of a binomial row is at most `(n+1)` times its middle term. -/
theorem two_pow_le_mul_middle (n : ℕ) :
    2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
  rw [← Nat.sum_range_choose n]
  calc ∑ m ∈ Finset.range (n + 1), Nat.choose n m
      ≤ ∑ _m ∈ Finset.range (n + 1), Nat.choose n (n / 2) := by
        exact Finset.sum_le_sum (fun m _ => Nat.choose_le_middle m n)
    _ = (n + 1) * Nat.choose n (n / 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp

/-- `choose n (⌊n/2⌋) ≤ 4^(⌊n/2⌋)`. -/
theorem middle_choose_le_four_pow (n : ℕ) :
    Nat.choose n (n / 2) ≤ 4 ^ (n / 2) := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · have h1 : (2 * m) / 2 = m := by omega
    rw [h1, ← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.centralBinom_le_four_pow m
  · have h1 : (2 * m + 1) / 2 = m := by omega
    rw [h1]
    have hsum := Nat.sum_range_choose (2 * m + 1)
    have hmem : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    have hpair : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1)
        ≤ 2 ^ (2 * m + 1) := by
      rw [← hsum]
      calc Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1)
          = ∑ x ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) x := by
              rw [Finset.sum_pair (by omega : m ≠ m + 1)]
        _ ≤ ∑ x ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) x := by
              exact Finset.sum_le_sum_of_subset_of_nonneg hmem
                (fun x _ _ => Nat.zero_le _)
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      have h := Nat.choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)
      rw [show 2 * m + 1 - (m + 1) = m by omega] at h
      exact h.symm
    have h2C : 2 * Nat.choose (2 * m + 1) m ≤ 2 ^ (2 * m + 1) := by
      rw [← hsym]
      omega
    have h4 : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_succ, pow_mul]
      ring
    rw [h4] at h2C
    exact Nat.le_of_mul_le_mul_left h2C (by norm_num)

/-- No carry at level `q` when `2q ≤ n < 3q` (for the middle split of `n`). -/
theorem carry_zero {n q : ℕ} (hq : 0 < q) (h1 : 2 * q ≤ n) (h2 : n < 3 * q) :
    n / 2 % q + (n - n / 2) % q < q := by
  set r := n - 2 * q with hr
  have hrlt : r < q := by omega
  have hn : n = 2 * q + r := by omega
  have hk : n / 2 = q + r / 2 := by
    rw [hn]
    omega
  have hm : n - n / 2 = q + (r - r / 2) := by
    rw [hk, hn]
    omega
  rw [hm, hk]
  have h1' : r / 2 < q := by omega
  have h2' : r - r / 2 < q := by omega
  have e1 : (q + r / 2) % q = r / 2 := by
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt h1'
  have e2 : (q + (r - r / 2)) % q = r - r / 2 := by
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt h2'
  rw [e1, e2]
  omega

/-- `lcmUpto n` divides `lcmUpto (⌈n/2⌉) * choose n (⌊n/2⌋)`. -/
theorem lcmUpto_mul_middle_dvd (n : ℕ) :
    n.lcmUpto ∣ ((n + 1) / 2).lcmUpto * Nat.choose n (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : (0 : ℕ).lcmUpto = 1 := by simp [Nat.lcmUpto]
    rw [h]
    exact one_dvd _
  have hch : Nat.choose n (n / 2) ≠ 0 := Nat.choose_ne_zero (Nat.div_le_self n 2)
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n)
    (mul_ne_zero (Nat.lcmUpto_ne_zero ((n + 1) / 2)) hch)]
  intro p hp
  have hmul : (((n + 1) / 2).lcmUpto * Nat.choose n (n / 2)).factorization p
      = ((n + 1) / 2).lcmUpto.factorization p +
          (Nat.choose n (n / 2)).factorization p := by
    rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) hch]
    rfl
  rw [Nat.factorization_lcmUpto n hp, hmul, Nat.factorization_lcmUpto ((n + 1) / 2) hp]
  set L := Nat.log p n with hL
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · omega
  have hLle : L - 1 ≤ Nat.log p ((n + 1) / 2) := by
    have hp2 : 2 ≤ p := hp.two_le
    have hpow : p ^ L ≤ n := Nat.pow_log_le_self p (by omega)
    have h2 : 2 * p ^ (L - 1) ≤ p ^ L := by
      have hL1 : L = (L - 1) + 1 := by omega
      rw [hL1, pow_succ]
      calc 2 * p ^ (L - 1) = p ^ (L - 1) * 2 := by ring
        _ ≤ p ^ (L - 1) * p := Nat.mul_le_mul_left _ hp2
    have h3 : 2 * p ^ (L - 1) ≤ n := le_trans h2 hpow
    have h4 : p ^ (L - 1) ≤ (n + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      omega
    exact Nat.le_log_of_pow_le hp.one_lt h4
  by_cases hge : L ≤ Nat.log p ((n + 1) / 2)
  · omega
  · have hlogm : Nat.log p ((n + 1) / 2) = L - 1 := by omega
    have hm_lt : (n + 1) / 2 < p ^ L := by
      have hne : (n + 1) / 2 ≠ 0 := by omega
      exact (Nat.log_lt_iff_lt_pow hp.one_lt hne).mp (by omega :
        Nat.log p ((n + 1) / 2) < L)
    have hk_lt : n / 2 < p ^ L := by
      have : n / 2 ≤ (n + 1) / 2 := by omega
      omega
    have hcond : p ^ L ≤ n / 2 % p ^ L + (n - n / 2) % p ^ L := by
      rw [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt (by omega : n - n / 2 < p ^ L)]
      have hpow : p ^ L ≤ n := Nat.pow_log_le_self p (by omega)
      omega
    have hmem : L ∈ (Finset.Ico 1 (L + 1)).filter
        (fun i => p ^ i ≤ n / 2 % p ^ i + (n - n / 2) % p ^ i) := by
      refine Finset.mem_filter.mpr ⟨?_, hcond⟩
      simp only [Finset.mem_Ico]
      omega
    have hfac := Nat.factorization_choose (p := p) (n := n) (k := n / 2) (b := L + 1)
      hp (Nat.div_le_self n 2) (Nat.lt_succ_self L)
    rw [hfac]
    have hpos : 0 < ((Finset.Ico 1 (L + 1)).filter
        (fun i => p ^ i ≤ n / 2 % p ^ i + (n - n / 2) % p ^ i)).card :=
      Finset.card_pos.mpr ⟨L, hmem⟩
    omega

/-- `lcmUpto n ≤ 4^n` by strong induction. -/
theorem lcmUpto_le_four_pow (n : ℕ) : n.lcmUpto ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [Nat.lcmUpto]
      · decide
    have hb : 0 < Nat.choose n (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
    have hdvd := lcmUpto_mul_middle_dvd n
    have hle : n.lcmUpto ≤ ((n + 1) / 2).lcmUpto * Nat.choose n (n / 2) :=
      Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos _) hb) hdvd
    have hih : ((n + 1) / 2).lcmUpto ≤ 4 ^ ((n + 1) / 2) :=
      ih ((n + 1) / 2) (by omega)
    have hcb := middle_choose_le_four_pow n
    calc n.lcmUpto ≤ ((n + 1) / 2).lcmUpto * Nat.choose n (n / 2) := hle
      _ ≤ 4 ^ ((n + 1) / 2) * 4 ^ (n / 2) := Nat.mul_le_mul hih hcb
      _ = 4 ^ n := by
          rw [← pow_add]
          congr 1
          omega

/-- `choose n (⌊n/2⌋)` divides `lcmUpto (⌊n/3⌋) * pStar n`. -/
theorem middle_choose_dvd_lcmUpto_mul_pStar (n : ℕ) :
    Nat.choose n (n / 2) ∣ (n / 3).lcmUpto * pStar n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : Nat.choose 0 0 = 1 := by simp
    rw [h]
    exact one_dvd _
  have hch : Nat.choose n (n / 2) ≠ 0 := Nat.choose_ne_zero (Nat.div_le_self n 2)
  rw [← Nat.factorization_prime_le_iff_dvd hch
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (pStar_ne_zero n))]
  intro p hp
  have hmul : ((n / 3).lcmUpto * pStar n).factorization p
      = (n / 3).lcmUpto.factorization p + (pStar n).factorization p := by
    rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (pStar_ne_zero n)]
    rfl
  rw [hmul, Nat.factorization_lcmUpto (n / 3) hp]
  have haL : (Nat.choose n (n / 2)).factorization p ≤ Nat.log p n :=
    Nat.factorization_choose_le_log
  set L := Nat.log p n with hL
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · omega
  have hpL : p ^ L ≤ n := Nat.pow_log_le_self p (by omega)
  have hpLne : p ^ L ≠ 0 := pow_ne_zero L hp.ne_zero
  by_cases hbig : n / 2 < p ^ L
  · -- top power lies in `(n/2, n]`, so it divides `pStar n` and contributes `L`
    have hmem : p ^ L ∈ (Finset.Ioc (n / 2) n).filter IsPrimePow := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hbig, hpL⟩, ?_⟩
      exact ⟨p, L, Nat.prime_iff.mp hp, hLpos, rfl⟩
    have hdvd : p ^ L ∣ pStar n := by
      unfold pStar
      exact Finset.dvd_prod_of_mem _ hmem
    have hfacpL : (p ^ L).factorization p = L := by
      rw [hp.factorization_pow]
      simp
    have hle := Nat.factorization_le_factorization_of_dvd_right (a := p) hdvd hpLne (pStar_ne_zero n)
    rw [hfacpL] at hle
    omega
  · -- `p^L ≤ n/2`; split whether `p^L ≤ n/3`
    have hLle3 : p ^ L ≤ n / 2 := by omega
    by_cases h3 : p ^ L ≤ n / 3
    · have hlog : L ≤ Nat.log p (n / 3) := Nat.le_log_of_pow_le hp.one_lt h3
      omega
    · -- `n/3 < p^L ≤ n/2`: no carry at level `L`, so valuation ≤ `L - 1`
      have hnot : L ∉ (Finset.Ico 1 (L + 1)).filter
          (fun i => p ^ i ≤ n / 2 % p ^ i + (n - n / 2) % p ^ i) := by
        intro hmem
        have hcond := (Finset.mem_filter.mp hmem).2
        have hcz := carry_zero (n := n) (q := p ^ L) (pow_pos hp.pos L) (by omega) (by omega)
        omega
      have hsub : (Finset.Ico 1 (L + 1)).filter
          (fun i => p ^ i ≤ n / 2 % p ^ i + (n - n / 2) % p ^ i) ⊆
          Finset.Ico 1 (L + 1) := Finset.filter_subset _ _
      have hne : (Finset.Ico 1 (L + 1)).filter
          (fun i => p ^ i ≤ n / 2 % p ^ i + (n - n / 2) % p ^ i) ≠
          Finset.Ico 1 (L + 1) := by
        intro h
        have hmem : L ∈ Finset.Ico 1 (L + 1) := by
          simp only [Finset.mem_Ico]
          omega
        rw [← h] at hmem
        exact hnot hmem
      have hss : (Finset.Ico 1 (L + 1)).filter
          (fun i => p ^ i ≤ n / 2 % p ^ i + (n - n / 2) % p ^ i) ⊂
          Finset.Ico 1 (L + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      have hcardlt := Finset.card_lt_card hss
      have hcardIco : (Finset.Ico 1 (L + 1)).card = L := by
        rw [Nat.card_Ico]
        omega
      rw [hcardIco] at hcardlt
      have hfac := Nat.factorization_choose (p := p) (n := n) (k := n / 2) (b := L + 1)
        hp (Nat.div_le_self n 2) (Nat.lt_succ_self L)
      rw [hfac]
      have hlog : Nat.log p (n / 3) = L - 1 := by
        have hpL2 : 2 ≤ p ^ L := by
          have hL1 : 1 ≤ L := by omega
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ L := Nat.pow_le_pow_right hp.pos hL1
        have hne3 : n / 3 ≠ 0 := by omega
        have hlt : Nat.log p (n / 3) < L := by
          exact (Nat.log_lt_iff_lt_pow hp.one_lt hne3).mpr (by omega)
        have hge : L - 1 ≤ Nat.log p (n / 3) := by
          refine Nat.le_log_of_pow_le hp.one_lt ?_
          have hL1 : L = (L - 1) + 1 := by omega
          have hp2 : 2 ≤ p := hp.two_le
          have hpowL : p ^ L = p ^ (L - 1) * p := by
            nth_rewrite 1 [hL1]
            rw [pow_succ]
          have h2 : 2 * p ^ L ≤ n := by omega
          have h3' : 3 * p ^ (L - 1) ≤ 2 * p ^ L := by
            rw [hpowL]
            have h2p : (3 : ℕ) ≤ 2 * p := by nlinarith
            calc 3 * p ^ (L - 1) ≤ (2 * p) * p ^ (L - 1) := Nat.mul_le_mul_right _ h2p
              _ = 2 * (p ^ (L - 1) * p) := by ring
          have h4 : 3 * p ^ (L - 1) ≤ n := le_trans h3' h2
          exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mpr (by simpa [mul_comm] using h4)
        omega
      rw [hlog]
      omega

/-- First clause of `elementary_growth`. -/
theorem head_growth (b : ℕ) :
    2 ^ b ≤ (b + 1) * 4 ^ (b / 3) * pStar b := by
  have hC : Nat.choose b (b / 2) ≤ 4 ^ (b / 3) * pStar b := by
    have hdvd := middle_choose_dvd_lcmUpto_mul_pStar b
    have hle : Nat.choose b (b / 2) ≤ (b / 3).lcmUpto * pStar b :=
      Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos _) (pStar_pos b)) hdvd
    calc Nat.choose b (b / 2) ≤ (b / 3).lcmUpto * pStar b := hle
      _ ≤ 4 ^ (b / 3) * pStar b := Nat.mul_le_mul_right _ (lcmUpto_le_four_pow _)
  calc 2 ^ b ≤ (b + 1) * Nat.choose b (b / 2) := two_pow_le_mul_middle b
    _ ≤ (b + 1) * (4 ^ (b / 3) * pStar b) := Nat.mul_le_mul_left _ hC
    _ = (b + 1) * 4 ^ (b / 3) * pStar b := by ring

/-- Base computations for the step-three induction. -/
theorem exp_base_le (r : ℕ) (hr : r < 3) :
    (3 * 683 + r + 1) * 2 ^ 671 ≤ 2 ^ (683 + r) := by
  have hle : 3 * 683 + r + 1 ≤ 2 ^ (12 + r) := by interval_cases r <;> norm_num
  calc (3 * 683 + r + 1) * 2 ^ 671 ≤ 2 ^ (12 + r) * 2 ^ 671 := Nat.mul_le_mul_right _ hle
    _ = 2 ^ (12 + r + 671) := by rw [← pow_add]
    _ = 2 ^ (683 + r) := by congr 1; omega

/-- Step-three induction of the exponent `t + r` (with `b = 3t + r`). -/
theorem exp_growth_aux (r : ℕ) (hr : r < 3) : ∀ d : ℕ,
    (3 * (683 + d) + r + 1) * 2 ^ 671 ≤ 2 ^ ((683 + d) + r) := by
  intro d
  induction d with
  | zero => simpa using exp_base_le r hr
  | succ d ih =>
    have h2 : 3 * (683 + (d + 1)) + r + 1 ≤ 2 * (3 * (683 + d) + r + 1) := by omega
    calc (3 * (683 + (d + 1)) + r + 1) * 2 ^ 671
        ≤ (2 * (3 * (683 + d) + r + 1)) * 2 ^ 671 := Nat.mul_le_mul_right _ h2
      _ = 2 * ((3 * (683 + d) + r + 1) * 2 ^ 671) := by ring
      _ ≤ 2 * 2 ^ ((683 + d) + r) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ ((683 + d) + r + 1) := by rw [pow_succ]; ring
      _ = 2 ^ ((683 + (d + 1)) + r) := by congr 1; omega

theorem exp_growth (r : ℕ) (hr : r < 3) (t : ℕ) (ht : 683 ≤ t) :
    (3 * t + r + 1) * 2 ^ 671 ≤ 2 ^ (t + r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact exp_growth_aux r hr d

/-- Second clause of `elementary_growth`. -/
theorem pStar_ge (b : ℕ) (hb : 2049 ≤ b) : 2 ^ 671 ≤ pStar b := by
  set t := b / 3 with ht
  set r := b % 3 with hr
  have hbtr : b = 3 * t + r := by
    rw [ht, hr]
    have := Nat.div_add_mod b 3
    omega
  have hrlt : r < 3 := Nat.mod_lt _ (by norm_num)
  have ht683 : 683 ≤ t := by omega
  have hg := head_growth b
  have hkey := exp_growth r hrlt t ht683
  have hb1 : b + 1 = 3 * t + r + 1 := by omega
  have hpow : 2 ^ b = 2 ^ (t + r) * 4 ^ t := by
    rw [hbtr, show 3 * t + r = (t + r) + 2 * t by omega, pow_add]
    congr 1
    rw [show 4 ^ t = 2 ^ (2 * t) by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]
  have hcancel : 2 ^ (t + r) ≤ (b + 1) * pStar b := by
    rw [hpow] at hg
    have h4 : 0 < 4 ^ t := pow_pos (by norm_num) t
    have hg' : 2 ^ (t + r) * 4 ^ t ≤ (b + 1) * pStar b * 4 ^ t := by
      calc 2 ^ (t + r) * 4 ^ t ≤ (b + 1) * 4 ^ t * pStar b := hg
        _ = (b + 1) * pStar b * 4 ^ t := by ring
    exact Nat.le_of_mul_le_mul_right hg' h4
  have h1 : (b + 1) * 2 ^ 671 ≤ 2 ^ (t + r) := by
    rw [hb1]
    exact hkey
  have h3 : (b + 1) * 2 ^ 671 ≤ (b + 1) * pStar b := le_trans h1 hcancel
  exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos b)

end Erdos288.Review
