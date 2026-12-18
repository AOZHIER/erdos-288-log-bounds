import Erdos288.Basic

/- Erdős #288 · D01 short-interval divisibility (2026-12-14).

`short_interval_lcm_dvd` proves, for `0 ≤ m ≤ n`,
  lcm(n - m + 1, ..., n) ∣ lcm(1, ..., m) * choose n m.

The proof is prime-by-prime via `Nat.factorization_choose` (the carry
description of the valuation of a binomial coefficient) and the
`Nat.factorization_lcmUpto` / `Finset.factorization_lcm` tools already used in
`ElementaryGrowth.lean`.  Edge cases `m = 0` (empty interval), `m = n`, and
`n = 0` are handled explicitly. -/

namespace Erdos288.Review

/-- `D m = lcm(1, ..., m)`, with `D 0 = 1`. -/
def D (m : Nat) : Nat := Nat.lcmUpto m

/-- Least common multiple of the integer interval `{n - m + 1, ..., n}`. -/
def shortIntervalLcm (n m : Nat) : Nat :=
  (Finset.Icc (n - m + 1) n).lcm id

/-- If `q` divides `n - i` and `i < m ≤ n` with `q > m - i`, then
`(n - m) % q = q - (m - i)`. -/
lemma mod_sub_eq_of_dvd_sub {q n m i : Nat}
    (hq : 0 < q) (hi : i < m) (hmn : m ≤ n) (hmi : m - i < q) (hd : q ∣ n - i) :
    (n - m) % q = q - (m - i) := by
  have hin : i ≤ n := by omega
  have hnm_eq : n - m = (n - i) - (m - i) := by omega
  obtain ⟨c, hc⟩ := hd
  have hcpos : 0 < c := by
    by_contra hc0
    have hc0' : c = 0 := by omega
    rw [hc0'] at hc
    simp at hc
    omega
  have hc_eq : c = (c - 1) + 1 := by omega
  have hsplit : n - m = q * (c - 1) + (q - (m - i)) := by
    rw [hnm_eq, hc]
    have hq_mul : q * c = q * (c - 1) + q := by
      calc q * c = q * ((c - 1) + 1) := by rw [← hc_eq]
        _ = q * (c - 1) + q := by ring
    rw [hq_mul]
    have hmile : m - i ≤ q := le_of_lt hmi
    omega
  rw [hsplit, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- For every `x` in `{n - m + 1, ..., n}` and every prime `p`,
`v_p(x) ≤ floor(log_p m) + v_p(choose n m)`. -/
lemma factorization_le_choose_of_mem {n m x p : Nat}
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hx : x ∈ Finset.Icc (n - m + 1) n) (hp : p.Prime) :
    x.factorization p ≤ Nat.log p m + (Nat.choose n m).factorization p := by
  have hx_bounds := Finset.mem_Icc.mp hx
  have hx1 : 1 ≤ x := by omega
  have hxle : x ≤ n := hx_bounds.2
  have hxne : x ≠ 0 := by omega
  set b := Nat.log p m with hb
  set B := Nat.log p n + 1 with hB
  set L := x.factorization p with hL
  set F := (Finset.Ico 1 B).filter
      (fun j => p ^ j ≤ m % p ^ j + (n - m) % p ^ j) with hF
  have hch : (Nat.choose n m).factorization p = F.card := by
    have h := Nat.factorization_choose (p := p) (n := n) (k := m) (b := B)
      hp hmn (by rw [hB]; exact Nat.lt_succ_self _)
    simpa [F] using h
  by_cases hLb : L ≤ b
  · rw [hch]
    omega
  · have hbL : b < L := by omega
    have hLlog : L ≤ Nat.log p n := by
      have hpowdvd : p ^ L ∣ x :=
        (hp.pow_dvd_iff_le_factorization hxne).mpr le_rfl
      have hpowle : p ^ L ≤ x := Nat.le_of_dvd (by omega) hpowdvd
      exact Nat.le_log_of_pow_le hp.one_lt (le_trans hpowle hxle)
    have hsub : Finset.Ico (b + 1) (L + 1) ⊆ F := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      obtain ⟨hjb, hjL⟩ := hj
      have hjB : j < B := by omega
      have hmj : m < p ^ j := by
        have hlt := Nat.lt_pow_succ_log_self hp.one_lt m
        rw [← hb] at hlt
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right hp.one_lt.le (by omega : b + 1 ≤ j))
      have hm_mod : m % p ^ j = m := Nat.mod_eq_of_lt hmj
      set i := n - x with hi
      have him : i < m := by
        have := hx_bounds.1
        omega
      have hxeq : x = n - i := by omega
      have hiq : i < p ^ j := lt_trans him hmj
      have hqdx : p ^ j ∣ x := by
        apply (hp.pow_dvd_iff_le_factorization hxne).mpr
        rw [← hL]
        omega
      have hqdn : p ^ j ∣ n - i := by
        rwa [← hxeq]
      have hqpos : 0 < p ^ j := pow_pos hp.pos j
      have hn_mod : n % p ^ j = i := by
        have hn_eq : n = x + i := by omega
        have hmodx : x % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hqdx
        rw [hn_eq, Nat.add_mod, hmodx, zero_add]
        rw [Nat.mod_eq_of_lt hiq]
        exact Nat.mod_eq_of_lt hiq
      have hnm_mod : (n - m) % p ^ j = p ^ j - (m - i) :=
        mod_sub_eq_of_dvd_sub hqpos him hmn (by omega) hqdn
      have hcarry : p ^ j ≤ m % p ^ j + (n - m) % p ^ j := by
        rw [hm_mod, hnm_mod]
        have hmile : m - i ≤ p ^ j := le_trans (Nat.sub_le m i) (le_of_lt hmj)
        omega
      rw [hF, Finset.mem_filter]
      constructor
      · rw [Finset.mem_Ico]
        omega
      · exact hcarry
    have hcard := Finset.card_le_card hsub
    have hcardIco : (Finset.Ico (b + 1) (L + 1)).card = L - b := by
      rw [Nat.card_Ico]
      omega
    rw [hcardIco] at hcard
    rw [hch]
    omega

/-- Prime-by-prime factorization of the interval lcm. -/
lemma factorization_shortIntervalLcm {n m p : Nat}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (shortIntervalLcm n m).factorization p =
      (Finset.Icc (n - m + 1) n).sup (fun x => x.factorization p) := by
  unfold shortIntervalLcm
  have hf : ∀ x ∈ Finset.Icc (n - m + 1) n, (id x : Nat) ≠ 0 := by
    intro x hx
    have hx1 : 1 ≤ x := by
      have := (Finset.mem_Icc.mp hx).1
      omega
    change x ≠ 0
    omega
  rw [Finset.factorization_lcm (f := id) hf p]
  rfl

/-- D01 main lemma: the lcm of `n - m + 1, ..., n` divides
`lcm(1, ..., m) * choose n m` for `0 ≤ m ≤ n`. -/
theorem short_interval_lcm_dvd (n m : Nat) (hm : m ≤ n) :
    shortIntervalLcm n m ∣ D m * Nat.choose n m := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hempty : Finset.Icc (n - 0 + 1) n = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [shortIntervalLcm, hempty]
    simp [D, Nat.lcmUpto]
  · have hLne : shortIntervalLcm n m ≠ 0 := by
      unfold shortIntervalLcm
      rw [Finset.lcm_ne_zero_iff]
      intro x hx
      have hx1 : 1 ≤ x := by
        have := (Finset.mem_Icc.mp hx).1
        omega
      change x ≠ 0
      omega
    have hDne : D m ≠ 0 := by
      unfold D
      exact Nat.lcmUpto_ne_zero m
    have hCne : Nat.choose n m ≠ 0 := Nat.choose_ne_zero hm
    rw [← Nat.factorization_prime_le_iff_dvd hLne (mul_ne_zero hDne hCne)]
    intro p hp
    have hmul : (D m * Nat.choose n m).factorization p =
        (D m).factorization p + (Nat.choose n m).factorization p := by
      rw [Nat.factorization_mul hDne hCne]
      rfl
    rw [hmul]
    have hDfac : (D m).factorization p = Nat.log p m := by
      unfold D
      exact Nat.factorization_lcmUpto m hp
    rw [hDfac, factorization_shortIntervalLcm hmpos hm]
    apply Finset.sup_le
    intro x hx
    exact factorization_le_choose_of_mem hmpos hm hx hp

end Erdos288.Review
