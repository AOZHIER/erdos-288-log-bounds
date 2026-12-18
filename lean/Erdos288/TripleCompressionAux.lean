import Erdos288.ShortInterval

/- Erdős #288 · D04 three-point compression auxiliary lemmas (2026-12-15).

Three natural-number tools requested for the D04 compression iteration:
* `choose_dvd_shortIntervalLcm`: `C(n,h) ∣ lcm(n-h+1, ..., n)` for `0 < h ≤ n`;
* `cube_le_of_32_cube_le`: `32 n^3 ≤ 705 m^2 ⇒ n^3 ≤ 27 m^2`;
* `six_pow_le_of_cube_le`: `n^3 ≤ 27 m^2` and `729 ≤ m` imply `n^6 ≤ m^5`.

The first lemma is the converse-direction companion of D01's
`short_interval_lcm_dvd`; it is proved prime-by-prime with the carry formula
for `Nat.factorization_choose`, matching the style of D01.  The other two are
elementary algebraic estimates. -/

namespace Erdos288.Review

/-- `Nat.choose n h` divides the lcm of `{n-h+1, ..., n}` when `0 < h ≤ n`. -/
theorem choose_dvd_shortIntervalLcm {n h : Nat} (hh : 0 < h) (hhn : h ≤ n) :
    Nat.choose n h ∣ shortIntervalLcm n h := by
  have hCne : Nat.choose n h ≠ 0 := Nat.choose_ne_zero hhn
  have hLne : shortIntervalLcm n h ≠ 0 := by
    unfold shortIntervalLcm
    rw [Finset.lcm_ne_zero_iff]
    intro x hx
    have hx1 : 1 ≤ x := by
      have := (Finset.mem_Icc.mp hx).1
      omega
    change x ≠ 0
    omega
  rw [← Nat.factorization_prime_le_iff_dvd hCne hLne]
  intro p hp
  set S : Finset Nat := Finset.Icc (n - h + 1) n with hS
  set E : Nat := S.sup (fun x => x.factorization p) with hE
  have hLfac : (shortIntervalLcm n h).factorization p = E := by
    have h := factorization_shortIntervalLcm (n := n) (m := h) (p := p) hh hhn
    rw [hE, hS]
    exact h
  rw [hLfac]
  set B : Nat := Nat.log p n + 1 with hB
  set F : Finset Nat := (Finset.Ico 1 B).filter
    (fun k => p ^ k ≤ h % p ^ k + (n - h) % p ^ k) with hF
  have hch : (Nat.choose n h).factorization p = F.card := by
    have h := Nat.factorization_choose (p := p) (n := n) (k := h) (b := B) hp hhn
      (by rw [hB]; exact Nat.lt_succ_self _)
    simpa [F] using h
  rw [hch]
  have hsub : F ⊆ Finset.Ico 1 (E + 1) := by
    intro k hk
    rw [hF, Finset.mem_filter, Finset.mem_Ico] at hk
    obtain ⟨hkIco, hkcarr⟩ := hk
    have hk1 : 1 ≤ k := hkIco.1
    set q : Nat := p ^ k with hq
    have hqpos : 0 < q := by
      rw [hq]
      exact pow_pos hp.pos k
    set a : Nat := h % q with ha
    set b : Nat := (n - h) % q with hb
    have halt : a < q := Nat.mod_lt _ hqpos
    have hblt : b < q := Nat.mod_lt _ hqpos
    have hqle : q ≤ a + b := by
      simpa [hq, ha, hb] using hkcarr
    have hsumlt : a + b < 2 * q := by omega
    have hnmod : n % q = (a + b) % q := by
      conv_lhs => rw [← Nat.add_sub_of_le hhn]
      rw [Nat.add_mod]
    have hr_eq : n % q = a + b - q := by
      rw [hnmod, Nat.mod_eq_sub_mod hqle]
      exact Nat.mod_eq_of_lt (by omega)
    have hr_lt_h : n % q < h := by
      rw [hr_eq]
      have hale : a ≤ h := Nat.mod_le h q
      omega
    set x : Nat := n - n % q with hx
    have hxS : x ∈ S := by
      rw [hS]
      have hrle : n % q ≤ n := Nat.mod_le n q
      have hxh : n - h + 1 ≤ x := by omega
      have hxn : x ≤ n := by omega
      exact Finset.mem_Icc.mpr ⟨hxh, hxn⟩
    have hxne : x ≠ 0 := by
      have hrle : n % q ≤ n := Nat.mod_le n q
      have hxh : n - h + 1 ≤ x := by omega
      have hpos : 0 < n - h + 1 := by omega
      omega
    have hqdx : q ∣ x := by
      have h := Nat.dvd_sub_mod (n := q) (k := n)
      simpa [x, hq] using h
    have hk_le_fac : k ≤ x.factorization p := by
      have hq_dvd : p ^ k ∣ x := by simpa [hq] using hqdx
      exact (hp.pow_dvd_iff_le_factorization hxne).mp hq_dvd
    have hxE : x.factorization p ≤ E := by
      rw [hE]
      exact Finset.le_sup (f := fun x => x.factorization p) hxS
    have hkE : k ≤ E := le_trans hk_le_fac hxE
    exact Finset.mem_Ico.mpr ⟨hk1, by omega⟩
  have hcard := Finset.card_le_card hsub
  have hcardIco : (Finset.Ico 1 (E + 1)).card = E := by
    rw [Nat.card_Ico]
    omega
  rw [hcardIco] at hcard
  exact hcard

/-- `32 n^3 ≤ 705 m^2` implies `n^3 ≤ 27 m^2`. -/
theorem cube_le_of_32_cube_le {n m : Nat} (h : 32 * n ^ 3 ≤ 705 * m ^ 2) :
    n ^ 3 ≤ 27 * m ^ 2 := by
  have h864 : (705 : Nat) * m ^ 2 ≤ 32 * (27 * m ^ 2) := by
    have hcoef : (705 : Nat) ≤ 32 * 27 := by norm_num
    have h := Nat.mul_le_mul_right (m ^ 2) hcoef
    calc
      (705 : Nat) * m ^ 2 ≤ (32 * 27) * m ^ 2 := h
      _ = 32 * (27 * m ^ 2) := by ring
  have h32 : 32 * n ^ 3 ≤ 32 * (27 * m ^ 2) := le_trans h h864
  exact Nat.le_of_mul_le_mul_left h32 (by norm_num : 0 < 32)

/-- `n^3 ≤ 27 m^2` and `m ≥ 729` imply `n^6 ≤ m^5`. -/
theorem six_pow_le_of_cube_le {n m : Nat}
    (h : n ^ 3 ≤ 27 * m ^ 2) (hm : 729 ≤ m) :
    n ^ 6 ≤ m ^ 5 := by
  calc
    n ^ 6 = (n ^ 3) ^ 2 := by
      rw [show 6 = 3 * 2 by norm_num, pow_mul]
    _ ≤ (27 * m ^ 2) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 729 * m ^ 4 := by ring
    _ ≤ m * m ^ 4 := Nat.mul_le_mul_right (m ^ 4) hm
    _ = m ^ 5 := by ring

/-- Natural-number form of the D04 compression normalization. -/
theorem cube_scaled_normalization_nat {n m : Nat} (h : n ^ 3 ≤ 64 * m ^ 2) :
    n ^ 3 * 64 ^ 2 ≤ (64 * m) ^ 2 * 64 := by
  have h1 : n ^ 3 * 64 ^ 2 ≤ (64 * m ^ 2) * 64 ^ 2 :=
    Nat.mul_le_mul_right (64 ^ 2) h
  calc
    n ^ 3 * 64 ^ 2 ≤ (64 * m ^ 2) * 64 ^ 2 := h1
    _ = (64 * m) ^ 2 * 64 := by ring

/-- Rational form of the D04 compression normalization, with explicit `ℚ`. -/
theorem cube_scaled_normalization_rat {n m : Nat} (h : n ^ 3 ≤ 64 * m ^ 2) :
    ((n : ℚ) / 64) ^ 3 ≤ ((m : ℚ) / 64) ^ 2 := by
  have hQ : (n : ℚ) ^ 3 ≤ 64 * (m : ℚ) ^ 2 := by
    exact_mod_cast h
  have h64 : (64 : ℚ) ≠ 0 := by norm_num
  field_simp [h64]
  exact hQ

/-- `1 + T/4 < T` for natural `T ≥ 2`. -/
theorem one_add_quarter_lt_nat {T : Nat} (hT : 2 ≤ T) :
    1 + T / 4 < T := by
  have hdm := Nat.div_add_mod T 4
  have hmod := Nat.mod_lt T (by norm_num : 0 < 4)
  omega

/-- `1 + T/4 < T` for rational `T ≥ 2`. -/
theorem one_add_quarter_lt_rat {T : ℚ} (hT : 2 ≤ T) :
    1 + T / 4 < T := by
  linarith

/-- Arithmetic obstruction form of the D04 compression step. -/
theorem lt_sq_of_cube_gt {p m n : Nat}
    (h : n ^ 3 > 64 * m ^ 2) (hnm : n < m) (hn2p : n < 2 * p) :
    m < p ^ 2 := by
  have hnpos : 0 < n := by
    by_contra hnot
    have hn0 : n = 0 := by omega
    subst n
    simp at h
  have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le n) hnm
  have h4m : 4 * m < n ^ 2 := by
    by_contra hnot
    have hle : n ^ 2 ≤ 4 * m := by omega
    have h1 : n ^ 4 ≤ 16 * m ^ 2 := by
      calc
        n ^ 4 = (n ^ 2) ^ 2 := by ring
        _ ≤ (4 * m) ^ 2 := Nat.pow_le_pow_left hle 2
        _ = 16 * m ^ 2 := by ring
    have h2 : 16 * m ^ 2 < 64 * n * m ^ 2 := by
      have hcoef : (16 : Nat) < 64 * n := by nlinarith
      exact Nat.mul_lt_mul_of_pos_right hcoef (pow_pos hmpos 2)
    have h3 : 64 * n * m ^ 2 < n ^ 4 := by
      calc
        64 * n * m ^ 2 = (64 * m ^ 2) * n := by ring
        _ < n ^ 3 * n := Nat.mul_lt_mul_of_pos_right h hnpos
        _ = n ^ 4 := by ring
    omega
  have hn2sq : n ^ 2 < (2 * p) ^ 2 :=
    Nat.pow_lt_pow_left hn2p (by norm_num : (2 : Nat) ≠ 0)
  have hn2sq' : n ^ 2 < 4 * p ^ 2 := by
    simpa [mul_pow] using hn2sq
  have h4m' : 4 * m < 4 * p ^ 2 := lt_trans h4m hn2sq'
  nlinarith

end Erdos288.Review
