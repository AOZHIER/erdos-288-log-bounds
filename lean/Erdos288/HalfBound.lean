import Erdos288.Basic

/- Erdős 288 · B1 first piece: the half-interval bound (late evening, 2026-12-14).

If `Sol a b c L k` and `HalfThreshold b L`, then `2a ≤ b`.

Contradiction route (paper derivation in TASK_dsh.md, 第一批): if `2a > b`, put
`m = b/2`.  Then `a ≥ m+1`, `c ≥ b+1`, and

  `k = H a b + J c L ≤ H (m+1) b + H (b+1) (b+L) = H (m+1) (b+L)`.

The main branch `max 8 (4L) ≤ b` gives `m ≥ 4` and `2L ≤ m`.  For
`m+1 ≤ n ≤ 2m` the chord inequality `(n-m-1)(2m-n) ≥ 0` gives
`1/n ≤ (3m+1-n)/(2m(m+1))`, whose sum is `3/4 - 1/(2(m+1))`; the tail has at
most `L+1 ≤ m/2+1` terms, each at most `1/(2m+1)`.  Hence
`H (m+1) (b+L) < 1`, contradicting the integrality `k ≥ 1`.

The small branches `L=1, b ∈ {4..7}` and `L=2, b ∈ {6,7}` are checked by
`norm_num` on the exact fractions `47/60, 19/20, 319/420, 743/840` and
`743/840, 2509/2520`. -/

namespace Erdos288.Review

/-- Split an interval sum at `q`. -/
theorem H_Icc_split {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) (f : ℕ → ℚ) :
    ∑ n ∈ Finset.Icc p r, f n =
      ∑ n ∈ Finset.Icc p q, f n + ∑ n ∈ Finset.Icc (q + 1) r, f n := by
  have hdisj : Disjoint (Finset.Icc p q) (Finset.Icc (q + 1) r) :=
    Finset.disjoint_left.mpr (by
      intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2
      omega)
  rw [← Finset.sum_union hdisj]
  congr 1
  ext n
  simp only [Finset.mem_Icc, Finset.mem_union]
  omega

/-- `H a b` is positive on a nonempty interval. -/
theorem H_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : 0 < H a b := by
  unfold H
  refine Finset.sum_pos ?_ ?_
  · intro n hn
    have hn1 : 1 ≤ n := le_trans ha (Finset.mem_Icc.mp hn).1
    exact inv_pos.mpr (by exact_mod_cast hn1 : (0 : ℚ) < (n : ℚ))
  · exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩

/-- `J c L` is positive. -/
theorem J_pos {c L : ℕ} (hc : 1 ≤ c) (hL : 1 ≤ L) : 0 < J c L := by
  unfold J
  refine Finset.sum_pos ?_ ?_
  · intro j hj
    have hj' : j < L := Finset.mem_range.mp hj
    have : 0 < c := by omega
    exact inv_pos.mpr (by positivity)
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

private lemma H_mono_left {a b m : ℕ} (hm : m + 1 ≤ a) :
    H a b ≤ H (m + 1) b := by
  unfold H
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨le_trans hm h1, h2⟩
  · intro n hn1 _hn2
    have hn1' : m + 1 ≤ n := (Finset.mem_Icc.mp hn1).1
    have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    exact inv_nonneg.mpr hnpos.le

private lemma J_le_H_tail {b c L : ℕ} (hbc : b + 1 ≤ c) :
    J c L ≤ H (b + 1) (b + L) := by
  have hH : H (b + 1) (b + L) = ∑ j ∈ Finset.range L, (((b : ℚ) + 1 + (j : ℚ))⁻¹) := by
    unfold H
    have hIcc : Finset.Icc (b + 1) (b + L) = Finset.Ico (b + 1) (b + L + 1) :=
      (Finset.Ico_add_one_right_eq_Icc (b + 1) (b + L)).symm
    rw [hIcc]
    have h := (Finset.sum_Ico_add'
      (f := fun x : ℕ => ((x : ℚ)⁻¹)) (a := 0) (b := L) (c := b + 1)).symm
    rw [show (0 : ℕ) + (b + 1) = b + 1 by omega,
      show L + (b + 1) = b + L + 1 by omega] at h
    rw [h]
    rw [Finset.range_eq_Ico]
    refine Finset.sum_congr rfl ?_
    intro j _
    push_cast
    ring
  rw [hH]
  unfold J
  refine Finset.sum_le_sum ?_
  intro j hj
  have hj' : j < L := Finset.mem_range.mp hj
  have hbase : (b : ℚ) + 1 ≤ (c : ℚ) := by exact_mod_cast hbc
  have hpos : (0 : ℚ) < (b : ℚ) + 1 + (j : ℚ) := by positivity
  have hle : (b : ℚ) + 1 + (j : ℚ) ≤ (c : ℚ) + (j : ℚ) := by linarith
  exact inv_anti₀ hpos hle

private lemma inv_le_linear {m n : ℕ} (hm : 1 ≤ m) (h1 : m + 1 ≤ n) (h2 : n ≤ 2 * m) :
    ((n : ℚ))⁻¹ ≤ ((3 * m + 1 - n : ℕ) : ℚ) / (2 * (m : ℚ) * ((m : ℚ) + 1)) := by
  have hn : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hden : (0 : ℚ) < 2 * (m : ℚ) * ((m : ℚ) + 1) := by positivity
  rw [← one_div, div_le_div_iff₀ hn hden]
  have hle3 : n ≤ 3 * m + 1 := by omega
  have hle4 : m + 1 ≤ 2 * m := by omega
  have hkey : (n : ℚ) * ((3 * m + 1 - n : ℕ) : ℚ) - 2 * (m : ℚ) * ((m : ℚ) + 1) =
      ((n - (m + 1) : ℕ) : ℚ) * ((2 * m - n : ℕ) : ℚ) := by
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub hle3]
    push_cast
    ring
  have hnonneg : 0 ≤ ((n - (m + 1) : ℕ) : ℚ) * ((2 * m - n : ℕ) : ℚ) := by positivity
  linarith

private lemma sum_range_cast_id (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have h := Finset.sum_range_sub (fun i : ℕ => (i : ℚ) * ((i : ℚ) - 1) / 2) n
  have h2 : ∀ i : ℕ, ((i + 1 : ℕ) : ℚ) * (((i + 1 : ℕ) : ℚ) - 1) / 2
      - (i : ℚ) * ((i : ℚ) - 1) / 2 = (i : ℚ) := by
    intro i
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i _ => h2 i)] at h
  simpa using h

private lemma sum_linear (m : ℕ) :
    (∑ n ∈ Finset.Icc (m + 1) (2 * m), ((3 * m + 1 - n : ℕ) : ℚ)) =
      (m : ℚ) * (3 * (m : ℚ) + 1) / 2 := by
  have hc : ∀ n ∈ Finset.Icc (m + 1) (2 * m),
      ((3 * m + 1 - n : ℕ) : ℚ) = (3 * (m : ℚ) + 1) - (n : ℚ) := by
    intro n hn
    have hle : n ≤ 3 * m + 1 := by
      have := (Finset.mem_Icc.mp hn).2
      omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib]
  have hIcc : Finset.Icc (m + 1) (2 * m) = Finset.Ico (m + 1) (2 * m + 1) :=
    (Finset.Ico_add_one_right_eq_Icc (m + 1) (2 * m)).symm
  have hsumN : (∑ n ∈ Finset.Icc (m + 1) (2 * m), (n : ℚ)) =
      (3 * (m : ℚ) ^ 2 + (m : ℚ)) / 2 := by
    rw [hIcc, Finset.sum_Ico_eq_sub (fun n : ℕ => (n : ℚ)) (by omega)]
    rw [sum_range_cast_id (2 * m + 1), sum_range_cast_id (m + 1)]
    push_cast
    ring
  have hconst : (∑ _n ∈ Finset.Icc (m + 1) (2 * m), (3 * (m : ℚ) + 1)) =
      (m : ℚ) * (3 * (m : ℚ) + 1) := by
    rw [Finset.sum_const, Nat.card_Icc]
    have hcard : 2 * m + 1 - (m + 1) = m := by omega
    rw [hcard]
    simp
    ring
  rw [hsumN, hconst]
  ring

private lemma sum_half_le (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.Icc (m + 1) (2 * m), ((n : ℚ)⁻¹)) ≤
      (3 : ℚ) / 4 - 1 / (2 * ((m : ℚ) + 1)) := by
  calc (∑ n ∈ Finset.Icc (m + 1) (2 * m), ((n : ℚ)⁻¹))
      ≤ ∑ n ∈ Finset.Icc (m + 1) (2 * m),
          ((3 * m + 1 - n : ℕ) : ℚ) / (2 * (m : ℚ) * ((m : ℚ) + 1)) := by
        refine Finset.sum_le_sum ?_
        intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact inv_le_linear hm h1 h2
    _ = (∑ n ∈ Finset.Icc (m + 1) (2 * m), ((3 * m + 1 - n : ℕ) : ℚ)) /
          (2 * (m : ℚ) * ((m : ℚ) + 1)) := by
        rw [Finset.sum_div]
    _ = (3 : ℚ) / 4 - 1 / (2 * ((m : ℚ) + 1)) := by
        rw [sum_linear m]
        have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
        field_simp
        ring

private lemma tail_le (m b L : ℕ) (hb : b ≤ 2 * m + 1) :
    (∑ n ∈ Finset.Icc (2 * m + 1) (b + L), ((n : ℚ)⁻¹)) ≤
      ((L : ℚ) + 1) / (2 * (m : ℚ) + 1) := by
  have hcard : (Finset.Icc (2 * m + 1) (b + L)).card ≤ L + 1 := by
    rw [Nat.card_Icc]
    omega
  calc (∑ n ∈ Finset.Icc (2 * m + 1) (b + L), ((n : ℚ)⁻¹))
      ≤ ∑ _n ∈ Finset.Icc (2 * m + 1) (b + L), ((2 * (m : ℚ) + 1))⁻¹ := by
        refine Finset.sum_le_sum ?_
        intro n hn
        have hn' : 2 * m + 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hq : (2 * (m : ℚ) + 1) ≤ (n : ℚ) := by exact_mod_cast hn'
        have hpos : (0 : ℚ) < 2 * (m : ℚ) + 1 := by positivity
        exact inv_anti₀ hpos hq
    _ = ((Finset.Icc (2 * m + 1) (b + L)).card : ℚ) * ((2 * (m : ℚ) + 1))⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((L : ℚ) + 1) * ((2 * (m : ℚ) + 1))⁻¹ := by
        gcongr
        exact_mod_cast hcard
    _ = ((L : ℚ) + 1) / (2 * (m : ℚ) + 1) := by
        rw [div_eq_mul_inv]

private lemma sum_lt_one_main {b L : ℕ} (hb4 : 4 ≤ b) (hb4L : 4 * L ≤ b) :
    H (b / 2 + 1) (b + L) < 1 := by
  set m := b / 2 with hm
  have hm2le : 2 ≤ m := by omega
  have hmL : 2 * L ≤ m := by omega
  have hb_le : b ≤ 2 * m + 1 := by omega
  have hm2 : m + 1 ≤ 2 * m := by omega
  have hsplit : H (m + 1) (b + L) =
      (∑ n ∈ Finset.Icc (m + 1) (2 * m), ((n : ℚ)⁻¹)) +
      (∑ n ∈ Finset.Icc (2 * m + 1) (b + L), ((n : ℚ)⁻¹)) := by
    unfold H
    exact H_Icc_split hm2 (by omega) (fun n => ((n : ℚ)⁻¹))
  rw [hsplit]
  have h1 := sum_half_le m (by omega)
  have h2 := tail_le m b L hb_le
  have h3 : (3 : ℚ) / 4 - 1 / (2 * ((m : ℚ) + 1)) + ((L : ℚ) + 1) / (2 * (m : ℚ) + 1) < 1 := by
    have hmq2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2le
    have hLq : (L : ℚ) ≤ (m : ℚ) / 2 := by
      have h2L : (2 : ℚ) * (L : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmL
      linarith
    have hmono : ((L : ℚ) + 1) / (2 * (m : ℚ) + 1) ≤ ((m : ℚ) / 2 + 1) / (2 * (m : ℚ) + 1) := by
      have hden : (0 : ℚ) < 2 * (m : ℚ) + 1 := by positivity
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    have h5 : (3 : ℚ) / 4 - 1 / (2 * ((m : ℚ) + 1)) + ((m : ℚ) / 2 + 1) / (2 * (m : ℚ) + 1) =
        1 - ((m : ℚ) - 1) / (4 * ((m : ℚ) + 1) * (2 * (m : ℚ) + 1)) := by
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hm2' : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hpos : (0 : ℚ) < ((m : ℚ) - 1) / (4 * ((m : ℚ) + 1) * (2 * (m : ℚ) + 1)) := by
      refine div_pos (by linarith) ?_
      positivity
    have h6 : (3 : ℚ) / 4 - 1 / (2 * ((m : ℚ) + 1)) + ((m : ℚ) / 2 + 1) / (2 * (m : ℚ) + 1) < 1 := by
      rw [h5]
      linarith
    linarith
  linarith

/-- Sanity check of the small branches used below. -/
private lemma small_lt_one {b L : ℕ} (h : b < 8)
    (h2 : L = 2 ∧ 6 ≤ b ∨ L = 1 ∧ 4 ≤ b) :
    H (b / 2 + 1) (b + L) < 1 := by
  rcases h2 with ⟨hL, hb6⟩ | ⟨hL, hb4⟩
  · subst hL
    interval_cases b <;> norm_num [H, Finset.sum_Icc_succ_top]
  · subst hL
    interval_cases b <;> norm_num [H, Finset.sum_Icc_succ_top]

/-- B1 first piece: the half-interval bound. -/
theorem half_of_sol {a b c L : ℕ} {k : ℤ} (s : Sol a b c L k) (h : HalfThreshold b L) :
    2 * a ≤ b := by
  by_contra hcon
  push Not at hcon
  have ha : 1 ≤ a := s.ha
  have hab : a ≤ b := s.hab
  have hbc : b < c := s.hbc
  have hL : 1 ≤ L := s.hL
  have hc1 : 1 ≤ c := by omega
  have ha_ge : b / 2 + 1 ≤ a := by omega
  have hcb : b + 1 ≤ c := by omega
  have hle : H a b + J c L ≤ H (b / 2 + 1) (b + L) := by
    have hH1 : H a b ≤ H (b / 2 + 1) b := H_mono_left ha_ge
    have hJ1 : J c L ≤ H (b + 1) (b + L) := J_le_H_tail hcb
    have hsplit : H (b / 2 + 1) (b + L) =
        H (b / 2 + 1) b + H (b + 1) (b + L) := by
      unfold H
      exact H_Icc_split (by omega) (by omega) (fun n => ((n : ℚ)⁻¹))
    linarith
  have hkpos : (0 : ℚ) < (k : ℚ) := by
    rw [← s.eqn]
    have hHp : 0 < H a b := H_pos ha hab
    have hJp : 0 < J c L := J_pos hc1 hL
    linarith
  have hk1 : (1 : ℚ) ≤ (k : ℚ) := by
    have hkpos' : (0 : ℤ) < k := by exact_mod_cast hkpos
    have hk1' : (1 : ℤ) ≤ k := by omega
    exact_mod_cast hk1'
  have hlt : H (b / 2 + 1) (b + L) < 1 := by
    by_cases hmain : max 8 (4 * L) ≤ b
    · exact sum_lt_one_main
        (le_trans (le_trans (by norm_num : (4 : ℕ) ≤ 8) (le_max_left _ _)) hmain)
        (le_trans (le_max_right _ _) hmain)
    · have h8 : b < 8 := by
        by_contra hb
        push Not at hb
        apply hmain
        rcases h with h1 | ⟨hL2, _⟩ | ⟨hL1, _⟩
        · exact h1
        · rw [hL2]; omega
        · rw [hL1]; omega
      have hsmall : L = 2 ∧ 6 ≤ b ∨ L = 1 ∧ 4 ≤ b := by
        rcases h with h1 | h2 | h1
        · exact absurd h1 hmain
        · exact Or.inl h2
        · exact Or.inr h1
      exact small_lt_one h8 hsmall
  have hk_le : (k : ℚ) ≤ H (b / 2 + 1) (b + L) := by
    have := s.eqn
    linarith
  linarith

/-- G2 auxiliary shortcut: the rational chord bound works under the weaker
threshold `max 4 (4L) ≤ b`, reusing the existing lemmas of this module.
`HalfThreshold`, `forced_window` and the other public declarations are not
changed; this is an independent helper. -/
theorem half_of_sol_of_max4 {a b c L : ℕ} {k : ℤ} (s : Sol a b c L k)
    (h : max 4 (4 * L) ≤ b) : 2 * a ≤ b := by
  by_contra hcon
  push Not at hcon
  have ha : 1 ≤ a := s.ha
  have hab : a ≤ b := s.hab
  have hbc : b < c := s.hbc
  have hL : 1 ≤ L := s.hL
  have hc1 : 1 ≤ c := by omega
  have ha_ge : b / 2 + 1 ≤ a := by omega
  have hcb : b + 1 ≤ c := by omega
  have hle : H a b + J c L ≤ H (b / 2 + 1) (b + L) := by
    have hH1 : H a b ≤ H (b / 2 + 1) b := H_mono_left ha_ge
    have hJ1 : J c L ≤ H (b + 1) (b + L) := J_le_H_tail hcb
    have hsplit : H (b / 2 + 1) (b + L) =
        H (b / 2 + 1) b + H (b + 1) (b + L) := by
      unfold H
      exact H_Icc_split (by omega) (by omega) (fun n => ((n : ℚ)⁻¹))
    linarith
  have hkpos : (0 : ℚ) < (k : ℚ) := by
    rw [← s.eqn]
    have hHp : 0 < H a b := H_pos ha hab
    have hJp : 0 < J c L := J_pos hc1 hL
    linarith
  have hk1 : (1 : ℚ) ≤ (k : ℚ) := by
    have hkpos' : (0 : ℤ) < k := by exact_mod_cast hkpos
    have hk1' : (1 : ℤ) ≤ k := by omega
    exact_mod_cast hk1'
  have hlt : H (b / 2 + 1) (b + L) < 1 :=
    sum_lt_one_main (le_trans (le_max_left 4 (4 * L)) h)
      (le_trans (le_max_right 4 (4 * L)) h)
  have hk_le : (k : ℚ) ≤ H (b / 2 + 1) (b + L) := by
    have := s.eqn
    linarith
  linarith

end Erdos288.Review
