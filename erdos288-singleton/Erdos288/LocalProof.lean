import Erdos288.Clearing

namespace Erdos288.SingletonForm
open Filter Finset
variable {b p v y : ℕ} [hp : Fact p.Prime]

private theorem pair_coeff (hb : 7 ≤ b) (ha : 3*(b/7) < p)
    (hbv : b = p+v) (hv : v < p) (hy : y < p) :
    (p:ℤ) ∣ residueCoeff b y + residueCoeff b (p+y) := by
  have odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have base : b/p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have q : (b/7)/p = 0 := Nat.div_eq_of_lt (by omega)
  have e : b-6*(b/7)-1 < p := by omega
  have last : (lastDigit b (p+y) : ZMod p) = lastDigit b y := by
    unfold lastDigit
    apply low_digit e
    simp
  have first : (headDigit b (p+y) : ZMod p) = -(headDigit b y : ZMod p) := by
    have f := head_eq (b := b) (h := 1) hy
    have g := head_eq (b := b) (h := 0) hy
    simp only [one_mul,zero_mul,zero_add] at f g
    rw [f,g]
    simp [headScale,base,q,pow_add,odd.neg_one_pow]
  change (p:ℤ) ∣ headDigit b y * lastDigit b y + headDigit b (p+y) * lastDigit b (p+y)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,Int.cast_mul,last,first]
  ring

private theorem pair_val (hb : 7 ≤ b) (ha : 3*(b/7) < p)
    (hbv : b = p+v) (hv : v < p) (hy : y < p) :
    Val p 1 ((residueCoeff b y:ℚ)*(harmonicRat y-harmonicRat v) +
      (residueCoeff b (p+y):ℚ)*(harmonicRat (p+y)-harmonicRat b)) := by
  have reg : ¬p ∣ (harmonicRat y-harmonicRat v).den := fun d =>
    (hp.out.dvd_mul.mp (dvd_trans d (Rat.sub_den_dvd _ _))).elim (Val.harmonic hy) (Val.harmonic hv)
  have div := pair_coeff hb ha hbv hv hy
  by_cases le : y ≤ v
  · have diff : Val p 1 ((harmonicRat (p+y)-harmonicRat b)-(harmonicRat y-harmonicRat v)) := by
      rw [hbv]
      obtain ⟨r,hr,eq⟩ := section6_harmonic_shift_pDiv hp.out le hv
      exact ⟨r,hr,by rw [pow_one,eq]⟩
    have h := Val.of_dvd (s := 1) (by rwa [pow_one] : (p:ℤ)^1 ∣
      residueCoeff b y + residueCoeff b (p+y)) reg
    convert h.add (diff.scale (residueCoeff b (p+y))) using 1
    push_cast
    ring
  · have z : residueCoeff b (p+y) = 0 := by
      simp [residueCoeff,Nat.choose_eq_zero_of_lt (by omega : b < p+y)]
    rw [z,add_zero] at div
    rw [z,Int.cast_zero,zero_mul,add_zero]
    exact Val.of_dvd (by rwa [pow_one]) reg


private theorem tail_div (hb : 7 ≤ b) (ha : 3*(b/7) < p) (h1 : p ≤ b)
    (h2 : b < 2*p) (h3 : p ≤ b-2*(b/7)) :
    (p:ℤ)^2 ∣ (∑ y ∈ range p, residueCoeff b y) - paperQ b := by
  rw [← sum_range_add_sum_Ico (residueCoeff b) (show 3*(b/7)+1 ≤ p by omega),
    show paperQ b = ∑ i ∈ range (3*(b/7)+1), residueCoeff b i from rfl,add_sub_cancel_left]
  apply dvd_sum
  intro i hi
  obtain ⟨l,u⟩ := mem_Ico.mp hi
  by_cases t : i < b-3*(b/7)
  · rw [residueCoeff_middle_zero l (by omega)]; simp
  have v : b%p = b-p := by
    rw [Nat.mod_eq_sub_mod h1,Nat.mod_eq_of_lt (by omega)]
  have hd := head_double (b := b) (h := 0) u (by omega)
    (by rw [Nat.mod_eq_of_lt (by omega : b/7 < p)]; omega)
  rw [zero_mul,zero_add] at hd
  exact dvd_mul_of_dvd_left hd (lastDigit b i)

omit hp in
private theorem pair_total (hb : 7 ≤ b) (hbv : b = p+v) (hv : v < p) :
    let L := ∑ i ∈ range p, residueCoeff b i
    paperP b = (paperQ b - (L:ℚ)) * harmonicRat b + (L:ℚ)*harmonicRat v +
      ∑ y ∈ range p, ((residueCoeff b y:ℚ)*(harmonicRat y-harmonicRat v) +
        (residueCoeff b (p+y):ℚ)*(harmonicRat (p+y)-harmonicRat b)) := by
  have z : (∑ i ∈ range (p+p), (residueCoeff b i:ℚ)) = 0 := by
    rw [← sum_subset (s₁ := range (b+1)) (range_mono (by omega)) (by
      intro i _ hi
      rw [mem_range] at hi
      simp [residueCoeff,Nat.choose_eq_zero_of_lt (by omega : b < i)]),
      ← Int.cast_sum,residue_sum_zero hb,Int.cast_zero]
  rw [sum_range_add] at z
  dsimp only
  rw [padded_P hb (show b < p+p by omega),sum_range_add,Int.cast_sum,sum_add_distrib]
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
  linear_combination harmonicRat b * z

theorem cleared_large (hb : 7 ≤ b) (ha : 3*(b/7) < p) (h1 : p ≤ b)
    (h2 : b < 2*p) (h3 : p ≤ b-2*(b/7)) (H : BlockLaw b p 1) :
    (p:ℤ)^1 ∣ (cleared b).num := by
  let v := b-p
  have hv : v < p := by unfold v; omega
  have hbv : b = p+v := by unfold v; omega
  let L := ∑ i ∈ range p, residueCoeff b i
  have hvp : Val p 1 (paperP b) := by
    rw [pair_total hb hbv hv]
    refine Val.add (Val.add ?_ ?_) (Val.sum _ fun y hy => pair_val hb ha hbv hv (mem_range.mp hy))
    · have hdiv : (p:ℤ)^2 ∣ paperQ b - L :=
        by rw [← neg_sub,dvd_neg]; exact tail_div hb ha h1 h2 h3
      obtain ⟨m,hm⟩ := hdiv
      have he : (paperQ b:ℚ) - L = (p:ℚ)^2*m := by exact_mod_cast hm
      have hs := Val.scaled_harmonic (p := p) (n := b) (by nlinarith [hp.out.two_le])
      rw [he]
      convert Val.of_dvd (dvd_mul_right ((p:ℤ)^1) m) hs using 1
      push_cast
      ring
    · have hl := (H 0).2.1
      simp only [zero_mul,zero_add] at hl
      exact Val.of_dvd hl (Val.harmonic hv)
  have t := hvp.scale (Nat.lcmUpto (3*(b/7)))
  rw [Int.cast_natCast] at t
  change Val p 1 (cleared b) at t
  obtain ⟨m,hm⟩ := cleared_integral b
  rw [hm] at t ⊢
  rw [Rat.num_intCast]
  exact t.dvd

theorem local_divisibility {b : ℕ} (hb : 224000224 ≤ b) : LocalDivisibility b := by
  intro p hp hm
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,cut,rows,large⟩ := selected_rows hb hp hm
  have H := blocks_of_rows (by omega : 7 ≤ b) rows
  refine ⟨block_Q hp.pos H,?_⟩
  rcases le_or_gt p (3*(b/7)) with h|h
  · exact cleared_small (by omega) (by omega) h H
  obtain ⟨s,h1,h2,h3⟩ := large h
  rw [s] at H ⊢
  exact cleared_large (by omega) h h1 h2 h3 H

theorem local_eventually : ∀ᶠ b in atTop, LocalDivisibility b :=
  (eventually_ge_atTop 224000224).mono fun _ hb => local_divisibility hb

theorem singleton_finite_of_sizes (sizes : ∀ᶠ b in atTop, SizeBounds b) : Solutions.Finite :=
  singleton_finite_of_local_bounds local_eventually sizes

end Erdos288.SingletonForm
