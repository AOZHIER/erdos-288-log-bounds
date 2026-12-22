import Erdos288.Blocks

namespace Erdos288.SingletonForm
open Finset

theorem blocks_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n p : ℕ) :
    ∑ i ∈ range (n*p), f i = ∑ h ∈ range n, ∑ y ∈ range p, f (h*p+y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private theorem window {n p : ℕ} (hp : 0 < p) :
    n/p*p ≤ n ∧ n < (n/p+1)*p := by
  rw [add_mul,one_mul]
  have := Nat.mod_lt n hp
  have ht := Nat.div_add_mod n p
  rw [mul_comm p] at ht
  omega

theorem block_Q {b p s : ℕ} (hp : 0 < p) (H : BlockLaw b p s) :
    (p:ℤ)^s ∣ paperQ b := by
  let n := 3*(b/7)
  let f := residueCoeff b
  let m := n/p
  have hw : m*p ≤ n ∧ n < (m+1)*p := window hp
  have main : (p:ℤ)^s ∣ ∑ i ∈ range ((m+1)*p), f i := by
    rw [blocks_sum]
    exact dvd_sum (fun h _ => (H h).2.1)
  rw [← sum_range_add_sum_Ico f (show n+1 ≤ (m+1)*p by omega)] at main
  refine (dvd_add_left ?_).mp main
  apply dvd_sum
  intro i hi
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  rw [add_mul,one_mul] at hr
  have hn : m*p+n%p = n := by rw [mul_comm]; exact Nat.div_add_mod n p
  have ht := (H m).2.2 (i-m*p) (by omega) (show n%p < i-m*p by omega)
  rwa [Nat.add_sub_of_le (by omega : m*p ≤ i)] at ht


theorem padded_P {b m : ℕ} (hb : 7 ≤ b) (hm : b < m) :
    paperP b = (paperQ b : ℚ) * harmonicRat b +
      ∑ i ∈ range m, (residueCoeff b i : ℚ) * harmonicRat i := by
  have he := finite_form_identity hb
  have hs : ∑ i ∈ range (b+1), (residueCoeff b i : ℚ) * harmonicRat i =
      ∑ i ∈ range m, (residueCoeff b i : ℚ) * harmonicRat i := by
    apply sum_subset (range_mono hm)
    intro i _ hi
    rw [mem_range] at hi
    simp [residueCoeff,Nat.choose_eq_zero_of_lt (by omega : b < i)]
  rw [← hs]; linarith

/-- A rational equal to p^s times a rational with denominator prime to p. -/
def Val (p s : ℕ) (x : ℚ) : Prop := ∃ t : ℚ, ¬p ∣ t.den ∧ x = (p:ℚ)^s*t

namespace Val
variable {p s : ℕ} [hp : Fact p.Prime] {x y : ℚ}

theorem add (hx : Val p s x) (hy : Val p s y) : Val p s (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a+b,fun t => (hp.out.dvd_mul.mp (dvd_trans t (Rat.add_den_dvd a b))).elim ha hb,
    (mul_add _ _ _).symm⟩

theorem sub (hx : Val p s x) (hy : Val p s y) : Val p s (x-y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a-b,fun t => (hp.out.dvd_mul.mp (dvd_trans t (Rat.sub_den_dvd a b))).elim ha hb,
    (mul_sub _ _ _).symm⟩

omit hp in
theorem scale (hx : Val p s x) (n : ℤ) : Val p s (n*x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  refine ⟨n*a,?_,by ring⟩
  intro h
  have t := dvd_trans h (Rat.mul_den_dvd n a)
  rw [Rat.den_intCast,one_mul] at t
  exact ha t

theorem sum (I : Finset ℕ) {f : ℕ → ℚ} (h : ∀ i ∈ I, Val p s (f i)) :
    Val p s (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simpa using hp.out.not_dvd_one, by simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit hp in
theorem of_dvd {n : ℤ} (hn : (p:ℤ)^s ∣ n) (hx : ¬p ∣ x.den) : Val p s (n*x) := by
  obtain ⟨m,rfl⟩ := hn
  refine ⟨m*x,?_,by push_cast; ring⟩
  intro h
  have t := dvd_trans h (Rat.mul_den_dvd m x)
  rw [Rat.den_intCast,one_mul] at t
  exact hx t

theorem dvd {n : ℤ} (hn : Val p s n) : (p:ℤ)^s ∣ n := by
  obtain ⟨t,ht,eq⟩ := hn
  have e : n*(t.den:ℤ) = (p:ℤ)^s*t.num := by
    have q := congrArg (fun r : ℚ => r*t.den) eq
    rw [mul_assoc,Rat.mul_den_eq_num] at q
    exact_mod_cast q
  have d : (p:ℤ)^s ∣ n*(t.den:ℤ) := ⟨_,e⟩
  rw [← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at d
  rw [← Nat.cast_pow,Int.natCast_dvd]
  exact ((hp.out.coprime_iff_not_dvd.mpr ht).pow_left s).dvd_of_dvd_mul_right d

private theorem unit_den (i : ℕ) : ((1:ℚ) / (i:ℚ)).den ∣ i := by
  rw [show (1:ℚ) / (i:ℚ) = Rat.divInt 1 i by rw [Rat.divInt_eq_div]; rfl]
  exact Int.ofNat_dvd.mp (Rat.den_dvd 1 i)

theorem harmonic {n : ℕ} (hn : n < p) : ¬p ∣ (harmonicRat n).den := by
  have hr : Val p 0 (harmonicRat n) := by
    unfold harmonicRat
    apply sum
    intro i hi
    refine ⟨_,?_,by rw [pow_zero,one_mul]⟩
    rw [← Nat.cast_add_one]
    exact fun d => (Nat.le_of_dvd (by omega : 0 < i+1) (dvd_trans d (unit_den _))).not_gt
      (lt_of_le_of_lt (mem_range.mp hi) hn)
  obtain ⟨t,ht,eq⟩ := hr
  rw [eq,pow_zero,one_mul]; exact ht

theorem rest (n : ℕ) : ∃ r : ℚ, ¬p ∣ r.den ∧
    (p:ℚ)*harmonicRat n = harmonicRat (n/p)+(p:ℚ)*r := by
  refine ⟨_,?_,prime_mul_harmonicRat_split hp.out⟩
  have t : Val p 0 (∑ i ∈ (Icc 1 n).filter (fun i => ¬p ∣ i), (1:ℚ) / (i:ℚ)) := by
    apply sum
    intro i hi
    refine ⟨_,?_,by rw [pow_zero,one_mul]⟩
    exact fun d => (mem_filter.mp hi).2 (dvd_trans d (unit_den i))
  obtain ⟨r,hr,eq⟩ := t
  rw [eq,pow_zero,one_mul]
  exact hr

theorem scaled_harmonic {n : ℕ} (hn : n < p^2) :
    ¬p ∣ ((p:ℚ)*harmonicRat n).den := by
  obtain ⟨r,hr,eq⟩ := rest (p := p) n
  rw [eq]
  have low := harmonic (p := p) (n := n/p) ((Nat.div_lt_iff_lt_mul hp.out.pos).mpr
    (by rwa [sq] at hn))
  have h : ¬p ∣ ((p:ℚ)*r).den := by
    intro t
    have d := dvd_trans t (Rat.mul_den_dvd p r)
    rw [Rat.den_natCast,one_mul] at d
    exact hr d
  exact fun t => (hp.out.dvd_mul.mp (dvd_trans t (Rat.add_den_dvd _ _))).elim low h

end Val

variable {b p s : ℕ} [hp : Fact p.Prime]

private theorem scaled_block (H : BlockLaw b p s) {h : ℕ} (hh : h < p) :
    Val p s (∑ y ∈ range p, (residueCoeff b (h*p+y):ℚ) * ((p:ℚ)*harmonicRat (h*p+y))) := by
  let C (y : ℕ) := residueCoeff b (h*p+y)
  let F (y : ℕ) := (C y:ℚ)*((p:ℚ)*harmonicRat (h*p+y))
  have a := Val.of_dvd (H h).2.1 (Val.harmonic hh)
  rw [Int.cast_sum,sum_mul] at a
  let G (y : ℕ) := (C y:ℚ)*harmonicRat h
  have d : Val p s (∑ y ∈ range p, (F y - G y)) := by
    apply Val.sum
    intro y hy
    have l := mem_range.mp hy
    obtain ⟨r,hr,eq⟩ := Val.rest (p := p) (h*p+y)
    rw [add_comm (h*p) y,Nat.add_mul_div_right _ _ hp.out.pos,Nat.div_eq_of_lt l,zero_add,
        add_comm y (h*p)] at eq
    have hd : (p:ℤ)^s ∣ (p:ℤ)*C y :=
      dvd_trans (pow_dvd_pow _ (by omega : s ≤ (s-1)+1)) (by
        rw [pow_succ']; exact mul_dvd_mul_left _ ((H h).1 y l))
    convert Val.of_dvd hd hr using 1
    unfold F G
    rw [eq]
    push_cast
    ring
  rw [sum_sub_distrib] at d
  have t := d.add a
  change Val p s ((∑ y ∈ range p, F y) - (∑ y ∈ range p, G y) + (∑ y ∈ range p, G y)) at t
  rwa [sub_add_cancel] at t

theorem cleared_small (hb : 7 ≤ b) (hb2 : b < p^2) (hl : p ≤ 3*(b/7)) (H : BlockLaw b p s) :
    (p:ℤ)^s ∣ (cleared b).num := by
  have hv : Val p s ((p:ℚ)*paperP b) := by
    rw [padded_P hb (window (n := b) hp.out.pos).2,blocks_sum,mul_add,mul_left_comm]
    apply (Val.of_dvd (block_Q hp.out.pos H) (Val.scaled_harmonic hb2)).add
    rw [mul_sum]
    apply Val.sum
    intro h hh
    rw [mul_sum]
    simp_rw [mul_left_comm (p:ℚ) (↑(residueCoeff b _) : ℚ)]
    exact scaled_block H (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hh))
      ((Nat.div_lt_iff_lt_mul hp.out.pos).mpr (by rwa [sq] at hb2)))
  have hd : p ∣ Nat.lcmUpto (3*(b/7)) :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.out.pos,hl⟩)
  obtain ⟨n,hn⟩ := hd
  have hc : Val p s (cleared b) := by
    unfold cleared
    rw [hn,Nat.cast_mul,mul_comm (p:ℚ),mul_assoc,← Int.cast_natCast (R := ℚ) n]
    exact hv.scale n
  obtain ⟨m,hm⟩ := cleared_integral b
  rw [hm] at hc ⊢
  rw [Rat.num_intCast]
  exact hc.dvd

end Erdos288.SingletonForm
