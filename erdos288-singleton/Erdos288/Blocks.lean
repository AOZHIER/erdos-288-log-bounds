import Erdos288.Selected
import Erdos288.Digits

namespace Erdos288.SingletonForm
open Finset

/-- Padded blocks, including the last partial block. The last clause permits
cutting at the left endpoint group without losing divisibility. -/
def BlockLaw (b p s : ℕ) : Prop :=
  ∀ h : ℕ,
    (∀ y < p, (p:ℤ)^(s-1) ∣ residueCoeff b (h*p+y)) ∧
    (p:ℤ)^s ∣ ∑ y ∈ range p, residueCoeff b (h*p+y) ∧
    ∀ y < p, (3*(b/7))%p < y → (p:ℤ)^s ∣ residueCoeff b (h*p+y)

variable {p : ℕ} [hp : Fact p.Prime]

private theorem shifted_sum {u e z n : ℕ} (hd : u+e < n) (hn : n < p) :
    ∑ y ∈ range p, (-1 : ZMod p)^y * (n.choose y : ZMod p) *
      ((u+y).choose u : ZMod p) * (zChoose ((z:ℤ)-y) e : ZMod p) = 0 := by
  have h := congrArg (Int.cast (R := ZMod p)) (shifted_zero n u e z hd)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast,Int.cast_zero] at h
  refine Eq.trans (sum_subset (s₁ := range (n+1)) (range_mono hn) ?_).symm h
  intro i _ hi
  simp [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hi; omega : n < i)]

private theorem normalize {z e y : ℕ} (M : ℤ) (j : ℕ)
    (hz : z < p) (he : e < p) (hy : y < p) (h : y ≤ z ∨ z < e) :
    (zChoose (M*p+((z:ℤ)-y)) (j*p+e) : ZMod p) =
      (zChoose (if z < e then M-1 else M) j : ZMod p) * (zChoose ((z:ℤ)-y) e : ZMod p) := by
  by_cases le : y ≤ z
  · rw [← Nat.cast_sub le,zChoose_lucas_modP M j _ e (by omega) he,
      zChoose_natCast,Int.cast_natCast]
    split_ifs with t
    · rw [Nat.choose_eq_zero_of_lt (by omega : z-y < e), Nat.cast_zero,mul_zero,mul_zero]
    · rfl
  · have ll : y ≤ p+z := by omega
    have eq : M*p+((z:ℤ)-y) = (M-1)*p+↑(p+z-y:ℕ) := by
      rw [Nat.cast_sub ll,Nat.cast_add]; ring
    have t : (zChoose ((z:ℤ)-y) e : ZMod p) = ((p+z-y).choose e : ZMod p) := by
      rw [low_digit (y := ↑(p+z-y:ℕ)) he (by
        rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Nat.cast_sub ll,
          Nat.cast_add,ZMod.natCast_self,zero_add]),zChoose_natCast,Int.cast_natCast]
    rw [eq,zChoose_lucas_modP _ _ _ _ (by omega) he, t,ite_eq_left (by omega)]

private theorem row_one {b : ℕ} (hb : 7 ≤ b)
    (hd : (b/7)%p + (b-6*(b/7)-1)%p < b%p)
    (hm : p-1 ≤ (3*(b/7))%p + (b-6*(b/7)-1)%p + (b/7)%p)
    (hz : (b-3*(b/7)-1)%p = ((3*(b/7))%p+(b-6*(b/7)-1)%p)%p) :
    BlockLaw b p 1 := by
  intro h
  let u := (b/7)%p
  let e := (b-6*(b/7)-1)%p
  let w := (3*(b/7))%p
  let z := (b-3*(b/7)-1)%p
  let v := b%p
  let j := (b-6*(b/7)-1)/p
  let M := highDigit b p h
  let K : ZMod p := (headScale b p h : ZMod p) * (zChoose (if z < e then M-1 else M) j : ZMod p)
  change p-1 ≤ w+e+u at hm
  change z = (w+e)%p at hz
  have hw : w < p := Nat.mod_lt _ hp.out.pos
  have he : e < p := Nat.mod_lt _ hp.out.pos
  have hu : u < p := Nat.mod_lt _ hp.out.pos
  have hz' : z < p := Nat.mod_lt _ hp.out.pos
  have val (y : ℕ) (hy : y < p) : (residueCoeff b (h*p+y) : ZMod p) =
      K*((-1:ZMod p)^y * (v.choose y : ZMod p) * ((u+y).choose u : ZMod p) *
        (zChoose ((z:ℤ)-y) e : ZMod p)) := by
    change ((headDigit b (h*p+y) * lastDigit b (h*p+y) : ℤ) : ZMod p) = _
    rw [Int.cast_mul,head_eq hy]
    by_cases t : p-1-u < y
    · have q := upper_zero hu hy t
      unfold u at *
      rw [q]; ring
    have alt : y ≤ z ∨ z < e := by
      by_cases hwe : w+e < p
      · rw [Nat.mod_eq_of_lt hwe] at hz; omega
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ w+e),Nat.mod_eq_of_lt (by omega)] at hz
        omega
    rw [last_eq hb, normalize M j hz' he hy alt]
    unfold K v u
    ring
  refine ⟨fun y _ => by simp,?_,?_⟩
  · rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum,
      sum_congr rfl (fun y hy => val y (mem_range.mp hy)), ← mul_sum,
      shifted_sum (z := z) hd (Nat.mod_lt _ hp.out.pos), mul_zero]
  · intro y hy ht
    change w < y at ht
    rw [pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd,val y hy]
    by_cases t : p-1-u < y
    · rw [upper_zero hu hy t]; ring
    have le : y ≤ w+e := by omega
    have eq : ((z:ℤ) : ZMod p) = ((↑(w+e:ℕ):ℤ) : ZMod p) := by
      rw [Int.cast_natCast,Int.cast_natCast,hz,ZMod.natCast_mod]
    rw [low_digit (y := ↑(w+e-y:ℕ)) he (by
      rw [Int.cast_sub,eq,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Nat.cast_sub le]),
      zChoose_eq_zero_of_nat_lt (by omega : w+e-y < e),Int.cast_zero,mul_zero,mul_zero]

private theorem trivial_row {b : ℕ} (hb : 7 ≤ b)
    (hze : (b-3*(b/7)-1)%p < (b-6*(b/7)-1)%p)
    (hlim : b%p ≤ (b-3*(b/7)-1)%p ∨ p-1-(b/7)%p ≤ (b-3*(b/7)-1)%p) :
    BlockLaw b p 1 := by
  intro h
  have div (y : ℕ) (hy : y < p) : (p:ℤ) ∣ residueCoeff b (h*p+y) := by
    change (p:ℤ) ∣ headDigit b (h*p+y)*lastDigit b (h*p+y)
    by_cases t : y ≤ (b-3*(b/7)-1)%p
    · exact dvd_mul_of_dvd_right (last_small hb t (by omega)) _
    exact dvd_mul_of_dvd_left (head_vanish hy (by omega)) _
  simp only [pow_one]
  exact ⟨fun _ _ => by simp,dvd_sum fun y hy => div y (mem_range.mp hy),fun y hy _ => div y hy⟩

private theorem double_eval {u v z e y : ℕ} (hu : u < p) (hep : e < p)
    (_hv : v < z) (he : z < e) (hl : z-v = e-1-z)
    (hy : y ≤ z) :
    let l := z-v
    ((-1 : ZMod p)^y * (v.choose y : ZMod p) * ((u+y).choose u : ZMod p)) *
      ((-1:ZMod p)^(e-1-(z-y)) * ((z-y).factorial : ZMod p) *
        ((e-1-(z-y)).factorial : ZMod p)) =
    ((-1:ZMod p)^l * (v.factorial:ZMod p) * (l.factorial:ZMod p)^2) *
      ((-1 : ZMod p)^y * ((p-1-u).choose y : ZMod p) *
        ((l+y).choose l : ZMod p) * (zChoose ((z:ℤ)-y) l : ZMod p)) := by
  dsimp only
  rw [← Nat.cast_sub hy,zChoose_natCast,Int.cast_natCast]
  by_cases ht : y ≤ p-1-u
  · rw [section5_upper_binom_modP hu ht]
    by_cases ty : y ≤ v
    · have f := congrArg (Nat.cast (R := ZMod p))
        (section5_binom_factorial_identity (ell := z-v) (z := z) (e := e) ty (by omega) (by omega))
      simp only [Nat.cast_mul,Nat.cast_pow] at f
      have s : (-1:ZMod p)^y * (-1)^y = 1 := by rw [← mul_pow]; simp
      rw [show e-1-(z-y) = e-1-z+y by omega,pow_add _ (e-1-z), ← hl]
      rw [← hl] at f
      linear_combination
        ((-1:ZMod p)^y * (-1)^(z-v) * ((p-1-u).choose y : ZMod p)) * f +
        ((-1:ZMod p)^y * (-1)^(z-v) * ((p-1-u).choose y : ZMod p) *
          (v.choose y : ZMod p) * ((z-y).factorial : ZMod p) * ((z-v+y).factorial : ZMod p)) * s
    · rw [Nat.choose_eq_zero_of_lt (by omega : v < y),Nat.choose_eq_zero_of_lt (by omega : z-y < z-v)]
      simp
  · rw [upper_zero hu (by omega) (by omega),Nat.choose_eq_zero_of_lt (by omega : p-1-u < y)]
    simp


private theorem row_two {b : ℕ} (hb : 7 ≤ b)
    (hv : b%p < (b-3*(b/7)-1)%p)
    (he : (b-3*(b/7)-1)%p < (b-6*(b/7)-1)%p)
    (hw : b%p < (3*(b/7))%p)
    (hn : p-1-(b/7)%p ≤ (b-3*(b/7)-1)%p)
    (hl : (b-3*(b/7)-1)%p-b%p = (b-6*(b/7)-1)%p-1-(b-3*(b/7)-1)%p)
    (hd : 2*((b-3*(b/7)-1)%p-b%p) < p-1-(b/7)%p) :
    BlockLaw b p 2 := by
  intro h
  let u := (b/7)%p
  let e := (b-6*(b/7)-1)%p
  let w := (3*(b/7))%p
  let z := (b-3*(b/7)-1)%p
  let v := b%p
  let j := (b-6*(b/7)-1)/p
  let M := highDigit b p h
  let l := z-v
  let N := p-1-u
  let C (y : ℕ) := residueCoeff b (h*p+y)
  let K : ZMod p := (headScale b p h : ZMod p) *
    ((M:ZMod p) * (zChoose (M-1) j : ZMod p)) *
    ((-1:ZMod p)^l * (v.factorial:ZMod p) * (l.factorial:ZMod p)^2)
  change v < z at hv
  change z < e at he
  change v < w at hw
  change N ≤ z at hn
  change z-v = e-1-z at hl
  change 2*l < N at hd
  have hep : e < p := Nat.mod_lt _ hp.out.pos
  have hu : u < p := Nat.mod_lt _ hp.out.pos
  have high (y : ℕ) (hy : y < p) (hh : z < y) : (p:ℤ)^2 ∣ C y :=
    dvd_mul_of_dvd_left (head_double (b := b) (h := h) hy (hv.trans hh) (hn.trans_lt hh))
      (lastDigit b (h*p+y))
  have low (y : ℕ) (hh : y ≤ z) : (p:ℤ) ∣ lastDigit b (h*p+y) :=
    last_small hb hh (lt_of_le_of_lt (Nat.sub_le _ _) he)
  have div (y : ℕ) (hy : y < p) : (p:ℤ) ∣ C y := by
    by_cases hh : y ≤ z
    · exact dvd_mul_of_dvd_right (low y hh) (headDigit b (h*p+y))
    exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (high y hy (by omega))
  refine ⟨fun y hy => by simpa using div y hy, ?_, ?_⟩
  case refine_2 =>
    intro y hy ht
    by_cases hh : y ≤ z
    · rw [sq]
      exact mul_dvd_mul (head_vanish (b := b) (h := h) hy (.inl (hw.trans ht))) (low y hh)
    exact high y hy (by omega)
  have val (y : ℕ) (hy : y < p) :
      ((C y / p : ℤ) : ZMod p) * (e.factorial : ZMod p) =
        K * ((-1 : ZMod p)^y * (N.choose y : ZMod p) * ((l+y).choose l : ZMod p) *
          (zChoose ((z:ℤ)-y) l : ZMod p)) := by
    by_cases hh : y ≤ z
    · have lift : ((lastDigit b (h*p+y) / p : ℤ) : ZMod p) * (e.factorial : ZMod p) =
          (M:ZMod p) * (zChoose (M-1) j : ZMod p) *
          (-1:ZMod p)^(e-1-(z-y)) * ((z-y).factorial : ZMod p) *
          ((e-1-(z-y)).factorial : ZMod p) := by
        rw [last_eq hb, ← Nat.cast_sub hh]
        exact (first_order_lucas_lift (lt_of_le_of_lt (Nat.sub_le z y) he) hep j M).2
      change (((headDigit b (h*p+y) * lastDigit b (h*p+y)) / p : ℤ) : ZMod p) * _ = _
      rw [Int.mul_ediv_assoc _ (low y hh),Int.cast_mul,mul_assoc,lift,head_eq hy]
      have t := double_eval hu hep hv he hl hh
      unfold K l N
      change (headScale b p h : ZMod p) * ((-1:ZMod p)^y * (v.choose y:ZMod p) *
        ((u+y).choose u:ZMod p)) * _ = _
      linear_combination ((headScale b p h : ZMod p) * M * (zChoose (M-1) j : ZMod p)) * t
    · obtain ⟨m,hm⟩ := high y hy (by omega)
      have ne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [hm,sq,mul_assoc,Int.mul_ediv_cancel_left _ ne,Int.cast_mul,
        Int.cast_natCast,ZMod.natCast_self, Nat.choose_eq_zero_of_lt (by omega : N < y)]
      simp
  have eq : (∑ y ∈ range p, C y) = (p:ℤ) * ∑ y ∈ range p, C y / p := by
    rw [mul_sum]
    exact sum_congr rfl fun y hy => (Int.mul_ediv_cancel' (div y (mem_range.mp hy))).symm
  change (p:ℤ)^2 ∣ ∑ y ∈ range p, C y
  rw [eq,sq]
  apply mul_dvd_mul_left
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sum]
  apply mul_right_cancel₀ (factor_ne hep)
  rw [zero_mul,sum_mul,sum_congr rfl (fun y hy => val y (mem_range.mp hy)),← mul_sum,
    shifted_sum (z := z) (show l+l < N by omega) (show N < p by omega),mul_zero]

theorem blocks_of_rows {b s : ℕ} (hb : 7 ≤ b)
    (hr : Rows p ((b/7)%p) ((b-6*(b/7)-1)%p) ((3*(b/7))%p) ((b-3*(b/7)-1)%p) (b%p) s) :
    BlockLaw b p s := by
  rcases hr with ⟨rfl,d,m,z⟩|⟨rfl,e,l⟩|⟨rfl,v,e,w,n,l,d⟩
  · exact row_one hb d m z
  · exact trivial_row hb e l
  · exact row_two hb v e w n l d

end Erdos288.SingletonForm
