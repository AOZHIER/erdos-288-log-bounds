import Erdos288.Assembly

namespace Erdos288.SingletonForm
open Finset

private theorem binom_expand (a i : ℕ) :
    ((i+a).choose a : ℤ) =
    ∑ l ∈ range (a+1), (i.choose l : ℤ) * (a.choose l : ℤ) := by
  rw [add_comm, ← zChoose_natCast, Nat.cast_add,zChoose_vandermonde]
  apply sum_congr rfl
  intro l hl
  rw [zChoose_natCast,Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hl))]

private theorem left_coeff {b i : ℕ} (hb : 7 ≤ b) (hi : i ≤ 3*(b/7)) :
    let a := b/7
    let g := b-6*a-1
    residueCoeff b i = (b.choose i : ℤ) * ((i+a).choose a : ℤ) *
      zChoose (-(g:ℤ)-1) (3*a-i) := by
  let a := b/7
  let g := b-6*a-1
  have h : (b:ℤ)-3*(a:ℤ)-1-i = ↑(g+(3*a-i):ℕ) := by unfold g a; omega
  have hsign : (-1:ℤ)^(i+a) = (-1:ℤ)^(3*a-i) := by
    have e : i+a+(3*a-i) = 2*(2*a) := by unfold a; omega
    have sq : ∀ n : ℕ, (-1:ℤ)^n * (-1)^n = 1 := fun n => by rw [← mul_pow]; simp
    apply mul_right_cancel₀ (pow_ne_zero (3*a-i) (by decide : (-1:ℤ) ≠ 0))
    rw [← pow_add,e,pow_mul,sq]
    norm_num
  change (-1:ℤ)^(i+a) * (b.choose i:ℤ) * ((i+a).choose a:ℤ) *
    zChoose ((b:ℤ)-3*a-1-i) g = _ * _ * zChoose (-(g:ℤ)-1) (3*a-i)
  rw [h,zChoose_natCast,zChoose_neg_succ,hsign,
    show (g+(3*a-i)).choose g = (g+(3*a-i)).choose (3*a-i) by
      simpa using (Nat.choose_symm (by omega : g ≤ g+(3*a-i))).symm]
  ring

private theorem inner_Q {b m l g : ℕ} (h : b = 2*m+g+1) (hl : l ≤ m) :
    ∑ i ∈ range (m+1), (b.choose i : ℤ) * (i.choose l : ℤ) *
      zChoose (-(g:ℤ)-1) (m-i) =
    (b.choose l : ℤ) * ((2*m-l).choose m : ℤ) := by
  have e : (2*m-l).choose m = (2*m-l).choose (m-l) := by
    simpa only [show 2*m-l-m = m-l by omega] using
      (Nat.choose_symm (by omega : m ≤ 2*m-l)).symm
  rw [e, ← zChoose_natCast (2*m-l), show (↑(2*m-l:ℕ):ℤ) = -(g:ℤ)-1+↑(b-l:ℕ) by omega,
    zChoose_vandermonde,mul_sum]
  rw [show m+1 = l+(m-l+1) by omega,sum_range_add]
  rw [sum_eq_zero (s := range l) (by
    intro i hi
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]), zero_add]
  refine sum_congr rfl fun r _ => ?_
  rw [← Nat.cast_mul, Nat.choose_mul (by omega : l ≤ l+r), Nat.add_sub_cancel_left,
    Nat.cast_mul, Nat.sub_add_eq, mul_assoc]

/-- The alternating sum of residues has an exact positive Vandermonde expansion. -/
theorem paperQ_positive_sum {b : ℕ} (hb : 7 ≤ b) :
    let a := b/7
    paperQ b = ∑ l ∈ range (a+1), (a.choose l : ℤ) * (b.choose l : ℤ) *
      ((6*a-l).choose (3*a) : ℤ) := by
  let a := b/7
  let m := 3*a
  let g := b-6*a-1
  let F (i l : ℕ) := (b.choose i:ℤ) * (i.choose l:ℤ) * zChoose (-(g:ℤ)-1) (m-i)
  have h : paperQ b = ∑ i ∈ range (m+1), ∑ l ∈ range (a+1), (a.choose l:ℤ)*F i l := by
    refine sum_congr rfl fun i hi => ?_
    rw [left_coeff hb (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [binom_expand,mul_sum,sum_mul]
    refine sum_congr rfl fun l _ => ?_
    unfold F m g a
    ring
  rw [h,sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [← mul_sum]
  unfold F
  rw [inner_Q (by unfold m g a; omega : b = 2*m+g+1)
    (by unfold m; have := mem_range.mp hl; omega : l ≤ m),← mul_assoc,
    show 2*m = 6*a by unfold m; omega]

end Erdos288.SingletonForm
