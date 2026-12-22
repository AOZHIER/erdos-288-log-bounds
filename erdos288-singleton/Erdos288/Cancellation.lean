import Erdos288.Assembly

namespace Erdos288.SingletonForm
open Polynomial

noncomputable def falling (u : ℤ) (n : ℕ) : ℤ[X] :=
  ∏ t ∈ Finset.range n, (C u - X - C (t:ℤ))

theorem falling_degree (u : ℤ) (n : ℕ) : (falling u n).natDegree ≤ n := by
  unfold falling
  refine le_trans (natDegree_prod_le _ _) ?_
  calc
    _ ≤ ∑ _t ∈ Finset.range n, (1:ℕ) := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact le_trans (natDegree_sub_le _ _) (max_le
        (le_trans (natDegree_sub_le _ _) (by simp)) (by simp))
    _ = n := by simp

theorem falling_eval (u x : ℤ) (n : ℕ) :
    (falling u n).eval x = (n.factorial:ℤ) * zChoose (u-x) n := by
  rw [zChoose_mul_factorial]
  change (evalRingHom x) (falling u n) = _
  simp [falling, map_prod]

/-- Cancellation in (4) by the b-th finite difference of a polynomial of degree < b. -/
theorem residue_sum_zero {b : ℕ} (hb : 7 ≤ b) :
    ∑ i ∈ Finset.range (b+1), residueCoeff b i = 0 := by
  let a := b/7
  let g := b - 6*a - 1
  let u : ℤ := b - 3*(a:ℤ) - 1
  let F := falling (-1) a * falling u g
  have hd : F.natDegree < b := by
    have h := (natDegree_mul_le (p := falling (-1) a) (q := falling u g)).trans
      (Nat.add_le_add (falling_degree _ _) (falling_degree _ _))
    exact lt_of_le_of_lt h (by unfold g a; omega)
  have hz := finite_diff_poly_eq_zero (N := b) F
    (fun _ h => coeff_eq_zero_of_natDegree_lt (hd.trans_le h))
  have hn : (a.factorial:ℤ) * g.factorial ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [mul_zero, Finset.mul_sum, ← hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold F
  rw [eval_mul, falling_eval, falling_eval,
    show (-1:ℤ) - i = -(i:ℤ) - 1 by ring, zChoose_neg_succ]
  change _ * ((-1:ℤ) ^ (i+a) * (Nat.choose b i : ℤ) * (Nat.choose (i+a) a : ℤ) *
    zChoose (u-i) g) = _
  rw [pow_add]
  ring

private theorem split_poles {b : ℕ} (hb : 7 ≤ b) (f : ℕ → ℚ)
    (hz : ∀ i, 3*(b/7) < i → i < b - 3*(b/7) → f i = 0) :
    ∑ i ∈ Finset.range (b+1), f i =
      (∑ i ∈ Finset.range (3*(b/7)+1), f i) +
      ∑ j ∈ Finset.range (3*(b/7)+1), f (b-j) := by
  let B := Finset.range (b+1)
  let a := b/7
  rw [← Finset.sum_filter_add_sum_filter_not B (fun i => i ≤ 3*a)]
  have l : B.filter (fun i => i ≤ 3*a) = Finset.range (3*(b/7)+1) := by
    ext i
    simp only [B,a,Finset.mem_filter,Finset.mem_range]
    omega
  rw [l]
  congr 1
  let T := B.filter (fun i => ¬ i ≤ 3*a)
  rw [← Finset.sum_filter_of_ne (s := T) (p := fun i => b - 3*a ≤ i) (by
    intro i hi hn
    have h := (Finset.mem_filter.mp hi).2
    by_contra! hu
    exact hn (hz i (by omega) hu))]
  symm
  refine Finset.sum_bij (fun j _ => b-j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp only [T,B,a,Finset.mem_filter,Finset.mem_range] at *
    omega
  · intro i hi j hj he
    simp only [Finset.mem_range] at hi hj
    omega
  · intro i hi
    simp only [T,B,a,Finset.mem_filter,Finset.mem_range] at hi
    exact ⟨b-i,Finset.mem_range.mpr (by omega),by omega⟩

theorem finite_form_identity {b : ℕ} (hb : 7 ≤ b) :
    (paperQ b : ℚ) * harmonicRat b - paperP b =
      -∑ i ∈ Finset.range (b+1), (residueCoeff b i : ℚ) * harmonicRat i := by
  have h := congrArg (fun z : ℤ => (z:ℚ)) (residue_sum_zero hb)
  push_cast at h
  rw [split_poles hb (fun i => (residueCoeff b i : ℚ)) (fun i l u => by
    rw [residueCoeff_middle_zero (by omega : 3*(b/7)+1 ≤ i) (by omega : i ≤ b - 3*(b/7)-1)]
    simp)] at h
  rw [split_poles hb (fun i => (residueCoeff b i : ℚ) * harmonicRat i) (fun i l u => by
    rw [residueCoeff_middle_zero (by omega : 3*(b/7)+1 ≤ i) (by omega : i ≤ b - 3*(b/7)-1)]
    simp)]
  unfold paperP paperQ
  rw [Int.cast_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linear_combination harmonicRat b * h

open Finset in
/-- The finite difference used for both the ordinary and double rows. -/
theorem shifted_zero (n u e z : ℕ) (hd : u+e < n) :
    ∑ y ∈ range (n+1), (-1 : ℤ)^y * (n.choose y : ℤ) * ((u+y).choose u : ℤ) *
      zChoose ((z:ℤ)-y) e = 0 := by
  let P := falling (-1) u * falling z e
  have h : P.natDegree < n :=
    lt_of_le_of_lt (natDegree_mul_le.trans
      (Nat.add_le_add (falling_degree _ _) (falling_degree _ _))) hd
  have ne : (u.factorial:ℤ)*e.factorial*(-1)^u ≠ 0 := by
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (by decide))
  apply mul_left_cancel₀ ne
  rw [mul_zero, ← finite_diff_poly_eq_zero (N := n) P
    (fun _ h' => coeff_eq_zero_of_natDegree_lt (h.trans_le h')), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold P
  rw [eval_mul, falling_eval, falling_eval, show (-1:ℤ)-y = -(y:ℤ)-1 by ring,
    zChoose_neg_succ, add_comm y u]
  ring

end Erdos288.SingletonForm
