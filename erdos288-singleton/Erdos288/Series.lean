import Erdos288.Cancellation

namespace Erdos288.SingletonForm
open Finset Polynomial Filter Topology

private noncomputable def beta (b n : ℕ) : ℝ :=
  ∑ i ∈ range (b+1), (-1:ℝ)^i * (b.choose i : ℝ) / (n+1+i:ℝ)

private theorem beta_step (b n : ℕ) :
    ((n:ℝ)+1)*beta (b+1) n = ((b:ℝ)+1)*beta b (n+1) := by
  have zero : ∑ i ∈ range (b+1+1), (-1:ℝ)^i * ((b+1).choose i:ℝ) = 0 := by
    have z := finite_diff_poly_eq_zero (N := b+1) (1 : ℝ[X])
      (fun _ hd => coeff_eq_zero_of_natDegree_lt (by simp; omega))
    simpa using z
  let f (i : ℕ) := (-1:ℝ)^i * ((b+1).choose i:ℝ)
  have step : ((n:ℝ)+1)*beta (b+1) n =
      ∑ i ∈ range (b+1+1), -(f i * i / (n+1+i:ℝ)) := by
    unfold beta
    rw [← sub_zero (((n:ℝ)+1)*_),← zero,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    field_simp
    ring
  rw [step,sum_range_succ']
  simp only [Nat.cast_zero,mul_zero,zero_div,neg_zero,add_zero]
  unfold beta
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  have eq := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq b i)
  simp only [Nat.cast_mul] at eq
  rw [pow_succ,mul_assoc _ (↑((b+1).choose (i+1)):ℝ),← eq]
  push_cast
  ring

private theorem beta_eq (b n : ℕ) :
    beta b n * (((n:ℝ)+b+1) * ((n+b).choose b:ℝ)) = 1 := by
  induction b generalizing n with
  | zero => simp [beta,show (n:ℝ)+1 ≠ 0 by positivity]
  | succ b ih =>
    have c := Nat.choose_succ_right_eq (n+(b+1)) b
    rw [show n+(b+1)-b = n+1 by omega,show n+(b+1) = n+1+b by omega] at c
    have d := congrArg (Nat.cast (R := ℝ)) c
    push_cast at d
    have t := ih (n+1)
    push_cast at t
    rw [show n+(b+1) = n+1+b by omega]
    push_cast
    apply mul_right_cancel₀ (show (b:ℝ)+1 ≠ 0 by positivity)
    rw [mul_assoc, mul_assoc, d]
    linear_combination
      ((n:ℝ)+1+b+1) * ((n+1+b).choose b : ℝ) * beta_step b n + ((b:ℝ)+1) * t


/-- The term R(n+1) after cancellation, with no division by a binomial equal to zero. -/
noncomputable def term (b n : ℕ) : ℝ :=
  let a := b/7
  let g := b-6*a-1
  (n.choose a:ℝ) * ((n+(b-3*a)).choose g:ℝ) /
    (((n:ℝ)+b+1) * ((n+b).choose b:ℝ))

private theorem diff_quotient {b : ℕ} (n : ℕ) (P : ℤ[X]) (hd : P.natDegree < b) :
    ∑ i ∈ range (b+1), (-1:ℝ)^i * (b.choose i:ℝ) * ((P.eval (i:ℤ):ℤ):ℝ) / (n+1+i:ℝ) =
      ((P.eval (-(n:ℤ)-1):ℤ):ℝ) * beta b n := by
  let t : ℤ := -(n:ℤ)-1
  obtain ⟨Q,hq⟩ := X_sub_C_dvd_sub_C_eval (a := t) (p := P)
  have deg : Q.natDegree < b := by
    by_cases z : Q = 0
    · rw [z,natDegree_zero]; omega
    have u := natDegree_sub_le P (C (P.eval t))
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) z,natDegree_X_sub_C,natDegree_C] at u
    omega
  have zero := congrArg (Int.cast (R := ℝ)) (finite_diff_poly_eq_zero (N := b) Q
    (fun _ hi => coeff_eq_zero_of_natDegree_lt (deg.trans_le hi)))
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    Int.cast_zero] at zero
  apply sub_eq_zero.mp
  unfold beta
  rw [mul_sum,← sum_sub_distrib,← zero]
  refine sum_congr rfl fun i _ => ?_
  have e := congrArg (eval (i:ℤ)) hq
  rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at e
  have d := congrArg (Int.cast (R := ℝ)) e
  unfold t at d
  simp only [Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Int.cast_one] at d
  rw [← mul_div_assoc,← sub_div,div_eq_iff (by positivity)]
  linear_combination ((-1:ℝ)^i * (b.choose i:ℝ)) * d

theorem term_fraction {b : ℕ} (hb : 7 ≤ b) (n : ℕ) :
    term b n = ∑ i ∈ range (b+1), (residueCoeff b i : ℝ) / (n+1+i:ℝ) := by
  let a := b/7
  let g := b-6*a-1
  let u : ℤ := b-3*(a:ℤ)-1
  let P := falling (-1) a * falling u g
  have hd : P.natDegree < b :=
    lt_of_le_of_lt (natDegree_mul_le.trans
      (Nat.add_le_add (falling_degree _ _) (falling_degree _ _))) (by unfold g a; omega)
  let A : ℤ := (a.factorial:ℤ) * g.factorial
  have hh (i : ℕ) :
      (-1:ℤ)^i * (b.choose i:ℤ) * P.eval (i:ℤ) = A * residueCoeff b i := by
    unfold P
    rw [eval_mul,falling_eval,falling_eval,show (-1:ℤ)-i = -(i:ℤ)-1 by ring,zChoose_neg_succ]
    unfold residueCoeff A u g a
    dsimp only
    rw [pow_add]
    ring
  have he : P.eval (-(n:ℤ)-1) = A * (n.choose a:ℤ) * ((n+(b-3*a)).choose g:ℤ) := by
    unfold P A
    rw [eval_mul,falling_eval,falling_eval,show (-1:ℤ)-(-(n:ℤ)-1) = n by ring,
      show u - (-(n:ℤ)-1) = ↑(n+(b-3*a):ℕ) by unfold u a; omega,zChoose_natCast,zChoose_natCast]
    ring
  have ne : (A:ℝ) ≠ 0 := by unfold A; push_cast; positivity
  apply mul_left_cancel₀ ne
  rw [mul_sum]
  calc
    _ = ((P.eval (-(n:ℤ)-1):ℤ):ℝ)*beta b n := by
      rw [he]
      have t := beta_eq b n
      have d : 0 < (n+b).choose b := Nat.choose_pos (by omega)
      change (A:ℝ) * ((n.choose a:ℝ) * ((n+(b-3*a)).choose g:ℝ) / _) = _
      simp only [Int.cast_mul,Int.cast_natCast]
      rw [← mul_div_assoc,
        div_eq_iff (by positivity)]
      linear_combination -((A:ℝ)*(n.choose a:ℝ)*((n+(b-3*a)).choose g:ℝ)) * t
    _ = _ := by
      rw [← diff_quotient n P hd]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_div_assoc]
      congr 1
      exact_mod_cast hh i


private theorem harm_shift (i : ℕ) :
    Tendsto (fun N : ℕ => (harmonicRat (N+i):ℝ) - (harmonicRat N:ℝ)) atTop (𝓝 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have t : Tendsto (fun N : ℕ => (↑(N+i:ℕ):ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat i))
    have h := ih.add (tendsto_inv_atTop_zero.comp t)
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun N => ?_)
    change _ = (harmonicRat (N+i+1):ℝ) - harmonicRat N
    rw [harmonicRat_succ]
    simp only [Function.comp_apply,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    rw [one_div]
    ring

private theorem harm_range (i N : ℕ) :
    ∑ n ∈ range N, (1:ℝ)/(n+1+i:ℝ) =
    (harmonicRat (N+i):ℝ) - (harmonicRat i:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,show N+1+i = N+i+1 by omega,harmonicRat_succ]
    push_cast
    rw [show (N:ℝ)+1+i = N+i+1 by ring]
    ring

theorem paperI_limit {b : ℕ} (hb : 7 ≤ b) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, term b n) atTop (𝓝 (paperI b)) := by
  let C (i : ℕ) := (residueCoeff b i:ℝ)
  have zero : ∑ i ∈ range (b+1), C i = 0 := by
    unfold C
    rw [← Int.cast_sum,residue_sum_zero hb,Int.cast_zero]
  have eq : paperI b = ∑ i ∈ range (b+1), C i * (0-(harmonicRat i:ℝ)) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) (finite_form_identity hb)
    push_cast at h
    simpa [paperI,C,sum_neg_distrib] using h
  rw [eq]
  let f (i N : ℕ) := C i * (((harmonicRat (N+i):ℝ) - harmonicRat N) - harmonicRat i)
  have lim : Tendsto (fun N => ∑ i ∈ range (b+1), f i N) atTop
      (𝓝 (∑ i ∈ range (b+1), C i * (0-(harmonicRat i:ℝ)))) :=
    tendsto_finsetSum _ (fun i _ => ((harm_shift i).sub_const _).const_mul _)
  refine lim.congr' (Eventually.of_forall fun N => ?_)
  simp_rw [term_fraction hb]
  rw [sum_comm]
  have z : (∑ i ∈ range (b+1), C i * (harmonicRat N:ℝ)) = 0 := by rw [← sum_mul,zero,zero_mul]
  rw [← add_zero (∑ i ∈ range (b+1), f i N),← z,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [show ∀ n : ℕ, (residueCoeff b i:ℝ)/(n+1+i:ℝ) =
      C i * (1/(n+1+i:ℝ)) by intro n; unfold C; ring,← mul_sum,harm_range]
  unfold f
  ring

end Erdos288.SingletonForm
