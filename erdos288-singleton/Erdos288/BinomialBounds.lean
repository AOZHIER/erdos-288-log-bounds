import Erdos288.Assembly

namespace Erdos288.SingletonForm
open Real Finset

/-- Bound one binomial coefficient with a fixed Bernoulli weight. -/
theorem choose_upper {L M : ℝ} (h : exp (-L) + exp (-M) ≤ 1) {n k : ℕ} (hk : k ≤ n) :
    log (n.choose k : ℝ) ≤ L*k + M*((n:ℝ)-k) := by
  have ht : (exp (-L))^k * (exp (-M))^(n-k) * (n.choose k:ℝ) ≤ 1 := by
    have hs := single_le_sum (f := fun i => (exp (-L))^i * (exp (-M))^(n-i) * (n.choose i:ℝ))
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [← add_pow] at hs
    exact hs.trans (pow_le_one₀ (by positivity) h)
  have ne := Nat.choose_pos hk
  apply (log_le_iff_le_exp (by positivity)).2
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,Nat.cast_sub hk,
    show (k:ℝ)*(-L)+((n:ℝ)-k)*(-M) = -(L*k+M*((n:ℝ)-k)) by ring,exp_neg,
    inv_mul_le_iff₀ (exp_pos _),mul_one] at ht
  exact ht


private theorem mode_bound {n k : ℕ} (h : 0 < k) (hk : k < n) :
    (n:ℝ)^n ≤ (n+1:ℝ) * ((k:ℝ)^k * (n-k:ℝ)^(n-k) * (n.choose k:ℝ)) := by
  let T (i : ℕ) := (k:ℝ)^i * (n-k:ℝ)^(n-i) * (n.choose i:ℝ)
  have pos : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have eq (i : ℕ) (hi : i < n) :
      T (i+1) * (((i:ℝ)+1)*(n-k:ℝ)) = T i * ((n-i:ℝ)*k) := by
    have e := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n i)
    simp only [Nat.cast_mul,Nat.cast_sub hi.le,Nat.cast_add,Nat.cast_one] at e
    unfold T
    rw [show n-i = n-(i+1)+1 by omega,pow_succ,pow_succ]
    linear_combination (k:ℝ)^i * (n-k:ℝ)^(n-(i+1)) * k * ((n:ℝ)-k) * e
  have max (i : ℕ) (hi : i ≤ n) : T i ≤ T k := by
    rcases le_total i k with le|le
    · clear hi
      induction le using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i hi ih =>
        apply le_trans _ ih
        apply (mul_le_mul_iff_of_pos_right (show 0 < ((i:ℝ)+1)*(n-k:ℝ) by positivity)).mp
        rw [eq i (by omega)]
        apply mul_le_mul_of_nonneg_left _ (by unfold T; positivity)
        have t : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
        nlinarith
    · induction i, le using Nat.le_induction with
      | base => exact le_rfl
      | succ i le ih =>
        apply le_trans _ (ih (by omega))
        apply (mul_le_mul_iff_of_pos_right (show 0 < ((i:ℝ)+1)*(n-k:ℝ) by positivity)).mp
        rw [eq i hi]
        apply mul_le_mul_of_nonneg_left _ (by unfold T; positivity)
        have t : (k:ℝ) ≤ i := by exact_mod_cast le
        nlinarith
  have sum := sum_le_card_nsmul (range (n+1)) T (T k) fun i hi => max i (Nat.le_of_lt_succ (mem_range.mp hi))
  unfold T at sum
  rw [← add_pow, add_sub_cancel,card_range,nsmul_eq_mul,Nat.cast_add_one] at sum
  exact sum

theorem choose_lower {L M : ℝ} {n k : ℕ} (h : 0 < k) (hk : k < n)
    (hl : exp L * k ≤ n) (hm : exp M * ((n:ℝ)-k) ≤ n) :
    L*k + M*((n:ℝ)-k) - log (n+1:ℝ) ≤ log (n.choose k:ℝ) := by
  have kp : (0:ℝ) < k := by positivity
  have np : (0:ℝ) < n := by exact_mod_cast h.trans hk
  have pos : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have c := Nat.choose_pos hk.le
  have t := log_le_log (by positivity) (mode_bound h hk)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,Nat.cast_sub hk.le] at t
  have l := log_le_log (by positivity) hl
  have m := log_le_log (by positivity) hm
  rw [log_mul (by positivity) kp.ne', log_exp] at l
  rw [log_mul (by positivity) pos.ne', log_exp] at m
  linarith [mul_le_mul_of_nonneg_left l kp.le,mul_le_mul_of_nonneg_left m pos.le]

theorem log_loss {a x : ℝ} (h : 10^12 ≤ a) (hx : 0 < x) (hu : x ≤ 10*a) :
    log x ≤ a/100000 := by
  apply (log_le_iff_le_exp hx).mpr
  apply le_trans _ (quadratic_le_exp_of_nonneg (show 0 ≤ a/100000 by linarith))
  nlinarith

theorem exp_pair {L M : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (h : (∑ i ∈ range 12, L^i / i.factorial)⁻¹ +
         (∑ i ∈ range 12, M^i / i.factorial)⁻¹ ≤ 1)
    (p : 0 < ∑ i ∈ range 12, L^i / i.factorial)
    (q : 0 < ∑ i ∈ range 12, M^i / i.factorial) :
    exp (-L) + exp (-M) ≤ 1 := by
  rw [exp_neg,exp_neg]
  exact le_trans (add_le_add (inv_anti₀ p (sum_le_exp_of_nonneg hl 12))
    (inv_anti₀ q (sum_le_exp_of_nonneg hm 12))) h

theorem exp_cap {L R : ℝ} (h : 0 ≤ L/2) (u : L/2 ≤ 1)
    (b : ((∑ i ∈ range 9, (L/2)^i / i.factorial) + (L/2)^9 * (↑(9:ℕ)+1) /
      ((Nat.factorial 9:ℝ)*↑(9:ℕ)))^2 ≤ R) : exp L ≤ R := by
  have t := Real.exp_bound' h u (by decide : 0 < 9)
  rw [show L = L/2+L/2 by ring,exp_add,← sq]
  exact le_trans (pow_le_pow_left₀ (exp_pos _).le t 2) b

end Erdos288.SingletonForm
