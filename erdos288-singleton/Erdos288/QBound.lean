import Erdos288.Constants
import Erdos288.PositiveQ

namespace Erdos288.SingletonForm
open Finset Real

private theorem summand {a b i : ℕ} (ha : 10^12 ≤ a) (h : a = b/7) (hi : i ≤ a) :
    (a.choose i:ℝ) * (b.choose i:ℝ) * ((6*a-i).choose (3*a):ℝ) ≤ exp (6.54*a) := by
  have bi : i ≤ b := by omega
  have mi : 3*a ≤ 6*a-i := by omega
  have h1 := choose_upper weight0 hi
  have h2 := choose_upper weight1 bi
  have h3 := choose_upper weight2 mi
  rw [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ 6*a),Nat.cast_mul] at h3
  have a1 := Nat.choose_pos hi
  have a2 := Nat.choose_pos bi
  have a3 := Nat.choose_pos mi
  have ta : (10:ℝ)^12 ≤ a := by exact_mod_cast ha
  have tb : (b:ℝ) ≤ 7*a+6 := by exact_mod_cast (show b ≤ 7*a+6 by omega)
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  norm_num at h3
  linarith [Nat.cast_nonneg (α := ℝ) i, (show (i:ℝ) ≤ a by exact_mod_cast hi)]

theorem paperQ_bound {b : ℕ} (h : 10^12 ≤ b/7) :
    |(paperQ b:ℝ)| < exp (655/100 * (↑(b/7:ℕ):ℝ)) := by
  let a := b/7
  have ha : (10:ℝ)^12 ≤ a := by exact_mod_cast h
  have hl := log_loss ha (show 0 < (a:ℝ)+1 by positivity) (by linarith)
  rw [paperQ_positive_sum (by omega : 7 ≤ b)]
  push_cast
  rw [abs_of_nonneg (sum_nonneg (fun _ _ => by positivity))]
  apply lt_of_le_of_lt (sum_le_card_nsmul _ _ (exp (6.54*a)) (fun i hi =>
    summand h rfl (Nat.le_of_lt_succ (mem_range.mp hi))))
  rw [card_range,nsmul_eq_mul,Nat.cast_add_one,← log_lt_iff_lt_exp (by positivity),
    log_mul (by positivity) (by positivity),log_exp]
  change log ((a:ℝ)+1) + 6.54*a < 655/100*a
  linarith

end Erdos288.SingletonForm
