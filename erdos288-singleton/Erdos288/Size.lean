import Erdos288.QBound
import Erdos288.Peak
import Erdos288.LocalProof

namespace Erdos288.SingletonForm
open Filter Finset Real

private theorem near_peak {a b n : ℕ} (ha : 10^12 ≤ a) (h : a = b/7)
    (lo : 12259*a ≤ 10000*n) (hi : 10000*n ≤ 12261*a) :
    exp (-0.33*a) ≤ mass b n ∧ mass b n ≤ exp (-0.323*a) := by
  let g := b-6*a-1
  let t := n+(b-3*a)
  let m := n+b
  have gp : 0 < g := by unfold g; omega
  have gt : g < t := by unfold g t; omega
  have na : a < n := by omega
  have bm : b < m := by unfold m; omega
  have ap : 0 < a := by omega
  have bp : 0 < b := by omega
  have ta : (10:ℝ)^12 ≤ a := by exact_mod_cast ha
  have tb : (7:ℝ)*a ≤ b := by exact_mod_cast (show 7*a ≤ b by omega)
  have ub : (b:ℝ) ≤ 7*a+6 := by exact_mod_cast (show b ≤ 7*a+6 by omega)
  have tl : (12259:ℝ)*a ≤ 10000*n := by exact_mod_cast lo
  have tu : (10000:ℝ)*n ≤ 12261*a := by exact_mod_cast hi
  have tg : (g:ℝ) = (b:ℝ)-6*a-1 := by
    unfold g
    rw [Nat.cast_sub (by omega : 1 ≤ b-6*a),Nat.cast_sub (by omega : 6*a ≤ b)]
    push_cast
    rfl
  have tt : (t:ℝ) = (n:ℝ)+b-3*a := by
    unfold t
    rw [Nat.cast_add,Nat.cast_sub (by omega : 3*a ≤ b)]
    push_cast
    ring
  have tm : (m:ℝ) = n+b := Nat.cast_add _ _
  have u1 := choose_upper weight3 na.le
  have u2 := choose_upper weight4 gt.le
  have u3 := choose_upper weight5 bm.le
  have l1 := choose_lower (L := 20360/100000) (M := 169050/100000) ap na
    ((mul_le_mul_of_nonneg_right cap2 (by positivity : 0 ≤ (a:ℝ))).trans (by linarith))
    ((mul_le_mul_of_nonneg_right cap3 (by linarith : 0 ≤ (n:ℝ)-a)).trans (by linarith))
  have l2 := choose_lower (L := 165350/100000) (M := 21230/100000) gp gt
    ((mul_le_mul_of_nonneg_right cap4 (by positivity : 0 ≤ (g:ℝ))).trans (by linarith))
    ((mul_le_mul_of_nonneg_right cap5 (by linarith : 0 ≤ (t:ℝ)-g)).trans (by linarith))
  have l3 := choose_lower (L := 16134/100000) (M := 190340/100000) bp bm
    ((mul_le_mul_of_nonneg_right cap0 (by positivity : 0 ≤ (b:ℝ))).trans (by linarith))
    ((mul_le_mul_of_nonneg_right cap1 (by linarith : 0 ≤ (m:ℝ)-b)).trans (by linarith))
  have dl := log_loss ta (show 0 < (n:ℝ)+1 by positivity) (by linarith)
  have dt := log_loss ta (show 0 < (t:ℝ)+1 by positivity) (by linarith)
  have dm := log_loss ta (show 0 < (m:ℝ)+1 by positivity) (by linarith)
  have du := log_loss ta (show 0 < (m:ℝ) by positivity) (by linarith)
  have pd := log_natCast_nonneg m
  have ca := Nat.choose_pos na.le
  have cg := Nat.choose_pos gt.le
  have cb := Nat.choose_pos bm.le
  have em : mass b n = (m:ℝ) * (n.choose a:ℝ) * (t.choose g:ℝ) / (m.choose b:ℝ) := by
    rw [tm]
    unfold t g m
    rw [h]
    rfl
  rw [em,← le_log_iff_exp_le (by positivity),← log_le_iff_le_exp (by positivity),
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  constructor <;> linarith


private theorem partial_bound {b : ℕ} {B : ℝ} (hb : 0 < b) (pos : 0 ≤ B)
    (bd : ∀ n, mass b n ≤ B) (N : ℕ) : ∑ n ∈ range N, term b n ≤ B := by
  let f (n : ℕ) := -(B/((n:ℝ)+b))
  calc
    _ ≤ ∑ n ∈ range N, (f (n+1)-f n) := by
      refine sum_le_sum fun n _ => ?_
      rw [term_mass hb]
      refine le_trans (div_le_div_of_nonneg_right (bd n) (by positivity)) (le_of_eq ?_)
      unfold f
      rw [Nat.cast_add_one,show (n:ℝ)+1+b = n+b+1 by ring]
      field_simp
      ring
    _ = f N - f 0 := sum_range_sub f _
    _ ≤ B := by
      unfold f
      rw [Nat.cast_zero,zero_add]
      have h : B / (b:ℝ) ≤ B := div_le_self pos (by exact_mod_cast hb)
      linarith [show 0 ≤ B/((N:ℝ)+b) by positivity]

theorem paperI_bounds {b : ℕ} (ha : 10^12 ≤ b/7) :
    let a := b/7
    exp (-(34/100:ℝ)*a) < paperI b ∧ paperI b < exp (-(32/100:ℝ)*a) := by
  let a := b/7
  have hb : 7 ≤ b := by omega
  have hp : 0 < b := by omega
  have ap : (10:ℝ)^12 ≤ a := by exact_mod_cast ha
  have bp : (b:ℝ) ≤ 7*a+6 := by exact_mod_cast (show b ≤ 7*a+6 by unfold a; omega)
  have lim := paperI_limit hb
  constructor
  · let n := 1226*a/1000
    have l : 12259*a ≤ 10000*n := by unfold n a; omega
    have u : 10000*n ≤ 12261*a := by unfold n a; omega
    have lower : term b n ≤ paperI b := by
      apply ge_of_tendsto lim
      filter_upwards [eventually_ge_atTop (n+1)] with N hN
      apply single_le_sum _ (mem_range.mpr hN)
      intro i _
      unfold term
      dsimp only
      positivity
    apply lt_of_lt_of_le _ lower
    have upper : (10000:ℝ)*n ≤ 12261*a := by exact_mod_cast u
    have d := log_loss ap (show 0 < (n:ℝ)+b by positivity) (by linarith)
    have e := log_loss ap (show 0 < (n:ℝ)+b+1 by positivity) (by linarith)
    rw [term_mass hp, lt_div_iff₀ (by positivity)]
    apply lt_of_lt_of_le _ (near_peak ha rfl l u).1
    rw [← log_lt_iff_lt_exp (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp]
    change -(34/100:ℝ)*a + (log (n+b:ℝ) + log (n+b+1:ℝ)) < -0.33*a
    linarith
  · have bd := mass_global ha rfl (exp_pos (-0.323*a)).le
      (fun _ l u => (near_peak ha rfl l u).2)
    apply lt_of_le_of_lt (le_of_tendsto lim (Eventually.of_forall
      (partial_bound hp (exp_pos _).le bd)))
    apply exp_lt_exp.mpr
    change -0.323*(a:ℝ) < -(32/100:ℝ)*a
    linarith

theorem size_bounds {b : ℕ} (h : 10^12 ≤ b/7) : SizeBounds b := by
  obtain ⟨l,u⟩ := paperI_bounds h
  exact ⟨l,u,paperQ_bound h⟩

theorem sizes_eventually : ∀ᶠ b in atTop, SizeBounds b :=
  (eventually_ge_atTop (7*10^12)).mono fun _ h => size_bounds (by omega)

/-- Theorem A, uniformly over the full left interval and all integers. -/
theorem eventual_separation :
    ∀ᶠ b : ℕ in atTop, ∀ x : ℕ, x < b → ∀ m : ℤ,
      exp (-(99/100:ℝ)*b) < |(harmonicRat b:ℝ) - harmonicRat x - m| :=
  eventual_separation_of_forms (forms_of_bounds
    (local_eventually.mono fun b h => (local_iff b).mp h) sizes_eventually)

/-- Corollary B. No order condition on the extra denominator. -/
theorem singleton_finite : Solutions.Finite :=
  singleton_finite_of_sizes sizes_eventually

theorem singleton_finite_explicit :
    {t : ℕ × ℕ × ℕ | t.1 < t.2.1 ∧ 1 ≤ t.2.2 ∧ ∃ m : ℤ,
      harmonicRat t.2.1 - harmonicRat t.1 + 1 / (t.2.2:ℚ) = m}.Finite :=
  singleton_finite

end Erdos288.SingletonForm
