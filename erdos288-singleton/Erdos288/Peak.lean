import Erdos288.Series

namespace Erdos288.SingletonForm
open Finset Real

/-- Weight chosen so that the reciprocal majorant telescopes. -/
noncomputable def mass (b n : ℕ) : ℝ :=
  let a := b/7
  (n+b:ℝ) * (n.choose a:ℝ) * ((n+(b-3*a)).choose (b-6*a-1):ℝ) / ((n+b).choose b:ℝ)

theorem term_mass {b : ℕ} (hb : 0 < b) (n : ℕ) :
    term b n = mass b n / (((n:ℝ)+b)*((n:ℝ)+b+1)) := by
  have c : 0 < (n+b).choose b := Nat.choose_pos (by omega)
  unfold term mass
  dsimp only
  field_simp

private theorem choose_next {n k : ℕ} (h : k ≤ n) :
    ((n+1).choose k:ℝ) * ((n:ℝ)+1-k) = (n.choose k:ℝ) * (n+1:ℝ) := by
  have t := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq n k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : k ≤ n+1),Nat.cast_add_one] at t
  exact t.symm

theorem mass_ratio {b n a : ℕ} (hb : 7 ≤ b) (h : a = b/7) (hn : a ≤ n) :
    mass b (n+1)*(((n:ℝ)+1-a)*(n+3*(a:ℝ)+2)*(n+b:ℝ)) =
    mass b n * (((n:ℝ)+1)^2*((n:ℝ)+b-3*a+1)) := by
  let g := b-6*a-1
  let t := n+(b-3*a)
  have h1 := choose_next hn
  have h2 := choose_next (show g ≤ t by unfold g t; omega)
  have h3 := choose_next (show b ≤ n+b by omega)
  have eq : (t:ℝ)+1-g = (n:ℝ)+3*a+2 := by
    unfold t g
    rw [Nat.cast_add, Nat.cast_sub (by omega : 3*a ≤ b), Nat.cast_sub (by omega : 1 ≤ b-6*a),
      Nat.cast_sub (by omega : 6*a ≤ b)]
    push_cast
    ring
  rw [eq] at h2
  have eq' : (t:ℝ)+1 = (n:ℝ)+b-3*a+1 := by
    unfold t
    rw [Nat.cast_add,Nat.cast_sub (by omega : 3*a ≤ b)]
    push_cast
    ring
  rw [eq'] at h2
  rw [Nat.cast_add,show (n:ℝ)+b+1-b = n+1 by ring] at h3
  have c1 : 0 < (n+b+1).choose b := Nat.choose_pos (by omega)
  have c2 : 0 < (n+b).choose b := Nat.choose_pos (by omega)
  unfold mass
  dsimp only
  rw [← h,show n+1+(b-3*a) = t+1 by unfold t; omega,
    show n+1+b = n+b+1 by omega, Nat.cast_add_one,show (n:ℝ)+1+b = n+b+1 by ring]
  change _ * ((n+1).choose a:ℝ) * ((t+1).choose g:ℝ) / _ * _ =
    _ * (n.choose a:ℝ) * (t.choose g:ℝ) / _ * _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
  have d := congrArg₂ (· * ·) h1 h2
  calc
    _ = (((n+1).choose a:ℝ) * ((n:ℝ)+1-a) * (((t+1).choose g:ℝ) * (n+3*(a:ℝ)+2))) *
        (((n+b).choose b:ℝ) * (n+b+1:ℝ)) * (n+b:ℝ) := by ring
    _ = _ := by rw [d,← h3]; ring


private theorem direction {a b t : ℝ} (ha : 10^12 ≤ a)
    (hl : 7*a ≤ b) (hu : b ≤ 7*a+6) (ht : 0 ≤ t) :
    let R := t^2*(t+b-3*a)
    let L := (t-a)*(t+3*a+1)*(t+b-1)
    (t ≤ 1.22591*a → L ≤ R) ∧ (1.2261*a ≤ t → R ≤ L) := by
  dsimp only
  have ap : 0 < a := by linarith
  have r : 0 ≤ b-7*a := by linarith
  have rr : 0 ≤ 6-(b-7*a) := by linarith
  constructor
  · intro h
    have q : 0.0007*a^2 ≤ 21*a^2-11*a*t-5*t^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 11*a+5*(1.22591*a+t) by positivity)]
    have small : 0 ≤ 0.0007*a^3+4*a^2-a-(16*a+5)*t := by
      have m : 100*a^2 ≤ 0.0007*a^3 := by
        nlinarith [mul_nonneg (show 0 ≤ 0.0007*a-100 by linarith) (sq_nonneg a)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 16*a+5 by positivity)]
    linarith only [small,mul_le_mul_of_nonneg_left q ap.le,
      mul_nonneg r (show 0 ≤ 3*a^2+a by positivity),
      mul_nonneg rr (show 0 ≤ (2*a+1)*t by positivity)]
  · intro h
    have q : 21*a^2-11*a*t-5*t^2 ≤ -0.003*a^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 11*a+5*(1.2261*a+t) by positivity)]
    have m : 100*a^2 ≤ 0.003*a^3 := by
      nlinarith [mul_nonneg (show 0 ≤ 0.003*a-100 by linarith) (sq_nonneg a)]
    have small : -0.003*a^3+22*a^2+5*a ≤ 0 := by nlinarith
    linarith only [small,mul_le_mul_of_nonneg_left q ap.le,
      mul_nonneg rr (show 0 ≤ 3*a^2+a by positivity),
      mul_nonneg r (show 0 ≤ (2*a+1)*t by positivity),
      mul_nonneg (show 0 ≤ 4*a-1 by linarith) ht]

private theorem mass_step {b a n : ℕ} (ha : 10^12 ≤ a) (h : a = b/7) (hn : a ≤ n) :
    (100000*(n+1) ≤ 122591*a → mass b n ≤ mass b (n+1)) ∧
    (12261*a ≤ 10000*(n+1) → mass b (n+1) ≤ mass b n) := by
  have ta : (10:ℝ)^12 ≤ a := by exact_mod_cast ha
  have hb : 7 ≤ b := by omega
  have tb : (7:ℝ)*a ≤ b := by exact_mod_cast (show 7*a ≤ b by omega)
  have ub : (b:ℝ) ≤ 7*a+6 := by exact_mod_cast (show b ≤ 7*a+6 by omega)
  have dir := direction ta tb ub (show (0:ℝ) ≤ n+1 by positivity)
  have ratio := mass_ratio hb h hn
  have hn' : (a:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < ((n:ℝ)+1-a)*(n+3*(a:ℝ)+2)*(n+b:ℝ) := by
    have : 0 < (n:ℝ)+1-a := by linarith
    positivity
  have mass0 : 0 ≤ mass b n := by unfold mass; dsimp only; positivity
  have l : ((n:ℝ)+1-a)*(n+1+3*(a:ℝ)+1)*(n+1+b-1:ℝ) =
      ((n:ℝ)+1-a)*(n+3*(a:ℝ)+2)*(n+b:ℝ) := by ring
  dsimp only at dir
  rw [l,show (n:ℝ)+1+b-3*a = n+b-3*a+1 by ring] at dir
  constructor <;> intro ht <;> apply (mul_le_mul_iff_of_pos_right pos).mp <;>
    rw [ratio] <;> apply mul_le_mul_of_nonneg_left _ mass0
  · apply dir.1
    have z : (100000:ℝ)*(n+1) ≤ 122591*a := by exact_mod_cast ht
    linarith
  · apply dir.2
    have z : (12261:ℝ)*a ≤ 10000*(n+1) := by exact_mod_cast ht
    linarith


/-- Only the narrow peak interval needs a numerical bound, even for the infinite tail. -/
theorem mass_global {a b : ℕ} {B : ℝ} (ha : 10^12 ≤ a) (h : a = b/7) (pos : 0 ≤ B)
    (bd : ∀ n : ℕ, 12259*a ≤ 10000*n → 10000*n ≤ 12261*a → mass b n ≤ B)
    (n : ℕ) : mass b n ≤ B := by
  by_cases hn : n < a
  · unfold mass
    simp [Nat.choose_eq_zero_of_lt (show n < b/7 by omega),pos]
  by_cases small : n ≤ 12259*a/10000+1
  · induction small using Nat.decreasingInduction with
    | self => exact bd _ (by omega) (by omega)
    | of_succ i hi ih =>
      exact ((mass_step ha h (by omega : a ≤ i)).1 (by omega)).trans (ih (by omega))
  by_cases big : 12261*a/10000 ≤ n
  · induction n, big using Nat.le_induction with
    | base => exact bd _ (by omega) (by omega)
    | succ i hi ih =>
      exact ((mass_step ha h (by omega : a ≤ i)).2 (by omega)).trans (ih (by omega) (by omega))
  exact bd _ (by omega) (by omega)

end Erdos288.SingletonForm
