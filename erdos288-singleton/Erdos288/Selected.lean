import Erdos288.Local

namespace Erdos288.SingletonForm
open Finset

private def hit (a p : ℕ) (i : Fin 5) (j : ℕ) : Prop :=
  ⌊leftRate i j * a⌋₊ < p ∧ p ≤ ⌊rightRate i j * a⌋₊

private theorem bounds {a p j : ℕ} {i : Fin 5} (h : hit a p i j) :
    a / p = j ∧
    (lower i + 1/10000) * (p:ℝ) ≤ (a % p : ℕ) ∧
    ((a % p : ℕ):ℝ) < (upper i - 1/10000) * p := by
  have lim : 0 < lower i + 1/10000 ∧ lower i + 1/10000 < upper i - 1/10000 ∧
      upper i - 1/10000 < 1 := by fin_cases i <;> norm_num [upper,lower]
  have pp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) h.1
  have l : 0 < (j:ℝ) + lower i + 1/10000 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have r : 0 < (j:ℝ) + upper i - 1/10000 := by linarith
  unfold hit leftRate rightRate at h
  rw [one_div (_ + upper i - _), inv_mul_eq_div, one_div (_ + lower i + _), inv_mul_eq_div,
    Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity),
    div_lt_iff₀ r, le_div_iff₀ l] at h
  have pos : (0:ℝ) < p := by positivity
  have eq : a / p = j := Nat.div_eq_of_lt_le
    (by exact_mod_cast (show (j:ℝ)*p ≤ a by nlinarith [mul_pos lim.1 pos]))
    (by exact_mod_cast (show (a:ℝ) < (j+1:ℝ)*p by nlinarith [lim.2.2]))
  have t := Nat.div_add_mod a p
  rw [eq] at t
  have tt : (p:ℝ)*j + (a%p:ℕ) = a := by exact_mod_cast t
  exact ⟨eq,by linarith,by linarith⟩

private theorem row {a p : ℕ} (i : Fin 5) :
    ∑ j ∈ range 32, (if ⌊leftRate i j * a⌋₊ < p ∧ p ≤ ⌊rightRate i j * a⌋₊ then 1 else 0 : ℕ) =
    if a/p < 32 ∧ ⌊leftRate i (a/p) * a⌋₊ < p ∧ p ≤ ⌊rightRate i (a/p) * a⌋₊ then 1 else 0 := by
  by_cases ht : a/p < 32
  · rw [sum_eq_single_of_mem (a/p) (mem_range.mpr ht)]
    · simp [ht]
    · intro j _ ne
      exact ite_eq_right (fun h => ne (bounds (i := i) (a := a) (p := p) (j := j) h).1.symm)
  · rw [ite_eq_right (by tauto)]
    exact sum_eq_zero fun j hj => ite_eq_right fun h => ht ((bounds (i := i) (a := a) (p := p)
      (j := j) h).1.symm ▸ mem_range.mp hj)

/-- Arithmetic data used by the block calculations. -/
def Rows (p u e w z v s : ℕ) : Prop :=
  (s = 1 ∧ u+e < v ∧ p-1 ≤ w+e+u ∧ z = (w+e)%p) ∨
  (s = 1 ∧ z < e ∧ (v ≤ z ∨ p-1-u ≤ z)) ∨
  (s = 2 ∧ v < z ∧ z < e ∧ v < w ∧ p-1-u ≤ z ∧
    z-v = e-1-z ∧ 2*(z-v) < p-1-u)

private theorem selected {a p : ℕ} (hp : 0 < p) (hm : 0 < multiplicity a p) :
    a/p < 32 ∧
    let u := a%p
    let s := multiplicity a p
    (s = 1 ∧ 2001*p ≤ 10000*u ∧ 70000*u ≤ 19993*p) ∨
    (s = 1 ∧ 4001*p ≤ 10000*u ∧ 70000*u ≤ 29993*p) ∨
    ((s = 1 ∨ s = 2 ∧ 6001*p ≤ 10000*u) ∧ 40007*p ≤ 70000*u ∧ 30000*u ≤ 19997*p) ∨
    (s = 1 ∧ 8001*p ≤ 10000*u ∧ 10000*u ≤ 9999*p) := by
  let f (i : Fin 5) := if a/p < 32 ∧ ⌊leftRate i (a/p) * a⌋₊ < p ∧
    p ≤ ⌊rightRate i (a/p) * a⌋₊ then 1 else 0
  have eq : multiplicity a p = f 0 + f 1 + f 2 + f 3 + f 4 := by
    unfold multiplicity
    simp_rw [row (a := a) (p := p)]
    exact Fin.sum_univ_five f
  have h (i : Fin 5) : f i = 0 ∨ (f i = 1 ∧ a/p < 32 ∧
      (lower i + 1/10000) * (p:ℝ) ≤ (a%p:ℕ) ∧
      ((a%p:ℕ):ℝ) < (upper i - 1/10000) * p) := by
    unfold f
    split_ifs with h
    · exact Or.inr ⟨rfl,h.1,(bounds (a := a) (p := p) (j := a/p) (i := i) h.2).2⟩
    · exact Or.inl rfl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  norm_num [lower,upper] at h0 h1 h2 h3 h4
  have u0 : f 0 = 0 ∨ f 0 = 1 ∧ a/p < 32 ∧ 2001*p ≤ 10000*(a%p) ∧ 70000*(a%p) ≤ 19993*p := by
    rcases h0 with h0|⟨e,t,l,r⟩
    · exact .inl h0
    exact .inr ⟨e,t,by exact_mod_cast (show 2001*(p:ℝ) ≤ 10000*(a%p:ℕ) by linarith),
      by exact_mod_cast (show 70000*((a%p:ℕ):ℝ) ≤ 19993*p by linarith)⟩
  have u1 : f 1 = 0 ∨ f 1 = 1 ∧ a/p < 32 ∧ 4001*p ≤ 10000*(a%p) ∧ 70000*(a%p) ≤ 29993*p := by
    rcases h1 with h1|⟨e,t,l,r⟩
    · exact .inl h1
    exact .inr ⟨e,t,by exact_mod_cast (show 4001*(p:ℝ) ≤ 10000*(a%p:ℕ) by linarith),
      by exact_mod_cast (show 70000*((a%p:ℕ):ℝ) ≤ 29993*p by linarith)⟩
  have u2 : f 2 = 0 ∨ f 2 = 1 ∧ a/p < 32 ∧ 40007*p ≤ 70000*(a%p) ∧ 30000*(a%p) ≤ 19997*p := by
    rcases h2 with h2|⟨e,t,l,r⟩
    · exact .inl h2
    exact .inr ⟨e,t,by exact_mod_cast (show 40007*(p:ℝ) ≤ 70000*(a%p:ℕ) by linarith),
      by exact_mod_cast (show 30000*((a%p:ℕ):ℝ) ≤ 19997*p by linarith)⟩
  have u3 : f 3 = 0 ∨ f 3 = 1 ∧ a/p < 32 ∧ 6001*p ≤ 10000*(a%p) ∧ 30000*(a%p) ≤ 19997*p := by
    rcases h3 with h3|⟨e,t,l,r⟩
    · exact .inl h3
    exact .inr ⟨e,t,by exact_mod_cast (show 6001*(p:ℝ) ≤ 10000*(a%p:ℕ) by linarith),
      by exact_mod_cast (show 30000*((a%p:ℕ):ℝ) ≤ 19997*p by linarith)⟩
  have u4 : f 4 = 0 ∨ f 4 = 1 ∧ a/p < 32 ∧ 8001*p ≤ 10000*(a%p) ∧ 10000*(a%p) ≤ 9999*p := by
    rcases h4 with h4|⟨e,t,l,r⟩
    · exact .inl h4
    exact .inr ⟨e,t,by exact_mod_cast (show 8001*(p:ℝ) ≤ 10000*(a%p:ℕ) by linarith),
      by exact_mod_cast (show 10000*((a%p:ℕ):ℝ) ≤ 9999*p by linarith)⟩
  clear h h0 h1 h2 h3 h4
  dsimp only
  omega

private theorem remainder {n p t q : ℕ} (he : n = q*p+t) (ht : t < p) : n%p = t := by
  rw [he,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht]

/-- All selected primes eventually satisfy the cutoff and exactly the row conditions.
The last clause isolates primes absent from the clearing LCM. -/
theorem selected_rows {b p : ℕ} (hb : 224000224 ≤ b) (hp : p.Prime)
    (hm : 0 < multiplicity (b/7) p) :
    let a := b/7
    10^6 < p ∧ b+a < p^2 ∧
    Rows p (a%p) ((b-6*a-1)%p) ((3*a)%p) ((b-3*a-1)%p) (b%p) (multiplicity a p) ∧
    (3*a < p → multiplicity a p = 1 ∧ p ≤ b ∧ b < 2*p ∧ p ≤ b-2*a) := by
  let a := b/7
  let j := a/p
  let u := a%p
  let r := b%7
  have ha : a = j*p+u := by rw [mul_comm]; exact (Nat.div_add_mod a p).symm
  have hr : b = 7*a+r := (Nat.div_add_mod b 7).symm
  have hr' : r ≤ 6 := by unfold r; omega
  obtain ⟨hj,hh⟩ := selected (a := a) hp.pos hm
  have lt : a < 32*p := (Nat.div_lt_iff_lt_mul hp.pos).mp hj
  have big : 10^6 < p := by unfold a at lt; omega
  have hu : u ≤ a := Nat.mod_le _ _
  dsimp only at hh ⊢
  change 10^6 < p ∧ b+a < p^2 ∧ Rows p u ((b-6*a-1)%p) ((3*a)%p)
    ((b-3*a-1)%p) (b%p) (multiplicity a p) ∧ (3*a < p → multiplicity a p = 1 ∧ p ≤ b ∧ b < 2*p ∧ p ≤ b-2*a)
  refine ⟨big,by nlinarith [show 256*p+6 < p^2 by nlinarith],?_⟩
  have hE : 1 ≤ u+r ∧ u+r-1 < p := by unfold u; omega
  have eg : (b-6*a-1)%p = u+r-1 := remainder (q := j) (by omega) hE.2
  rw [eg]
  have zw : (b-3*a-1)%p = ((3*a)%p+(u+r-1))%p := by
    rw [← eg, ← Nat.add_mod, show 3*a+(b-6*a-1) = b-3*a-1 by omega]
  rcases hh with ⟨s,l,h⟩|⟨s,l,h⟩|⟨s,l,h⟩|⟨s,l,h⟩
  · have q := section3_zone_I1 big hr' l h
    dsimp only at q
    have short : 3*a < p → u = a := fun h => Nat.mod_eq_of_lt (by omega)
    have ev : b%p = 7*u+r-p := remainder (q := 7*j+1) (by rw [add_mul,mul_assoc]; unfold u at *; omega)
      (by unfold u; omega)
    have ew : (3*a)%p = 3*u := remainder (q := 3*j) (by rw [ha]; ring) (by unfold u; omega)
    refine ⟨Or.inl ⟨s,?_,?_,zw⟩,?_⟩ <;> unfold u at * <;> omega
  · have q := section3_zone_I2 big hr' l h
    dsimp only at q
    have ev : b%p = 7*u+r-2*p := remainder (q := 7*j+2)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    have ew : (3*a)%p = 3*u-p := remainder (q := 3*j+1)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    refine ⟨Or.inl ⟨s,?_,?_,zw⟩,?_⟩ <;> unfold u at * <;> omega
  · have q := section3_zone_II_III big hr' l h
    dsimp only at q
    have ev : b%p = 7*u+r-4*p := remainder (q := 7*j+4)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    have ew : (3*a)%p = 3*u-p := remainder (q := 3*j+1)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    have ez : (b-3*a-1)%p = 4*u+r-1-2*p := remainder (q := 4*j+2)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    unfold Rows; unfold u at *
    omega
  · have q := section3_zone_IV big hr' l h
    dsimp only at q
    have ez : (b-3*a-1)%p = 4*u+r-1-3*p := remainder (q := 4*j+3)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    unfold Rows; unfold u at *
    omega

end Erdos288.SingletonForm
