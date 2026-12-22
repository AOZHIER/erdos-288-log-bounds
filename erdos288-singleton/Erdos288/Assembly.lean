import Erdos288.Bands

namespace Erdos288.SingletonForm
open Filter

def paperQ (b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (3*(b/7)+1), residueCoeff b i

/-- The second sum indexes the right poles by j = b - i. -/
def paperP (b : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (3*(b/7)+1), (residueCoeff b i : ℚ) * harmonicRat i) +
  ∑ j ∈ Finset.range (3*(b/7)+1),
    (residueCoeff b (b-j) : ℚ) * (harmonicRat (b-j) - harmonicRat b)

def cleared (b : ℕ) : ℚ := (Nat.lcmUpto (3*(b/7)) : ℚ) * paperP b

private theorem int_sum {s : Finset ℕ} {f : ℕ → ℚ}
    (h : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ z : ℤ, ∑ i ∈ s, f i = z := by
  choose! z hz using h
  refine ⟨∑ i ∈ s, z i, ?_⟩
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl hz

private theorem right_clear {b j : ℕ} (hj : j ≤ 3*(b/7)) :
    ∃ z : ℤ, (Nat.lcmUpto (3*(b/7)) : ℚ) * ((residueCoeff b (b-j) : ℚ) *
      (harmonicRat (b-j) - harmonicRat b)) = z := by
  let a := b/7
  let D := Nat.lcmUpto (3*a)
  let w : ℤ := (-1 : ℤ) ^ (b-j+a) * (Nat.choose (b-j+a) a : ℤ) *
    zChoose ((b : ℤ) - 3 * (a : ℤ) - 1 - ((b-j : ℕ) : ℤ)) (b-6*a-1)
  have he : residueCoeff b (b-j) = w * (Nat.choose b j : ℤ) := by
    unfold residueCoeff w a
    dsimp only
    rw [Nat.choose_symm (by omega : j ≤ b)]
    ring
  have hc : ∃ z : ℤ, (D:ℚ) * ((Nat.choose b j : ℚ) *
      (harmonicRat b - harmonicRat (b-j))) = z := by
    rw [vandermonde_harmonic_clearing b j (by omega), Finset.mul_sum]
    apply int_sum
    intro l hl
    obtain ⟨hl1,hlj⟩ := Finset.mem_Icc.mp hl
    have hd : l ∣ D := Finset.dvd_lcm (f := id)
      (Finset.mem_Icc.mpr ⟨hl1,hlj.trans hj⟩)
    obtain ⟨d,hd⟩ := hd
    refine ⟨(d : ℤ) * (-1) ^ (l-1) * (Nat.choose b (j-l) : ℤ), ?_⟩
    rw [hd]
    push_cast
    field_simp
  obtain ⟨z,hz⟩ := hc
  refine ⟨-w*z, ?_⟩
  rw [he]
  push_cast
  rw [← hz]
  unfold D a
  ring

theorem cleared_integral (b : ℕ) : ∃ z : ℤ, cleared b = z := by
  unfold cleared paperP
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have left : ∃ z : ℤ, (∑ i ∈ Finset.range (3*(b/7)+1),
      (Nat.lcmUpto (3*(b/7)) : ℚ) * ((residueCoeff b i : ℚ) * harmonicRat i)) = z := by
    apply int_sum
    intro i hi
    obtain ⟨d,hd⟩ := lcm_mul_harmonicRat_isInt (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    refine ⟨residueCoeff b i * d, ?_⟩
    rw [Int.cast_mul, ← hd]
    unfold Nat.lcmUpto
    ring
  obtain ⟨l,hl⟩ := left
  obtain ⟨r,hr⟩ := int_sum (s := Finset.range (3*(b/7)+1))
    (f := fun j => (Nat.lcmUpto (3*(b/7)) : ℚ) * ((residueCoeff b (b-j) : ℚ) *
      (harmonicRat (b-j) - harmonicRat b)))
    (fun j hj => right_clear (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  exact ⟨l+r, by rw [hl,hr,Int.cast_add]⟩

noncomputable def paperI (b : ℕ) : ℝ :=
  (paperQ b : ℝ) * (harmonicRat b : ℝ) - (paperP b : ℝ)

/-- The two remaining arithmetic requirements for the concrete coefficients. -/
def Divisibility (b : ℕ) : Prop :=
  (commonFactor (b/7) : ℤ) ∣ paperQ b ∧
  (commonFactor (b/7) : ℤ) ∣ (cleared b).num

/-- The remaining analytic inequalities, with the actual finite sums fixed. -/
def SizeBounds (b : ℕ) : Prop :=
  let a : ℝ := ↑(b/7 : ℕ)
  Real.exp (-(34/100 : ℝ)*a) < paperI b ∧ paperI b < Real.exp (-(32/100 : ℝ)*a) ∧
    |(paperQ b : ℝ)| < Real.exp (655/100*a)

theorem forms_of_bounds (divs : ∀ᶠ b in atTop, Divisibility b)
    (sizes : ∀ᶠ b in atTop, SizeBounds b) : ∀ᶠ b in atTop, FormAt b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lcm_estimate.and commonFactor_growth)
  filter_upwards [divs, sizes, eventually_ge_atTop (7*N)] with b hd hs hb
  obtain ⟨d,g⟩ := hN (b/7) (by omega)
  have gp : 0 < commonFactor (b/7) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, Real.log_zero] at g
    exact (by positivity : (0:ℝ) ≤ 270/100 * (↑(b/7 : ℕ) : ℝ)).not_gt g
  obtain ⟨z,hz⟩ := cleared_integral b
  obtain ⟨hq,hp⟩ := hd
  rw [hz, Rat.num_intCast] at hp
  obtain ⟨t,ht⟩ := hp
  refine ⟨commonFactor (b/7), paperQ b, paperP b, paperI b, Nat.lcmUpto_pos _, gp,
    rfl,hq,⟨t,?_⟩,hs.1,hs.2.1,hs.2.2,g,d⟩
  change cleared b = _
  rw [hz,ht]
  push_cast
  rfl

theorem singleton_finite_of_bounds (divs : ∀ᶠ b in atTop, Divisibility b)
    (sizes : ∀ᶠ b in atTop, SizeBounds b) : Solutions.Finite :=
  finite_of_forms (forms_of_bounds divs sizes)

end Erdos288.SingletonForm
