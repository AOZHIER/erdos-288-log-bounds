import Erdos288

open Filter

-- Independent signatures use only Mathlib's harmonic numbers.
example :
    {t : ℕ × ℕ × ℕ | t.1 < t.2.1 ∧ 1 ≤ t.2.2 ∧
      ∃ m : ℤ, harmonic t.2.1 - harmonic t.1 + 1 / (t.2.2 : ℚ) = (m : ℚ)}.Finite :=
  Erdos288.SingletonForm.singleton_finite_harmonic

example :
    ∀ᶠ b : ℕ in atTop, ∀ x : ℕ, x < b → ∀ m : ℤ,
      Real.exp (-(99/100:ℝ) * b) <
        |(harmonic b : ℝ) - (harmonic x : ℝ) - (m : ℝ)| :=
  Erdos288.SingletonForm.separation_harmonic

#check Erdos288.SingletonForm.singleton_finite_harmonic
#check Erdos288.SingletonForm.separation_harmonic
#print axioms Erdos288.SingletonForm.singleton_finite_harmonic
#print axioms Erdos288.SingletonForm.separation_harmonic
#print Erdos288.SingletonForm.Solutions
#print harmonic
