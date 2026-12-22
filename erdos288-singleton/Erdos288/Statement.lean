import Erdos288.Size
import Mathlib.NumberTheory.Harmonic.Defs

namespace Erdos288.SingletonForm
open Filter

theorem harmonicRat_eq_harmonic (n : ℕ) : harmonicRat n = harmonic n := by
  simp [harmonicRat, harmonic, one_div]

/-- The full positive singleton statement in Mathlib notation. -/
theorem singleton_finite_harmonic :
    {t : ℕ × ℕ × ℕ | t.1 < t.2.1 ∧ 1 ≤ t.2.2 ∧ ∃ m : ℤ,
      harmonic t.2.1 - harmonic t.1 + 1 / (t.2.2:ℚ) = m}.Finite := by
  simpa only [harmonicRat_eq_harmonic] using singleton_finite_explicit

theorem separation_harmonic :
    ∀ᶠ b : ℕ in atTop, ∀ x : ℕ, x < b → ∀ m : ℤ,
      Real.exp (-(99/100:ℝ)*b) < |(harmonic b:ℝ) - harmonic x - m| := by
  simpa only [harmonicRat_eq_harmonic] using eventual_separation

end Erdos288.SingletonForm
