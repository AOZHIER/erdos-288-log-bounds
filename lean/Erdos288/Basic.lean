import Mathlib

/- Erdős 288. Shared definitions for the six public goals.

   Sources:
   * docs/handoffs/Erdos288_dsh_20261214.md (appendix, 2026-12-14 draft)
   * review_288_20261213/Erdos288Merged.lean (earlier draft)

   This module contains definitions only; each public theorem lives in its own
   file so that the dependency order of the handoff is visible in the build. -/

namespace Erdos288.Review

def H (a b : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc a b, (n : ℚ)⁻¹

def J (c L : ℕ) : ℚ :=
  ∑ j ∈ Finset.range L, ((c : ℚ) + (j : ℚ))⁻¹

structure Sol (a b c L : ℕ) (k : ℤ) : Prop where
  ha : 1 ≤ a
  hab : a ≤ b
  hbc : b < c
  hL : 1 ≤ L
  eqn : H a b + J c L = (k : ℚ)

-- Offsets are natural numbers. All uses of seg require l,r < d and 0 < w.
def seg (d l r w : ℕ) : ℚ := H (d * w - l) (d * w + r)
def T (d l r w : ℕ) : ℚ := (d : ℚ) * seg d l r w

def PositiveOdd (w : ℕ) : Prop := 0 < w ∧ Odd w
def UnitTwo (x : ℚ) : Prop := Odd x.num ∧ Odd x.den

-- Canonical representatives 1,3,...,d-1. No inversion in a non-field.
def Matches (d l₁ r₁ l₂ r₂ u : ℕ) : Prop :=
  ∃ w₀ : ℕ, PositiveOdd w₀ ∧ w₀ < d ∧
    ∀ w : ℕ, PositiveOdd w →
      (Odd (seg d l₁ r₁ u + seg d l₂ r₂ w).den ↔ Nat.ModEq d w w₀)

def IsSign (s : ℤ) : Prop := s = 1 ∨ s = -1
def R (Q X : ℤ) : ℤ := X ^ 2 - 1 - 4 * Q
def S2 (Q : ℤ) : ℤ := 1 + 2 * Q
def S3 (Q : ℤ) : ℤ := 1 + 2 * Q - 2 * Q ^ 2
def Div2 (n : ℕ) (z : ℤ) : Prop := (2 : ℤ) ^ n ∣ z
def Exact2 (n : ℕ) (z : ℤ) : Prop := Div2 n z ∧ ¬ Div2 (n + 1) z

noncomputable def pStar (b : ℕ) : ℕ := by
  classical
  exact ∏ q ∈ (Finset.Ioc (b / 2) b).filter IsPrimePow, q

def prodTail (c L : ℕ) : ℕ := ∏ j ∈ Finset.range L, (c + j)
def HalfThreshold (b L : ℕ) : Prop :=
  max 8 (4 * L) ≤ b ∨ (L = 2 ∧ 6 ≤ b) ∨ (L = 1 ∧ 4 ≤ b)

def Xof (a b : ℕ) (k : ℤ) : ℤ :=
  k * ((H a b).den : ℤ) - (H a b).num

def scale100 : ℕ := 2 ^ 100
def F100 (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, scale100 / (j + 1)
def gap100 (b k n : ℕ) : ℤ :=
  (k : ℤ) * (scale100 : ℤ) - (F100 b : ℤ) + (F100 n : ℤ)

-- The small check excludes exactly the (R = 0, X > 2b+1) conjunction.
def SmallOK : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2048 →
    let x := Xof a b ⌈H a b⌉
    ¬ (R ((H a b).den : ℤ) x = 0 ∧ 2 * (b : ℤ) + 1 < x)

-- j is a lower-bound witness in [0,b]. Endpoints require only one test.
-- The tests rule out every gap in [0,2b+10] since F100 is increasing here.
def LargeOK : Prop :=
  ∀ b : ℕ, 2049 ≤ b → b ≤ 65536 →
    ∀ k : ℕ, 1 ≤ k → k ≤ F100 b / scale100 + 1 →
      ∃ j : ℕ, j ≤ b ∧
        (∀ i : ℕ, j = i + 1 → gap100 b k i < 0) ∧
        (j < b → 2 * (b : ℤ) + 10 < gap100 b k j)

end Erdos288.Review
