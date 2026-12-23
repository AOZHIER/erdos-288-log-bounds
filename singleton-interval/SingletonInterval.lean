import Erdos288
import Mathlib.Data.PNat.Interval
import Mathlib.Algebra.BigOperators.Intervals

/- Target statement from The Formal Conjectures Authors (Apache-2.0),
   FormalConjectures/ErdosProblems/288.lean, variant i2_card_eq_1.
   Standalone proof. No imports from the conjecture repository. -/
namespace Erdos288
namespace IntervalAudit

abbrev Endpoints := (ℕ+ × ℕ+) × ℕ+

def encode (t : Endpoints) : ℕ × ℕ × ℕ :=
  (t.1.1.val - 1, t.1.2.val, t.2.val)

def intervals : Set Endpoints :=
  {t | t.1.1 ≤ t.1.2 ∧ ∃ n : ℕ+,
    (∑ i ∈ Set.Icc t.1.1 t.1.2, ((i.val : ℚ)⁻¹)) + (t.2.val : ℚ)⁻¹ = n.val}

def triples : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 < t.2.1 ∧ 1 ≤ t.2.2 ∧ ∃ m : ℤ,
    harmonic t.2.1 - harmonic t.1 + 1 / (t.2.2 : ℚ) = m}

theorem interval_sum (a b : ℕ+) (hab : a ≤ b) :
    (∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ)) = harmonic b.val - harmonic (a.val - 1) := by
  have ha := a.pos
  change a.val ≤ b.val at hab
  unfold harmonic
  rw [← Finset.sum_Ico_eq_sub _ (by omega : a.val - 1 ≤ b.val)]
  refine Finset.sum_bij (fun i _ => i.val - 1) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h,k⟩ := Set.mem_Icc.mp (Set.mem_toFinset.mp hi)
    change a.val ≤ i.val at h
    change i.val ≤ b.val at k
    exact Finset.mem_Ico.mpr (by omega)
  · intro i _ j _ h
    have := i.pos
    have := j.pos
    apply PNat.eq
    omega
  · intro i hi
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp hi
    refine ⟨⟨i+1, by omega⟩, Set.mem_toFinset.mpr (Set.mem_Icc.mpr ?_), rfl⟩
    change a.val ≤ i+1 ∧ i+1 ≤ b.val
    omega
  · intro i _
    rw [Nat.sub_add_cancel i.pos]

theorem encode_bij : Set.BijOn encode intervals triples := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨a,b⟩,c⟩ ⟨hab,n,hn⟩
    change a ≤ b at hab
    have h := (PNat.coe_le_coe a b).mpr hab
    have := a.pos
    refine ⟨show a.val - 1 < b.val by omega, c.pos, (n.val : ℤ), ?_⟩
    change (∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ)) + (c⁻¹ : ℚ) = n.val at hn
    rw [interval_sum a b hab] at hn
    simpa only [encode, one_div, Int.cast_natCast] using hn
  · rintro ⟨⟨a,b⟩,c⟩ _ ⟨⟨d,e⟩,f⟩ _ h
    simp only [encode, Prod.mk.injEq] at h
    change a.val - 1 = d.val - 1 ∧ b.val = e.val ∧ c.val = f.val at h
    have ad : a.val = d.val := by
      simpa only [Nat.sub_add_cancel a.pos, Nat.sub_add_cancel d.pos] using
        congrArg (fun k : ℕ => k + 1) h.1
    exact Prod.ext (Prod.ext (PNat.eq ad) (PNat.eq h.2.1)) (PNat.eq h.2.2)
  · rintro ⟨x,b,c⟩ ⟨hx,hc,m,hm⟩
    change x < b at hx
    change 1 ≤ c at hc
    let A : ℕ+ := ⟨x+1, by omega⟩
    let B : ℕ+ := ⟨b, by omega⟩
    let C : ℕ+ := ⟨c, hc⟩
    have hab : A ≤ B := hx
    refine ⟨((A,B),C), ⟨hab, ?_⟩, rfl⟩
    change harmonic b - harmonic x + 1 / (c : ℚ) = m at hm
    change harmonic B.val - harmonic (A.val-1) + 1 / (c : ℚ) = m at hm
    rw [← interval_sum A B hab, one_div] at hm
    have hp : 0 < (m : ℚ) := by
      rw [← hm]
      exact add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg (fun i _ => by positivity)) (by positivity)
    have hmpos : 0 < m := by exact_mod_cast hp
    refine ⟨⟨m.toNat, by omega⟩, ?_⟩
    change (∑ i ∈ Set.Icc A B, (i⁻¹ : ℚ)) + (c:ℚ)⁻¹ = (m.toNat : ℚ)
    rw [hm, ← Int.cast_natCast, Int.toNat_of_nonneg hmpos.le]

end IntervalAudit
open IntervalAudit

theorem erdos_288.variants.i2_card_eq_1 : Set.Finite { (I, n₂) : (ℕ+ × ℕ+) × ℕ+ |
    I.1 ≤ I.2 ∧ ∃ n : ℕ+, ∑ n₁ ∈ Set.Icc I.1 I.2, (n₁⁻¹ : ℚ) + (n₂⁻¹ : ℚ) = n } := by
  change intervals.Finite
  exact Set.Finite.of_injOn encode_bij.mapsTo encode_bij.injOn
    SingletonForm.singleton_finite_harmonic

#print axioms IntervalAudit.interval_sum
#print axioms IntervalAudit.encode_bij
#print axioms erdos_288.variants.i2_card_eq_1
#print erdos_288.variants.i2_card_eq_1
end Erdos288
