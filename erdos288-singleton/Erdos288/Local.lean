import Erdos288.Assembly

namespace Erdos288.SingletonForm
open Filter

noncomputable def multiplicity (a p : ℕ) : ℕ :=
  ∑ i : Fin 5, ∑ j ∈ Finset.range 32,
    if ⌊leftRate i j * a⌋₊ < p ∧ p ≤ ⌊rightRate i j * a⌋₊ then 1 else 0

private theorem primorial_count (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (primorial n).factorization p = if p ≤ n then 1 else 0 := by
  split_ifs with h
  · have hi := (Nat.squarefree_iff_factorization_le_one (primorial_ne_zero n)).mp
      (squarefree_primorial n) p
    have lo := hp.factorization_pos_of_dvd (primorial_ne_zero n) (hp.dvd_primorial_iff.mpr h)
    omega
  · exact Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_primorial_iff.mp h)

private theorem band_div (a : ℕ) (i : Fin 5) (j : ℕ) :
    primorial ⌊leftRate i j * a⌋₊ ∣ primorial ⌊rightRate i j * a⌋₊ := by
  apply primorial_dvd_primorial
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold leftRate rightRate
  apply one_div_le_one_div_of_le
  · fin_cases i <;> norm_num [lower] <;> positivity
  · fin_cases i <;> norm_num [lower, upper] <;> linarith

theorem commonFactor_ne_zero (a : ℕ) : commonFactor a ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  intro h
  have he := Nat.div_mul_cancel (band_div a i j)
  unfold band at h
  rw [h,zero_mul] at he
  exact primorial_ne_zero _ he.symm

theorem multiplicity_eq (a : ℕ) {p : ℕ} (hp : p.Prime) :
    (commonFactor a).factorization p = multiplicity a p := by
  unfold commonFactor multiplicity
  have hn := Finset.prod_ne_zero_iff.mp (commonFactor_ne_zero a)
  rw [Nat.factorization_prod_apply hn]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.factorization_prod_apply (Finset.prod_ne_zero_iff.mp (hn i hi))]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold band
  rw [Nat.factorization_div (band_div a i j), Finsupp.tsub_apply,
    primorial_count _ hp, primorial_count _ hp]
  split_ifs <;> omega

theorem commonFactor_dvd_iff {a : ℕ} {z : ℤ} :
    (commonFactor a : ℤ) ∣ z ↔
      ∀ p : ℕ, p.Prime → 0 < multiplicity a p → (p : ℤ) ^ multiplicity a p ∣ z := by
  constructor
  · intro h p hp _
    have hd : p ^ multiplicity a p ∣ commonFactor a :=
      (hp.pow_dvd_iff_le_factorization (commonFactor_ne_zero a)).mpr (multiplicity_eq a hp).ge
    exact dvd_trans (by exact_mod_cast hd : (p : ℤ) ^ multiplicity a p ∣ (commonFactor a : ℤ)) h
  · intro h
    apply Int.natCast_dvd.mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hk
    have he := (hp.pow_dvd_iff_le_factorization (commonFactor_ne_zero a)).mp hk
    rw [multiplicity_eq a hp] at he
    by_cases h0 : k = 0
    · simp [h0]
    have hd := h p hp (by omega)
    rw [← Nat.cast_pow] at hd
    exact dvd_trans (pow_dvd_pow _ he) (Int.natCast_dvd.mp hd)

def LocalDivisibility (b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 0 < multiplicity (b/7) p →
    (p : ℤ) ^ multiplicity (b/7) p ∣ paperQ b ∧
    (p : ℤ) ^ multiplicity (b/7) p ∣ (cleared b).num

theorem local_iff (b : ℕ) : LocalDivisibility b ↔ Divisibility b := by
  unfold LocalDivisibility Divisibility
  rw [commonFactor_dvd_iff, commonFactor_dvd_iff]
  exact ⟨fun h => ⟨fun p hp hm => (h p hp hm).1, fun p hp hm => (h p hp hm).2⟩,
    fun h p hp hm => ⟨h.1 p hp hm, h.2 p hp hm⟩⟩

theorem singleton_finite_of_local_bounds (localDvd : ∀ᶠ b in atTop, LocalDivisibility b)
    (sizes : ∀ᶠ b in atTop, SizeBounds b) : Solutions.Finite :=
  singleton_finite_of_bounds (localDvd.mono fun b h => (local_iff b).mp h) sizes

end Erdos288.SingletonForm
