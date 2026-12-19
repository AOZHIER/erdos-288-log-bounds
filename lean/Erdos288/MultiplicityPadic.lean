import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Erdős Problem #288 — Quadratic Formal Vanishing-Order Bound (Hart E1-J5, Tier 3 Certified)

Zero-`sorry`, standard-axiom Lean 4 formalization of `docs/E288_Multiplicity_20261218.md`:
for every `d ≥ 1` and every prime `p > d + 1` (writing `e = p - 1`), let
  `S_*(X) = -∑_{n ≥ 1} (B_n(1/2) / n) X^n`,  `Φ(X) = exp(S_*(X))`.
Then the `(d+1)(d+2)/2 × (d+1)(d+2)/2` rational matrix
  `A_{(r,k),(i,j)} = p^k * [X^{r + k*e}] (X^i * (Φ(X) - 1)^j)`  (`r + k ≤ d`, `i + j ≤ d`)
is `p`-integral and reduces modulo `p` to a lower-triangular matrix over `ZMod p` with
diagonal entries `(-1)^k ≠ 0`. Hence `det A ≠ 0` over `ℚ` and over every field `K` of
characteristic `0` (in particular `ℂ`).

Consequently, every nonzero polynomial `Q(X, Y) = ∑_{i+j ≤ d} q_{i,j} X^i (Y - 1)^j`
over any characteristic-0 field `K` has a nonzero `X^m` coefficient in `Q(X, Φ(X))` at some
degree `m ≤ d * (p - 1)` (so shifted order `m - d ≤ d * (p - 2)`). By Bertrand's postulate
there exists a prime `p` with `d + 1 < p ≤ 2*d + 1`, giving `m ≤ 2 * d ^ 2` and shifted
vanishing order `m - d ≤ d * (2 * d - 1) < 2 * d ^ 2`.
-/

open scoped BigOperators
open Finset

namespace Erdos288.Multiplicity

/-! ## Section 1: `p`-Integrality, Valuation Bounds, and `modP : ℚ → ZMod p` -/

/-- `q : ℚ` is `p`-integral (`v_p(q) ≥ 0`), expressed cleanly without `q = 0` edge cases. -/
def IsPInt (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

/-- `q : ℚ` has `p`-adic valuation at least `-k`: `p^k * q` is `p`-integral. -/
def HasValGeNeg (p k : ℕ) (q : ℚ) : Prop := IsPInt p ((p : ℚ) ^ k * q)

/-- Reduction of a `p`-integral rational modulo `p` into `ZMod p`. -/
noncomputable def modP (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p)⁻¹)

lemma isPInt_zero (p : ℕ) [hp : Fact p.Prime] : IsPInt p 0 := by
  simpa [IsPInt] using hp.out.not_dvd_one

lemma isPInt_one (p : ℕ) [hp : Fact p.Prime] : IsPInt p 1 := by
  simpa [IsPInt] using hp.out.not_dvd_one

lemma isPInt_natCast (p n : ℕ) [hp : Fact p.Prime] : IsPInt p (n : ℚ) := by
  simpa [IsPInt] using hp.out.not_dvd_one

lemma isPInt_intCast (p : ℕ) (n : ℤ) [hp : Fact p.Prime] : IsPInt p (n : ℚ) := by
  simpa [IsPInt] using hp.out.not_dvd_one

lemma isPInt_neg {p : ℕ} {q : ℚ} (hq : IsPInt p q) : IsPInt p (-q) := by
  simpa [IsPInt] using hq

lemma isPInt_add {p : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : IsPInt p q₁) (h2 : IsPInt p q₂) : IsPInt p (q₁ + q₂) := by
  intro hdvd
  have hmul : p ∣ q₁.den * q₂.den := dvd_trans hdvd (Rat.add_den_dvd q₁ q₂)
  rcases hp.out.dvd_mul.mp hmul with h | h
  · exact h1 h
  · exact h2 h

lemma isPInt_sub {p : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : IsPInt p q₁) (h2 : IsPInt p q₂) : IsPInt p (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact isPInt_add h1 (isPInt_neg h2)

lemma isPInt_mul {p : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : IsPInt p q₁) (h2 : IsPInt p q₂) : IsPInt p (q₁ * q₂) := by
  intro hdvd
  have hmul : p ∣ q₁.den * q₂.den := dvd_trans hdvd (Rat.mul_den_dvd q₁ q₂)
  rcases hp.out.dvd_mul.mp hmul with h | h
  · exact h1 h
  · exact h2 h

lemma isPInt_pow {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq : IsPInt p q) (n : ℕ) :
    IsPInt p (q ^ n) := by
  induction n with
  | zero => simpa using isPInt_one p
  | succ k ih => rw [pow_succ]; exact isPInt_mul ih hq

lemma isPInt_sum {ι : Type*} {p : ℕ} [hp : Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_zero p
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isPInt_prod {ι : Type*} {p : ℕ} [hp : Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_one p
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isPInt_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isPInt_div_nat {p m : ℕ} {a : ℤ} (hm : ¬ p ∣ m) :
    IsPInt p ((a : ℚ) / (m : ℚ)) := by
  have hden : ((a : ℚ) / (m : ℚ)).den ∣ m := by
    have hq : (a : ℚ) / (m : ℚ) = Rat.divInt a m := by
      rw [Rat.divInt_eq_div]; rfl
    rw [hq]
    exact Int.ofNat_dvd.mp (Rat.den_dvd a m)
  intro hdvd
  exact hm (dvd_trans hdvd hden)

lemma isPInt_div_nat_mul {p m : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : IsPInt p q) (hm : ¬ p ∣ m) : IsPInt p (q / (m : ℚ)) := by
  rw [div_eq_mul_inv]
  have hinv : IsPInt p ((m : ℚ)⁻¹) := by
    have := isPInt_div_nat (p := p) (a := 1) hm
    simpa [one_div] using this
  exact isPInt_mul hq hinv

lemma hasValGeNeg_zero_iff (p : ℕ) (q : ℚ) : HasValGeNeg p 0 q ↔ IsPInt p q := by
  simp [HasValGeNeg]

lemma hasValGeNeg_mono {p k₁ k₂ : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hk : k₁ ≤ k₂) (hq : HasValGeNeg p k₁ q) : HasValGeNeg p k₂ q := by
  unfold HasValGeNeg at *
  have hsplit : (p : ℚ) ^ k₂ * q = (p : ℚ) ^ (k₂ - k₁) * ((p : ℚ) ^ k₁ * q) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  rw [hsplit]
  exact isPInt_mul (isPInt_pow (isPInt_natCast p p) _) hq

lemma hasValGeNeg_add {p k : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : HasValGeNeg p k q₁) (h2 : HasValGeNeg p k q₂) : HasValGeNeg p k (q₁ + q₂) := by
  unfold HasValGeNeg at *
  rw [mul_add]
  exact isPInt_add h1 h2

lemma hasValGeNeg_neg {p k : ℕ} {q : ℚ} (hq : HasValGeNeg p k q) : HasValGeNeg p k (-q) := by
  unfold HasValGeNeg at *
  rw [mul_neg]
  exact isPInt_neg hq

lemma hasValGeNeg_sub {p k : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : HasValGeNeg p k q₁) (h2 : HasValGeNeg p k q₂) : HasValGeNeg p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact hasValGeNeg_add h1 (hasValGeNeg_neg h2)

lemma hasValGeNeg_mul {p k₁ k₂ : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : HasValGeNeg p k₁ q₁) (h2 : HasValGeNeg p k₂ q₂) :
    HasValGeNeg p (k₁ + k₂) (q₁ * q₂) := by
  unfold HasValGeNeg at *
  have hrew : (p : ℚ) ^ (k₁ + k₂) * (q₁ * q₂) = ((p : ℚ) ^ k₁ * q₁) * ((p : ℚ) ^ k₂ * q₂) := by
    rw [pow_add]; ring
  rw [hrew]
  exact isPInt_mul h1 h2

lemma hasValGeNeg_sum {ι : Type*} {p k : ℕ} [hp : Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, HasValGeNeg p k (f i)) : HasValGeNeg p k (∑ i ∈ s, f i) := by
  unfold HasValGeNeg at *
  rw [Finset.mul_sum]
  exact isPInt_sum s _ hf

lemma zmod_den_ne_zero {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq : IsPInt p q) :
    (q.den : ZMod p) ≠ 0 := by
  intro h0
  exact hq ((ZMod.natCast_eq_zero_iff q.den p).mp h0)

lemma modP_eq_of_eq_div {p : ℕ} [hp : Fact p.Prime] {q : ℚ} {a : ℤ} {b : ℕ}
    (hq : IsPInt p q) (hb : ¬ p ∣ b) (heq : q = (a : ℚ) / (b : ℚ)) :
    modP p q = (a : ZMod p) * ((b : ZMod p)⁻¹) := by
  have hb_ne_nat : b ≠ 0 := fun h => hb (h ▸ dvd_zero p)
  have hb_q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne_nat
  have hqden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq] at heq
    exact (div_eq_div_iff hqden_q hb_q).mp heq
  have hcross_z : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hcross_mod : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hcross_z
    simpa using h
  have hd_ne : (q.den : ZMod p) ≠ 0 := zmod_den_ne_zero hq
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro h0; exact hb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  unfold modP
  calc
    (q.num : ZMod p) * (q.den : ZMod p)⁻¹
        = (q.num : ZMod p) * (b : ZMod p) * (b : ZMod p)⁻¹ * (q.den : ZMod p)⁻¹ := by
          rw [mul_assoc (q.num : ZMod p), mul_inv_cancel₀ hb_ne, mul_one]
    _ = (a : ZMod p) * (q.den : ZMod p) * (b : ZMod p)⁻¹ * (q.den : ZMod p)⁻¹ := by
          rw [hcross_mod]
    _ = (a : ZMod p) * (b : ZMod p)⁻¹ * ((q.den : ZMod p) * (q.den : ZMod p)⁻¹) := by ring
    _ = (a : ZMod p) * (b : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hd_ne, mul_one]

lemma modP_zero (p : ℕ) : modP p 0 = 0 := by
  simp [modP]

lemma modP_one (p : ℕ) [hp : Fact p.Prime] : modP p 1 = 1 := by
  simp [modP]

lemma modP_intCast (p : ℕ) [hp : Fact p.Prime] (a : ℤ) : modP p (a : ℚ) = (a : ZMod p) := by
  simp [modP]

lemma modP_natCast (p : ℕ) [hp : Fact p.Prime] (n : ℕ) : modP p (n : ℚ) = (n : ZMod p) := by
  simp [modP]

lemma modP_neg {p : ℕ} [hp : Fact p.Prime] {q : ℚ} : modP p (-q) = -modP p q := by
  simp [modP, neg_mul]

lemma modP_add {p : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : IsPInt p q₁) (h2 : IsPInt p q₂) :
    modP p (q₁ + q₂) = modP p q₁ + modP p q₂ := by
  have h12 : IsPInt p (q₁ + q₂) := isPInt_add h1 h2
  have hb : ¬ p ∣ q₁.den * q₂.den := fun hd =>
    (hp.out.dvd_mul.mp hd).elim h1 h2
  have heq : q₁ + q₂ =
      ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
    push_cast
    field_simp [hd1, hd2]
  rw [modP_eq_of_eq_div h12 hb heq]
  have hd1 : (q₁.den : ZMod p) ≠ 0 := zmod_den_ne_zero h1
  have hd2 : (q₂.den : ZMod p) ≠ 0 := zmod_den_ne_zero h2
  unfold modP
  push_cast
  rw [mul_inv_rev, add_mul]
  calc
    (q₁.num : ZMod p) * (q₂.den : ZMod p) * ((q₂.den : ZMod p)⁻¹ * (q₁.den : ZMod p)⁻¹) +
        (q₂.num : ZMod p) * (q₁.den : ZMod p) * ((q₂.den : ZMod p)⁻¹ * (q₁.den : ZMod p)⁻¹)
        = (q₁.num : ZMod p) * ((q₂.den : ZMod p) * (q₂.den : ZMod p)⁻¹) * (q₁.den : ZMod p)⁻¹ +
          (q₂.num : ZMod p) * ((q₁.den : ZMod p) * (q₁.den : ZMod p)⁻¹) * (q₂.den : ZMod p)⁻¹ := by
            ring
    _ = (q₁.num : ZMod p) * (q₁.den : ZMod p)⁻¹ + (q₂.num : ZMod p) * (q₂.den : ZMod p)⁻¹ := by
            rw [mul_inv_cancel₀ hd2, mul_inv_cancel₀ hd1, mul_one, mul_one]

lemma modP_sub {p : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : IsPInt p q₁) (h2 : IsPInt p q₂) :
    modP p (q₁ - q₂) = modP p q₁ - modP p q₂ := by
  rw [sub_eq_add_neg, modP_add h1 (isPInt_neg h2), modP_neg, ← sub_eq_add_neg]

lemma modP_mul {p : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : IsPInt p q₁) (h2 : IsPInt p q₂) :
    modP p (q₁ * q₂) = modP p q₁ * modP p q₂ := by
  have h12 : IsPInt p (q₁ * q₂) := isPInt_mul h1 h2
  have hb : ¬ p ∣ q₁.den * q₂.den := fun hd =>
    (hp.out.dvd_mul.mp hd).elim h1 h2
  have heq : q₁ * q₂ = ((q₁.num * q₂.num : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
    push_cast
    ring
  rw [modP_eq_of_eq_div h12 hb heq]
  unfold modP
  push_cast
  rw [mul_inv_rev]
  ring

lemma modP_pow {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq : IsPInt p q) (n : ℕ) :
    modP p (q ^ n) = (modP p q) ^ n := by
  induction n with
  | zero => simpa using modP_one p
  | succ k ih => rw [pow_succ, modP_mul (isPInt_pow hq k) hq, ih, pow_succ]

lemma modP_sum {ι : Type*} {p : ℕ} [hp : Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) :
    modP p (∑ i ∈ s, f i) = ∑ i ∈ s, modP p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modP_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
        modP_add (hf a (Finset.mem_insert_self a s))
          (isPInt_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma modP_prod {ι : Type*} {p : ℕ} [hp : Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) :
    modP p (∏ i ∈ s, f i) = ∏ i ∈ s, modP p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modP_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        modP_mul (hf a (Finset.mem_insert_self a s))
          (isPInt_prod s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma modP_mul_prime_eq_zero {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq : IsPInt p q) :
    modP p ((p : ℚ) * q) = 0 := by
  rw [modP_mul (isPInt_natCast p p) hq, modP_natCast, ZMod.natCast_self, zero_mul]

lemma modP_of_hasValGeNeg_lt {p k j : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hjk : j < k) (hq : HasValGeNeg p j q) :
    modP p ((p : ℚ) ^ k * q) = 0 := by
  have h1 : HasValGeNeg p (k - 1) q := hasValGeNeg_mono (by omega) hq
  have hsplit : (p : ℚ) ^ k * q = (p : ℚ) * ((p : ℚ) ^ (k - 1) * q) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hsplit]
  exact modP_mul_prime_eq_zero h1

/-- `modP p` commutes with the matrix determinant for any `p`-integral square matrix. -/
theorem modP_det_eq_det_map {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime]
    (A : Matrix ι ι ℚ) (hA : ∀ i j, IsPInt p (A i j)) :
    modP p A.det = (A.map (modP p)).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  have hterm_int : ∀ σ : Equiv.Perm ι, IsPInt p (Equiv.Perm.sign σ • ∏ i, A (σ i) i) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul]
    exact isPInt_mul (isPInt_intCast p _) (isPInt_prod Finset.univ _ (fun i _ => hA (σ i) i))
  rw [modP_sum Finset.univ _ (fun σ _ => hterm_int σ)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      modP_mul (isPInt_intCast p _) (isPInt_prod Finset.univ _ (fun i _ => hA (σ i) i)),
      modP_intCast, modP_prod Finset.univ _ (fun i _ => hA (σ i) i)]
  simp [Matrix.map_apply]


/-! ## Section 2: Legendre Factorial Bound & Bernoulli Generating Recurrence -/

/-- By Legendre's formula, `1 / m!` has `p`-adic valuation at least `-⌊(m - 1) / (p - 1)⌋`. -/
theorem inv_factorial_hasValGeNeg {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) :
    HasValGeNeg p ((m - 1) / (p - 1)) ((1 : ℚ) / (m.factorial : ℚ)) := by
  set v := multiplicity p m.factorial
  have hlt : (p - 1) * v < m :=
    sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega)
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hv_le : v ≤ (m - 1) / (p - 1) := by
    rw [Nat.le_div_iff_mul_le hp1_pos, mul_comm]
    omega
  have hdvd : p ^ v ∣ m.factorial := pow_multiplicity_dvd p m.factorial
  set r := m.factorial / p ^ v
  have hfac : m.factorial = p ^ v * r := (Nat.mul_div_cancel' hdvd).symm
  have hr_ndvd : ¬ p ∣ r := by
    intro hpr
    have hpow : p ^ (v + 1) ∣ m.factorial := by
      rcases hpr with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hfac, ht, pow_succ]; ring
    have hfin : FiniteMultiplicity p m.factorial :=
      Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one, Nat.factorial_pos m⟩
    have hle : v + 1 ≤ v := (hfin.pow_dvd_iff_le_multiplicity).mp hpow
    omega
  have hv_bound : HasValGeNeg p v ((1 : ℚ) / (m.factorial : ℚ)) := by
    unfold HasValGeNeg
    have hpv_ne : ((p : ℚ) ^ v) ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hrew : (p : ℚ) ^ v * ((1 : ℚ) / (m.factorial : ℚ)) = ((1 : ℤ) : ℚ) / (r : ℚ) := by
      rw [hfac]
      push_cast
      field_simp [hpv_ne]
    rw [hrew]
    exact isPInt_div_nat hr_ndvd
  exact hasValGeNeg_mono hv_le hv_bound

/-- `bHalfSeq k = B_k(1/2) / k!`. -/
noncomputable def bHalfSeq (k : ℕ) : ℚ :=
  ((Polynomial.bernoulli k).eval (1 / 2 : ℚ)) / (k.factorial : ℚ)

/-- `invSuccFactSeq k = 1 / (k + 1)!`. -/
def invSuccFactSeq (k : ℕ) : ℚ :=
  (1 : ℚ) / ((k + 1).factorial : ℚ)

/-- `expHalfSeq k = (1 / 2)^k / k!`. -/
def expHalfSeq (k : ℕ) : ℚ :=
  ((1 / 2 : ℚ) ^ k) / (k.factorial : ℚ)

/-- `hSeq n = -B_n(1/2) / n` for `n ≥ 1`, and `hSeq 0 = 0`. -/
noncomputable def hSeq : ℕ → ℚ
  | 0 => 0
  | n + 1 => -((Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ)) / ((n + 1 : ℕ) : ℚ)

/-- Exact Bernoulli polynomial convolution identity at `t = 1/2`:
    `∑_{k=0}^n (B_k(1/2) / k!) * (1 / (n - k + 1)!) = (1/2)^n / n!`. -/
theorem bHalfSeq_conv (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), bHalfSeq k * invSuccFactSeq (n - k) = expHalfSeq n := by
  have hsum := congrArg (Polynomial.evalRingHom (1 / 2 : ℚ)) (Polynomial.sum_bernoulli n)
  simp only [map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_monomial] at hsum
  have hfac_ne : (((n + 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hdiv : (∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℚ) *
      (Polynomial.bernoulli k).eval (1 / 2 : ℚ)) / ((n + 1).factorial : ℚ) =
      ((n + 1 : ℚ) * (1 / 2 : ℚ) ^ n) / ((n + 1).factorial : ℚ) := by
    rw [hsum]
  rw [Finset.sum_div] at hdiv
  have hlhs : ∀ k ∈ Finset.range (n + 1),
      ((n + 1).choose k : ℚ) * (Polynomial.bernoulli k).eval (1 / 2 : ℚ) /
        ((n + 1).factorial : ℚ) =
      bHalfSeq k * invSuccFactSeq (n - k) := by
    intro k hk
    have hkle : k ≤ n + 1 := by
      have := Finset.mem_range.mp hk; omega
    have hsub : n + 1 - k = n - k + 1 := by
      have := Finset.mem_range.mp hk; omega
    have hch := Nat.choose_mul_factorial_mul_factorial hkle
    have hch_q : ((n + 1).choose k : ℚ) * (k.factorial : ℚ) * ((n - k + 1).factorial : ℚ) =
        ((n + 1).factorial : ℚ) := by
      rw [← hsub]
      exact_mod_cast hch
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_ne : ((n - k + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k + 1))
    unfold bHalfSeq invSuccFactSeq
    field_simp [hk_ne, hnk_ne, hfac_ne]
    linear_combination (Polynomial.bernoulli k).eval (1 / 2 : ℚ) * hch_q
  have hrhs : ((n + 1 : ℚ) * (1 / 2 : ℚ) ^ n) / ((n + 1).factorial : ℚ) = expHalfSeq n := by
    unfold expHalfSeq
    rw [Nat.factorial_succ]
    push_cast
    have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hnf_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1_ne, hnf_ne]
  rw [← Finset.sum_congr rfl hlhs, hdiv, hrhs]

lemma div_add_div_le {a b e : ℕ} (he : 0 < e) : a / e + b / e ≤ (a + b) / e := by
  rw [Nat.le_div_iff_mul_le he, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self a e) (Nat.div_mul_le_self b e)

/-- `v_p(B_n(1/2) / n!) ≥ -⌊n / (p - 1)⌋` for every odd prime `p` and every `n : ℕ`. -/
theorem bHalfSeq_hasValGeNeg {p : ℕ} [hp : Fact p.Prime] (hp_odd : 2 < p) :
    ∀ n : ℕ, HasValGeNeg p (n / (p - 1)) (bHalfSeq n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hconv := bHalfSeq_conv n
    rw [Finset.sum_range_succ, Nat.sub_self] at hconv
    have hinv0 : invSuccFactSeq 0 = 1 := by simp [invSuccFactSeq]
    rw [hinv0, mul_one] at hconv
    have hsolve : bHalfSeq n = expHalfSeq n -
        ∑ k ∈ Finset.range n, bHalfSeq k * invSuccFactSeq (n - k) := by
      linarith
    rw [hsolve]
    have hexp : HasValGeNeg p (n / (p - 1)) (expHalfSeq n) := by
      unfold expHalfSeq
      have h2_ndvd : ¬ p ∣ 2 ^ n := by
        intro hdvd
        have h2 : p ∣ 2 := hp.out.dvd_of_dvd_pow hdvd
        have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h2
        omega
      have hhalf : IsPInt p ((1 / 2 : ℚ) ^ n) := by
        have hrew : (1 / 2 : ℚ) ^ n = ((1 : ℤ) : ℚ) / ((2 ^ n : ℕ) : ℚ) := by
          push_cast; rw [one_div, inv_pow, one_div]
        rw [hrew]
        exact isPInt_div_nat h2_ndvd
      by_cases hn0 : n = 0
      · subst hn0; simpa [HasValGeNeg] using isPInt_one p
      · have hfac := inv_factorial_hasValGeNeg (p := p) (m := n) (by omega)
        have hfac' : HasValGeNeg p (n / (p - 1)) ((1 : ℚ) / (n.factorial : ℚ)) :=
          hasValGeNeg_mono (Nat.div_le_div_right (by omega)) hfac
        have hmul := hasValGeNeg_mul (k₁ := 0) (k₂ := n / (p - 1))
          ((hasValGeNeg_zero_iff p _).mpr hhalf) hfac'
        simpa [div_eq_mul_inv] using hmul
    refine hasValGeNeg_sub hexp (hasValGeNeg_sum (Finset.range n) _ (fun k hk => ?_))
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hbk := ih k hk_lt
    have hinv := inv_factorial_hasValGeNeg (p := p) (m := n - k + 1) (by omega)
    have hinv' : HasValGeNeg p ((n - k) / (p - 1)) (invSuccFactSeq (n - k)) := by
      simpa [invSuccFactSeq] using hinv
    have hprod := hasValGeNeg_mul hbk hinv'
    have hdiv_le : k / (p - 1) + (n - k) / (p - 1) ≤ n / (p - 1) := by
      have := div_add_div_le (a := k) (b := n - k) (Nat.sub_pos_of_lt hp.out.one_lt)
      rwa [Nat.add_sub_of_le (le_of_lt hk_lt)] at this
    exact hasValGeNeg_mono hdiv_le hprod

/-- At `n = e = p - 1`, `B_e(1/2)/e! + 1/p!` is `p`-integral (for odd prime `p`). -/
theorem bHalfSeq_e_add_inv_fact_isPInt {p : ℕ} [hp : Fact p.Prime] (hp_odd : 2 < p) :
    IsPInt p (bHalfSeq (p - 1) + (1 : ℚ) / (p.factorial : ℚ)) := by
  set e := p - 1
  have he_pos : 1 ≤ e := by omega
  have hconv := bHalfSeq_conv e
  rw [Finset.sum_range_succ, Nat.sub_self] at hconv
  have hinv0 : invSuccFactSeq 0 = 1 := by simp [invSuccFactSeq]
  rw [hinv0, mul_one] at hconv
  have hsplit_zero :
      ∑ k ∈ Finset.range e, bHalfSeq k * invSuccFactSeq (e - k) =
        bHalfSeq 0 * invSuccFactSeq e +
        ∑ k ∈ Finset.Ico 1 e, bHalfSeq k * invSuccFactSeq (e - k) := by
    have hrange : Finset.range e = insert 0 (Finset.Ico 1 e) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero]
  have hb0 : bHalfSeq 0 = 1 := by simp [bHalfSeq, Polynomial.bernoulli_zero]
  have hinve : invSuccFactSeq e = (1 : ℚ) / (p.factorial : ℚ) := by
    simp [invSuccFactSeq, e, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [hsplit_zero, hb0, one_mul, hinve] at hconv
  have hsolve : bHalfSeq e + (1 : ℚ) / (p.factorial : ℚ) =
      expHalfSeq e - ∑ k ∈ Finset.Ico 1 e, bHalfSeq k * invSuccFactSeq (e - k) := by
    linarith
  rw [hsolve]
  have hexp_int : IsPInt p (expHalfSeq e) := by
    unfold expHalfSeq
    have h2_ndvd : ¬ p ∣ 2 ^ e := by
      intro hdvd
      have h2 : p ∣ 2 := hp.out.dvd_of_dvd_pow hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h2
      omega
    have he_fac_ndvd : ¬ p ∣ e.factorial := by
      rw [hp.out.dvd_factorial]
      omega
    have hrew : ((1 / 2 : ℚ) ^ e) / (e.factorial : ℚ) =
        ((1 : ℤ) : ℚ) / (((2 ^ e * e.factorial) : ℕ) : ℚ) := by
      push_cast; rw [one_div, inv_pow, div_eq_mul_inv, one_div, mul_inv_rev, mul_comm]
    rw [hrew]
    exact isPInt_div_nat (fun hd => (hp.out.dvd_mul.mp hd).elim h2_ndvd he_fac_ndvd)
  refine isPInt_sub hexp_int (isPInt_sum (Finset.Ico 1 e) _ (fun k hk => ?_))
  obtain ⟨hk1, hke⟩ := Finset.mem_Ico.mp hk
  have hbk : IsPInt p (bHalfSeq k) := by
    have h := bHalfSeq_hasValGeNeg hp_odd k
    rw [Nat.div_eq_of_lt hke, hasValGeNeg_zero_iff] at h
    exact h
  have hinv_int : IsPInt p (invSuccFactSeq (e - k)) := by
    unfold invSuccFactSeq
    have hlt : e - k + 1 < p := by omega
    have hndvd : ¬ p ∣ (e - k + 1).factorial := by
      rw [hp.out.dvd_factorial]; omega
    exact isPInt_div_nat (a := 1) hndvd
  exact isPInt_mul hbk hinv_int

/-- `hSeq n = -(n - 1)! * bHalfSeq n` for `n ≥ 1`. -/
lemma hSeq_eq_neg_fac_mul_bHalfSeq {n : ℕ} (hn : 1 ≤ n) :
    hSeq n = -(((n - 1).factorial : ℕ) : ℚ) * bHalfSeq n := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [hSeq, bHalfSeq, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hm_ne, hm1_ne]

/-- `v_p(h_n) ≥ -⌊n / (p - 1)⌋` for every odd prime `p` and every `n : ℕ`. -/
theorem hSeq_hasValGeNeg {p : ℕ} [hp : Fact p.Prime] (hp_odd : 2 < p) (n : ℕ) :
    HasValGeNeg p (n / (p - 1)) (hSeq n) := by
  by_cases hn0 : n = 0
  · subst hn0; simpa [hSeq, HasValGeNeg] using isPInt_zero p
  · rw [hSeq_eq_neg_fac_mul_bHalfSeq (by omega)]
    have hfac : HasValGeNeg p 0 (-(((n - 1).factorial : ℕ) : ℚ)) := by
      rw [hasValGeNeg_zero_iff]
      exact isPInt_neg (isPInt_natCast p _)
    simpa using hasValGeNeg_mul hfac (bHalfSeq_hasValGeNeg hp_odd n)

/-- Exact leading residue: `p * h_{p-1} ≡ -1 (mod p)` for every odd prime `p`. -/
theorem modP_p_mul_hSeq_e {p : ℕ} [hp : Fact p.Prime] (hp_odd : 2 < p) :
    modP p ((p : ℚ) * hSeq (p - 1)) = (-1 : ZMod p) := by
  set e := p - 1
  have he_pos : 1 ≤ e := by omega
  have h1 := bHalfSeq_e_add_inv_fact_isPInt hp_odd
  set δ := bHalfSeq e + (1 : ℚ) / (p.factorial : ℚ)
  have hdecomp : (p : ℚ) * hSeq e = ((1 : ℤ) : ℚ) / (e : ℚ) -
      (p : ℚ) * ((((e - 1).factorial : ℕ) : ℚ) * δ) := by
    rw [hSeq_eq_neg_fac_mul_bHalfSeq he_pos]
    have hp_fac_nat : p.factorial = p * e * (e - 1).factorial := by
      have h1 : p.factorial = p * e.factorial := by
        conv_lhs => rw [show p = e + 1 by omega, Nat.factorial_succ]
        rw [show e + 1 = p by omega]
      have h2 : e.factorial = e * (e - 1).factorial := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, Nat.factorial_succ]
        rw [show (e - 1) + 1 = e by omega]
      rw [h1, h2, mul_assoc]
    have hp_fac : (p.factorial : ℚ) = (p : ℚ) * (e : ℚ) * ((e - 1).factorial : ℚ) := by
      exact_mod_cast hp_fac_nat
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have he_ne : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hef_ne : (((e - 1).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (e - 1))
    dsimp [δ]
    rw [hp_fac]
    field_simp [hp_ne, he_ne, hef_ne]
    ring
  have he_ndvd : ¬ p ∣ e := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hterm1_int : IsPInt p (((1 : ℤ) : ℚ) / (e : ℚ)) := isPInt_div_nat he_ndvd
  have hδ_mul_int : IsPInt p ((((e - 1).factorial : ℕ) : ℚ) * δ) :=
    isPInt_mul (isPInt_natCast p _) h1
  have hterm2_int : IsPInt p ((p : ℚ) * ((((e - 1).factorial : ℕ) : ℚ) * δ)) :=
    isPInt_mul (isPInt_natCast p p) hδ_mul_int
  rw [hdecomp, modP_sub hterm1_int hterm2_int, modP_mul_prime_eq_zero hδ_mul_int, sub_zero,
      modP_eq_of_eq_div hterm1_int he_ndvd rfl]
  have he_mod : (e : ZMod p) = (-1 : ZMod p) := by
    have : (e : ZMod p) + 1 = 0 := by
      have h : e + 1 = p := by omega
      have hcast : ((e + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [h]
      simpa [ZMod.natCast_self] using hcast
    linear_combination this
  simp [he_mod]


/-! ## Section 3: Formal Power Series Exponential `psExp` & Product Representation -/

/-- Formal exponential of a power series `f` (with `constantCoeff f = 0`):
    `[X^n] psExp f = ∑_{k=0}^n ([X^n] f^k) / k!`. -/
noncomputable def psExp (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n + 1), (PowerSeries.coeff n (f ^ k)) / (k.factorial : ℚ))

lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f = 0) :
    ∀ {k n : ℕ}, n < k → PowerSeries.coeff n (f ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, hf, mul_zero]
    · have hx1 : x.1 < k := by omega
      rw [ih hx1, zero_mul]

lemma coeff_psExp_eq_sum_of_le {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f = 0)
    {n N : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (psExp f) =
      ∑ k ∈ Finset.range (N + 1), (PowerSeries.coeff n (f ^ k)) / (k.factorial : ℚ) := by
  simp only [psExp, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) (fun k _ hk_not => ?_)
  have hnk : n < k := by
    simp only [Finset.mem_range] at hk_not; omega
  rw [coeff_pow_eq_zero_of_lt hf hnk, zero_div]

lemma coeff_psExp_zero (f : PowerSeries ℚ) : PowerSeries.coeff 0 (psExp f) = 1 := by
  simp [psExp]

/-- Functional equation `psExp (f + g) = psExp f * psExp g` when both have constant coeff `0`. -/
theorem psExp_add {f g : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    psExp (f + g) = psExp f * psExp g := by
  ext n
  have hfg0 : PowerSeries.constantCoeff (f + g) = 0 := by simp [hf, hg]
  simp only [psExp, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hlhs :
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n ((f + g) ^ k) / (k.factorial : ℚ) =
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff n (f ^ i * g ^ (k - i)) / ((i.factorial : ℚ) * ((k - i).factorial : ℚ)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [add_pow, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hch := Nat.choose_mul_factorial_mul_factorial hik
    have hch_q : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
        (k.factorial : ℚ) := by exact_mod_cast hch
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hi_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hki_ne : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    have hcoeff : PowerSeries.coeff n (f ^ i * g ^ (k - i) * (k.choose i : PowerSeries ℚ)) =
        PowerSeries.coeff n (f ^ i * g ^ (k - i)) * (k.choose i : ℚ) := by
      rw [← map_natCast PowerSeries.C, PowerSeries.coeff_mul_C]
    rw [hcoeff]
    field_simp [hk_ne, hi_ne, hki_ne]
    linear_combination PowerSeries.coeff n (f ^ i * g ^ (k - i)) * hch_q
  have hpair_zero : ∀ i j : ℕ, n < i + j → PowerSeries.coeff n (f ^ i * g ^ j) = 0 := by
    intro i j hij
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    by_cases h1 : x.1 < i
    · rw [coeff_pow_eq_zero_of_lt hf h1, zero_mul]
    · have h2 : x.2 < j := by omega
      rw [coeff_pow_eq_zero_of_lt hg h2, mul_zero]
  have hsum_ij :
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff n (f ^ i * g ^ (k - i)) / ((i.factorial : ℚ) * ((k - i).factorial : ℚ)) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff n (f ^ i * g ^ j) / ((i.factorial : ℚ) * (j.factorial : ℚ)) := by
    have h1 :
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff n (f ^ i * g ^ (k - i)) / ((i.factorial : ℚ) * ((k - i).factorial : ℚ)) =
          ∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x => x.1 + x.2 ≤ n),
            PowerSeries.coeff n (f ^ x.1 * g ^ x.2) / ((x.1.factorial : ℚ) * (x.2.factorial : ℚ)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun a _ => (a.2, a.1 - a.2)) ?_ ?_ ?_ ?_
      · intro ⟨k, i⟩ ha
        simp only [Finset.mem_sigma, Finset.mem_range] at ha
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro ⟨k₁, i₁⟩ h1 ⟨k₂, i₂⟩ h2 heq
        simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
        simp only [Prod.mk.injEq] at heq
        have hk : k₁ = k₂ := by omega
        subst hk
        have hi : i₁ = i₂ := heq.1
        subst hi; rfl
      · intro ⟨i, j⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
        refine ⟨⟨i + j, i⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · simp
      · intro ⟨k, i⟩ _
        rfl
    have h2 :
        ∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x => x.1 + x.2 ≤ n),
            PowerSeries.coeff n (f ^ x.1 * g ^ x.2) / ((x.1.factorial : ℚ) * (x.2.factorial : ℚ)) =
          ∑ x ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
            PowerSeries.coeff n (f ^ x.1 * g ^ x.2) / ((x.1.factorial : ℚ) * (x.2.factorial : ℚ)) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx_not => ?_)
      have hgt : n < x.1 + x.2 := by
        simp only [Finset.mem_filter, not_and] at hx_not
        by_contra hle; push Not at hle
        exact hx_not (by assumption) hle
      rw [hpair_zero x.1 x.2 hgt, zero_div]
    rw [h1, h2, Finset.sum_product]
  have hrhs :
      ∑ x ∈ Finset.antidiagonal n,
          (∑ i ∈ Finset.range (x.1 + 1), PowerSeries.coeff x.1 (f ^ i) / (i.factorial : ℚ)) *
          (∑ j ∈ Finset.range (x.2 + 1), PowerSeries.coeff x.2 (g ^ j) / (j.factorial : ℚ)) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff n (f ^ i * g ^ j) / ((i.factorial : ℚ) * (j.factorial : ℚ)) := by
    have hpad : ∀ x ∈ Finset.antidiagonal n,
        (∑ i ∈ Finset.range (x.1 + 1), PowerSeries.coeff x.1 (f ^ i) / (i.factorial : ℚ)) *
        (∑ j ∈ Finset.range (x.2 + 1), PowerSeries.coeff x.2 (g ^ j) / (j.factorial : ℚ)) =
        (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff x.1 (f ^ i) / (i.factorial : ℚ)) *
        (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff x.2 (g ^ j) / (j.factorial : ℚ)) := by
      intro x hx
      have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
      congr 1
      · refine Finset.sum_subset (Finset.range_mono (by omega)) (fun i _ hi => ?_)
        simp only [Finset.mem_range] at hi
        rw [coeff_pow_eq_zero_of_lt hf (by omega), zero_div]
      · refine Finset.sum_subset (Finset.range_mono (by omega)) (fun j _ hj => ?_)
        simp only [Finset.mem_range] at hj
        rw [coeff_pow_eq_zero_of_lt hg (by omega), zero_div]
    rw [Finset.sum_congr rfl hpad]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [PowerSeries.coeff_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hlhs, hsum_ij, ← hrhs]

lemma psExp_zero : psExp 0 = 1 := by
  ext n
  cases n with
  | zero => simp [psExp]
  | succ m =>
    simp only [psExp, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    cases k with
    | zero => simp [PowerSeries.coeff_one]
    | succ j => simp [zero_pow (Nat.succ_ne_zero j)]

lemma psExp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ a ∈ s, PowerSeries.constantCoeff (f a) = 0) :
    psExp (∑ a ∈ s, f a) = ∏ a ∈ s, psExp (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psExp_zero]
  | @insert a s ha ih =>
    have hs0 : PowerSeries.constantCoeff (∑ b ∈ s, f b) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
        psExp_add (hf a (Finset.mem_insert_self a s)) hs0,
        ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

lemma monomial_pow_eq (a k : ℕ) (c : ℚ) :
    (PowerSeries.monomial a c) ^ k = PowerSeries.monomial (k * a) (c ^ k) := by
  induction k with
  | zero => simp [PowerSeries.monomial_zero_eq_C]
  | succ k ih =>
    rw [pow_succ, ih, PowerSeries.monomial_mul_monomial, pow_succ,
        show k * a + a = (k + 1) * a by ring]

lemma coeff_psExp_monomial {a : ℕ} (ha : 1 ≤ a) (c : ℚ) (m : ℕ) :
    PowerSeries.coeff m (psExp (PowerSeries.monomial a c)) =
      if a ∣ m then c ^ (m / a) / (((m / a).factorial : ℕ) : ℚ) else 0 := by
  simp only [psExp, PowerSeries.coeff_mk]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      PowerSeries.coeff m ((PowerSeries.monomial a c) ^ k) / (k.factorial : ℚ) =
        if k * a = m then c ^ k / (k.factorial : ℚ) else 0 := by
    intro k _
    rw [monomial_pow_eq, PowerSeries.coeff_monomial]
    by_cases h : k * a = m
    · simp [h]
    · have h' : m ≠ k * a := Ne.symm h
      simp [h, h']
  rw [Finset.sum_congr rfl hterm]
  by_cases hdvd : a ∣ m
  · simp only [hdvd, ite_true]
    have hmem : m / a ∈ Finset.range (m + 1) := by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_self m a)
    rw [Finset.sum_eq_single (m / a)]
    · rw [Nat.div_mul_cancel hdvd]; simp
    · intro k _ hne
      have hkm : k * a ≠ m := by
        intro heq
        apply hne
        rw [← heq, Nat.mul_div_cancel k (by omega)]
      simp [hkm]
    · intro hnot; exact absurd hmem hnot
  · simp only [hdvd, ite_false]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hkm : k * a ≠ m := fun heq => hdvd ⟨k, by linarith⟩
    simp [hkm]

lemma coeff_pow_eq_of_trunc {f g : PowerSeries ℚ} {N : ℕ}
    (hfg : ∀ m < N, PowerSeries.coeff m f = PowerSeries.coeff m g) (k : ℕ) :
    ∀ m < N, PowerSeries.coeff m (f ^ k) = PowerSeries.coeff m (g ^ k) := by
  induction k with
  | zero => intro m _; rfl
  | succ k ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    rw [ih x.1 (by omega), hfg x.2 (by omega)]

lemma coeff_psExp_eq_of_trunc {f g : PowerSeries ℚ} {N : ℕ}
    (hfg : ∀ m < N, PowerSeries.coeff m f = PowerSeries.coeff m g) :
    ∀ m < N, PowerSeries.coeff m (psExp f) = PowerSeries.coeff m (psExp g) := by
  intro m hm
  simp only [psExp, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [coeff_pow_eq_of_trunc hfg k m hm]


/-! ## Section 4: `p`-adic Valuation & Leading Residue of `Φ(X) = exp(S_*(X))` for `n < p * (p - 1)` -/

/-- `S_*(X) = ∑_{n ≥ 1} h_n X^n` where `h_n = -B_n(1/2) / n`. -/
noncomputable def sStarSeries : PowerSeries ℚ :=
  PowerSeries.mk hSeq

/-- `Φ(X) = exp(S_*(X))`. -/
noncomputable def phiSeries : PowerSeries ℚ :=
  psExp sStarSeries

/-- Series valuation growth predicate up to `< N`: `v_p([X^m] f) ≥ -⌊m / (p - 1)⌋`. -/
def HasSeriesBound (p N : ℕ) (f : PowerSeries ℚ) : Prop :=
  ∀ m < N, HasValGeNeg p (m / (p - 1)) (PowerSeries.coeff m f)

lemma hasSeriesBound_one (p N : ℕ) [hp : Fact p.Prime] : HasSeriesBound p N 1 := by
  intro m _
  by_cases hm : m = 0
  · subst hm; simpa [HasValGeNeg] using isPInt_one p
  · simp only [PowerSeries.coeff_one, hm, ite_false]
    simpa [HasValGeNeg] using isPInt_zero p

lemma hasSeriesBound_mul {p N : ℕ} [hp : Fact p.Prime] {f g : PowerSeries ℚ}
    (hf : HasSeriesBound p N f) (hg : HasSeriesBound p N g) :
    HasSeriesBound p N (f * g) := by
  intro m hm
  rw [PowerSeries.coeff_mul]
  refine hasValGeNeg_sum (Finset.antidiagonal m) _ (fun x hx => ?_)
  have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have h1 := hf x.1 (by omega)
  have h2 := hg x.2 (by omega)
  have hdiv : x.1 / (p - 1) + x.2 / (p - 1) ≤ m / (p - 1) := by
    rw [← hsum]; exact div_add_div_le (Nat.sub_pos_of_lt hp.out.one_lt)
  exact hasValGeNeg_mono hdiv (hasValGeNeg_mul h1 h2)

lemma hasSeriesBound_prod {ι : Type*} {p N : ℕ} [hp : Fact p.Prime]
    (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ a ∈ s, HasSeriesBound p N (f a)) :
    HasSeriesBound p N (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSeriesBound_one p N
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasSeriesBound_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

lemma hasSeriesBound_pow {p N : ℕ} [hp : Fact p.Prime] {f : PowerSeries ℚ}
    (hf : HasSeriesBound p N f) (j : ℕ) : HasSeriesBound p N (f ^ j) := by
  induction j with
  | zero => simpa using hasSeriesBound_one p N
  | succ k ih => rw [pow_succ]; exact hasSeriesBound_mul ih hf

lemma hasValGeNeg_pow_div_nat {p k j : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : HasValGeNeg p k q) : HasValGeNeg p (j * k) (q ^ j) := by
  induction j with
  | zero => simpa [HasValGeNeg] using isPInt_one p
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasValGeNeg_mul ih hq

lemma factor_hasSeriesBound {p a : ℕ} [hp : Fact p.Prime] (hp_odd : 2 < p) (ha : 1 ≤ a) :
    HasSeriesBound p (p * (p - 1)) (psExp (PowerSeries.monomial a (hSeq a))) := by
  set e := p - 1
  have he_pos : 0 < e := by omega
  intro m hm
  rw [coeff_psExp_monomial ha]
  by_cases hdvd : a ∣ m
  · simp only [hdvd, ite_true]
    set j := m / a
    have hm_eq : j * a = m := Nat.div_mul_cancel hdvd
    by_cases hj0 : j = 0
    · have hm0 : m = 0 := by rw [← hm_eq, hj0, zero_mul]
      subst hm0
      rw [hj0]
      simpa [HasValGeNeg] using isPInt_one p
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_le_m : j ≤ m := Nat.div_le_self m a
      by_cases ha_lt : a < e
      · have hha : IsPInt p (hSeq a) := by
          have := hSeq_hasValGeNeg hp_odd a
          rwa [Nat.div_eq_of_lt ha_lt, hasValGeNeg_zero_iff] at this
        have hpow : HasValGeNeg p 0 (hSeq a ^ j) := by
          rw [hasValGeNeg_zero_iff]; exact isPInt_pow hha j
        have hfac := inv_factorial_hasValGeNeg (p := p) (m := j) hj1
        have hdiv_le : (j - 1) / e ≤ m / e := Nat.div_le_div_right (by omega)
        have hmul := hasValGeNeg_mul hpow (hasValGeNeg_mono hdiv_le hfac)
        simpa [div_eq_mul_inv] using hmul
      · have ha_ge : e ≤ a := by omega
        have hj_lt_p : j < p := by nlinarith
        have hj_ndvd : ¬ p ∣ j.factorial := by
          rw [hp.out.dvd_factorial]; omega
        have hha := hSeq_hasValGeNeg hp_odd a
        have hpow := hasValGeNeg_pow_div_nat (j := j) hha
        have hinv : HasValGeNeg p 0 ((1 : ℚ) / (j.factorial : ℚ)) := by
          rw [hasValGeNeg_zero_iff]; exact isPInt_div_nat hj_ndvd
        have hmul : HasValGeNeg p (j * (a / e)) (hSeq a ^ j / (j.factorial : ℚ)) := by
          simpa [div_eq_mul_inv] using hasValGeNeg_mul hpow hinv
        have hdiv_le : j * (a / e) ≤ m / e := by
          rw [Nat.le_div_iff_mul_le he_pos, ← hm_eq]
          have : (a / e) * e ≤ a := Nat.div_mul_le_self a e
          calc
            j * (a / e) * e = j * ((a / e) * e) := by ring
            _ ≤ j * a := Nat.mul_le_mul_left j this
        exact hasValGeNeg_mono hdiv_le hmul
  · simp only [hdvd, ite_false]
    simpa [HasValGeNeg] using isPInt_zero p

/-- Main valuation bound for `Φ(X) = exp(S_*(X))`:
    `v_p([X^m] Φ) ≥ -⌊m / (p - 1)⌋` for all `m < p * (p - 1)`. -/
theorem phi_hasSeriesBound {p : ℕ} [hp : Fact p.Prime] (hp_odd : 2 < p) :
    HasSeriesBound p (p * (p - 1)) phiSeries := by
  set N := p * (p - 1)
  set S_trunc : PowerSeries ℚ := ∑ a ∈ Finset.Ico 1 N, PowerSeries.monomial a (hSeq a)
  have htrunc : ∀ m < N, PowerSeries.coeff m sStarSeries = PowerSeries.coeff m S_trunc := by
    intro m hm
    simp only [sStarSeries, PowerSeries.coeff_mk, S_trunc, map_sum, PowerSeries.coeff_monomial]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [hSeq]
      symm
      refine Finset.sum_eq_zero (fun a ha => ?_)
      have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
      simp [show 0 ≠ a by omega]
    · have hmem : m ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, hm⟩
      rw [Finset.sum_eq_single m]
      · simp
      · intro a _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
  have hzero : ∀ a ∈ Finset.Ico 1 N,
      PowerSeries.constantCoeff (PowerSeries.monomial a (hSeq a)) = 0 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]
    simp [show 0 ≠ a by omega]
  have hprod_eq : psExp S_trunc = ∏ a ∈ Finset.Ico 1 N, psExp (PowerSeries.monomial a (hSeq a)) :=
    psExp_finset_sum (Finset.Ico 1 N) _ hzero
  have hprod_bound : HasSeriesBound p N (psExp S_trunc) := by
    rw [hprod_eq]
    refine hasSeriesBound_prod (Finset.Ico 1 N) _ (fun a ha => ?_)
    exact factor_hasSeriesBound hp_odd (Finset.mem_Ico.mp ha).1
  intro m hm
  unfold phiSeries
  rw [coeff_psExp_eq_of_trunc htrunc m hm]
  exact hprod_bound m hm

/-- At degree `e = p - 1`, `[X^e] Φ - h_e` is `p`-integral, hence `p * [X^e] Φ ≡ -1 (mod p)`. -/
theorem modP_p_mul_phi_e {p : ℕ} [hp : Fact p.Prime] (hp_odd : 2 < p) :
    modP p ((p : ℚ) * PowerSeries.coeff (p - 1) phiSeries) = (-1 : ZMod p) := by
  set e := p - 1
  have he_pos : 1 ≤ e := by omega
  set S_le : PowerSeries ℚ := ∑ a ∈ Finset.Ico 1 (e + 1), PowerSeries.monomial a (hSeq a)
  have htrunc : ∀ m < e + 1, PowerSeries.coeff m sStarSeries = PowerSeries.coeff m S_le := by
    intro m hm
    simp only [sStarSeries, PowerSeries.coeff_mk, S_le, map_sum, PowerSeries.coeff_monomial]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [hSeq]
      symm
      refine Finset.sum_eq_zero (fun a ha => ?_)
      have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
      simp [show 0 ≠ a by omega]
    · have hmem : m ∈ Finset.Ico 1 (e + 1) := Finset.mem_Ico.mpr ⟨by omega, hm⟩
      rw [Finset.sum_eq_single m]
      · simp
      · intro a _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
  set S_lt : PowerSeries ℚ := ∑ a ∈ Finset.Ico 1 e, PowerSeries.monomial a (hSeq a)
  have hsplit : S_le = S_lt + PowerSeries.monomial e (hSeq e) := by
    have hIco : Finset.Ico 1 (e + 1) = insert e (Finset.Ico 1 e) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [show S_le = ∑ a ∈ Finset.Ico 1 (e + 1), PowerSeries.monomial a (hSeq a) from rfl,
        hIco, Finset.sum_insert (by simp), add_comm]
  have hzero_lt : ∀ a ∈ Finset.Ico 1 e,
      PowerSeries.constantCoeff (PowerSeries.monomial a (hSeq a)) = 0 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]
    simp [show 0 ≠ a by omega]
  have hSlt0 : PowerSeries.constantCoeff S_lt = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero (fun a ha => hzero_lt a ha)
  have hme0 : PowerSeries.constantCoeff (PowerSeries.monomial e (hSeq e)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]
    simp [show 0 ≠ e by omega]
  have hexp_split : psExp S_le = psExp S_lt * psExp (PowerSeries.monomial e (hSeq e)) := by
    rw [hsplit, psExp_add hSlt0 hme0]
  have hlt_int : ∀ m ≤ e, IsPInt p (PowerSeries.coeff m (psExp S_lt)) := by
    have hprod_lt : psExp S_lt = ∏ a ∈ Finset.Ico 1 e, psExp (PowerSeries.monomial a (hSeq a)) :=
      psExp_finset_sum (Finset.Ico 1 e) _ hzero_lt
    have hfac_int : ∀ a ∈ Finset.Ico 1 e, ∀ m ≤ e,
        IsPInt p (PowerSeries.coeff m (psExp (PowerSeries.monomial a (hSeq a)))) := by
      intro a ha m hm
      obtain ⟨ha1, hae⟩ := Finset.mem_Ico.mp ha
      rw [coeff_psExp_monomial ha1]
      by_cases hdvd : a ∣ m
      · simp only [hdvd, ite_true]
        set j := m / a
        have hj_le : j ≤ e := le_trans (Nat.div_le_self m a) hm
        have hj_ndvd : ¬ p ∣ j.factorial := by rw [hp.out.dvd_factorial]; omega
        have hha : IsPInt p (hSeq a) := by
          have := hSeq_hasValGeNeg hp_odd a
          rwa [Nat.div_eq_of_lt hae, hasValGeNeg_zero_iff] at this
        exact isPInt_div_nat_mul (isPInt_pow hha j) hj_ndvd
      · simp only [hdvd, ite_false]
        exact isPInt_zero p
    have hprod_int : ∀ s : Finset ℕ, (∀ a ∈ s, ∀ m ≤ e,
        IsPInt p (PowerSeries.coeff m (psExp (PowerSeries.monomial a (hSeq a))))) →
        ∀ m ≤ e, IsPInt p (PowerSeries.coeff m (∏ a ∈ s, psExp (PowerSeries.monomial a (hSeq a)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ m _
        simp only [Finset.prod_empty, PowerSeries.coeff_one]
        split_ifs
        · exact isPInt_one p
        · exact isPInt_zero p
      | @insert a s ha ih =>
        intro hs m hm
        rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
        refine isPInt_sum (Finset.antidiagonal m) _ (fun x hx => ?_)
        have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        exact isPInt_mul (hs a (Finset.mem_insert_self a s) x.1 (by omega))
          (ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)) x.2 (by omega))
    rw [hprod_lt]
    exact hprod_int (Finset.Ico 1 e) hfac_int
  have hcoeff_e : PowerSeries.coeff e phiSeries = PowerSeries.coeff e (psExp S_lt) + hSeq e := by
    unfold phiSeries
    rw [coeff_psExp_eq_of_trunc htrunc e (by omega), hexp_split, PowerSeries.coeff_mul]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    have hfirst : PowerSeries.coeff e (psExp S_lt) *
        PowerSeries.coeff 0 (psExp (PowerSeries.monomial e (hSeq e))) =
        PowerSeries.coeff e (psExp S_lt) := by
      rw [coeff_psExp_zero, mul_one]
    have hrest :
        ∑ k ∈ Finset.range e, PowerSeries.coeff k (psExp S_lt) *
          PowerSeries.coeff (e - k) (psExp (PowerSeries.monomial e (hSeq e))) = hSeq e := by
      have h0_mem : 0 ∈ Finset.range e := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · rw [coeff_psExp_zero, one_mul, Nat.sub_zero, coeff_psExp_monomial he_pos]
        simp [Nat.div_self (by omega : 0 < e)]
      · intro k hk hne
        have hk_lt : k < e := Finset.mem_range.mp hk
        rw [coeff_psExp_monomial he_pos]
        have hndvd : ¬ e ∣ e - k := by
          intro hdvd
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        simp [hndvd]
      · intro hnot; exact absurd h0_mem hnot
    rw [Nat.sub_self, hfirst, hrest, add_comm]
  rw [hcoeff_e, mul_add]
  have hint1 : IsPInt p ((p : ℚ) * PowerSeries.coeff e (psExp S_lt)) :=
    isPInt_mul (isPInt_natCast p p) (hlt_int e le_rfl)
  have hint2 : IsPInt p ((p : ℚ) * hSeq e) := by
    have := hSeq_hasValGeNeg hp_odd e
    simpa [HasValGeNeg, e, Nat.div_self (by omega : 0 < e)] using this
  rw [modP_add hint1 hint2, modP_mul_prime_eq_zero (hlt_int e le_rfl), zero_add]
  exact modP_p_mul_hSeq_e hp_odd


/-! ## Section 5: The Explicit Lower-Triangular Matrix `A` (`docs/E288_Multiplicity_20261218.md` §2) -/

/-- Index set `{(r, k) : r + k ≤ d}` as a finite lexicographically ordered subtype. -/
abbrev Idx (d : ℕ) :=
  { x : Lex (Fin (d + 1) × Fin (d + 1)) // (ofLex x).1.val + (ofLex x).2.val ≤ d }

/-- Helper: valuation & residue of `[X^m] (Φ - 1)^j` for `m < p * (p - 1)`. -/
lemma phi_sub_one_const : PowerSeries.constantCoeff (phiSeries - 1) = 0 := by
  simp [phiSeries, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_psExp_zero]

lemma phi_sub_one_hasSeriesBound {p : ℕ} [hp : Fact p.Prime] (hp_odd : 2 < p) :
    HasSeriesBound p (p * (p - 1)) (phiSeries - 1) := by
  intro m hm
  have h1 := phi_hasSeriesBound hp_odd m hm
  have h2 := hasSeriesBound_one p (p * (p - 1)) m hm
  rw [map_sub]
  exact hasValGeNeg_sub h1 h2

lemma coeff_pow_eq_sum_tuples (f : PowerSeries ℚ) (j m : ℕ) :
    PowerSeries.coeff m (f ^ j) =
      ∑ t ∈ (Finset.univ : Finset (Fin j → Fin (m + 1))).filter
          (fun t => ∑ a : Fin j, (t a).val = m),
        ∏ a : Fin j, PowerSeries.coeff (t a).val f := by
  induction j generalizing m with
  | zero =>
    by_cases hm : m = 0
    · subst hm
      simp [PowerSeries.coeff_one]
    · simp only [pow_zero, PowerSeries.coeff_one, hm, ite_false]
      symm
      refine Finset.sum_eq_zero (fun t ht => ?_)
      have h0 := (Finset.mem_filter.mp ht).2
      simp at h0
      exact absurd h0.symm hm
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ => Fin.snoc (fun a : Fin j => ⟨(p.2 a).val, by
        have h1 : p.1 < m + 1 := by simp at *; omega
        have h2 := (p.2 a).isLt
        omega⟩) ⟨m - p.1, by omega⟩)
      ?_ ?_ ?_ ?_
    · intro ⟨u, t⟩ hp_mem
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · intro ⟨u₁, t₁⟩ h1 ⟨u₂, t₂⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      have hlast := congrFun heq (Fin.last j)
      simp only [Fin.snoc_last, Fin.mk.injEq] at hlast
      have hu : u₁ = u₂ := by omega
      subst hu
      congr 1
      ext a
      have ha := congrFun heq a.castSucc
      simp only [Fin.snoc_castSucc, Fin.mk.injEq] at ha
      exact ha
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      set lastVal := (t (Fin.last j)).val
      have hlast_le : lastVal ≤ m := by
        rw [← ht]
        exact Finset.single_le_sum (f := fun a : Fin (j + 1) => (t a).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last j))
      set u := m - lastVal
      have hu_sum : ∑ a : Fin j, (t a.castSucc).val = u := by
        have := ht
        rw [Fin.sum_univ_castSucc] at this
        omega
      let t' : Fin j → Fin (u + 1) := fun a => ⟨(t a.castSucc).val, by
        have hle : (t a.castSucc).val ≤ u := by
          rw [← hu_sum]
          exact Finset.single_le_sum (f := fun b : Fin j => (t b.castSucc).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        omega⟩
      refine ⟨⟨u, t'⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨by omega, hu_sum⟩
      · ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [u, lastVal]; omega
        · intro i; simp [t']
    · intro ⟨u, t⟩ _
      rw [Fin.prod_univ_castSucc]
      simp

/-- Key valuation/residue lemma for `[X^{k*e}] (Φ - 1)^j` when `k < p`:
    - For `j > k`: `p^k * [X^{k*e}] (Φ - 1)^j ≡ 0 (mod p)`;
    - For `j = k`: `p^k * [X^{k*e}] (Φ - 1)^k ≡ (-1)^k (mod p)`. -/
theorem modP_pow_ke_phi_sub_one {p k j : ℕ} [hp : Fact p.Prime] (hp_odd : 2 < p)
    (hk_lt : k < p) :
    (k < j → modP p ((p : ℚ) ^ k * PowerSeries.coeff (k * (p - 1)) ((phiSeries - 1) ^ j)) = 0) ∧
    (j = k → modP p ((p : ℚ) ^ k * PowerSeries.coeff (k * (p - 1)) ((phiSeries - 1) ^ j)) =
      (-1 : ZMod p) ^ k) := by
  set e := p - 1
  have he_pos : 0 < e := by omega
  have hke_lt : k * e < p * e := Nat.mul_lt_mul_of_pos_right hk_lt he_pos
  have hphi_b := phi_sub_one_hasSeriesBound hp_odd
  have hterm_val : ∀ (m : ℕ) (t : Fin j → Fin (m + 1)), m ≤ k * e →
      HasValGeNeg p (∑ a : Fin j, (t a).val / e)
        (∏ a : Fin j, PowerSeries.coeff (t a).val (phiSeries - 1)) := by
    intro m t hm
    have hprod_val : ∀ (s : Finset (Fin j)),
        HasValGeNeg p (∑ a ∈ s, (t a).val / e)
          (∏ a ∈ s, PowerSeries.coeff (t a).val (phiSeries - 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa [HasValGeNeg] using isPInt_one p
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have hta_le : (t a).val ≤ m := Nat.lt_succ_iff.mp (t a).isLt
        have hta_lt : (t a).val < p * e := by omega
        exact hasValGeNeg_mul (hphi_b (t a).val hta_lt) ih
    exact hprod_val Finset.univ
  have hsum_div_le : ∀ (t : Fin j → Fin (k * e + 1)),
      (∑ a : Fin j, (t a).val = k * e) → ∑ a : Fin j, (t a).val / e ≤ k := by
    intro t hsum
    have hmul : (∑ a : Fin j, (t a).val / e) * e ≤ k * e := by
      calc
        (∑ a : Fin j, (t a).val / e) * e = ∑ a : Fin j, ((t a).val / e) * e := Finset.sum_mul ..
        _ ≤ ∑ a : Fin j, (t a).val := Finset.sum_le_sum (fun a _ => Nat.div_mul_le_self (t a).val e)
        _ = k * e := hsum
    exact Nat.le_of_mul_le_mul_right hmul he_pos
  have hstrict_of_ge : ∀ (t : Fin j → Fin (k * e + 1)),
      k ≤ j →
      (∑ a : Fin j, (t a).val = k * e) →
      (∀ a : Fin j, 1 ≤ (t a).val) →
      (∑ a : Fin j, (t a).val / e = k) →
      (j = k ∧ ∀ a : Fin j, (t a).val = e) := by
    intro t hkj hsum hpos heq_k
    have hmul_eq : ∑ a : Fin j, ((t a).val / e) * e = ∑ a : Fin j, (t a).val := by
      rw [← Finset.sum_mul, heq_k, hsum]
    have hdiv_exact : ∀ a : Fin j, ((t a).val / e) * e = (t a).val := by
      intro a
      by_contra hne
      have hlt : ((t a).val / e) * e < (t a).val :=
        lt_of_le_of_ne (Nat.div_mul_le_self (t a).val e) hne
      have hsum_lt := Finset.sum_lt_sum
        (fun b _ => Nat.div_mul_le_self (t b).val e)
        ⟨a, Finset.mem_univ a, hlt⟩
      omega
    have hge_e : ∀ a : Fin j, e ≤ (t a).val := by
      intro a
      have hpos_a := hpos a
      have hq_pos : 1 ≤ (t a).val / e := by
        by_contra h0
        have hzero : (t a).val / e = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        have hex := hdiv_exact a
        rw [hzero, zero_mul] at hex
        exact absurd hex (by omega)
      calc
        e = 1 * e := (one_mul e).symm
        _ ≤ ((t a).val / e) * e := Nat.mul_le_mul_right e hq_pos
        _ = (t a).val := hdiv_exact a
    have hjk_le : j * e ≤ k * e := by
      calc
        j * e = ∑ _a : Fin j, e := by simp
        _ ≤ ∑ a : Fin j, (t a).val := Finset.sum_le_sum (fun a _ => hge_e a)
        _ = k * e := hsum
    have hjk : j ≤ k := Nat.le_of_mul_le_mul_right hjk_le he_pos
    have hjeq : j = k := le_antisymm hjk hkj
    have hall_eq : ∀ a : Fin j, (t a).val = e := by
      intro a
      by_contra hne
      have hgt : e < (t a).val := lt_of_le_of_ne (hge_e a) (Ne.symm hne)
      have hsum_gt : j * e < k * e := by
        calc
          j * e = ∑ _b : Fin j, e := by simp
          _ < ∑ b : Fin j, (t b).val :=
            Finset.sum_lt_sum (fun b _ => hge_e b) ⟨a, Finset.mem_univ a, hgt⟩
          _ = k * e := hsum
      rw [hjeq] at hsum_gt
      exact lt_irrefl _ hsum_gt
    exact ⟨hjeq, hall_eq⟩
  have hterm_zero_of_zero : ∀ (t : Fin j → Fin (k * e + 1)),
      (∃ a : Fin j, (t a).val = 0) →
      (∏ a : Fin j, PowerSeries.coeff (t a).val (phiSeries - 1)) = 0 := by
    intro t ⟨a, ha0⟩
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff, phi_sub_one_const]
  have hterm_isPInt : ∀ (t : Fin j → Fin (k * e + 1)),
      (∑ a : Fin j, (t a).val = k * e) →
      IsPInt p ((p : ℚ) ^ k * ∏ a : Fin j, PowerSeries.coeff (t a).val (phiSeries - 1)) := by
    intro t hsum
    exact hasValGeNeg_mono (hsum_div_le t hsum) (hterm_val (k * e) t le_rfl)
  set T := (Finset.univ : Finset (Fin j → Fin (k * e + 1))).filter
      (fun t => ∑ a : Fin j, (t a).val = k * e)
  have hcoeff_eq :
      (p : ℚ) ^ k * PowerSeries.coeff (k * e) ((phiSeries - 1) ^ j) =
        ∑ t ∈ T, (p : ℚ) ^ k * ∏ a : Fin j, PowerSeries.coeff (t a).val (phiSeries - 1) := by
    rw [coeff_pow_eq_sum_tuples, Finset.mul_sum]
  rw [hcoeff_eq, modP_sum T _ (fun t ht => hterm_isPInt t (Finset.mem_filter.mp ht).2)]
  constructor
  · intro hkj
    refine Finset.sum_eq_zero (fun t ht => ?_)
    have hsum := (Finset.mem_filter.mp ht).2
    by_cases hpos : ∀ a : Fin j, 1 ≤ (t a).val
    · have hlt : ∑ a : Fin j, (t a).val / e < k := by
        apply lt_of_le_of_ne (hsum_div_le t hsum)
        intro heq
        have hjeq := (hstrict_of_ge t (le_of_lt hkj) hsum hpos heq).1
        omega
      exact modP_of_hasValGeNeg_lt hlt (hterm_val (k * e) t le_rfl)
    · push Not at hpos
      obtain ⟨a, ha⟩ := hpos
      rw [hterm_zero_of_zero t ⟨a, by omega⟩, mul_zero, modP_zero]
  · rintro rfl
    by_cases hk0 : j = 0
    · subst hk0
      have hT : T = Finset.univ := by
        ext t; simp [T]
      rw [hT]
      simp [modP_one]
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hk0
      have he_lt : e < j * e + 1 := by nlinarith
      let t0 : Fin j → Fin (j * e + 1) := fun _ => ⟨e, he_lt⟩
      have ht0_mem : t0 ∈ T := by
        simp [T, t0]
      rw [Finset.sum_eq_single t0]
      · have hprod_eq : (p : ℚ) ^ j * ∏ _a : Fin j, PowerSeries.coeff e (phiSeries - 1) =
            ((p : ℚ) * PowerSeries.coeff e (phiSeries - 1)) ^ j := by
          simp [mul_pow]
        have hcoeff_sub : PowerSeries.coeff e (phiSeries - 1) = PowerSeries.coeff e phiSeries := by
          rw [map_sub, PowerSeries.coeff_one]
          simp [show e ≠ 0 by omega]
        have hint_e : IsPInt p ((p : ℚ) * PowerSeries.coeff e phiSeries) := by
          have := phi_hasSeriesBound hp_odd e (by nlinarith)
          simpa [HasValGeNeg, e, Nat.div_self he_pos] using this
        dsimp only [t0]
        rw [hprod_eq, hcoeff_sub, modP_pow hint_e j, modP_p_mul_phi_e hp_odd]
      · intro t ht hne
        have hsum := (Finset.mem_filter.mp ht).2
        by_cases hpos : ∀ a : Fin j, 1 ≤ (t a).val
        · have hlt : ∑ a : Fin j, (t a).val / e < j := by
            apply lt_of_le_of_ne (hsum_div_le t hsum)
            intro heq
            have hall := (hstrict_of_ge t le_rfl hsum hpos heq).2
            apply hne
            ext a
            exact hall a
          exact modP_of_hasValGeNeg_lt hlt (hterm_val (j * e) t le_rfl)
        · push Not at hpos
          obtain ⟨a, ha⟩ := hpos
          rw [hterm_zero_of_zero t ⟨a, by omega⟩, mul_zero, modP_zero]
      · intro hnot; exact absurd ht0_mem hnot

/-- The explicit `(d+1)(d+2)/2 × (d+1)(d+2)/2` matrix from `docs/E288_Multiplicity_20261218.md` §2:
    `A_{(r,k),(i,j)} = p^k * [X^{r + k*(p-1)}] (X^i * (Φ(X) - 1)^j)`. -/
noncomputable def multiplicityMatrix (d p : ℕ) : Matrix (Idx d) (Idx d) ℚ :=
  fun u v =>
    let r := (ofLex u.val).1.val
    let k := (ofLex u.val).2.val
    let i := (ofLex v.val).1.val
    let j := (ofLex v.val).2.val
    (p : ℚ) ^ k * PowerSeries.coeff (r + k * (p - 1))
      (PowerSeries.X ^ i * (phiSeries - 1) ^ j)

lemma coeff_X_pow_mul_eq (f : PowerSeries ℚ) (i m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X ^ i * f) =
      if i ≤ m then PowerSeries.coeff (m - i) f else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases him : i ≤ m
  · simp only [him, ite_true]
    have hmem : (i, m - i) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (by omega)
    rw [Finset.sum_eq_single (i, m - i)]
    · simp [PowerSeries.coeff_X_pow]
    · intro x hx hne
      have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      have hx1 : x.1 ≠ i := by
        intro h1; apply hne; ext
        · exact h1
        · omega
      simp [PowerSeries.coeff_X_pow, hx1]
    · intro hnot; exact absurd hmem hnot
  · simp only [him, ite_false]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    have hx1 : x.1 ≠ i := by omega
    simp [PowerSeries.coeff_X_pow, hx1]

/-- Every entry of `multiplicityMatrix d p` is `p`-integral whenever `d + 1 < p`. -/
theorem multiplicityMatrix_isPInt {d p : ℕ} [hp : Fact p.Prime] (hd : 1 ≤ d) (hdp : d + 1 < p) :
    ∀ u v : Idx d, IsPInt p (multiplicityMatrix d p u v) := by
  set e := p - 1
  have hp_odd : 2 < p := by omega
  have he_pos : 0 < e := by omega
  have hpow_b : ∀ j, HasSeriesBound p (p * e) ((phiSeries - 1) ^ j) :=
    fun j => hasSeriesBound_pow (phi_sub_one_hasSeriesBound hp_odd) j
  intro u v
  dsimp only [multiplicityMatrix]
  set r := (ofLex u.val).1.val
  set k := (ofLex u.val).2.val
  set i := (ofLex v.val).1.val
  set j := (ofLex v.val).2.val
  have hrk : r + k ≤ d := u.property
  have hr_lt_e : r < e := by omega
  have hm_lt : r + k * e < p * e := by
    have hk_le : k ≤ d := by omega
    calc
      r + k * e < e + d * e := by nlinarith
      _ = (d + 1) * e := by ring
      _ < p * e := Nat.mul_lt_mul_of_pos_right hdp he_pos
  rw [coeff_X_pow_mul_eq]
  change IsPInt p ((p : ℚ) ^ k * if i ≤ r + k * e then
      PowerSeries.coeff (r + k * e - i) ((phiSeries - 1) ^ j) else 0)
  by_cases hi : i ≤ r + k * e
  · simp only [hi, ite_true]
    have hsub_lt : r + k * e - i < p * e := by omega
    have hval := hpow_b j (r + k * e - i) hsub_lt
    have hdiv_le : (r + k * e - i) / e ≤ k := by
      have hle : r + k * e - i ≤ r + k * e := Nat.sub_le _ _
      have h1 : (r + k * e - i) / e ≤ (r + k * e) / e := Nat.div_le_div_right hle
      have h2 : (r + k * e) / e = k := by
        rw [Nat.add_mul_div_right r k he_pos, Nat.div_eq_of_lt hr_lt_e, zero_add]
      omega
    exact hasValGeNeg_mono hdiv_le hval
  · simp only [hi, ite_false, mul_zero]
    exact isPInt_zero p

/-- Modulo `p`, `multiplicityMatrix d p` is lower-triangular with diagonal `(-1)^k ≠ 0`. -/
theorem multiplicityMatrix_modP_triangular_and_diag {d p : ℕ} [hp : Fact p.Prime]
    (hd : 1 ≤ d) (hdp : d + 1 < p) :
    ((multiplicityMatrix d p).map (modP p)).IsLowerTriangular ∧
      ∀ u : Idx d, (multiplicityMatrix d p).map (modP p) u u = (-1 : ZMod p) ^ (ofLex u.val).2.val := by
  set e := p - 1
  have hp_odd : 2 < p := by omega
  have he_pos : 0 < e := by omega
  have hpow_b : ∀ j, HasSeriesBound p (p * e) ((phiSeries - 1) ^ j) :=
    fun j => hasSeriesBound_pow (phi_sub_one_hasSeriesBound hp_odd) j
  constructor
  · intro u v huv
    simp only [Matrix.map_apply]
    dsimp only [multiplicityMatrix]
    set r := (ofLex u.val).1.val
    set k := (ofLex u.val).2.val
    set i := (ofLex v.val).1.val
    set j := (ofLex v.val).2.val
    have hrk : r + k ≤ d := u.property
    have hij : i + j ≤ d := v.property
    have hr_lt_e : r < e := by omega
    have hk_lt_p : k < p := by omega
    have huv_lt : u.val < v.val := OrderDual.toDual_lt_toDual.mp huv
    have hlex : r < i ∨ (r = i ∧ k < j) := by
      have h := Prod.Lex.lt_iff.mp huv_lt
      rcases h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨congrArg Fin.val h1, h2⟩
    rw [coeff_X_pow_mul_eq]
    change modP p ((p : ℚ) ^ k * if i ≤ r + k * e then
        PowerSeries.coeff (r + k * e - i) ((phiSeries - 1) ^ j) else 0) = 0
    rcases hlex with hri | ⟨hri, hkj⟩
    · by_cases hi : i ≤ r + k * e
      · simp only [hi, ite_true]
        have hsub_lt_ke : r + k * e - i < k * e := by omega
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, zero_mul, add_zero] at hi
          omega
        have hsub_lt : r + k * e - i < p * e := by nlinarith
        have hdiv_lt : (r + k * e - i) / e < k := by
          rw [Nat.div_lt_iff_lt_mul he_pos]
          exact hsub_lt_ke
        exact modP_of_hasValGeNeg_lt hdiv_lt (hpow_b j (r + k * e - i) hsub_lt)
      · simp only [hi, ite_false, mul_zero, modP_zero]
    · have hi : i ≤ r + k * e := by omega
      simp only [hi, ite_true, show r + k * e - i = k * e by omega]
      exact (modP_pow_ke_phi_sub_one hp_odd hk_lt_p).1 hkj
  · intro u
    simp only [Matrix.map_apply]
    dsimp only [multiplicityMatrix]
    set r := (ofLex u.val).1.val
    set k := (ofLex u.val).2.val
    have hrk : r + k ≤ d := u.property
    have hk_lt_p : k < p := by omega
    rw [coeff_X_pow_mul_eq]
    have hi : r ≤ r + k * (p - 1) := Nat.le_add_right r (k * (p - 1))
    simp only [hi, ite_true, Nat.add_sub_cancel_left]
    exact (modP_pow_ke_phi_sub_one hp_odd hk_lt_p).2 rfl

/-- Nonsingularity of `multiplicityMatrix d p` over `ℚ` for every `d ≥ 1` and prime `p > d + 1`. -/
theorem multiplicityMatrix_det_ne_zero {d p : ℕ} [hp : Fact p.Prime]
    (hd : 1 ≤ d) (hdp : d + 1 < p) :
    (multiplicityMatrix d p).det ≠ 0 := by
  intro hdet0
  obtain ⟨htri, hdiag⟩ := multiplicityMatrix_modP_triangular_and_diag (p := p) hd hdp
  have hmod_det : ((multiplicityMatrix d p).map (modP p)).det = 0 := by
    rw [← modP_det_eq_det_map (multiplicityMatrix d p) (multiplicityMatrix_isPInt hd hdp),
        hdet0, modP_zero]
  rw [Matrix.det_of_isLowerTriangular _ htri] at hmod_det
  have hprod_ne : (∏ u : Idx d, (multiplicityMatrix d p).map (modP p) u u) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun u _ => ?_)
    rw [hdiag u]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact hprod_ne hmod_det


/-! ## Section 6: Main Theorems (Hart E1-J5 — General Field `K` of Char 0 & Bertrand `< 2d^2`) -/

/-- For every `d ≥ 1`, prime `p > d + 1`, field `K` of characteristic 0 (in particular `ℂ`),
    and nonzero polynomial `Q(X, Y) = ∑_{i+j ≤ d} q_{i,j} X^i (Y - 1)^j`,
    the formal power series `Q(X, Φ(X))` has a nonzero coefficient of degree `m ≤ d * (p - 1)`
    (equivalently, after subtracting the `X^d` inversion shift, vanishing order `≤ d * (p - 2)`). -/
theorem multiplicity_bound_of_prime {d p : ℕ} (hd : 1 ≤ d) (hp_prime : Nat.Prime p)
    (hdp : d + 1 < p) {K : Type*} [Field K] [CharZero K]
    (Q : Idx d → K) (hQ : Q ≠ 0) :
    ∃ m : ℕ, m ≤ d * (p - 1) ∧
      (∑ v : Idx d, Q v *
        ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex v.val).1.val *
            (phiSeries - 1) ^ (ofLex v.val).2.val) : ℚ) : K)) ≠ 0 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hdet_q : (multiplicityMatrix d p).det ≠ 0 := multiplicityMatrix_det_ne_zero hd hdp
  let f : ℚ →+* K := Rat.castHom K
  have hdet_K : ((multiplicityMatrix d p).map f).det ≠ 0 := by
    change (f.mapMatrix (multiplicityMatrix d p)).det ≠ 0
    rw [← RingHom.map_det f (multiplicityMatrix d p)]
    intro h0
    have hq0 : (multiplicityMatrix d p).det = 0 :=
      (map_eq_zero_iff f (RingHom.injective f)).mp h0
    exact hdet_q hq0
  have hmv_ne : ((multiplicityMatrix d p).map f).mulVec Q ≠ 0 := by
    intro h0
    set M := (multiplicityMatrix d p).map f
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_K)
    have hQ0 : Q = 0 := by
      calc
        Q = (1 : Matrix (Idx d) (Idx d) K).mulVec Q := (Matrix.one_mulVec Q).symm
        _ = (M⁻¹ * M).mulVec Q := by rw [hinv]
        _ = M⁻¹.mulVec (M.mulVec Q) := (Matrix.mulVec_mulVec Q M⁻¹ M).symm
        _ = M⁻¹.mulVec 0 := by rw [h0]
        _ = 0 := Matrix.mulVec_zero M⁻¹
    exact hQ hQ0
  have hex : ∃ u : Idx d, ((multiplicityMatrix d p).map f).mulVec Q u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmv_ne (funext hall)
  obtain ⟨u, hu⟩ := hex
  set r := (ofLex u.val).1.val
  set k := (ofLex u.val).2.val
  have hm_le : r + k * (p - 1) ≤ d * (p - 1) := by
    have hrk : r + k ≤ d := u.property
    have hr_le : r ≤ (d - k) * (p - 1) := by
      have hp1 : 1 ≤ p - 1 := by omega
      calc
        r ≤ d - k := by omega
        _ = (d - k) * 1 := (mul_one _).symm
        _ ≤ (d - k) * (p - 1) := Nat.mul_le_mul_left (d - k) hp1
    have hdk : (d - k) * (p - 1) + k * (p - 1) = d * (p - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : k ≤ d)]
    omega
  refine ⟨r + k * (p - 1), hm_le, ?_⟩
  intro hsum0
  apply hu
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, multiplicityMatrix]
  have hfactor :
      ∑ v : Idx d, f ((p : ℚ) ^ k * PowerSeries.coeff (r + k * (p - 1))
          (PowerSeries.X ^ (ofLex v.val).1.val * (phiSeries - 1) ^ (ofLex v.val).2.val)) * Q v =
        f ((p : ℚ) ^ k) * ∑ v : Idx d, Q v *
          ((PowerSeries.coeff (r + k * (p - 1))
            (PowerSeries.X ^ (ofLex v.val).1.val * (phiSeries - 1) ^ (ofLex v.val).2.val) : ℚ) : K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [map_mul]
    change f ((p : ℚ) ^ k) * ((PowerSeries.coeff (r + k * (p - 1))
      (PowerSeries.X ^ (ofLex v.val).1.val * (phiSeries - 1) ^ (ofLex v.val).2.val) : ℚ) : K) * Q v = _
    ring
  rw [hfactor, hsum0, mul_zero]

/-- Quadratic formal vanishing-order bound (`docs/E288_Multiplicity_20261218.md` Main Proposition,
    Hart E1-J5): for every `d ≥ 1` and every characteristic-0 field `K` (e.g. `ℂ`),
    using Bertrand's postulate there is a prime `d + 1 < p ≤ 2*d + 1`, so every nonzero
    total-degree `≤ d` polynomial `Q(X, Y) = ∑_{i+j ≤ d} q_{i,j} X^i (Y - 1)^j` has a
    nonzero `X^m` coefficient in `Q(X, Φ(X))` with `m ≤ d * (2 * d - 1) + d = 2 * d ^ 2`
    (hence shifted order `m - d ≤ d * (2 * d - 1) < 2 * d ^ 2`). -/
theorem quadratic_multiplicity_bound {d : ℕ} (hd : 1 ≤ d)
    {K : Type*} [Field K] [CharZero K]
    (Q : Idx d → K) (hQ : Q ≠ 0) :
    ∃ m : ℕ, m ≤ 2 * d ^ 2 ∧ m - d < 2 * d ^ 2 ∧
      (∑ v : Idx d, Q v *
        ((PowerSeries.coeff m (PowerSeries.X ^ (ofLex v.val).1.val *
            (phiSeries - 1) ^ (ofLex v.val).2.val) : ℚ) : K)) ≠ 0 := by
  obtain ⟨p, hp_prime, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (d + 1) (by omega)
  have hp_ne_even : p ≠ 2 * (d + 1) := by
    intro heq
    have h2dvd : 2 ∣ p := ⟨d + 1, heq⟩
    rcases hp_prime.eq_one_or_self_of_dvd 2 h2dvd with h | h
    · omega
    · omega
  have hp_le : p ≤ 2 * d + 1 := by omega
  obtain ⟨m, hm_le, hm_ne⟩ := multiplicity_bound_of_prime hd hp_prime hgt Q hQ
  have hm_sq : m ≤ 2 * d ^ 2 := by
    calc
      m ≤ d * (p - 1) := hm_le
      _ ≤ d * (2 * d) := Nat.mul_le_mul_left d (by omega)
      _ = 2 * d ^ 2 := by ring
  have hd2_pos : 1 ≤ 2 * d ^ 2 := by nlinarith
  have hm_shift : m - d < 2 * d ^ 2 := by omega
  exact ⟨m, hm_sq, hm_shift, hm_ne⟩

end Erdos288.Multiplicity

