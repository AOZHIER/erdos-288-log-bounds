import Erdos288.PrimeBounds

namespace Erdos288.SingletonForm
open Filter Topology

noncomputable def lower : Fin 5 → ℝ := ![1/5,2/5,4/7,3/5,4/5]
noncomputable def upper : Fin 5 → ℝ := ![2/7,3/7,2/3,2/3,1]

noncomputable def leftRate (i : Fin 5) (j : ℕ) : ℝ :=
  1 / (j + upper i - 1/10000)
noncomputable def rightRate (i : Fin 5) (j : ℕ) : ℝ :=
  1 / (j + lower i + 1/10000)

private lemma rates (i : Fin 5) (j : ℕ) :
    0 < leftRate i j ∧ leftRate i j ≤ rightRate i j := by
  have h : 0 < lower i + 1/10000 ∧ lower i + 1/10000 < upper i - 1/10000 := by
    fin_cases i <;> norm_num [lower, upper]
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by linarith) (by linarith)⟩

/-- Primes in (a/(j+U-ε),a/(j+L+ε)]. Endpoints on the left may be dropped. -/
noncomputable def band (a : ℕ) (i : Fin 5) (j : ℕ) : ℕ :=
  primorial ⌊rightRate i j * a⌋₊ / primorial ⌊leftRate i j * a⌋₊

noncomputable def commonFactor (a : ℕ) : ℕ :=
  ∏ i : Fin 5, ∏ j ∈ Finset.range 32, band a i j

private theorem band_spec (a : ℕ) (i : Fin 5) (j : ℕ) :
    0 < band a i j ∧ Real.log (band a i j) =
      Chebyshev.theta (rightRate i j * a) - Chebyshev.theta (leftRate i j * a) := by
  have hd := primorial_dvd_primorial (Nat.floor_mono
    (mul_le_mul_of_nonneg_right (rates i j).2 (Nat.cast_nonneg (α := ℝ) a)))
  have e : band a i j * primorial ⌊leftRate i j * a⌋₊ = primorial ⌊rightRate i j * a⌋₊ :=
    Nat.div_mul_cancel hd
  have pos : 0 < band a i j := Nat.pos_of_ne_zero (by
    intro h
    rw [h, zero_mul] at e
    exact (primorial_ne_zero _) e.symm)
  refine ⟨pos, ?_⟩
  rw [Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial, ← e,
    Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast primorial_ne_zero _)]
  ring

private theorem scaled_theta {t : ℝ} (ht : 0 < t) :
    Tendsto (fun a : ℕ => Chebyshev.theta (t * a) / a) atTop (𝓝 t) := by
  have h := (Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ht)).mul_const t
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  simp only [Function.comp_apply]
  field_simp

noncomputable def bandMass : ℝ :=
  ∑ i : Fin 5, ∑ j ∈ Finset.range 32, (rightRate i j - leftRate i j)

theorem commonFactor_limit :
    Tendsto (fun a : ℕ => Real.log (commonFactor a) / a) atTop (𝓝 bandMass) := by
  have hp (a : ℕ) (i : Fin 5) (j : ℕ) : (band a i j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (band_spec a i j).1.ne'
  have e (a : ℕ) : Real.log (commonFactor a) / a =
      ∑ i : Fin 5, ∑ j ∈ Finset.range 32,
        (Chebyshev.theta (rightRate i j * a) / a - Chebyshev.theta (leftRate i j * a) / a) := by
    simp only [commonFactor, Nat.cast_prod]
    rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => hp a i j)), Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.log_prod (fun j _ => hp a i j), Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [(band_spec a i j).2, sub_div]
  simp_rw [e]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (scaled_theta ((rates i j).1.trans_le (rates i j).2)).sub (scaled_theta (rates i j).1)

set_option maxHeartbeats 4000000 in
theorem mass_lower : 270/100 < bandMass := by
  norm_num [bandMass, Fin.sum_univ_succ, Finset.sum_range_succ, leftRate, rightRate, lower, upper]

theorem commonFactor_growth : ∀ᶠ a : ℕ in atTop,
    270/100 * a < Real.log (commonFactor a) := by
  filter_upwards [commonFactor_limit.eventually (lt_mem_nhds mass_lower),
    eventually_gt_atTop 0] with a h ha
  exact (lt_div_iff₀ (by positivity : (0:ℝ) < a)).mp h

end Erdos288.SingletonForm
