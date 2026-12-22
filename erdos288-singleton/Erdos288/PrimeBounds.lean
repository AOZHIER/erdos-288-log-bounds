import Erdos288.Finiteness
import Mathlib.NumberTheory.LSeries.WeakPNT

namespace Erdos288.SingletonForm

open Filter Topology

theorem prime_estimate : PrimeEstimate := by
  have h := Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (Ioo_mem_nhds (show (999:ℝ)/1000 < 1 by norm_num)
    (show (1:ℝ) < 1001/1000 by norm_num)), eventually_gt_atTop 0] with n hn hn0
  change 999/1000 < Chebyshev.theta n / (n:ℝ) ∧ Chebyshev.theta n / (n:ℝ) < 1001/1000 at hn
  have e : primeProduct n = primorial n := by
    unfold primeProduct primorial
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨⟨_,u⟩,pr⟩ => ⟨by omega,pr⟩,
      fun ⟨l,pr⟩ => ⟨⟨pr.pos,by omega⟩,pr⟩⟩
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hn
  have pos : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  rw [e, ← Real.lt_log_iff_exp_lt pos, ← Real.log_lt_iff_lt_exp pos]
  exact ⟨(lt_div_iff₀ (by positivity)).mp hn.1,(div_lt_iff₀ (by positivity)).mp hn.2⟩

theorem lcm_estimate : ∀ᶠ a : ℕ in atTop,
    Real.log (Nat.lcmUpto (3*a)) < 301/100 * (a:ℝ) := by
  have h := Chebyshev.tendsto_psi_div_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (show (1:ℝ) < 1001/1000 by norm_num)))
  refine eventually_atTop.2 ⟨N+1, fun a ha => ?_⟩
  have he : Chebyshev.psi (↑(3*a : ℕ)) / (↑(3*a : ℕ) : ℝ) < 1001/1000 := hN (3*a) (by omega)
  rw [Chebyshev.psi_eq_log_lcmUpto] at he
  have hp : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  push_cast at he
  linarith [(div_lt_iff₀ (by positivity)).mp he]

theorem finite_of_forms (forms : ∀ᶠ b in atTop, FormAt b) : Solutions.Finite :=
  singleton_finite_of_form_and_prime_estimate forms prime_estimate

end Erdos288.SingletonForm
