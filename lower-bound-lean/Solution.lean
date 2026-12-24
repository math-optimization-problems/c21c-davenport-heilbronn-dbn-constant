module

public import DavenportHeilbronnDBN.ThetaSym
import DavenportHeilbronnDBN.AnalyticBounds
import DavenportHeilbronnDBN.EvalSound
import DavenportHeilbronnDBN.NewtonDisk
import DavenportHeilbronnDBN.HeatIntegral


namespace DavenportHeilbronnDBN


public section

theorem dh_nonreal_simple_zero :
    ∃ z : ℂ, dhH t0Bound z = 0 ∧ deriv (dhH t0Bound) z ≠ 0 ∧ 0 < z.im := by
  have hfun1 : dhH t0Bound = fun w => 2 * heatF dhPhi t0Bound w :=
    funext (dhH_eq_two_mul_heatF t0Bound)
  have hd1 : ∀ z ∈ Metric.closedBall z0Val rVal,
      HasDerivAt (dhH t0Bound) (deriv (dhH t0Bound) z) z := by
    intro z _
    have h := (heatF_hasDerivAt dhPhi_heatKernel t0Bound z).const_mul (2 : ℂ)
    rw [hfun1, h.deriv]
    exact h
  have hfun2 : deriv (dhH t0Bound) = fun w => 2 * deriv (heatF dhPhi t0Bound) w := by
    ext w
    rw [hfun1]
    exact deriv_const_mul (2 : ℂ) (heatF_hasDerivAt dhPhi_heatKernel t0Bound w).differentiableAt
  have hd2 : ∀ z ∈ Metric.closedBall z0Val rVal,
      HasDerivAt (deriv (dhH t0Bound)) (deriv (deriv (dhH t0Bound)) z) z := by
    intro z _
    have h := (heatF_deriv_hasDerivAt dhPhi_heatKernel t0Bound z).const_mul (2 : ℂ)
    rw [hfun2, h.deriv]
    exact h
  obtain ⟨z, _, hz0, hdz, him⟩ := exists_uhp_simple_zero_in_closedBall
    (dhH t0Bound) z0Val rVal M2Val rVal_pos M2Val_nonneg rVal_lt_y0
    hd1 hd2 dh_deriv2_le_M2Val dh_newton_contraction_holds
  exact ⟨z, hz0, hdz, him⟩

theorem dh_eventual_real_zeros_threshold (t : ℝ)
    (h : ∀ s ≥ t, ∀ z : ℂ, dhH s z = 0 → z.im = 0) :
    t0Bound < t := by
  by_contra hle
  have hge : t ≤ t0Bound := le_of_not_gt hle
  obtain ⟨z, hz0, _, him⟩ := dh_nonreal_simple_zero
  have hz_real := h t0Bound hge z hz0
  linarith

end

end DavenportHeilbronnDBN
