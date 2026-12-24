module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import DavenportHeilbronnDBN.HeatIntegral


namespace DavenportHeilbronnDBN

public theorem exists_simple_zero_in_closedBall
    (f : ℂ → ℂ) (z0 : ℂ) (r M2 : ℝ)
    (hr : 0 < r)
    (hM2 : 0 ≤ M2)
    (hd1 : ∀ z ∈ Metric.closedBall z0 r, HasDerivAt f (deriv f z) z)
    (hd2 : ∀ z ∈ Metric.closedBall z0 r, HasDerivAt (deriv f) (deriv (deriv f) z) z)
    (hbound : ∀ z ∈ Metric.closedBall z0 r, ‖deriv (deriv f) z‖ ≤ M2)
    (hcond : ‖f z0‖ + M2 * r ^ 2 < ‖deriv f z0‖ * r) :
    ∃ z ∈ Metric.closedBall z0 r, f z = 0 ∧ deriv f z ≠ 0 := by
  have hM2r2_lt : M2 * r ^ 2 < ‖deriv f z0‖ * r :=
    lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hcond
  have hM2r_lt : M2 * r < ‖deriv f z0‖ := by
    have : (M2 * r) * r < ‖deriv f z0‖ * r := by linarith
    exact lt_of_mul_lt_mul_right this hr.le
  have hdp_pos : 0 < ‖deriv f z0‖ :=
    lt_of_le_of_lt (mul_nonneg hM2 hr.le) hM2r_lt
  have hdp_ne : deriv f z0 ≠ 0 := norm_pos_iff.mp hdp_pos
  have hz0_mem : z0 ∈ Metric.closedBall z0 r := Metric.mem_closedBall_self hr.le
  have hconv : Convex ℝ (Metric.closedBall z0 r) := convex_closedBall z0 r
  let g : ℂ → ℂ := fun z => z - f z / deriv f z0
  let g' : ℂ → ℂ := fun z => 1 - deriv f z / deriv f z0
  have hg_deriv : ∀ z ∈ Metric.closedBall z0 r, HasDerivWithinAt g (g' z) (Metric.closedBall z0 r) z := by
    intro z hz
    have h1 : HasDerivAt g (g' z) z := by
      have hid : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
      have hdiv : HasDerivAt (fun w : ℂ => f w / deriv f z0) (deriv f z / deriv f z0) z :=
        (hd1 z hz).div_const (deriv f z0)
      exact hid.sub hdiv
    exact h1.hasDerivWithinAt
  have hdf_lip : ∀ z ∈ Metric.closedBall z0 r, ‖deriv f z - deriv f z0‖ ≤ M2 * r := by
    intro z hz
    have h1 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hd2 w hw).hasDerivWithinAt) hbound hz0_mem hz
    have hdist : ‖z - z0‖ ≤ r := by
      simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hz)
    calc ‖deriv f z - deriv f z0‖
        ≤ M2 * ‖z - z0‖ := h1
      _ ≤ M2 * r := mul_le_mul_of_nonneg_left hdist hM2
  let K : ℝ := M2 * r / ‖deriv f z0‖
  have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg hM2 hr.le) hdp_pos.le
  have hK_lt : K < 1 := (div_lt_one hdp_pos).mpr hM2r_lt
  have hg'_bound : ∀ z ∈ Metric.closedBall z0 r, ‖g' z‖ ≤ K := by
    intro z hz
    have heq : g' z = (deriv f z0 - deriv f z) / deriv f z0 := by
      dsimp [g']
      field_simp [hdp_ne]
    rw [heq, norm_div, norm_sub_rev]
    exact div_le_div_of_nonneg_right (hdf_lip z hz) hdp_pos.le
  have hg_lip : ∀ x ∈ Metric.closedBall z0 r, ∀ y ∈ Metric.closedBall z0 r,
      ‖g y - g x‖ ≤ K * ‖y - x‖ := by
    intro x hx y hy
    exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg'_bound hx hy
  have hmaps : Set.MapsTo g (Metric.closedBall z0 r) (Metric.closedBall z0 r) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hstep1 : ‖g z - g z0‖ ≤ K * ‖z - z0‖ := hg_lip z0 hz0_mem z hz
    have hdist : ‖z - z0‖ ≤ r := by
      simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hz)
    have hstep2 : ‖g z0 - z0‖ = ‖f z0‖ / ‖deriv f z0‖ := by
      dsimp [g]
      rw [sub_sub_cancel_left, norm_neg, norm_div]
    calc ‖g z - z0‖
        = ‖(g z - g z0) + (g z0 - z0)‖ := by ring_nf
      _ ≤ ‖g z - g z0‖ + ‖g z0 - z0‖ := norm_add_le _ _
      _ ≤ K * r + ‖f z0‖ / ‖deriv f z0‖ := by
          linarith [mul_le_mul_of_nonneg_left hdist hK_nn]
      _ = (‖f z0‖ + M2 * r ^ 2) / ‖deriv f z0‖ := by
          dsimp [K]
          field_simp [hdp_pos.ne']
          ring
      _ ≤ (‖deriv f z0‖ * r) / ‖deriv f z0‖ :=
          div_le_div_of_nonneg_right hcond.le hdp_pos.le
      _ = r := by field_simp [hdp_pos.ne']
  let Knn : NNReal := ⟨K, hK_nn⟩
  have hKnn_lt : Knn < 1 := by exact_mod_cast hK_lt
  have hcontr : ContractingWith Knn (hmaps.restrict g (Metric.closedBall z0 r) (Metric.closedBall z0 r)) := by
    refine ⟨hKnn_lt, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (g x.1) (g y.1) ≤ K * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    simpa [norm_sub_rev] using hg_lip y.1 y.2 x.1 x.2
  have hcomplete : IsComplete (Metric.closedBall z0 r) :=
    Metric.isClosed_closedBall.isComplete
  have hfin : edist z0 (g z0) ≠ ⊤ := edist_ne_top z0 (g z0)
  obtain ⟨z, hz_mem, hfix, _, _⟩ := hcontr.exists_fixedPoint' hcomplete hmaps hz0_mem hfin
  refine ⟨z, hz_mem, ?_, ?_⟩
  · have hgz : z - f z / deriv f z0 = z := hfix
    have hdiv0 : f z / deriv f z0 = 0 := by linear_combination -hgz
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hdp_ne
  · intro hdz0
    have hsub := hdf_lip z hz_mem
    rw [hdz0, zero_sub, norm_neg] at hsub
    linarith

public theorem exists_uhp_simple_zero_in_closedBall
    (f : ℂ → ℂ) (z0 : ℂ) (r M2 : ℝ)
    (hr : 0 < r)
    (hM2 : 0 ≤ M2)
    (hUHP : r < z0.im)
    (hd1 : ∀ z ∈ Metric.closedBall z0 r, HasDerivAt f (deriv f z) z)
    (hd2 : ∀ z ∈ Metric.closedBall z0 r, HasDerivAt (deriv f) (deriv (deriv f) z) z)
    (hbound : ∀ z ∈ Metric.closedBall z0 r, ‖deriv (deriv f) z‖ ≤ M2)
    (hcond : ‖f z0‖ + M2 * r ^ 2 < ‖deriv f z0‖ * r) :
    ∃ z ∈ Metric.closedBall z0 r, f z = 0 ∧ deriv f z ≠ 0 ∧ 0 < z.im := by
  obtain ⟨z, hz, hfz, hdz⟩ :=
    exists_simple_zero_in_closedBall f z0 r M2 hr hM2 hd1 hd2 hbound hcond
  refine ⟨z, hz, hfz, hdz, ?_⟩
  have hdist : ‖z - z0‖ ≤ r := by
    simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hz)
  have him : |z.im - z0.im| ≤ r := by
    calc |z.im - z0.im|
        = |(z - z0).im| := by rfl
      _ ≤ ‖z - z0‖ := Complex.abs_im_le_norm (z - z0)
      _ ≤ r := hdist
  have := (abs_le.mp him).1
  linarith

end DavenportHeilbronnDBN
