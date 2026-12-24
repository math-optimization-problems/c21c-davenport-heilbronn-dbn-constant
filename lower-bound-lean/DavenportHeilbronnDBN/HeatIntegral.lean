module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import DavenportHeilbronnDBN.TrapezoidError


namespace DavenportHeilbronnDBN

open Complex MeasureTheory Filter Set Topology

public structure HeatKernel (Φ : ℝ → ℝ) : Prop where
  cont : Continuous Φ
  decay : ∃ C ≥ (0 : ℝ), ∃ c > (0 : ℝ), ∀ u ≥ (0 : ℝ), |Φ u| ≤ C * Real.exp (-c * Real.exp (2 * u))

public noncomputable def heatF (Φ : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))

public theorem norm_cos_mul_ofReal_le (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (|z.im| * u) := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * (u : ℂ) * I)‖ = Real.exp (-z.im * u) := by
    rw [Complex.norm_exp]; congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have h2 : ‖Complex.exp (-(z * (u : ℂ)) * I)‖ = Real.exp (z.im * u) := by
    rw [Complex.norm_exp]; congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hle1 : Real.exp (-z.im * u) ≤ Real.exp (|z.im| * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs z.im) hu)
  have hle2 : Real.exp (z.im * u) ≤ Real.exp (|z.im| * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self z.im) hu)
  calc ‖(Complex.exp (z * (u : ℂ) * I) + Complex.exp (-(z * (u : ℂ)) * I)) / 2‖
      = ‖Complex.exp (z * (u : ℂ) * I) + Complex.exp (-(z * (u : ℂ)) * I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (z * (u : ℂ) * I)‖ + ‖Complex.exp (-(z * (u : ℂ)) * I)‖) / 2 := by
        linarith [norm_add_le (Complex.exp (z * (u : ℂ) * I)) (Complex.exp (-(z * (u : ℂ)) * I))]
    _ ≤ (Real.exp (|z.im| * u) + Real.exp (|z.im| * u)) / 2 := by rw [h1, h2]; linarith
    _ = Real.exp (|z.im| * u) := by ring

public theorem norm_sin_mul_ofReal_le (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.sin (z * (u : ℂ))‖ ≤ Real.exp (|z.im| * u) := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-(z * (u : ℂ)) * I)‖ = Real.exp (z.im * u) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  have h2 : ‖Complex.exp (z * (u : ℂ) * I)‖ = Real.exp (-z.im * u) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  have hle1 : Real.exp (z.im * u) ≤ Real.exp (|z.im| * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self z.im) hu)
  have hle2 : Real.exp (-z.im * u) ≤ Real.exp (|z.im| * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs z.im) hu)
  calc ‖(Complex.exp (-(z * (u : ℂ)) * I) - Complex.exp (z * (u : ℂ) * I)) * I / 2‖
      = ‖Complex.exp (-(z * (u : ℂ)) * I) - Complex.exp (z * (u : ℂ) * I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-(z * (u : ℂ)) * I)‖ + ‖Complex.exp (z * (u : ℂ) * I)‖) / 2 := by
        linarith [norm_sub_le (Complex.exp (-(z * (u : ℂ)) * I)) (Complex.exp (z * (u : ℂ) * I))]
    _ ≤ (Real.exp (|z.im| * u) + Real.exp (|z.im| * u)) / 2 := by rw [h1, h2]; linarith
    _ = Real.exp (|z.im| * u) := by ring

private theorem superexp_le_const_exp_neg (c t M : ℝ) (hc : 0 < c) (k : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ u ≥ (0 : ℝ),
      u ^ k * Real.exp (t * u ^ 2 + M * u) * Real.exp (-c * Real.exp (2 * u)) ≤ A * Real.exp (-u) := by
  have hlim : Tendsto (fun u : ℝ =>
      u ^ k * Real.exp (t * u ^ 2 + (M + 1) * u - c * Real.exp (2 * u))) atTop (𝓝 0) := by
    have hpoly : ∀ u ≥ (0 : ℝ), u ^ k ≤ (Nat.factorial k : ℝ) * Real.exp u := by
      intro u hu
      have hsum := Real.sum_le_exp_of_nonneg hu (k + 1)
      have hterm : u ^ k / (Nat.factorial k : ℝ) ≤
          ∑ m ∈ Finset.range (k + 1), u ^ m / (Nat.factorial m : ℝ) :=
        Finset.single_le_sum (f := fun m : ℕ => u ^ m / (Nat.factorial m : ℝ))
          (fun m _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      exact (div_le_iff₀ hfac).mp (hterm.trans hsum) |>.trans_eq (mul_comm _ _)
    have hexp_dom : ∀ u ≥ (0 : ℝ), (2 * u) ^ 3 / 6 ≤ Real.exp (2 * u) := by
      intro u hu
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * u) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hsum
      have hnn1 : 0 ≤ 2 * u := by linarith
      have hnn2 : 0 ≤ (2 * u) ^ 2 / 2 := by positivity
      linarith
    have hquad_tend : Tendsto (fun u : ℝ =>
        t * u ^ 2 + (M + 2) * u - c * ((2 * u) ^ 3 / 6)) atTop atBot := by
      have hrewrite : (fun u : ℝ => t * u ^ 2 + (M + 2) * u - c * ((2 * u) ^ 3 / 6)) =
          (fun u : ℝ => u ^ 3 * (-(4 * c / 3) + t * u⁻¹ + (M + 2) * (u ^ 2)⁻¹)) := by
        ext u
        by_cases hu : u = 0
        · subst hu; simp
        · field_simp [hu]; ring
      have hfac1 : Tendsto (fun u : ℝ => u ^ 3) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 3 ≠ 0)
      have hfac2 : Tendsto (fun u : ℝ => -(4 * c / 3) + t * u⁻¹ + (M + 2) * (u ^ 2)⁻¹)
          atTop (𝓝 (-(4 * c / 3))) := by
        have h1 : Tendsto (fun u : ℝ => t * u⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.const_mul t
        have h2 : Tendsto (fun u : ℝ => (M + 2) * (u ^ 2)⁻¹) atTop (𝓝 0) := by
          have : Tendsto (fun u : ℝ => (u ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa using this.const_mul (M + 2)
        simpa using (tendsto_const_nhds.add h1).add h2
      rw [hrewrite]
      exact hfac1.atTop_mul_neg (by linarith : -(4 * c / 3) < 0) hfac2
    refine squeeze_zero_norm' (a := fun u : ℝ =>
        (Nat.factorial k : ℝ) * Real.exp (t * u ^ 2 + (M + 2) * u - c * ((2 * u) ^ 3 / 6))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      have hnn : 0 ≤ u ^ k * Real.exp (t * u ^ 2 + (M + 1) * u - c * Real.exp (2 * u)) := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      calc u ^ k * Real.exp (t * u ^ 2 + (M + 1) * u - c * Real.exp (2 * u))
          ≤ ((Nat.factorial k : ℝ) * Real.exp u) * Real.exp (t * u ^ 2 + (M + 1) * u - c * Real.exp (2 * u)) :=
            mul_le_mul_of_nonneg_right (hpoly u hu) (Real.exp_pos _).le
        _ = (Nat.factorial k : ℝ) * Real.exp (t * u ^ 2 + (M + 2) * u - c * Real.exp (2 * u)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (Nat.factorial k : ℝ) * Real.exp (t * u ^ 2 + (M + 2) * u - c * ((2 * u) ^ 3 / 6)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact Real.exp_le_exp.mpr (by nlinarith [hexp_dom u hu])
    · simpa using (Real.tendsto_exp_atBot.comp hquad_tend).const_mul (Nat.factorial k : ℝ)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  set R0 : ℝ := max R 0
  have hcont : Continuous (fun u : ℝ =>
      u ^ k * Real.exp (t * u ^ 2 + (M + 1) * u - c * Real.exp (2 * u))) := by
    fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) R0) hcont.continuousOn
  refine ⟨max (max B 1) 0, le_max_right _ _, fun u hu => ?_⟩
  have hbound_prod : u ^ k * Real.exp (t * u ^ 2 + (M + 1) * u - c * Real.exp (2 * u)) ≤ max (max B 1) 0 := by
    by_cases hle : u ≤ R0
    · have h1 := hB u ⟨hu, hle⟩
      have hnn : 0 ≤ u ^ k * Real.exp (t * u ^ 2 + (M + 1) * u - c * Real.exp (2 * u)) := by positivity
      rw [Real.norm_of_nonneg hnn] at h1
      exact h1.trans ((le_max_left B 1).trans (le_max_left _ 0))
    · have hge : R ≤ u := le_trans (le_max_left R 0) (le_of_not_ge hle)
      have h1 := hR u hge
      rw [Real.dist_eq, sub_zero] at h1
      have hnn : 0 ≤ u ^ k * Real.exp (t * u ^ 2 + (M + 1) * u - c * Real.exp (2 * u)) := by positivity
      rw [abs_of_nonneg hnn] at h1
      exact h1.le.trans ((le_max_right B 1).trans (le_max_left _ 0))
  have heq : u ^ k * Real.exp (t * u ^ 2 + M * u) * Real.exp (-c * Real.exp (2 * u)) =
      (u ^ k * Real.exp (t * u ^ 2 + (M + 1) * u - c * Real.exp (2 * u))) * Real.exp (-u) := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hbound_prod (Real.exp_pos _).le

private theorem integrableOn_exp_neg_Ioi :
    IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) volume := by
  have hcont : ContinuousWithinAt (fun u : ℝ => -Real.exp (-u)) (Ici 0) 0 :=
    (Real.continuous_exp.comp continuous_neg).neg.continuousWithinAt
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      (Real.hasDerivAt_exp (-u)).comp u h1
    have h3 : HasDerivAt (fun x : ℝ => -(Real.exp (-x))) (-(Real.exp (-u) * (-1))) u := h2.neg
    simpa using h3
  have hlim : Tendsto (fun u : ℝ => -Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun _ _ => (Real.exp_pos _).le) hlim

public theorem HeatKernel.integrable_weighted {Φ : ℝ → ℝ} (hΦ : HeatKernel Φ)
    (t M : ℝ) (k : ℕ) :
    IntegrableOn (fun u : ℝ => |Φ u| * Real.exp (t * u ^ 2 + M * u) * u ^ k) (Ioi 0) volume := by
  obtain ⟨C, hC, c, hc, hdecay⟩ := hΦ.decay
  obtain ⟨A, _hA, hdom⟩ := superexp_le_const_exp_neg c t M hc k
  have hcont : Continuous (fun u : ℝ => |Φ u| * Real.exp (t * u ^ 2 + M * u) * u ^ k) := by
    have := hΦ.cont
    fun_prop
  refine (integrableOn_exp_neg_Ioi.const_mul (C * A)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  have hnn : 0 ≤ |Φ u| * Real.exp (t * u ^ 2 + M * u) * u ^ k := by positivity
  rw [Real.norm_of_nonneg hnn]
  calc |Φ u| * Real.exp (t * u ^ 2 + M * u) * u ^ k
      ≤ (C * Real.exp (-c * Real.exp (2 * u))) * Real.exp (t * u ^ 2 + M * u) * u ^ k := by
        have h1 := hdecay u hu0
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (pow_nonneg hu0 _)
    _ = C * (u ^ k * Real.exp (t * u ^ 2 + M * u) * Real.exp (-c * Real.exp (2 * u))) := by ring
    _ ≤ C * (A * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hdom u hu0) hC
    _ = (C * A) * Real.exp (-u) := by ring

public theorem heatF_hasDerivAt {Φ : ℝ → ℝ} (hΦ : HeatKernel Φ) (t : ℝ) (z0 : ℂ) :
    HasDerivAt (heatF Φ t)
      (∫ u in Ioi (0 : ℝ), -(((Real.exp (t * u ^ 2) * Φ u * u : ℝ) : ℂ)) * Complex.sin (z0 * (u : ℂ))) z0 := by
  set M : ℝ := |z0.im| + 1
  set F : ℂ → ℝ → ℂ := fun z u => ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))
  set F' : ℂ → ℝ → ℂ := fun z u => -(((Real.exp (t * u ^ 2) * Φ u * u : ℝ) : ℂ)) * Complex.sin (z * (u : ℂ))
  set bound : ℝ → ℝ := fun u => |Φ u| * Real.exp (t * u ^ 2 + M * u) * u ^ 1
  have h_meas : ∀ᶠ z in 𝓝 z0, AEStronglyMeasurable (F z) (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall fun z => by
      have : Continuous (F z) := by have := hΦ.cont; fun_prop
      exact this.aestronglyMeasurable
  have h_int : Integrable (F z0) (volume.restrict (Ioi (0 : ℝ))) := by
    have hdom := hΦ.integrable_weighted t |z0.im| 0
    have hcont : Continuous (F z0) := by have := hΦ.cont; fun_prop
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos := norm_cos_mul_ofReal_le z0 (le_of_lt hu)
    calc Real.exp (t * u ^ 2) * |Φ u| * ‖Complex.cos (z0 * (u : ℂ))‖
        ≤ Real.exp (t * u ^ 2) * |Φ u| * Real.exp (|z0.im| * u) :=
          mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = |Φ u| * Real.exp (t * u ^ 2 + |z0.im| * u) * u ^ 0 := by
          rw [Real.exp_add, pow_zero, mul_one]; ring
  have h_meas' : AEStronglyMeasurable (F' z0) (volume.restrict (Ioi (0 : ℝ))) := by
    have : Continuous (F' z0) := by have := hΦ.cont; fun_prop
    exact this.aestronglyMeasurable
  have h_bound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    hΦ.integrable_weighted t M 1
  have h_bound : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z0 1, ‖F' z u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
    have hu0 : 0 ≤ u := le_of_lt hu
    have hzim : |z.im| ≤ M := by
      have hd : ‖z - z0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have him : |z.im - z0.im| ≤ ‖z - z0‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z0)
      have htri : |z.im| ≤ |z.im - z0.im| + |z0.im| := by
        have := abs_add_le (z.im - z0.im) z0.im; simpa using this
      dsimp [M]; linarith
    dsimp [F', bound]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hu0]
    have hsin := (norm_sin_mul_ofReal_le z hu0).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzim hu0))
    calc Real.exp (t * u ^ 2) * |Φ u| * u * ‖Complex.sin (z * (u : ℂ))‖
        ≤ Real.exp (t * u ^ 2) * |Φ u| * u * Real.exp (M * u) :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = |Φ u| * Real.exp (t * u ^ 2 + M * u) * u ^ 1 := by
          rw [Real.exp_add, pow_one]; ring
  have h_diff : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z0 1, HasDerivAt (fun w => F w u) (F' z u) z := by
    refine Eventually.of_forall fun u z _ => ?_
    dsimp [F, F']
    have h1 : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => Complex.cos (w * (u : ℂ))) (-Complex.sin (z * (u : ℂ)) * (u : ℂ)) z :=
      h1.ccos
    have h3 := h2.const_mul ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ)
    convert h3 using 1
    push_cast; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z0 zero_lt_one)
    h_meas h_int h_meas' h_bound h_bound_int h_diff).2

public theorem heatF_deriv_eq {Φ : ℝ → ℝ} (hΦ : HeatKernel Φ) (t : ℝ) (z : ℂ) :
    deriv (heatF Φ t) z =
      ∫ u in Ioi (0 : ℝ), -(((Real.exp (t * u ^ 2) * Φ u * u : ℝ) : ℂ)) * Complex.sin (z * (u : ℂ)) :=
  (heatF_hasDerivAt hΦ t z).deriv

public theorem heatF_deriv_hasDerivAt {Φ : ℝ → ℝ} (hΦ : HeatKernel Φ) (t : ℝ) (z0 : ℂ) :
    HasDerivAt (deriv (heatF Φ t))
      (∫ u in Ioi (0 : ℝ), -(((Real.exp (t * u ^ 2) * Φ u * u ^ 2 : ℝ) : ℂ)) * Complex.cos (z0 * (u : ℂ))) z0 := by
  have hfun : deriv (heatF Φ t) = fun z =>
      ∫ u in Ioi (0 : ℝ), -(((Real.exp (t * u ^ 2) * Φ u * u : ℝ) : ℂ)) * Complex.sin (z * (u : ℂ)) := by
    ext z; exact heatF_deriv_eq hΦ t z
  rw [hfun]
  set M : ℝ := |z0.im| + 1
  set G : ℂ → ℝ → ℂ := fun z u => -(((Real.exp (t * u ^ 2) * Φ u * u : ℝ) : ℂ)) * Complex.sin (z * (u : ℂ))
  set G' : ℂ → ℝ → ℂ := fun z u => -(((Real.exp (t * u ^ 2) * Φ u * u ^ 2 : ℝ) : ℂ)) * Complex.cos (z * (u : ℂ))
  set bound : ℝ → ℝ := fun u => |Φ u| * Real.exp (t * u ^ 2 + M * u) * u ^ 2
  have h_meas : ∀ᶠ z in 𝓝 z0, AEStronglyMeasurable (G z) (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall fun z => by
      have : Continuous (G z) := by have := hΦ.cont; fun_prop
      exact this.aestronglyMeasurable
  have h_int : Integrable (G z0) (volume.restrict (Ioi (0 : ℝ))) := by
    have hdom := hΦ.integrable_weighted t |z0.im| 1
    have hcont : Continuous (G z0) := by have := hΦ.cont; fun_prop
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    dsimp [G]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hu0]
    have hsin := norm_sin_mul_ofReal_le z0 hu0
    calc Real.exp (t * u ^ 2) * |Φ u| * u * ‖Complex.sin (z0 * (u : ℂ))‖
        ≤ Real.exp (t * u ^ 2) * |Φ u| * u * Real.exp (|z0.im| * u) :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = |Φ u| * Real.exp (t * u ^ 2 + |z0.im| * u) * u ^ 1 := by
          rw [Real.exp_add, pow_one]; ring
  have h_meas' : AEStronglyMeasurable (G' z0) (volume.restrict (Ioi (0 : ℝ))) := by
    have : Continuous (G' z0) := by have := hΦ.cont; fun_prop
    exact this.aestronglyMeasurable
  have h_bound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    hΦ.integrable_weighted t M 2
  have h_bound : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z0 1, ‖G' z u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
    have hu0 : 0 ≤ u := le_of_lt hu
    have hzim : |z.im| ≤ M := by
      have hd : ‖z - z0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have him : |z.im - z0.im| ≤ ‖z - z0‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z0)
      have htri : |z.im| ≤ |z.im - z0.im| + |z0.im| := by
        have := abs_add_le (z.im - z0.im) z0.im; simpa using this
      dsimp [M]; linarith
    dsimp [G', bound]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg u)]
    have hcos := (norm_cos_mul_ofReal_le z hu0).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzim hu0))
    calc Real.exp (t * u ^ 2) * |Φ u| * u ^ 2 * ‖Complex.cos (z * (u : ℂ))‖
        ≤ Real.exp (t * u ^ 2) * |Φ u| * u ^ 2 * Real.exp (M * u) :=
          mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = |Φ u| * Real.exp (t * u ^ 2 + M * u) * u ^ 2 := by
          rw [Real.exp_add]; ring
  have h_diff : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z0 1, HasDerivAt (fun w => G w u) (G' z u) z := by
    refine Eventually.of_forall fun u z _ => ?_
    dsimp [G, G']
    have h1 : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => Complex.sin (w * (u : ℂ))) (Complex.cos (z * (u : ℂ)) * (u : ℂ)) z :=
      h1.csin
    have h3 := h2.const_mul (-(((Real.exp (t * u ^ 2) * Φ u * u : ℝ) : ℂ)))
    convert h3 using 1
    push_cast; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z0 zero_lt_one)
    h_meas h_int h_meas' h_bound h_bound_int h_diff).2

public theorem heatF_deriv2_eq {Φ : ℝ → ℝ} (hΦ : HeatKernel Φ) (t : ℝ) (z : ℂ) :
    deriv (deriv (heatF Φ t)) z =
      ∫ u in Ioi (0 : ℝ), -(((Real.exp (t * u ^ 2) * Φ u * u ^ 2 : ℝ) : ℂ)) * Complex.cos (z * (u : ℂ)) :=
  (heatF_deriv_hasDerivAt hΦ t z).deriv

end DavenportHeilbronnDBN
