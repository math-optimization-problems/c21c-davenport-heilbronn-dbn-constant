module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import DavenportHeilbronnDBN.ThetaSym


namespace DavenportHeilbronnDBN

open Complex MeasureTheory Filter Set Topology
open scoped FourierTransform Real


private theorem integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Ioi 0) volume := by
  have hcont : ContinuousWithinAt (fun t : ℝ => -(1 / c) * Real.exp (-c * t)) (Ici 0) 0 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul (-(1 / c))).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 / c) * Real.exp (-c * t)) (Real.exp (-c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (Real.exp (-c * x) * (-c)) x :=
      (Real.hasDerivAt_exp (-c * x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => -(1 / c) * Real.exp (-c * t))
        (-(1 / c) * (Real.exp (-c * x) * (-c))) x := h2.const_mul (-(1 / c))
    have heq : -(1 / c) * (Real.exp (-c * x) * (-c)) = Real.exp (-c * x) := by
      field_simp [hc.ne']
    rwa [heq] at h3
  have hlim : Tendsto (fun t : ℝ => -(1 / c) * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (-(1 / c))
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun x _ => (Real.exp_pos _).le) hlim

private theorem integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-c * x) = 1 / c := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 / c) * Real.exp (-c * t)) (Real.exp (-c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (Real.exp (-c * x) * (-c)) x :=
      (Real.hasDerivAt_exp (-c * x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => -(1 / c) * Real.exp (-c * t))
        (-(1 / c) * (Real.exp (-c * x) * (-c))) x := h2.const_mul (-(1 / c))
    have heq : -(1 / c) * (Real.exp (-c * x) * (-c)) = Real.exp (-c * x) := by
      field_simp [hc.ne']
    rwa [heq] at h3
  have hlim : Tendsto (fun t : ℝ => -(1 / c) * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (-(1 / c))
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_Ioi hc) hlim
  simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
  exact hval

private theorem integral_even_eq_two_mul_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf_int : Integrable f volume) (hEven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), f x := by
  have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) := Iic_disjoint_Ioi le_rfl
  have hsplit : ∫ x : ℝ, f x = (∫ x in Iic (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f x := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn]
  have hneg : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi]
    have hcomp := Measure.integral_comp_mul_left ((Iio (0 : ℝ)).indicator f) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hcomp
    rw [← hcomp]
    congr 1; ext x
    by_cases hx : 0 < x
    · have h1 : -x ∈ Iio (0 : ℝ) := by simp [hx]
      have h2 : x ∈ Ioi (0 : ℝ) := hx
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hEven x]
    · have h1 : -x ∉ Iio (0 : ℝ) := by simp [hx]
      have h2 : x ∉ Ioi (0 : ℝ) := hx
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hsplit, hneg, two_smul]

private theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := by
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Ioi 0) volume := by
    refine (integrableOn_exp_neg_mul_Ioi hc).congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  have hIio : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Iio 0) volume := by
    have h1 : Integrable ((Ioi (0 : ℝ)).indicator (fun x => Real.exp (-c * |x|))) volume :=
      hIoi.integrable_indicator measurableSet_Ioi
    have h2 : Integrable (fun x => (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-c * |t|)) ((-1 : ℝ) * x)) volume :=
      h1.comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)
    have h2_eq : (fun x => (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-c * |t|)) ((-1 : ℝ) * x)) =
        (Iio (0 : ℝ)).indicator (fun x => Real.exp (-c * |x|)) := by
      ext x
      by_cases hx : x < 0
      · have h1m : (-1 : ℝ) * x ∈ Ioi (0 : ℝ) := by simp [hx]
        have h2m : x ∈ Iio (0 : ℝ) := hx
        rw [Set.indicator_of_mem h1m, Set.indicator_of_mem h2m]
        simp [abs_neg]
      · have h1m : (-1 : ℝ) * x ∉ Ioi (0 : ℝ) := by simp [hx]
        have h2m : x ∉ Iio (0 : ℝ) := hx
        rw [Set.indicator_of_notMem h1m, Set.indicator_of_notMem h2m]
    exact (integrable_indicator_iff measurableSet_Iio).mp (h2_eq ▸ h2)
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Iic 0) volume := by
    rwa [integrableOn_Iic_iff_integrableOn_Iio]
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hIic.union hIoi

private theorem integral_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, Real.exp (-c * |x|) = 2 / c := by
  have h1 := integral_even_eq_two_mul_Ioi (integrable_exp_neg_mul_abs hc) (fun x => by simp [abs_neg])
  have h2 : ∫ x in Ioi (0 : ℝ), Real.exp (-c * |x|) = ∫ x in Ioi (0 : ℝ), Real.exp (-c * x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]
  rw [h1, h2, integral_exp_neg_mul_Ioi hc, smul_eq_mul]
  ring

private theorem exp_neg_mul_abs_le_rpow {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : x ≠ 0) :
    Real.exp (-c * |x|) ≤ (2 / c ^ 2) * |x| ^ (-(2 : ℝ)) := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have ht : 0 ≤ c * |x| := by positivity
  have hsum : ∑ m ∈ Finset.range 3, (c * |x|) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (c * |x|) :=
    Real.sum_le_exp_of_nonneg ht 3
  have hexp_ge : (c * |x|) ^ 2 / 2 ≤ Real.exp (c * |x|) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hsum
    linarith
  have hsq_pos : 0 < (c * |x|) ^ 2 / 2 := by positivity
  have hinv : Real.exp (-c * |x|) ≤ 2 / (c * |x|) ^ 2 := by
    rw [show -c * |x| = -(c * |x|) by ring, Real.exp_neg]
    calc (Real.exp (c * |x|))⁻¹
        ≤ ((c * |x|) ^ 2 / 2)⁻¹ := inv_anti₀ hsq_pos hexp_ge
      _ = 2 / (c * |x|) ^ 2 := by field_simp
  have hrpow : |x| ^ (-(2 : ℝ)) = (|x| ^ 2)⁻¹ := by
    rw [Real.rpow_neg hax.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow]
  calc Real.exp (-c * |x|)
      ≤ 2 / (c * |x|) ^ 2 := hinv
    _ = (2 / c ^ 2) * (|x| ^ 2)⁻¹ := by field_simp


public theorem contour_shift_eq
    (F : ℂ → ℂ) (a y0 B c : ℝ) (hy0 : |y0| ≤ a) (_hB : 0 ≤ B) (hc : 0 < c)
    (hHol : DifferentiableOn ℂ F {w : ℂ | |w.im| ≤ a})
    (hDecay : ∀ w : ℂ, |w.im| ≤ a → ‖F w‖ ≤ B * Real.exp (-c * |w.re|)) :
    (∫ x : ℝ, F x) = ∫ x : ℝ, F (x + y0 * I) := by
  have hCont : ContinuousOn F {w : ℂ | |w.im| ≤ a} := hHol.continuousOn
  have hInt_line : ∀ y : ℝ, |y| ≤ a → Integrable (fun x : ℝ => F (x + y * I)) volume := by
    intro y hy
    have hcont_y : Continuous (fun x : ℝ => F (x + y * I)) :=
      hCont.comp_continuous (continuous_ofReal.add continuous_const) fun x => by
        simp [hy]
    refine ((integrable_exp_neg_mul_abs hc).const_mul B).mono' hcont_y.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    have him : |(x + (y : ℂ) * I).im| ≤ a := by simp [hy]
    simpa using hDecay (x + y * I) him
  have hInt0 : Integrable (fun x : ℝ => F x) volume := by
    simpa using hInt_line 0 (by simp; exact (abs_nonneg y0).trans hy0)
  have hInty : Integrable (fun x : ℝ => F (x + y0 * I)) volume := hInt_line y0 hy0
  have hLHS_tend : Tendsto
      (fun R : ℝ => (∫ x in (-R)..R, F x) - ∫ x in (-R)..R, F (x + y0 * I))
      atTop (𝓝 ((∫ x : ℝ, F x) - ∫ x : ℝ, F (x + y0 * I))) := by
    have h1 := intervalIntegral_tendsto_integral hInt0 tendsto_neg_atTop_atBot tendsto_id
    have h2 := intervalIntegral_tendsto_integral hInty tendsto_neg_atTop_atBot tendsto_id
    exact h1.sub h2
  have hvert_tend : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..y0, F ((sgn * R : ℝ) + y * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ => B * |y0| * Real.exp (-c * R)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hbound : ∀ y ∈ uIoc (0 : ℝ) y0, ‖F ((sgn * R : ℝ) + y * I)‖ ≤ B * Real.exp (-c * R) := by
        intro y hy
        have hy_abs : |y| ≤ a := by
          rw [Set.uIoc_eq_union] at hy
          rcases hy with ⟨h0, hle⟩ | ⟨h0, hle⟩
          · rw [abs_of_pos h0]; exact hle.trans ((le_abs_self y0).trans hy0)
          · rw [abs_of_nonpos hle]; have := (abs_le.mp hy0).1; linarith
        have him : |((sgn * R : ℝ) + (y : ℂ) * I).im| ≤ a := by simp [hy_abs]
        have hre : |((sgn * R : ℝ) + (y : ℂ) * I).re| = R := by
          simp [abs_mul, hsgn, abs_of_nonneg hR]
        have hdec := hDecay ((sgn * R : ℝ) + y * I) him
        rwa [hre] at hdec
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simpa [sub_zero, mul_comm, mul_left_comm, mul_assoc] using hle
    · have h1 : Tendsto (fun R : ℝ => -c * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
      have h2 : Tendsto (fun R : ℝ => Real.exp (-c * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h1
      simpa using h2.const_mul (B * |y0|)
  have hRHS_tend : Tendsto
      (fun R : ℝ => I • (∫ y in (0 : ℝ)..y0, F ((-R : ℝ) + y * I)) -
        I • (∫ y in (0 : ℝ)..y0, F ((R : ℝ) + y * I)))
      atTop (𝓝 0) := by
    have hneg := (hvert_tend (-1) (by norm_num)).const_smul I
    have hpos := (hvert_tend 1 (by norm_num)).const_smul I
    simpa [neg_one_mul, one_mul] using hneg.sub hpos
  have heq_ev : ∀ᶠ R : ℝ in atTop,
      (∫ x in (-R)..R, F x) - (∫ x in (-R)..R, F (x + y0 * I)) =
      I • (∫ y in (0 : ℝ)..y0, F ((-R : ℝ) + y * I)) -
      I • (∫ y in (0 : ℝ)..y0, F ((R : ℝ) + y * I)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _hR
    have hsub : (uIcc (-R) R ×ℂ uIcc 0 y0) ⊆ {w : ℂ | |w.im| ≤ a} := by
      intro w hw
      have hwim := hw.2
      rw [Set.uIcc_eq_union] at hwim
      rcases hwim with ⟨h0, hle⟩ | ⟨hle, h0⟩
      · show |w.im| ≤ a
        rw [abs_of_nonneg h0]; exact hle.trans ((le_abs_self y0).trans hy0)
      · show |w.im| ≤ a
        rw [abs_of_nonpos h0]; have := (abs_le.mp hy0).1; linarith
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((-R : ℝ) : ℂ) ((R : ℝ) + y0 * I) (by
        refine hHol.mono ?_
        simpa [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im] using hsub)
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      mul_zero, zero_mul, sub_zero, mul_one, zero_add, add_zero] at hrect
    exact sub_eq_zero.mp (by linear_combination hrect)
  have hzero : (∫ x : ℝ, F x) - (∫ x : ℝ, F (x + y0 * I)) = 0 :=
    tendsto_nhds_unique hLHS_tend (hRHS_tend.congr' (heq_ev.mono fun _ h => h.symm))
  exact sub_eq_zero.mp hzero


public theorem trapezoid_halfline_error
    (g : ℂ → ℂ) (a h B c T_tail : ℝ) (N : ℕ)
    (ha : 0 < a) (hh : 0 < h) (hB : 0 ≤ B) (hc : 0 < c)
    (hEven : ∀ w : ℂ, g (-w) = g w)
    (hHol : DifferentiableOn ℂ g {w : ℂ | |w.im| ≤ a})
    (hDecay : ∀ w : ℂ, |w.im| ≤ a → ‖g w‖ ≤ B * Real.exp (-c * |w.re|))
    (hTail : h * ∑' k : ℕ, ‖g ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖ ≤ T_tail) :
    ‖(h : ℂ) * (g 0 / 2 + ∑ k ∈ Finset.range N, g ((h * ((k + 1 : ℕ) : ℝ) : ℝ)))
      - ∫ u in Ioi (0 : ℝ), g u‖
    ≤ T_tail + (2 * B / c) / (Real.exp (2 * Real.pi * a / h) - 1) := by
  set f : ℝ → ℂ := fun s => g ((h * s : ℝ) : ℂ)
  have hf_cont : Continuous f := by
    have hcont_g : ContinuousOn g {w : ℂ | |w.im| ≤ a} := hHol.continuousOn
    refine hcont_g.comp_continuous (continuous_ofReal.comp (continuous_const.mul continuous_id)) fun s => ?_
    simp [ha.le]
  have hf_decay : ∀ s : ℝ, ‖f s‖ ≤ B * Real.exp (-(c * h) * |s|) := by
    intro s
    have h1 := hDecay ((h * s : ℝ) : ℂ) (by simp [ha.le])
    have hre : |(((h * s : ℝ) : ℂ)).re| = h * |s| := by
      simp [abs_mul, abs_of_pos hh]
    rw [hre] at h1
    simpa [f, mul_assoc] using h1
  have hch : 0 < c * h := mul_pos hc hh
  have hf_bigO : f =O[cocompact ℝ] fun s : ℝ => |s| ^ (-(2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨B * (2 / (c * h) ^ 2), ?_⟩
    have hne : ∀ᶠ s : ℝ in cocompact ℝ, s ≠ 0 := by
      have hcpt : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
      filter_upwards [Filter.mem_cocompact.mpr ⟨Icc (-1 : ℝ) 1, hcpt, fun s hs => hs⟩] with s hs
      intro h0; subst h0; exact hs ⟨by norm_num, by norm_num⟩
    filter_upwards [hne] with s hs
    have hax : 0 < |s| := abs_pos.mpr hs
    have hrpow_nn : 0 ≤ |s| ^ (-(2 : ℝ)) := Real.rpow_nonneg hax.le _
    rw [Real.norm_of_nonneg hrpow_nn]
    calc ‖f s‖
        ≤ B * Real.exp (-(c * h) * |s|) := hf_decay s
      _ ≤ B * ((2 / (c * h) ^ 2) * |s| ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (exp_neg_mul_abs_le_rpow hch hs) hB
      _ = B * (2 / (c * h) ^ 2) * |s| ^ (-(2 : ℝ)) := by ring
  have hg_int : Integrable (fun u : ℝ => g u) volume := by
    have hcont_g : Continuous (fun u : ℝ => g u) :=
      hHol.continuousOn.comp_continuous continuous_ofReal fun u => by simp [ha.le]
    refine ((integrable_exp_neg_mul_abs hc).const_mul B).mono' hcont_g.aestronglyMeasurable ?_
    exact Eventually.of_forall fun u => by simpa using hDecay u (by simp [ha.le])
  have hFf_bound : ∀ n : ℤ,
      ‖𝓕 f n‖ ≤ (1 / h) * (2 * B / c) * Real.exp (-2 * Real.pi * |(n : ℝ)| * a / h) := by
    intro n
    rw [Real.fourier_real_eq_integral_exp_smul]
    set freq : ℝ := -2 * Real.pi * (n : ℝ) / h
    have hsub : (∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (n : ℝ)) * I) • f s) =
        (1 / h) • ∫ u : ℝ, Complex.exp ((freq : ℂ) * (u : ℂ) * I) * g u := by
      have h1 : ∀ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (n : ℝ)) * I) • f s =
          (fun u : ℝ => Complex.exp ((freq : ℂ) * (u : ℂ) * I) * g u) (h * s) := by
        intro s
        dsimp [f, freq]
        congr 2
        push_cast
        have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
        field_simp [hhC]
      simp_rw [h1]
      rw [Measure.integral_comp_mul_left (fun u : ℝ => Complex.exp ((freq : ℂ) * (u : ℂ) * I) * g u) h]
      rw [abs_of_pos (inv_pos.mpr hh), one_div]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    set y0 : ℝ := if 0 ≤ n then -a else a
    have hy0_abs : |y0| ≤ a := by
      dsimp [y0]; split_ifs <;> simp [abs_of_pos ha]
    have hfreq_y0 : -(freq * y0) = -2 * Real.pi * |(n : ℝ)| * a / h := by
      dsimp [freq, y0]
      split_ifs with hn
      · have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [abs_of_nonneg hnR]; ring
      · have hnR : (n : ℝ) < 0 := by exact_mod_cast (not_le.mp hn)
        rw [abs_of_neg hnR]; ring
    set F : ℂ → ℂ := fun w => Complex.exp ((freq : ℂ) * w * I) * g w
    have hF_hol : DifferentiableOn ℂ F {w : ℂ | |w.im| ≤ a} := by
      refine DifferentiableOn.mul ?_ hHol
      exact (((differentiable_id.const_mul (freq : ℂ)).mul_const I).cexp).differentiableOn
    have hF_decay : ∀ w : ℂ, |w.im| ≤ a →
        ‖F w‖ ≤ (Real.exp (|freq| * a) * B) * Real.exp (-c * |w.re|) := by
      intro w hw
      dsimp [F]
      rw [norm_mul, Complex.norm_exp_mul_I]
      have him_eq : ((freq : ℂ) * w).im = freq * w.im := by
        simp [Complex.mul_im]
      rw [him_eq]
      have h1 : -(freq * w.im) ≤ |freq| * a := by
        have h2 : |-(freq * w.im)| ≤ |freq| * a := by
          rw [abs_neg, abs_mul]
          exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
        exact (le_abs_self _).trans h2
      have h3 := Real.exp_le_exp.mpr h1
      have h4 := hDecay w hw
      rw [mul_assoc]
      exact mul_le_mul h3 h4 (norm_nonneg _) (Real.exp_pos _).le
    have hshift := contour_shift_eq F a y0 (Real.exp (|freq| * a) * B) c hy0_abs
      (mul_nonneg (Real.exp_pos _).le hB) hc hF_hol hF_decay
    rw [show (∫ u : ℝ, Complex.exp ((freq : ℂ) * (u : ℂ) * I) * g u) = ∫ u : ℝ, F u from rfl,
      hshift]
    have hnorm_le : ‖∫ u : ℝ, F (u + y0 * I)‖ ≤
        Real.exp (-2 * Real.pi * |(n : ℝ)| * a / h) * B * (2 / c) := by
      have hpoint : ∀ u : ℝ,
          ‖F (u + y0 * I)‖ ≤ (Real.exp (-2 * Real.pi * |(n : ℝ)| * a / h) * B) * Real.exp (-c * |u|) := by
        intro u
        dsimp [F]
        rw [norm_mul, Complex.norm_exp_mul_I]
        have him_eq : ((freq : ℂ) * ((u : ℂ) + (y0 : ℂ) * I)).im = freq * y0 := by
          simp [Complex.mul_im]
        rw [him_eq, hfreq_y0]
        have hdu : ‖g ((u : ℂ) + (y0 : ℂ) * I)‖ ≤ B * Real.exp (-c * |u|) := by
          simpa using hDecay ((u : ℂ) + (y0 : ℂ) * I) (by simp [hy0_abs])
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hdu (Real.exp_pos _).le
      calc ‖∫ u : ℝ, F (u + y0 * I)‖
          ≤ ∫ u : ℝ, ‖F (u + y0 * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, (Real.exp (-2 * Real.pi * |(n : ℝ)| * a / h) * B) * Real.exp (-c * |u|) := by
            have hcont_y : Continuous (fun u : ℝ => F (u + y0 * I)) :=
              hF_hol.continuousOn.comp_continuous (continuous_ofReal.add continuous_const) fun u => by
                simp [hy0_abs]
            have hint_F : Integrable (fun u : ℝ => ‖F (u + y0 * I)‖) volume := by
              refine (((integrable_exp_neg_mul_abs hc).const_mul (Real.exp (-2 * Real.pi * |(n : ℝ)| * a / h) * B)).mono'
                hcont_y.norm.aestronglyMeasurable ?_)
              exact Eventually.of_forall fun u => by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpoint u
            exact integral_mono hint_F
              ((integrable_exp_neg_mul_abs hc).const_mul (Real.exp (-2 * Real.pi * |(n : ℝ)| * a / h) * B)) hpoint
        _ = (Real.exp (-2 * Real.pi * |(n : ℝ)| * a / h) * B) * (2 / c) := by
            rw [integral_const_mul, integral_exp_neg_mul_abs hc]
    calc (1 / h) * ‖∫ u : ℝ, F (u + y0 * I)‖
        ≤ (1 / h) * (Real.exp (-2 * Real.pi * |(n : ℝ)| * a / h) * B * (2 / c)) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = (1 / h) * (2 * B / c) * Real.exp (-2 * Real.pi * |(n : ℝ)| * a / h) := by ring
  set q : ℝ := Real.exp (-2 * Real.pi * a / h)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpos : 0 < 2 * Real.pi * a / h := by positivity
    have heq : -2 * Real.pi * a / h = -(2 * Real.pi * a / h) := by ring
    linarith)
  have hq_pow : ∀ m : ℕ, Real.exp (-2 * Real.pi * (m : ℝ) * a / h) = q ^ m := by
    intro m
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hgeo_sum : HasSum (fun m : ℕ => q ^ (m + 1)) (1 / (Real.exp (2 * Real.pi * a / h) - 1)) := by
    have h1 := (hasSum_geometric_of_lt_one hq_pos.le hq_lt1).mul_left q
    have h2 : (fun m : ℕ => q * q ^ m) = (fun m : ℕ => q ^ (m + 1)) := by
      ext m; rw [pow_succ']
    rw [h2] at h1
    have hval : q * (1 - q)⁻¹ = 1 / (Real.exp (2 * Real.pi * a / h) - 1) := by
      have hexp_gt1 : 1 < Real.exp (2 * Real.pi * a / h) :=
        Real.one_lt_exp_iff.mpr (by positivity)
      have hq_inv : q = (Real.exp (2 * Real.pi * a / h))⁻¹ := by
        dsimp [q]; rw [← Real.exp_neg]; congr 1; ring
      rw [hq_inv]
      have hne1 : Real.exp (2 * Real.pi * a / h) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : Real.exp (2 * Real.pi * a / h) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt1.ne'
      field_simp [hne1, hne2]
    rwa [hval] at h1
  have hFf_pos_summable : Summable (fun m : ℕ => ‖𝓕 f ((m + 1 : ℕ) : ℤ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (hgeo_sum.summable.mul_left ((1 / h) * (2 * B / c)))
    have h1 := hFf_bound ((m + 1 : ℕ) : ℤ)
    have habs : |(((m + 1 : ℕ) : ℤ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [habs, hq_pow (m + 1)] at h1
    exact h1
  have hFf_neg_summable : Summable (fun m : ℕ => ‖𝓕 f (-((m + 1 : ℕ) : ℤ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (hgeo_sum.summable.mul_left ((1 / h) * (2 * B / c)))
    have h1 := hFf_bound (-((m + 1 : ℕ) : ℤ))
    have habs : |((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := by
      rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [habs, hq_pow (m + 1)] at h1
    simpa [Int.cast_neg] using h1
  have hFf_norm_summable : Summable (fun n : ℤ => ‖𝓕 f n‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · exact (summable_nat_add_iff 1).mp (by simpa [Nat.add_comm] using hFf_pos_summable)
    · exact (summable_nat_add_iff 1).mp (by simpa [Nat.add_comm] using hFf_neg_summable)
  have hFf_summable : Summable (fun n : ℤ => 𝓕 f n) := hFf_norm_summable.of_norm
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont one_lt_two
    hf_bigO hFf_summable 0
  have hpois0 : ∑' n : ℤ, f n = ∑' n : ℤ, 𝓕 f n := by
    simpa [fourier_coe_apply] using hpois
  have hFf0 : 𝓕 f 0 = ((2 / h : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), g u := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    change ∫ s : ℝ, g ((h * s : ℝ) : ℂ) = _
    rw [Measure.integral_comp_mul_left (fun u : ℝ => g u) h, abs_of_pos (inv_pos.mpr hh)]
    rw [integral_even_eq_two_mul_Ioi hg_int (fun u => by simpa using hEven u)]
    rw [Complex.real_smul, Complex.real_smul]
    push_cast; ring
  have hf_nat_norm_summable : Summable (fun k : ℕ => ‖f ((k + 1 : ℕ) : ℤ)‖) := by
    set r : ℝ := Real.exp (-(c * h))
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeo := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).summable.mul_left (B * r)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeo
    have h1 := hf_decay ((k + 1 : ℕ) : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at h1
    have h2 : Real.exp (-(c * h) * ((k + 1 : ℕ) : ℝ)) = r * r ^ k := by
      dsimp [r]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h1' : ‖f ((k + 1 : ℕ) : ℤ)‖ ≤ B * Real.exp (-(c * h) * ((k + 1 : ℕ) : ℝ)) := by
      simpa [Int.cast_natCast] using h1
    rw [h2] at h1'
    linarith
  have hf_norm_summable : Summable (fun n : ℤ => ‖f n‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hpos : Summable (fun k : ℕ => ‖f (k : ℤ)‖) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.add_comm] using hf_nat_norm_summable)
    have hneg : Summable (fun k : ℕ => ‖f ((-(k : ℤ) : ℤ) : ℝ)‖) := by
      refine hpos.congr fun k => ?_
      have hev : f ((-(k : ℤ) : ℤ) : ℝ) = f ((k : ℤ) : ℝ) := by
        dsimp [f]; rw [Int.cast_neg, mul_neg, Complex.ofReal_neg, hEven]
      rw [hev]
    exact ⟨hpos, hneg⟩
  have hf_summable : Summable (fun n : ℤ => f n) := hf_norm_summable.of_norm
  have hf_nat_summable : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) :=
    hf_nat_norm_summable.of_norm
  have htsum_int_split : ∀ {u : ℤ → ℂ}, Summable u →
      ∑' n : ℤ, u n = u 0 + (∑' k : ℕ, u ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, u (-((k + 1 : ℕ) : ℤ)) := by
    intro u hu
    have hpos : Summable (fun k : ℕ => u (k : ℤ)) :=
      (summable_int_iff_summable_nat_and_neg.mp hu).1
    have hneg : Summable (fun k : ℕ => u (-(k : ℤ))) :=
      (summable_int_iff_summable_nat_and_neg.mp hu).2
    have hneg1 : Summable (fun k : ℕ => u (-((k : ℤ) + 1))) := by
      have h := (summable_nat_add_iff 1).mpr hneg
      exact h.congr fun k => by congr 1
    have h1 := tsum_of_nat_of_neg_add_one hpos hneg1
    have h2 : ∑' k : ℕ, u (k : ℤ) = u 0 + ∑' k : ℕ, u ((k + 1 : ℕ) : ℤ) := by
      have := hpos.tsum_eq_zero_add
      simpa [Nat.add_comm] using this
    have h3 : (∑' k : ℕ, u (-((k : ℤ) + 1))) = ∑' k : ℕ, u (-((k + 1 : ℕ) : ℤ)) := by
      congr 1
    rw [h1, h2, h3]
  have hLHS_eq : ∑' n : ℤ, f n = g 0 + 2 * ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
    rw [htsum_int_split hf_summable]
    have hf0 : f ((0 : ℤ) : ℝ) = g 0 := by simp [f]
    have hneg_eq : (fun k : ℕ => f (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ))) = (fun k : ℕ => f (((k + 1 : ℕ) : ℤ) : ℝ)) := by
      ext k; dsimp [f]; rw [Int.cast_neg, mul_neg, Complex.ofReal_neg, hEven]
    rw [hf0, hneg_eq]; ring
  have hRHS_eq : ∑' n : ℤ, 𝓕 f n =
      𝓕 f 0 + ((∑' k : ℕ, 𝓕 f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, 𝓕 f (-((k + 1 : ℕ) : ℤ))) := by
    rw [htsum_int_split hFf_summable]
    have h0 : 𝓕 f ((0 : ℤ) : ℝ) = 𝓕 f 0 := by simp
    have hneg_f : (fun k : ℕ => 𝓕 f (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ))) =
        (fun k : ℕ => 𝓕 f (-((k + 1 : ℕ) : ℤ))) := by
      ext k; simp [Int.cast_neg]
    rw [h0, hneg_f]; ring
  have hnat_split : ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) =
      (∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, f ((N + 1 + k : ℕ) : ℤ) := by
    have h := hf_nat_summable.sum_add_tsum_nat_add N
    have heq : (fun k : ℕ => f (((k + N) + 1 : ℕ) : ℤ)) = (fun k : ℕ => f ((N + 1 + k : ℕ) : ℤ)) := by
      ext k; congr 2; omega
    rw [heq] at h
    exact h.symm
  have herr_id :
      (h : ℂ) * (g 0 / 2 + ∑ k ∈ Finset.range N, g ((h * ((k + 1 : ℕ) : ℝ) : ℝ)))
        - ∫ u in Ioi (0 : ℝ), g u =
      -((h : ℂ) * ∑' k : ℕ, f ((N + 1 + k : ℕ) : ℤ))
        + ((h : ℂ) / 2) * ((∑' k : ℕ, 𝓕 f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, 𝓕 f (-((k + 1 : ℕ) : ℤ))) := by
    have hsum_eq : ∑ k ∈ Finset.range N, g ((h * ((k + 1 : ℕ) : ℝ) : ℝ)) =
        ∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℤ) := by
      congr 1
    rw [hsum_eq]
    have hmaster : g 0 + 2 * ((∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, f ((N + 1 + k : ℕ) : ℤ)) =
        ((2 / h : ℝ) : ℂ) * (∫ u in Ioi (0 : ℝ), g u) +
          ((∑' k : ℕ, 𝓕 f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, 𝓕 f (-((k + 1 : ℕ) : ℤ))) := by
      rw [← hnat_split, ← hLHS_eq, hpois0, hRHS_eq, hFf0]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    rw [Complex.ofReal_div, Complex.ofReal_ofNat] at hmaster
    have hmul := congrArg (fun z : ℂ => ((h : ℂ) / 2) * z) hmaster
    have hlhs : ((h : ℂ) / 2) *
        (g 0 + 2 * ((∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, f ((N + 1 + k : ℕ) : ℤ))) =
        (h : ℂ) * (g 0 / 2 + ∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℤ)) +
          (h : ℂ) * ∑' k : ℕ, f ((N + 1 + k : ℕ) : ℤ) := by ring
    have hrhs : ((h : ℂ) / 2) *
        (2 / (h : ℂ) * (∫ u in Ioi (0 : ℝ), g u) +
          ((∑' k : ℕ, 𝓕 f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, 𝓕 f (-((k + 1 : ℕ) : ℤ)))) =
        (∫ u in Ioi (0 : ℝ), g u) +
          ((h : ℂ) / 2) * ((∑' k : ℕ, 𝓕 f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, 𝓕 f (-((k + 1 : ℕ) : ℤ))) := by
      field_simp [hhC]
    rw [hlhs, hrhs] at hmul
    linear_combination hmul
  rw [herr_id]
  have htail_norm : ‖-((h : ℂ) * ∑' k : ℕ, f ((N + 1 + k : ℕ) : ℤ))‖ ≤ T_tail := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    have htsum_le : ‖∑' k : ℕ, f ((N + 1 + k : ℕ) : ℤ)‖ ≤
        ∑' k : ℕ, ‖f ((N + 1 + k : ℕ) : ℤ)‖ := by
      refine norm_tsum_le_tsum_norm ?_
      have h := (summable_nat_add_iff N).mpr hf_nat_norm_summable
      exact h.congr fun k => by
        congr 1; congr 1
        have : (k + N) + 1 = N + 1 + k := by omega
        rw [this]
    have hterm_eq : (fun k : ℕ => ‖f ((N + 1 + k : ℕ) : ℤ)‖) =
        (fun k : ℕ => ‖g ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖) := by
      ext k; simp [f]
    calc h * ‖∑' k : ℕ, f ((N + 1 + k : ℕ) : ℤ)‖
        ≤ h * ∑' k : ℕ, ‖f ((N + 1 + k : ℕ) : ℤ)‖ := mul_le_mul_of_nonneg_left htsum_le hh.le
      _ = h * ∑' k : ℕ, ‖g ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖ := by rw [hterm_eq]
      _ ≤ T_tail := hTail
  have halias_norm :
      ‖((h : ℂ) / 2) * ((∑' k : ℕ, 𝓕 f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, 𝓕 f (-((k + 1 : ℕ) : ℤ)))‖ ≤
      (2 * B / c) / (Real.exp (2 * Real.pi * a / h) - 1) := by
    have hpos_le : ‖∑' k : ℕ, 𝓕 f ((k + 1 : ℕ) : ℤ)‖ ≤
        (1 / h) * (2 * B / c) * (1 / (Real.exp (2 * Real.pi * a / h) - 1)) := by
      calc ‖∑' k : ℕ, 𝓕 f ((k + 1 : ℕ) : ℤ)‖
          ≤ ∑' k : ℕ, ‖𝓕 f ((k + 1 : ℕ) : ℤ)‖ := norm_tsum_le_tsum_norm hFf_pos_summable
        _ ≤ ∑' k : ℕ, (1 / h) * (2 * B / c) * q ^ (k + 1) := by
            refine hFf_pos_summable.tsum_le_tsum (fun k => ?_)
              (hgeo_sum.summable.mul_left ((1 / h) * (2 * B / c)))
            have h1 := hFf_bound ((k + 1 : ℕ) : ℤ)
            have habs : |(((k + 1 : ℕ) : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
              rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
            rwa [habs, hq_pow (k + 1)] at h1
        _ = (1 / h) * (2 * B / c) * (1 / (Real.exp (2 * Real.pi * a / h) - 1)) := by
            rw [tsum_mul_left, hgeo_sum.tsum_eq]
    have hneg_le : ‖∑' k : ℕ, 𝓕 f (-((k + 1 : ℕ) : ℤ))‖ ≤
        (1 / h) * (2 * B / c) * (1 / (Real.exp (2 * Real.pi * a / h) - 1)) := by
      calc ‖∑' k : ℕ, 𝓕 f (-((k + 1 : ℕ) : ℤ))‖
          ≤ ∑' k : ℕ, ‖𝓕 f (-((k + 1 : ℕ) : ℤ))‖ := norm_tsum_le_tsum_norm hFf_neg_summable
        _ ≤ ∑' k : ℕ, (1 / h) * (2 * B / c) * q ^ (k + 1) := by
            refine hFf_neg_summable.tsum_le_tsum (fun k => ?_)
              (hgeo_sum.summable.mul_left ((1 / h) * (2 * B / c)))
            have h1 := hFf_bound (-((k + 1 : ℕ) : ℤ))
            have habs : |((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
              rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
            rw [habs, hq_pow (k + 1)] at h1
            simpa [Int.cast_neg] using h1
        _ = (1 / h) * (2 * B / c) * (1 / (Real.exp (2 * Real.pi * a / h) - 1)) := by
            rw [tsum_mul_left, hgeo_sum.tsum_eq]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, Complex.norm_ofNat]
    have htri := norm_add_le (∑' k : ℕ, 𝓕 f ((k + 1 : ℕ) : ℤ)) (∑' k : ℕ, 𝓕 f (-((k + 1 : ℕ) : ℤ)))
    calc (h / 2) * ‖(∑' k : ℕ, 𝓕 f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, 𝓕 f (-((k + 1 : ℕ) : ℤ))‖
        ≤ (h / 2) * (2 * ((1 / h) * (2 * B / c) * (1 / (Real.exp (2 * Real.pi * a / h) - 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = (2 * B / c) / (Real.exp (2 * Real.pi * a / h) - 1) := by
          field_simp [hh.ne']
  exact (norm_add_le _ _).trans (add_le_add htail_norm halias_norm)

end DavenportHeilbronnDBN
