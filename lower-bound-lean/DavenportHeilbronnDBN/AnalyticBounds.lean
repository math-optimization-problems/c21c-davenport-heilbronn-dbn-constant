module

public import DavenportHeilbronnDBN.ThetaSym
import all DavenportHeilbronnDBN.ThetaSym
public import DavenportHeilbronnDBN.HeatIntegral
import all DavenportHeilbronnDBN.HeatIntegral
public import DavenportHeilbronnDBN.TrapezoidError
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import DavenportHeilbronnDBN.NewtonDisk


namespace DavenportHeilbronnDBN

open Complex Real Set Filter Topology MeasureTheory


private theorem cos_seven_fifths_gt : (1 / 6 : ℝ) < Real.cos (7 / 5) := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  set δ : ℝ := Real.pi / 2 - 7 / 5
  have hδ_gt : (0.1707 : ℝ) < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < 0.171 := by dsimp [δ]; linarith
  have hcos : Real.cos (7 / 5) = Real.sin δ := by
    rw [show (7 / 5 : ℝ) = Real.pi / 2 - δ by dsimp [δ]; ring, Real.cos_pi_div_two_sub]
  rw [hcos]
  have hsin := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < δ)
  nlinarith [sq_nonneg δ]

private theorem pi_div_30_gt : (104 / 1000 : ℝ) < Real.pi / 30 := by
  linarith [Real.pi_gt_d4]

private theorem pi_div_5_gt : (628 / 1000 : ℝ) < Real.pi / 5 := by
  linarith [Real.pi_gt_d4]

private theorem exp_ge_deg4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h
  norm_num at h; linarith

private theorem poly_sub_exp4_le {v : ℝ} (hv : 0 ≤ v) :
    v ^ 2 / 4 + (21 / 4 : ℝ) * v - (104 / 1000 : ℝ) * Real.exp (4 * v) ≤ 3 := by
  have h4 := exp_ge_deg4 (by linarith : 0 ≤ 4 * v)
  have hlin : (104 / 1000 : ℝ) * (1 + 4 * v + (4 * v) ^ 2 / 2 + (4 * v) ^ 3 / 6 + (4 * v) ^ 4 / 24) ≤
      (104 / 1000 : ℝ) * Real.exp (4 * v) :=
    mul_le_mul_of_nonneg_left h4 (by norm_num)
  have hsq1 : 0 ≤ (v - 9 / 10) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ v * (v - 9 / 10) ^ 2 := mul_nonneg hv (sq_nonneg _)
  have hsq3 : 0 ≤ (v ^ 2 - 4 / 5) ^ 2 := sq_nonneg _
  nlinarith

private theorem exp_three_lt_21 : Real.exp 3 < 21 := by
  have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 3 = Real.exp (1 + 1 + 1) := by norm_num
    _ = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [Real.exp_add, Real.exp_add]
    _ < 2.72 * 2.72 * 2.72 := by
        have hp : 0 < Real.exp 1 := Real.exp_pos 1
        nlinarith
    _ < 21 := by norm_num

private theorem tsum_succ_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * q ^ m) ≤ 1 / (1 - q) ^ 2 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hq0]; exact hq)
  have h2 := hasSum_geometric_of_lt_one hq0 hq
  have hadd := h1.add h2
  have heq : (fun m : ℕ => (m : ℝ) * q ^ m + q ^ m) = (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * q ^ m) := by
    ext m; push_cast; ring
  rw [heq] at hadd
  rw [hadd.tsum_eq]
  have hne : (1 - q) ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hval : q / (1 - q) ^ 2 + (1 - q)⁻¹ = 1 / (1 - q) ^ 2 := by
    field_simp [hne]; ring
  rw [hval]

private theorem exp_neg_point312_lt : Real.exp (-(312 / 1000 : ℝ)) < 3 / 4 := by
  have h1 : (4 / 3 : ℝ) < Real.exp (312 / 1000) := by
    have h := exp_ge_deg4 (by norm_num : (0 : ℝ) ≤ 312 / 1000)
    nlinarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private theorem exp_neg_1p884_lt : Real.exp (-(1884 / 1000 : ℝ)) < 1 / 6 := by
  have h1 : (6 : ℝ) < Real.exp (1884 / 1000) := by
    have h := exp_ge_deg4 (by norm_num : (0 : ℝ) ≤ 1884 / 1000)
    nlinarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private theorem integrable_exp_neg_abs_one :
    Integrable (fun x : ℝ => Real.exp (-|x|)) volume ∧ (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
  have hpos := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
  have hneg := integrableOn_exp_mul_Iic (a := (1 : ℝ)) (by norm_num) 0
  have hpos_val : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x)) = 1 := by
    have h := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
    simpa using h
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iic 0) volume := by
    refine hneg.congr_fun (fun x hx => ?_) measurableSet_Iic
    simp only [Set.mem_Iic] at hx
    rw [abs_of_nonpos hx]; simp
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Ioi 0) volume := by
    refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hx
    rw [abs_of_pos hx]; simp
  have hunion : (Set.Iic (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ) = Set.univ := by
    ext x; simp
  have hint : Integrable (fun x : ℝ => Real.exp (-|x|)) volume := by
    rw [← integrableOn_univ, ← hunion]; exact hIic.union hIoi
  refine ⟨hint, ?_⟩
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2
  rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj measurableSet_Ioi hIic hIoi]
  have hneg_eq : (∫ x in Set.Iic (0 : ℝ), Real.exp (-|x|)) = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-|x|) := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => Real.exp (-|x|))
    rw [neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => by simp)
  have hpos_eq : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-|x|)) = 1 := by
    rw [← hpos_val]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
      simp only [Set.mem_Ioi] at hx; rw [abs_of_pos hx])
  rw [hneg_eq, hpos_eq]; norm_num


public noncomputable def dhPhiEven (w : ℂ) : ℂ :=
  (dhPhiC w + dhPhiC (-w)) / 2

public theorem dhPhiEven_even (w : ℂ) : dhPhiEven (-w) = dhPhiEven w := by
  unfold dhPhiEven; rw [neg_neg, add_comm]

public theorem dhPhiEven_eq {w : ℂ} (hw : |w.im| < Real.pi / 8) :
    dhPhiEven w = dhPhiC w := by
  unfold dhPhiEven; rw [dhPhiC_even hw]; ring

public theorem dhPhiEven_ofReal (u : ℝ) : dhPhiEven (u : ℂ) = (dhPhi u : ℂ) := by
  rw [dhPhiEven_eq (by simp [Real.pi_pos]), dhPhiC_ofReal]

public theorem dhPhi_even (u : ℝ) : dhPhi (-u) = dhPhi u := by
  apply Complex.ofReal_injective
  rw [← dhPhiEven_ofReal, ← dhPhiEven_ofReal, Complex.ofReal_neg, dhPhiEven_even]

public theorem dhPhiEven_differentiableOn :
    DifferentiableOn ℂ dhPhiEven {w : ℂ | |w.im| ≤ 7 / 20} := by
  have h720 : (7 / 20 : ℝ) < Real.pi / 8 := by linarith [Real.pi_gt_d4]
  have hsub : {w : ℂ | |w.im| ≤ 7 / 20} ⊆ {w : ℂ | |w.im| < Real.pi / 8} :=
    fun _ hw => lt_of_le_of_lt hw h720
  have h1 : DifferentiableOn ℂ dhPhiC {w : ℂ | |w.im| ≤ 7 / 20} :=
    dhPhiC_differentiableOn.mono hsub
  have h2 : DifferentiableOn ℂ (fun w : ℂ => dhPhiC (-w)) {w : ℂ | |w.im| ≤ 7 / 20} :=
    dhPhiC_differentiableOn.comp differentiable_neg.differentiableOn (fun w hw => by
      change |(-w).im| < Real.pi / 8; simpa using lt_of_le_of_lt hw h720)
  exact (h1.add h2).div_const 2

private theorem dhPhiC_norm_le_nonneg {w : ℂ} (hw : |w.im| ≤ 7 / 20) (hre : 0 ≤ w.re) :
    ‖dhPhiC w‖ ≤ 64 * Real.exp (3 * w.re - (104 / 1000 : ℝ) * Real.exp (4 * w.re)) := by
  have hcos_ge : (1 / 6 : ℝ) ≤ Real.cos (4 * w.im) := by
    rw [← Real.cos_abs (4 * w.im)]
    have habs : |4 * w.im| ≤ 7 / 5 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have hle : Real.cos (7 / 5) ≤ Real.cos |4 * w.im| := by
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨abs_nonneg _, by linarith [Real.pi_gt_d4]⟩
      · exact ⟨by norm_num, by linarith [Real.pi_gt_d4]⟩
      · exact habs
    linarith [cos_seven_fifths_gt]
  set c : ℝ := (104 / 1000 : ℝ) * Real.exp (4 * w.re)
  have hc_ge : (104 / 1000 : ℝ) ≤ c := by
    dsimp [c]
    have h1 : (1 : ℝ) ≤ Real.exp (4 * w.re) := Real.one_le_exp (by linarith)
    nlinarith
  have hexp4_re : (1 / 6 : ℝ) * Real.exp (4 * w.re) ≤ (Complex.exp (4 * w)).re := by
    rw [Complex.exp_re]
    have h1 : (4 * w).re = 4 * w.re := by simp
    have h2 : (4 * w).im = 4 * w.im := by simp
    rw [h1, h2, mul_comm (Real.exp (4 * w.re))]
    exact mul_le_mul_of_nonneg_right hcos_ge (Real.exp_pos _).le
  have hpi5_re : c ≤ (Real.pi / 5) * (Complex.exp (4 * w)).re := by
    have h1 := pi_div_30_gt
    dsimp [c]
    calc (104 / 1000 : ℝ) * Real.exp (4 * w.re)
        ≤ (Real.pi / 30) * Real.exp (4 * w.re) := mul_le_mul_of_nonneg_right h1.le (Real.exp_pos _).le
      _ = (Real.pi / 5) * ((1 / 6 : ℝ) * Real.exp (4 * w.re)) := by ring
      _ ≤ (Real.pi / 5) * (Complex.exp (4 * w)).re :=
          mul_le_mul_of_nonneg_left hexp4_re (by positivity)
  set q : ℝ := Real.exp (-3 * c)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt : q < 3 / 4 := by
    dsimp [q]
    calc Real.exp (-3 * c) ≤ Real.exp (-(312 / 1000 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ < 3 / 4 := exp_neg_point312_lt
  have hterm : ∀ m : ℕ,
      ‖((m + 1 : ℕ) : ℂ) * (dhCoeff (m + 1) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 / 5) * Complex.exp (4 * w))‖ ≤
      Real.exp (-c) * (((m + 1 : ℕ) : ℝ) * q ^ m) := by
    intro m
    set n : ℕ := m + 1
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre_le : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w)).re ≤ -c * (n : ℝ) ^ 2 := by
      have hrew : -((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w) =
          ((-(Real.pi / 5) * (n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.exp (4 * w) := by push_cast; ring
      rw [hrew, Complex.re_ofReal_mul]
      nlinarith [sq_nonneg (n : ℝ)]
    have hsq_ge : (3 * (m : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
      dsimp [n]; push_cast
      have hm : (m : ℝ) * ((m : ℝ) - 1) ≥ 0 := by
        cases m with
        | zero => simp
        | succ k =>
          have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
      nlinarith
    have hexp_le : Real.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w)).re ≤
        Real.exp (-c) * q ^ m := by
      dsimp [q]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc_pos : 0 < c := by linarith
      nlinarith
    have hcoeff : |dhCoeff n| ≤ 1 := abs_dhCoeff_le_one n
    calc (n : ℝ) * |dhCoeff n| * Real.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w)).re
        ≤ (n : ℝ) * 1 * (Real.exp (-c) * q ^ m) := by gcongr
      _ = Real.exp (-c) * ((n : ℝ) * q ^ m) := by ring
  have hsum_maj : Summable (fun m : ℕ => Real.exp (-c) * (((m + 1 : ℕ) : ℝ) * q ^ m)) := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hq0]; linarith)).summable
    have h2 := (hasSum_geometric_of_lt_one hq0 (by linarith)).summable
    exact ((h1.add h2).congr (fun m => by push_cast; ring)).mul_left _
  have hsum_norm : Summable (fun m : ℕ =>
      ‖((m + 1 : ℕ) : ℂ) * (dhCoeff (m + 1) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 / 5) * Complex.exp (4 * w))‖) :=
    hsum_maj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have htsum_le : ‖∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (dhCoeff (m + 1) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 / 5) * Complex.exp (4 * w))‖ ≤
      16 * Real.exp (-c) := by
    calc ‖∑' m : ℕ, _‖
        ≤ ∑' m : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' m : ℕ, Real.exp (-c) * (((m + 1 : ℕ) : ℝ) * q ^ m) :=
          hsum_norm.tsum_le_tsum hterm hsum_maj
      _ = Real.exp (-c) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * q ^ m := tsum_mul_left
      _ ≤ Real.exp (-c) * (1 / (1 - q) ^ 2) :=
          mul_le_mul_of_nonneg_left (tsum_succ_mul_pow_le hq0 (by linarith)) (Real.exp_pos _).le
      _ ≤ Real.exp (-c) * 16 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have h1 : (1 / 16 : ℝ) ≤ (1 - q) ^ 2 := by nlinarith
          rw [div_le_iff₀ (by positivity)]
          linarith
      _ = 16 * Real.exp (-c) := by ring
  unfold dhPhiC
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
  have h3re : (3 * w).re = 3 * w.re := by simp
  rw [h3re]
  calc 4 * Real.exp (3 * w.re) * ‖∑' m : ℕ, _‖
      ≤ 4 * Real.exp (3 * w.re) * (16 * Real.exp (-c)) := by gcongr
    _ = 64 * (Real.exp (3 * w.re) * Real.exp (-c)) := by ring
    _ = 64 * Real.exp (3 * w.re - c) := by rw [← Real.exp_add, sub_eq_add_neg]

public theorem dhPhiEven_strip_bound {w : ℂ} (hw : |w.im| ≤ 7 / 20) :
    ‖dhPhiEven w‖ ≤ 64 * Real.exp (3 * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|)) := by
  have h720 : (7 / 20 : ℝ) < Real.pi / 8 := by linarith [Real.pi_gt_d4]
  by_cases hre : 0 ≤ w.re
  · rw [dhPhiEven_eq (lt_of_le_of_lt hw h720), abs_of_nonneg hre]
    exact dhPhiC_norm_le_nonneg hw hre
  · have hre_neg : 0 ≤ (-w).re := by simp; linarith
    have hw_neg : |(-w).im| ≤ 7 / 20 := by simpa using hw
    rw [← dhPhiEven_even w, dhPhiEven_eq (lt_of_le_of_lt hw_neg h720)]
    have habs : (-w).re = |w.re| := by rw [Complex.neg_re, abs_of_neg (not_le.mp hre)]
    rw [← habs]
    exact dhPhiC_norm_le_nonneg hw_neg hre_neg

public theorem dhPhi_real_bound {u : ℝ} (hu : 0 ≤ u) :
    |dhPhi u| ≤ 8 * Real.exp (3 * u - (Real.pi / 5) * Real.exp (4 * u)) := by
  set c : ℝ := (Real.pi / 5) * Real.exp (4 * u)
  have hc_ge : (628 / 1000 : ℝ) ≤ c := by
    dsimp [c]
    have h1 : (1 : ℝ) ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
    nlinarith [pi_div_5_gt]
  set q : ℝ := Real.exp (-3 * c)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt : q < 1 / 6 := by
    dsimp [q]
    calc Real.exp (-3 * c) ≤ Real.exp (-(1884 / 1000 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ < 1 / 6 := exp_neg_1p884_lt
  have hterm : ∀ m : ℕ,
      |((m + 1 : ℕ) : ℝ) * dhCoeff (m + 1) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * u))| ≤
      Real.exp (-c) * (((m + 1 : ℕ) : ℝ) * q ^ m) := by
    intro m
    set n : ℕ := m + 1
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hsq_ge : (3 * (m : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
      dsimp [n]; push_cast
      have hm : (m : ℝ) * ((m : ℝ) - 1) ≥ 0 := by
        cases m with
        | zero => simp
        | succ k =>
          have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
      nlinarith
    have hexp_le : Real.exp (-(Real.pi * (n : ℝ) ^ 2 / 5) * Real.exp (4 * u)) ≤ Real.exp (-c) * q ^ m := by
      dsimp [q, c]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have harg : -(Real.pi * (n : ℝ) ^ 2 / 5) * Real.exp (4 * u) =
          -(Real.pi / 5 * Real.exp (4 * u)) * (n : ℝ) ^ 2 := by ring
      have hc_pos : 0 < Real.pi / 5 * Real.exp (4 * u) :=
        mul_pos (div_pos Real.pi_pos (by norm_num)) (Real.exp_pos _)
      rw [harg]; nlinarith
    have hcoeff : |dhCoeff n| ≤ 1 := abs_dhCoeff_le_one n
    calc (n : ℝ) * |dhCoeff n| * Real.exp (-(Real.pi * (n : ℝ) ^ 2 / 5) * Real.exp (4 * u))
        ≤ (n : ℝ) * 1 * (Real.exp (-c) * q ^ m) := by gcongr
      _ = Real.exp (-c) * ((n : ℝ) * q ^ m) := by ring
  have hsum_maj : Summable (fun m : ℕ => Real.exp (-c) * (((m + 1 : ℕ) : ℝ) * q ^ m)) := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hq0]; linarith)).summable
    have h2 := (hasSum_geometric_of_lt_one hq0 (by linarith)).summable
    exact ((h1.add h2).congr (fun m => by push_cast; ring)).mul_left _
  have hsum_norm : Summable (fun m : ℕ =>
      ‖((m + 1 : ℕ) : ℝ) * dhCoeff (m + 1) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * u))‖) :=
    hsum_maj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by simpa [Real.norm_eq_abs] using hterm m)
  unfold dhPhi; simp only [Nat.cast_ofNat]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (Real.exp_pos _)]
  have htsum : |∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * dhCoeff (m + 1) *
      Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * u))| ≤ 2 * Real.exp (-c) := by
    calc |∑' m : ℕ, _| = ‖∑' m : ℕ, _‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' m : ℕ, Real.exp (-c) * (((m + 1 : ℕ) : ℝ) * q ^ m) :=
          hsum_norm.tsum_le_tsum (fun m => by simpa [Real.norm_eq_abs] using hterm m) hsum_maj
      _ = Real.exp (-c) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * q ^ m := tsum_mul_left
      _ ≤ Real.exp (-c) * (1 / (1 - q) ^ 2) :=
          mul_le_mul_of_nonneg_left (tsum_succ_mul_pow_le hq0 (by linarith)) (Real.exp_pos _).le
      _ ≤ Real.exp (-c) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have h1 : (1 / 2 : ℝ) ≤ (1 - q) ^ 2 := by nlinarith
          rw [div_le_iff₀ (by positivity)]; linarith
      _ = 2 * Real.exp (-c) := by ring
  calc 4 * Real.exp (3 * u) * |∑' m : ℕ, _|
      ≤ 4 * Real.exp (3 * u) * (2 * Real.exp (-c)) := by gcongr
    _ = 8 * Real.exp (3 * u - c) := by rw [show 4 * Real.exp (3 * u) * (2 * Real.exp (-c)) =
        8 * (Real.exp (3 * u) * Real.exp (-c)) by ring, ← Real.exp_add, sub_eq_add_neg]

public theorem dhPhi_heatKernel : HeatKernel dhPhi := by
  refine ⟨?_, ⟨8, by norm_num, 1 / 10, by norm_num, ?_⟩⟩
  · have hcontC : Continuous (fun u : ℝ => dhPhiEven (u : ℂ)) :=
      dhPhiEven_differentiableOn.continuousOn.comp_continuous continuous_ofReal (fun u => by simp; norm_num)
    have hre : (fun u : ℝ => (dhPhiEven (u : ℂ)).re) = dhPhi := by
      ext u; rw [dhPhiEven_ofReal, Complex.ofReal_re]
    rw [← hre]
    exact Complex.continuous_re.comp hcontC
  · intro u hu
    have h1 := dhPhi_real_bound hu
    have hpi := pi_div_5_gt
    have he24 : Real.exp (2 * u) ≤ Real.exp (4 * u) := Real.exp_le_exp.mpr (by linarith)
    have he4_poly : 1 + 4 * u + (4 * u) ^ 2 / 2 ≤ Real.exp (4 * u) := by
      have h := exp_ge_deg4 (by linarith : 0 ≤ 4 * u)
      nlinarith [pow_nonneg (by linarith : 0 ≤ 4 * u) 3, pow_nonneg (by linarith : 0 ≤ 4 * u) 4]
    have hquad : 3 * u ≤ (528 / 1000 : ℝ) * Real.exp (4 * u) := by
      have hsq : 0 ≤ (u - 1 / 10) ^ 2 := sq_nonneg _
      nlinarith
    have hexp_cmp : 3 * u - (Real.pi / 5) * Real.exp (4 * u) ≤ -(1 / 10 : ℝ) * Real.exp (2 * u) := by
      have hmul : (628 / 1000 : ℝ) * Real.exp (4 * u) ≤ (Real.pi / 5) * Real.exp (4 * u) :=
        mul_le_mul_of_nonneg_right hpi.le (Real.exp_pos _).le
      nlinarith
    calc |dhPhi u|
        ≤ 8 * Real.exp (3 * u - (Real.pi / 5) * Real.exp (4 * u)) := h1
      _ ≤ 8 * Real.exp (-(1 / 10 : ℝ) * Real.exp (2 * u)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_cmp) (by norm_num)


private theorem integrable_dhH_integrand (t : ℝ) (z : ℂ) :
    Integrable (fun u : ℝ => ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))) volume := by
  have hcont : Continuous (fun u : ℝ => ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))) := by
    have hphi : Continuous dhPhi := dhPhi_heatKernel.cont
    fun_prop
  set M : ℝ := |t| + |z.im| + 4
  have hM : 0 < M := by dsimp [M]; positivity
  have hA : ∃ A ≥ (0 : ℝ), ∀ v ≥ (0 : ℝ),
      8 * Real.exp (|t| * v ^ 2 + (|z.im| + 3) * v - (Real.pi / 5) * Real.exp (4 * v)) ≤ A * Real.exp (-v) := by
    have hlim : Tendsto (fun v : ℝ => |t| * v ^ 2 + (|z.im| + 4) * v - (Real.pi / 5) * Real.exp (4 * v)) atTop atBot := by
      have hpoly : ∀ v ≥ (0 : ℝ), (4 * v) ^ 3 / 6 ≤ Real.exp (4 * v) := by
        intro v hv
        have h := exp_ge_deg4 (by linarith : 0 ≤ 4 * v)
        nlinarith [sq_nonneg (4 * v), pow_nonneg (by linarith : 0 ≤ 4 * v) 4]
      have hdom : Tendsto (fun v : ℝ => |t| * v ^ 2 + (|z.im| + 4) * v - (Real.pi / 5) * ((4 * v) ^ 3 / 6)) atTop atBot := by
        have hrew : (fun v : ℝ => |t| * v ^ 2 + (|z.im| + 4) * v - (Real.pi / 5) * ((4 * v) ^ 3 / 6)) =
            fun v : ℝ => v ^ 3 * (-(32 * Real.pi / 15) + |t| * v⁻¹ + (|z.im| + 4) * (v ^ 2)⁻¹) := by
          ext v; by_cases hv : v = 0
          · subst hv; simp
          · field_simp [hv]; ring
        rw [hrew]
        refine (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).atTop_mul_neg
          (by linarith [Real.pi_pos] : -(32 * Real.pi / 15) < 0) ?_
        have h1 : Tendsto (fun v : ℝ => |t| * v⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.const_mul |t|
        have h2 : Tendsto (fun v : ℝ => (|z.im| + 4) * (v ^ 2)⁻¹) atTop (𝓝 0) := by
          have : Tendsto (fun v : ℝ => (v ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa using this.const_mul (|z.im| + 4)
        simpa using (tendsto_const_nhds.add h1).add h2
      refine tendsto_atBot_mono' atTop ?_ hdom
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
      have := mul_le_mul_of_nonneg_left (hpoly v hv) (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 5)).le
      linarith
    have h0 : Tendsto (fun v : ℝ => 8 * Real.exp (|t| * v ^ 2 + (|z.im| + 4) * v - (Real.pi / 5) * Real.exp (4 * v)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul 8
    obtain ⟨R, hR⟩ := (h0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
    have hcont_f : Continuous (fun v : ℝ => 8 * Real.exp (|t| * v ^ 2 + (|z.im| + 4) * v - (Real.pi / 5) * Real.exp (4 * v))) := by
      fun_prop
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn hcont_f.continuousOn
    refine ⟨max B 1, le_trans zero_le_one (le_max_right _ _), fun v hv => ?_⟩
    have heq : 8 * Real.exp (|t| * v ^ 2 + (|z.im| + 3) * v - (Real.pi / 5) * Real.exp (4 * v)) =
        (8 * Real.exp (|t| * v ^ 2 + (|z.im| + 4) * v - (Real.pi / 5) * Real.exp (4 * v))) * Real.exp (-v) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    by_cases hle : v ≤ max R 0
    · have hb := hB v ⟨hv, hle⟩
      rw [Real.norm_of_nonneg (by positivity)] at hb
      exact hb.trans (le_max_left _ _)
    · have hr := hR v (le_trans (le_max_left R 0) (not_le.mp hle).le)
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hr
      exact hr.le.trans (le_max_right _ _)
  obtain ⟨A, hA0, hAbd⟩ := hA
  refine (integrable_exp_neg_abs_one.1.const_mul A).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hphi_u : |dhPhi u| ≤ 8 * Real.exp (3 * |u| - (Real.pi / 5) * Real.exp (4 * |u|)) := by
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]; exact dhPhi_real_bound hu
    · rw [← dhPhi_even u, abs_of_neg (not_le.mp hu)]; exact dhPhi_real_bound (by linarith)
  have hcos_u : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (|z.im| * |u|) := by
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]; exact norm_cos_mul_ofReal_le z hu
    · rw [← Complex.cos_neg, show -(z * (u : ℂ)) = z * ((-u : ℝ) : ℂ) by push_cast; ring, abs_of_neg (not_le.mp hu)]
      exact norm_cos_mul_ofReal_le z (by linarith)
  have ht_u : Real.exp (t * u ^ 2) ≤ Real.exp (|t| * |u| ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg u)
  calc Real.exp (t * u ^ 2) * |dhPhi u| * ‖Complex.cos (z * (u : ℂ))‖
      ≤ Real.exp (|t| * |u| ^ 2) * (8 * Real.exp (3 * |u| - (Real.pi / 5) * Real.exp (4 * |u|))) *
        Real.exp (|z.im| * |u|) := by gcongr
    _ = 8 * Real.exp (|t| * |u| ^ 2 + (|z.im| + 3) * |u| - (Real.pi / 5) * Real.exp (4 * |u|)) := by
        have : Real.exp (|t| * |u| ^ 2) * (8 * Real.exp (3 * |u| - (Real.pi / 5) * Real.exp (4 * |u|))) *
            Real.exp (|z.im| * |u|) =
            8 * (Real.exp (|t| * |u| ^ 2) * Real.exp (3 * |u| - (Real.pi / 5) * Real.exp (4 * |u|)) *
              Real.exp (|z.im| * |u|)) := by ring
        rw [this, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ A * Real.exp (-|u|) := hAbd |u| (abs_nonneg u)

public theorem dhH_eq_two_mul_heatF (t : ℝ) (z : ℂ) :
    dhH t z = 2 * heatF dhPhi t z := by
  unfold dhH heatF
  have hint := integrable_dhH_integrand t z
  have hsplit : (∫ u : ℝ, ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))) =
      (∫ u in Set.Iic (0 : ℝ), ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))) +
      (∫ u in Set.Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))) := by
    have hunion : (Set.Iic (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ) = Set.univ := by
      ext x; simp
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2
    rw [← setIntegral_univ, ← hunion,
        setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hneg_eq : (∫ u in Set.Iic (0 : ℝ),
      ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))) =
      ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ)) := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ)
      (fun u : ℝ => ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ)))
    rw [neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    rw [neg_sq, dhPhi_even, Complex.ofReal_neg, mul_neg, Complex.cos_neg]
  rw [hsplit, hneg_eq]; ring


private theorem norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have h2 : ‖Complex.exp (-w * I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  calc ‖(Complex.exp (w * I) + Complex.exp (-w * I)) / 2‖
      = ‖Complex.exp (w * I) + Complex.exp (-w * I)‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (w * I)‖ + ‖Complex.exp (-w * I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = (Real.exp (-w.im) + Real.exp w.im) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by
        gcongr
        · exact neg_le_abs w.im
        · exact le_abs_self w.im
    _ = Real.exp |w.im| := by ring

private theorem norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-w * I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have h2 : ‖Complex.exp (w * I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  calc ‖(Complex.exp (-w * I) - Complex.exp (w * I)) * I / 2‖
      = ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-w * I)‖ + ‖Complex.exp (w * I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ = (Real.exp w.im + Real.exp (-w.im)) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by
        gcongr
        · exact le_abs_self w.im
        · exact neg_le_abs w.im
    _ = Real.exp |w.im| := by ring

private theorem dh_tail_step_decay {U : ℝ} (hU : 7 / 4 ≤ U) {u : ℝ} (hu : U ≤ u) :
    4 * u + u ^ 2 / 4 - (Real.pi / 5) * Real.exp (4 * u) ≤
      (4 * U + U ^ 2 / 4 - (Real.pi / 5) * Real.exp (4 * U)) - 10 * (u - U) := by
  have hd : 0 ≤ u - U := by linarith
  have he7 : (100 : ℝ) ≤ Real.exp (4 * U) := by
    have h4 := exp_ge_deg4 (by linarith : 0 ≤ 4 * U)
    nlinarith [sq_nonneg (4 * U), sq_nonneg ((4 * U) ^ 2)]
  have hexp_diff : Real.exp (4 * U) * (4 * (u - U) + (4 * (u - U)) ^ 2 / 2) ≤
      Real.exp (4 * u) - Real.exp (4 * U) := by
    have h1 : Real.exp (4 * u) = Real.exp (4 * U) * Real.exp (4 * (u - U)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have h2 := exp_ge_deg4 (by linarith : 0 ≤ 4 * (u - U))
    have h3 : 1 + 4 * (u - U) + (4 * (u - U)) ^ 2 / 2 ≤ Real.exp (4 * (u - U)) := by
      nlinarith [pow_nonneg (by linarith : 0 ≤ 4 * (u - U)) 3,
        pow_nonneg (by linarith : 0 ≤ 4 * (u - U)) 4]
    nlinarith [Real.exp_pos (4 * U)]
  have hpi5 := pi_div_5_gt
  have hU_le_exp : U ≤ Real.exp (4 * U) / 4 := by
    have h1 : 1 + 4 * U ≤ Real.exp (4 * U) := by linarith [Real.add_one_le_exp (4 * U)]
    linarith
  have hcoeff1 : 14 + U / 2 ≤ 4 * (Real.pi / 5) * Real.exp (4 * U) := by
    have hmul : 4 * (628 / 1000 : ℝ) * Real.exp (4 * U) ≤ 4 * (Real.pi / 5) * Real.exp (4 * U) := by gcongr
    nlinarith
  have hcoeff2 : (1 / 4 : ℝ) ≤ 8 * (Real.pi / 5) * Real.exp (4 * U) := by
    have hmul : 8 * (628 / 1000 : ℝ) * Real.exp (4 * U) ≤ 8 * (Real.pi / 5) * Real.exp (4 * U) := by gcongr
    nlinarith
  have hpi_diff : (Real.pi / 5) * (Real.exp (4 * U) * (4 * (u - U) + (4 * (u - U)) ^ 2 / 2)) ≤
      (Real.pi / 5) * (Real.exp (4 * u) - Real.exp (4 * U)) :=
    mul_le_mul_of_nonneg_left hexp_diff (by positivity)
  nlinarith [sq_nonneg (u - U)]

private theorem dh_discrete_tail_le {step N : ℕ} (hstep : 100 ≤ step)
    (hU : 7 / 4 ≤ (N : ℝ) / (step : ℝ)) (g : ℂ → ℂ)
    (hg : ∀ u : ℝ, 0 ≤ u → ‖g (u : ℂ)‖ ≤ 16 * Real.exp (4 * u + u ^ 2 / 4 - (Real.pi / 5) * Real.exp (4 * u))) :
    let h : ℝ := 1 / (step : ℝ)
    h * ∑' k : ℕ, ‖g ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖ ≤
      32 * Real.exp (4 * ((N : ℝ) / (step : ℝ)) + ((N : ℝ) / (step : ℝ)) ^ 2 / 4 -
        (Real.pi / 5) * Real.exp (4 * ((N : ℝ) / (step : ℝ)))) := by
  intro h
  have hstep_pos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast (by omega : 0 < step)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ 1 / 100 := by
    dsimp [h]; rw [div_le_div_iff₀ hstep_pos (by norm_num)]
    have : (100 : ℝ) ≤ (step : ℝ) := by exact_mod_cast hstep
    linarith
  set U : ℝ := (N : ℝ) / (step : ℝ)
  set E : ℝ := Real.exp (4 * U + U ^ 2 / 4 - (Real.pi / 5) * Real.exp (4 * U))
  set q : ℝ := Real.exp (-10 * h)
  have hE_pos : 0 < E := Real.exp_pos _
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_geom : Summable (fun k : ℕ => (16 * E) * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hterm_le : ∀ k : ℕ, ‖g ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖ ≤ (16 * E) * q ^ k := by
    intro k
    have hu_eq : h * ((N + 1 + k : ℕ) : ℝ) - U = ((k + 1 : ℕ) : ℝ) * h := by
      dsimp [U, h]; push_cast; field_simp [hstep_pos.ne']; ring
    have hu_ge : U ≤ h * ((N + 1 + k : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * h := by positivity
      linarith
    have hu0 : 0 ≤ h * ((N + 1 + k : ℕ) : ℝ) := by positivity
    calc ‖g ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖
        ≤ 16 * Real.exp (4 * (h * ((N + 1 + k : ℕ) : ℝ)) + (h * ((N + 1 + k : ℕ) : ℝ)) ^ 2 / 4 -
            (Real.pi / 5) * Real.exp (4 * (h * ((N + 1 + k : ℕ) : ℝ)))) := hg _ hu0
      _ ≤ 16 * Real.exp ((4 * U + U ^ 2 / 4 - (Real.pi / 5) * Real.exp (4 * U)) -
            10 * (h * ((N + 1 + k : ℕ) : ℝ) - U)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (dh_tail_step_decay hU hu_ge)) (by norm_num)
      _ = (16 * E) * Real.exp (-10 * (h * ((N + 1 + k : ℕ) : ℝ) - U)) := by
          dsimp [E]; rw [sub_eq_add_neg, Real.exp_add]; ring
      _ = (16 * E) * Real.exp (-10 * (((k + 1 : ℕ) : ℝ) * h)) := by rw [hu_eq]
      _ ≤ (16 * E) * Real.exp (-10 * ((k : ℝ) * h)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          push_cast; nlinarith
      _ = (16 * E) * q ^ k := by
          dsimp [q]; rw [← Real.exp_nat_mul]; congr 2; ring
  have hsum_norm : Summable (fun k : ℕ => ‖g ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖) :=
    hsum_geom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  have htsum : (∑' k : ℕ, ‖g ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖) ≤ (16 * E) * (1 - q)⁻¹ := by
    calc (∑' k : ℕ, ‖g ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖)
        ≤ ∑' k : ℕ, (16 * E) * q ^ k := hsum_norm.tsum_le_tsum hterm_le hsum_geom
      _ = (16 * E) * ∑' k : ℕ, q ^ k := tsum_mul_left
      _ = (16 * E) * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
  have h1mq : h ≤ 1 - q := by
    have hexp : 1 + 10 * h ≤ Real.exp (10 * h) := by linarith [Real.add_one_le_exp (10 * h)]
    have hq_eq : q = (Real.exp (10 * h))⁻¹ := by dsimp [q]; rw [← Real.exp_neg]; congr 1; ring
    rw [hq_eq]
    have hinv : (Real.exp (10 * h))⁻¹ ≤ (1 + 10 * h)⁻¹ := inv_anti₀ (by linarith) hexp
    have hfrac : (1 + 10 * h)⁻¹ ≤ 1 - h := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hquot : h * (1 - q)⁻¹ ≤ 2 := by
    rw [mul_inv_le_iff₀ (by linarith)]
    linarith
  calc h * ∑' k : ℕ, ‖g ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖
      ≤ h * ((16 * E) * (1 - q)⁻¹) := mul_le_mul_of_nonneg_left htsum hh_pos.le
    _ = (h * (1 - q)⁻¹) * (16 * E) := by ring
    _ ≤ 2 * (16 * E) := mul_le_mul_of_nonneg_right hquot (by positivity)
    _ = 32 * E := by ring

public noncomputable def dhTrapPoissErr (step : ℕ) (U : ℝ) : ℝ :=
  64 * Real.exp (4 * U + U ^ 2 / 4 - (Real.pi / 5) * Real.exp (4 * U)) +
  6001 * Real.exp ((481 - 2 * Real.pi * (step : ℝ)) * (7 / 20))

private theorem dh_strip_integrand_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4)
    {z : ℂ} (hz_re : |z.re| ≤ 481) (hz_im : |z.im| ≤ 1 / 4) (derivFlag : Bool) :
    ∀ w : ℂ, |w.im| ≤ 7 / 20 →
      ‖(if derivFlag then w else 1) * Complex.exp ((t : ℂ) * w ^ 2) * dhPhiEven w *
        (if derivFlag then Complex.sin (z * w) else Complex.cos (z * w))‖ ≤
      (1499 * Real.exp (481 * (7 / 20))) * Real.exp (-|w.re|) := by
  intro w hw
  have hphi := dhPhiEven_strip_bound hw
  have htw : ‖Complex.exp ((t : ℂ) * w ^ 2)‖ ≤ Real.exp (w.re ^ 2 / 4) := by
    rw [Complex.norm_exp]
    have hre : ((t : ℂ) * w ^ 2).re = t * (w.re ^ 2 - w.im ^ 2) := by
      simp [sq, Complex.mul_re]
    rw [hre]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  have htrig : ‖if derivFlag then Complex.sin (z * w) else Complex.cos (z * w)‖ ≤
      Real.exp (481 * (7 / 20) + |w.re| / 4) := by
    have him : |(z * w).im| ≤ 481 * (7 / 20) + |w.re| / 4 := by
      rw [Complex.mul_im]
      calc |z.re * w.im + z.im * w.re|
          ≤ |z.re * w.im| + |z.im * w.re| := abs_add_le _ _
        _ = |z.re| * |w.im| + |z.im| * |w.re| := by rw [abs_mul, abs_mul]
        _ ≤ 481 * (7 / 20) + (1 / 4) * |w.re| := by gcongr
        _ = 481 * (7 / 20) + |w.re| / 4 := by ring
    cases derivFlag
    · exact (norm_cos_le_exp_abs_im (z * w)).trans (Real.exp_le_exp.mpr him)
    · exact (norm_sin_le_exp_abs_im (z * w)).trans (Real.exp_le_exp.mpr him)
  have hfac : ‖(if derivFlag then w else (1 : ℂ))‖ ≤ (11 / 10 : ℝ) * Real.exp (|w.re|) := by
    cases derivFlag
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_one]
      have h1 : (1 : ℝ) ≤ Real.exp |w.re| := Real.one_le_exp (abs_nonneg _)
      linarith
    · simp only [↓reduceIte]
      have hw_norm : ‖w‖ ≤ |w.re| + |w.im| := by
        calc ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
              rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
          _ ≤ Real.sqrt ((|w.re| + |w.im|) ^ 2) := by
              apply Real.sqrt_le_sqrt
              rw [add_sq, sq_abs, sq_abs]
              nlinarith [abs_nonneg w.re, abs_nonneg w.im]
          _ = |w.re| + |w.im| := Real.sqrt_sq (by positivity)
      have hexp1 : 1 + |w.re| ≤ Real.exp |w.re| := by linarith [Real.add_one_le_exp |w.re|]
      have h11 : |w.re| + 7 / 20 ≤ (11 / 10 : ℝ) * (1 + |w.re|) := by linarith [abs_nonneg w.re]
      nlinarith
  have hpoly := poly_sub_exp4_le (abs_nonneg w.re)
  have hre_sq : |w.re| ^ 2 = w.re ^ 2 := sq_abs w.re
  have hmain : Real.exp (w.re ^ 2 / 4) * Real.exp (3 * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|)) *
      Real.exp (|w.re| / 4) * Real.exp |w.re| ≤ 21 * Real.exp (-|w.re|) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have hsplit : Real.exp (w.re ^ 2 / 4 + (3 * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|)) +
        |w.re| / 4 + |w.re|) =
        Real.exp (|w.re| ^ 2 / 4 + (21 / 4 : ℝ) * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|)) *
        Real.exp (-|w.re|) := by
      rw [← Real.exp_add, hre_sq]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hpoly).trans exp_three_lt_21.le) (Real.exp_pos _).le
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖if derivFlag then w else (1 : ℂ)‖ * ‖Complex.exp ((t : ℂ) * w ^ 2)‖ * ‖dhPhiEven w‖ *
        ‖if derivFlag then Complex.sin (z * w) else Complex.cos (z * w)‖
      ≤ ((11 / 10 : ℝ) * Real.exp |w.re|) * Real.exp (w.re ^ 2 / 4) *
        (64 * Real.exp (3 * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|))) *
        Real.exp (481 * (7 / 20) + |w.re| / 4) := by gcongr
    _ = (11 / 10 * 64 * Real.exp (481 * (7 / 20))) *
        (Real.exp (w.re ^ 2 / 4) * Real.exp (3 * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|)) *
          Real.exp (|w.re| / 4) * Real.exp |w.re|) := by rw [Real.exp_add]; ring
    _ ≤ (11 / 10 * 64 * Real.exp (481 * (7 / 20))) * (21 * Real.exp (-|w.re|)) := by gcongr
    _ = ((11 / 10 * 64 * 21) * Real.exp (481 * (7 / 20))) * Real.exp (-|w.re|) := by ring
    _ ≤ (1499 * Real.exp (481 * (7 / 20))) * Real.exp (-|w.re|) := by gcongr; norm_num

private theorem poiss_const_le {step : ℕ} (hstep : 100 ≤ step) :
    2 * ((2 * (1499 * Real.exp (481 * (7 / 20))) / 1) /
      (Real.exp (2 * Real.pi * (7 / 20) / (1 / (step : ℝ))) - 1)) ≤
    6001 * Real.exp ((481 - 2 * Real.pi * (step : ℝ)) * (7 / 20)) := by
  have hstepR : (100 : ℝ) ≤ (step : ℝ) := by exact_mod_cast hstep
  have hstep_ne : (step : ℝ) ≠ 0 := by linarith
  set E : ℝ := Real.exp (2 * Real.pi * (step : ℝ) * (7 / 20))
  have hE_eq : Real.exp (2 * Real.pi * (7 / 20) / (1 / (step : ℝ))) = E := by
    dsimp [E]; congr 1; field_simp [hstep_ne]
  have hE_big : (6001 : ℝ) ≤ E := by
    dsimp [E]
    have harg : (10 : ℝ) ≤ 2 * Real.pi * (step : ℝ) * (7 / 20) := by
      have hpi := Real.pi_gt_d4
      nlinarith
    have h10 : (6001 : ℝ) ≤ Real.exp 10 := by
      have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (6001 : ℝ) ≤ (2.718 : ℝ) ^ 10 := by norm_num
        _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h1.le 10
    exact h10.trans (Real.exp_le_exp.mpr harg)
  have hE_sub : (0 : ℝ) < E - 1 := by linarith
  have hinv_le : 5996 / (E - 1) ≤ 6001 / E := by
    rw [div_le_div_iff₀ hE_sub (by linarith)]
    nlinarith
  rw [hE_eq]
  have hcomb : Real.exp ((481 - 2 * Real.pi * (step : ℝ)) * (7 / 20)) =
      Real.exp (481 * (7 / 20)) / E := by
    dsimp [E]; rw [← Real.exp_sub]; congr 1; ring
  rw [hcomb]
  have hlhs : 2 * ((2 * (1499 * Real.exp (481 * (7 / 20))) / 1) / (E - 1)) =
      Real.exp (481 * (7 / 20)) * (5996 / (E - 1)) := by ring
  have hrhs : 6001 * (Real.exp (481 * (7 / 20)) / E) = Real.exp (481 * (7 / 20)) * (6001 / E) := by ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le

private theorem dh_real_integrand_le {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4)
    {z : ℂ} (hz_im : |z.im| ≤ 1 / 4) (derivFlag : Bool) {u : ℝ} (hu : 0 ≤ u) :
    ‖(if derivFlag then (u : ℂ) else 1) * ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) *
      (if derivFlag then Complex.sin (z * (u : ℂ)) else Complex.cos (z * (u : ℂ)))‖ ≤
    16 * Real.exp (4 * u + u ^ 2 / 4 - (Real.pi / 5) * Real.exp (4 * u)) := by
  have hphi := dhPhi_real_bound hu
  have htrig : ‖if derivFlag then Complex.sin (z * (u : ℂ)) else Complex.cos (z * (u : ℂ))‖ ≤
      Real.exp (u / 4) := by
    have him : |(z * (u : ℂ)).im| ≤ u / 4 := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        abs_mul, abs_of_nonneg hu]
      nlinarith
    cases derivFlag
    · exact (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
    · exact (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
  have hfac : ‖(if derivFlag then (u : ℂ) else (1 : ℂ))‖ * Real.exp (u / 4) ≤ 2 * Real.exp u := by
    cases derivFlag
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_one, one_mul]
      have h1 : Real.exp (u / 4) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos u]
    · simp only [↓reduceIte, Complex.norm_real, Real.norm_of_nonneg hu]
      have h1 : u ≤ 2 * Real.exp (3 * u / 4) := by linarith [Real.add_one_le_exp (3 * u / 4)]
      calc u * Real.exp (u / 4) ≤ (2 * Real.exp (3 * u / 4)) * Real.exp (u / 4) := by gcongr
        _ = 2 * Real.exp u := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc ‖if derivFlag then (u : ℂ) else (1 : ℂ)‖ * (Real.exp (t * u ^ 2) * |dhPhi u|) *
        ‖if derivFlag then Complex.sin (z * (u : ℂ)) else Complex.cos (z * (u : ℂ))‖
      ≤ (‖if derivFlag then (u : ℂ) else (1 : ℂ)‖ * Real.exp (u / 4)) *
        (Real.exp (u ^ 2 / 4) * (8 * Real.exp (3 * u - (Real.pi / 5) * Real.exp (4 * u)))) := by
        have ht_le : Real.exp (t * u ^ 2) ≤ Real.exp (u ^ 2 / 4) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
        have h1 : ‖if derivFlag then (u : ℂ) else (1 : ℂ)‖ * (Real.exp (t * u ^ 2) * |dhPhi u|) *
            ‖if derivFlag then Complex.sin (z * (u : ℂ)) else Complex.cos (z * (u : ℂ))‖ =
            (‖if derivFlag then (u : ℂ) else (1 : ℂ)‖ *
              ‖if derivFlag then Complex.sin (z * (u : ℂ)) else Complex.cos (z * (u : ℂ))‖) *
            (Real.exp (t * u ^ 2) * |dhPhi u|) := by ring
        rw [h1]; gcongr
    _ ≤ (2 * Real.exp u) * (Real.exp (u ^ 2 / 4) * (8 * Real.exp (3 * u - (Real.pi / 5) * Real.exp (4 * u)))) := by
        gcongr
    _ = 16 * Real.exp (4 * u + u ^ 2 / 4 - (Real.pi / 5) * Real.exp (4 * u)) := by
        have : (2 * Real.exp u) * (Real.exp (u ^ 2 / 4) * (8 * Real.exp (3 * u - (Real.pi / 5) * Real.exp (4 * u)))) =
            16 * (Real.exp u * Real.exp (u ^ 2 / 4) * Real.exp (3 * u - (Real.pi / 5) * Real.exp (4 * u))) := by ring
        rw [this, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

public theorem dhH_trapezoid_err {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4)
    {z : ℂ} (hz_re : |z.re| ≤ 481) (hz_im : |z.im| ≤ 1 / 4)
    {step N : ℕ} (hstep : 100 ≤ step) (hU : 7 / 4 ≤ (N : ℝ) / (step : ℝ)) :
    let h : ℝ := 1 / (step : ℝ)
    let f : ℝ → ℂ := fun u => ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))
    ‖(h : ℂ) * f 0 + 2 * (h : ℂ) * (∑ k ∈ Finset.range N, f (((k + 1 : ℕ) : ℝ) * h)) - dhH t z‖ ≤
      dhTrapPoissErr step ((N : ℝ) / (step : ℝ)) := by
  intro h f
  have hstep_pos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast (by omega : 0 < step)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  let gC : ℂ → ℂ := fun w => Complex.exp ((t : ℂ) * w ^ 2) * dhPhiEven w * Complex.cos (z * w)
  have hgC_even : ∀ w : ℂ, gC (-w) = gC w := by
    intro w; dsimp [gC]; rw [neg_sq, dhPhiEven_even, mul_neg, Complex.cos_neg]
  have hgC_hol : DifferentiableOn ℂ gC {w : ℂ | |w.im| ≤ 7 / 20} := by
    refine DifferentiableOn.mul (DifferentiableOn.mul ?_ dhPhiEven_differentiableOn) ?_
    · exact ((differentiable_id.pow 2).const_mul (t : ℂ)).cexp.differentiableOn
    · exact ((differentiable_id.const_mul z).ccos).differentiableOn
  have hgC_decay : ∀ w : ℂ, |w.im| ≤ 7 / 20 →
      ‖gC w‖ ≤ (1499 * Real.exp (481 * (7 / 20))) * Real.exp (-(1 : ℝ) * |w.re|) := by
    intro w hw; simpa [gC] using dh_strip_integrand_bound ht0 ht1 hz_re hz_im false w hw
  have hgC_real : ∀ u : ℝ, gC (u : ℂ) = f u := by
    intro u; dsimp [gC, f]; rw [dhPhiEven_ofReal]; push_cast; rfl
  have hTail : h * ∑' k : ℕ, ‖gC ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖ ≤
      32 * Real.exp (4 * ((N : ℝ) / (step : ℝ)) + ((N : ℝ) / (step : ℝ)) ^ 2 / 4 -
        (Real.pi / 5) * Real.exp (4 * ((N : ℝ) / (step : ℝ)))) :=
    dh_discrete_tail_le hstep hU gC (fun u hu => by
      rw [hgC_real]; simpa [f] using dh_real_integrand_le ht0 ht1 hz_im false hu)
  have htrap := trapezoid_halfline_error gC (7 / 20) h (1499 * Real.exp (481 * (7 / 20))) 1
    (32 * Real.exp (4 * ((N : ℝ) / (step : ℝ)) + ((N : ℝ) / (step : ℝ)) ^ 2 / 4 -
      (Real.pi / 5) * Real.exp (4 * ((N : ℝ) / (step : ℝ))))) N
    (by norm_num) hh_pos (by positivity) (by norm_num) hgC_even hgC_hol hgC_decay hTail
  have hdhH : dhH t z = 2 * ∫ u in Set.Ioi (0 : ℝ), gC (u : ℂ) := by
    rw [dhH_eq_two_mul_heatF]; unfold heatF; congr 1; congr 1; ext u; exact (hgC_real u).symm
  have hsum_eq : (∑ k ∈ Finset.range N, gC ((h * ((k + 1 : ℕ) : ℝ) : ℝ))) =
      ∑ k ∈ Finset.range N, f (((k + 1 : ℕ) : ℝ) * h) := by
    congr 1; ext k; rw [hgC_real, mul_comm]
  have heq : (h : ℂ) * f 0 + 2 * (h : ℂ) * (∑ k ∈ Finset.range N, f (((k + 1 : ℕ) : ℝ) * h)) - dhH t z =
      2 * ((h : ℂ) * (gC 0 / 2 + ∑ k ∈ Finset.range N, gC ((h * ((k + 1 : ℕ) : ℝ) : ℝ))) -
        ∫ u in Set.Ioi (0 : ℝ), gC (u : ℂ)) := by
    rw [hdhH, hsum_eq, ← hgC_real 0]; push_cast; ring
  rw [heq, norm_mul, Complex.norm_ofNat]
  have hpoiss := poiss_const_le hstep
  unfold dhTrapPoissErr
  have h2 := mul_le_mul_of_nonneg_left htrap (by norm_num : (0 : ℝ) ≤ 2)
  dsimp only [h] at h2
  linarith

public theorem dhH_deriv_trapezoid_err {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4)
    {z : ℂ} (hz_re : |z.re| ≤ 481) (hz_im : |z.im| ≤ 1 / 4)
    {step N : ℕ} (hstep : 100 ≤ step) (hU : 7 / 4 ≤ (N : ℝ) / (step : ℝ)) :
    let h : ℝ := 1 / (step : ℝ)
    let f : ℝ → ℂ := fun u => -(u : ℂ) * ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.sin (z * (u : ℂ))
    ‖(h : ℂ) * f 0 + 2 * (h : ℂ) * (∑ k ∈ Finset.range N, f (((k + 1 : ℕ) : ℝ) * h)) - deriv (dhH t) z‖ ≤
      dhTrapPoissErr step ((N : ℝ) / (step : ℝ)) := by
  intro h f
  have hstep_pos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast (by omega : 0 < step)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  let gC : ℂ → ℂ := fun w => -w * Complex.exp ((t : ℂ) * w ^ 2) * dhPhiEven w * Complex.sin (z * w)
  have hgC_even : ∀ w : ℂ, gC (-w) = gC w := by
    intro w; dsimp [gC]; rw [neg_sq, dhPhiEven_even, mul_neg, Complex.sin_neg]; ring
  have hgC_hol : DifferentiableOn ℂ gC {w : ℂ | |w.im| ≤ 7 / 20} := by
    refine DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul differentiable_neg.differentiableOn ?_)
      dhPhiEven_differentiableOn) ?_
    · exact ((differentiable_id.pow 2).const_mul (t : ℂ)).cexp.differentiableOn
    · exact ((differentiable_id.const_mul z).csin).differentiableOn
  have hgC_decay : ∀ w : ℂ, |w.im| ≤ 7 / 20 →
      ‖gC w‖ ≤ (1499 * Real.exp (481 * (7 / 20))) * Real.exp (-(1 : ℝ) * |w.re|) := by
    intro w hw
    have hb := dh_strip_integrand_bound ht0 ht1 hz_re hz_im true w hw
    have hneg : ‖gC w‖ = ‖w * Complex.exp ((t : ℂ) * w ^ 2) * dhPhiEven w * Complex.sin (z * w)‖ := by
      dsimp [gC]; rw [show -w * Complex.exp ((t : ℂ) * w ^ 2) * dhPhiEven w * Complex.sin (z * w) =
        -(w * Complex.exp ((t : ℂ) * w ^ 2) * dhPhiEven w * Complex.sin (z * w)) by ring, norm_neg]
    rw [hneg]; simpa using hb
  have hgC_real : ∀ u : ℝ, gC (u : ℂ) = f u := by
    intro u; dsimp [gC, f]; rw [dhPhiEven_ofReal]; push_cast; ring
  have hTail : h * ∑' k : ℕ, ‖gC ((h * ((N + 1 + k : ℕ) : ℝ) : ℝ))‖ ≤
      32 * Real.exp (4 * ((N : ℝ) / (step : ℝ)) + ((N : ℝ) / (step : ℝ)) ^ 2 / 4 -
        (Real.pi / 5) * Real.exp (4 * ((N : ℝ) / (step : ℝ)))) :=
    dh_discrete_tail_le hstep hU gC (fun u hu => by
      rw [hgC_real]
      have h1 := dh_real_integrand_le ht0 ht1 hz_im true hu
      have hneg : ‖f u‖ = ‖(u : ℂ) * ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.sin (z * (u : ℂ))‖ := by
        dsimp [f]; rw [show -(u : ℂ) * ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.sin (z * (u : ℂ)) =
          -((u : ℂ) * ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.sin (z * (u : ℂ))) by ring, norm_neg]
      rw [hneg]; simpa using h1)
  have htrap := trapezoid_halfline_error gC (7 / 20) h (1499 * Real.exp (481 * (7 / 20))) 1
    (32 * Real.exp (4 * ((N : ℝ) / (step : ℝ)) + ((N : ℝ) / (step : ℝ)) ^ 2 / 4 -
      (Real.pi / 5) * Real.exp (4 * ((N : ℝ) / (step : ℝ))))) N
    (by norm_num) hh_pos (by positivity) (by norm_num) hgC_even hgC_hol hgC_decay hTail
  have hderiv_eq : deriv (dhH t) z = 2 * ∫ u in Set.Ioi (0 : ℝ), gC (u : ℂ) := by
    have hfun : dhH t = fun w => 2 * heatF dhPhi t w := funext (dhH_eq_two_mul_heatF t)
    rw [hfun]
    have hd := (heatF_hasDerivAt dhPhi_heatKernel t z).const_mul (2 : ℂ)
    rw [hd.deriv]
    congr 1; congr 1; ext u; rw [hgC_real]; dsimp [f]; push_cast; ring
  have hsum_eq : (∑ k ∈ Finset.range N, gC ((h * ((k + 1 : ℕ) : ℝ) : ℝ))) =
      ∑ k ∈ Finset.range N, f (((k + 1 : ℕ) : ℝ) * h) := by
    congr 1; ext k; rw [hgC_real, mul_comm]
  have heq : (h : ℂ) * f 0 + 2 * (h : ℂ) * (∑ k ∈ Finset.range N, f (((k + 1 : ℕ) : ℝ) * h)) - deriv (dhH t) z =
      2 * ((h : ℂ) * (gC 0 / 2 + ∑ k ∈ Finset.range N, gC ((h * ((k + 1 : ℕ) : ℝ) : ℝ))) -
        ∫ u in Set.Ioi (0 : ℝ), gC (u : ℂ)) := by
    rw [hderiv_eq, hsum_eq, ← hgC_real 0]; push_cast; ring
  rw [heq, norm_mul, Complex.norm_ofNat]
  have hpoiss := poiss_const_le hstep
  unfold dhTrapPoissErr
  have h2 := mul_le_mul_of_nonneg_left htrap (by norm_num : (0 : ℝ) ≤ 2)
  dsimp only [h] at h2
  linarith


public theorem dhPhi_trunc_err {u : ℝ} (hu : 0 ≤ u) {K : ℕ} (hK : 10 ≤ K) :
    |dhPhi u - 4 * Real.exp (3 * u) * ∑ m ∈ Finset.range K,
      ((m + 1 : ℕ) : ℝ) * dhCoeff (m + 1) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * u))| ≤
    8 * ((K + 1 : ℕ) : ℝ) * Real.exp (3 * u) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2) := by
  let term : ℕ → ℝ := fun m =>
    ((m + 1 : ℕ) : ℝ) * dhCoeff (m + 1) *
      Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * u))
  have hpi5 := pi_div_5_gt
  have he4 : (1 : ℝ) ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
  have hterm_tail : ∀ j : ℕ, |term (K + j)| ≤
      (((K + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ j := by
    intro j
    dsimp [term]
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hcoeff : |dhCoeff (K + j + 1)| ≤ 1 := abs_dhCoeff_le_one _
    have hK1_pos : (11 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 11 ≤ K + 1)
    have hlin : ((K + j + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j := by
      have hj_le : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ m ih =>
          rw [pow_succ]; push_cast
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          linarith
      have hsum : ((K + j + 1 : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) + (j : ℝ) := by push_cast; ring
      rw [hsum]; nlinarith [hj_le j]
    have hsq_ge : ((K + 1 : ℕ) : ℝ) ^ 2 + 22 * (j : ℝ) ≤ ((K + j + 1 : ℕ) : ℝ) ^ 2 := by
      have hsum : ((K + j + 1 : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) + (j : ℝ) := by push_cast; ring
      rw [hsum]; nlinarith [sq_nonneg (j : ℝ)]
    have hexp_step : Real.exp (-(Real.pi / 5) * 22 * (j : ℝ)) ≤ (1 / 4 : ℝ) ^ j := by
      have h1 : Real.exp (-(Real.pi / 5) * 22) ≤ 1 / 4 := by
        have harg : (4 : ℝ) ≤ (Real.pi / 5) * 22 := by nlinarith
        have h4 : (4 : ℝ) ≤ Real.exp ((Real.pi / 5) * 22) := by
          linarith [Real.add_one_le_exp ((Real.pi / 5) * 22)]
        rw [show -(Real.pi / 5) * 22 = -((Real.pi / 5) * 22) by ring, Real.exp_neg]
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      rw [show -(Real.pi / 5) * 22 * (j : ℝ) = (j : ℕ) * (-(Real.pi / 5) * 22) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h1 j
    have hexp_le : Real.exp (-(Real.pi * ((K + j + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * u)) ≤
        Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2) * (1 / 4 : ℝ) ^ j := by
      calc Real.exp (-(Real.pi * ((K + j + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * u))
          ≤ Real.exp (-(Real.pi / 5) * ((K + j + 1 : ℕ) : ℝ) ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hnn : 0 ≤ (Real.pi / 5) * ((K + j + 1 : ℕ) : ℝ) ^ 2 := by positivity
            have : -(Real.pi * ((K + j + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * u) =
                -((Real.pi / 5) * ((K + j + 1 : ℕ) : ℝ) ^ 2) * Real.exp (4 * u) := by ring
            rw [this]; nlinarith
        _ ≤ Real.exp (-(Real.pi / 5) * (((K + 1 : ℕ) : ℝ) ^ 2 + 22 * (j : ℝ))) := by
            apply Real.exp_le_exp.mpr; nlinarith [Real.pi_pos]
        _ = Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-(Real.pi / 5) * 22 * (j : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2) * (1 / 4 : ℝ) ^ j := by gcongr
    calc ((K + j + 1 : ℕ) : ℝ) * |dhCoeff (K + j + 1)| *
          Real.exp (-(Real.pi * ((K + j + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * u))
        ≤ (((K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j) * 1 *
          (Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2) * (1 / 4 : ℝ) ^ j) := by gcongr
      _ = (((K + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2)) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ j := by
          rw [mul_pow]; ring
      _ = (((K + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ j := by
          norm_num
  have hgeom : Summable (fun j : ℕ =>
      (((K + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_tail_norm : Summable (fun j : ℕ => ‖term (K + j)‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by simpa [Real.norm_eq_abs] using hterm_tail j)
  have hsum_tail : Summable (fun j : ℕ => term (K + j)) := hsum_tail_norm.of_norm
  have hsum_all : Summable term := (summable_nat_add_iff K).mp (by simpa [add_comm] using hsum_tail)
  have hsplit : (∑' m : ℕ, term m) - ∑ m ∈ Finset.range K, term m = ∑' j : ℕ, term (K + j) := by
    have h := hsum_all.sum_add_tsum_nat_add K
    have hcomm : (∑' j : ℕ, term (j + K)) = ∑' j : ℕ, term (K + j) := tsum_congr fun j => by rw [add_comm]
    linarith
  have hphi_diff : dhPhi u - 4 * Real.exp (3 * u) * ∑ m ∈ Finset.range K, term m =
      4 * Real.exp (3 * u) * ∑' j : ℕ, term (K + j) := by
    unfold dhPhi; simp only [Nat.cast_ofNat]
    change 4 * Real.exp (3 * u) * (∑' m : ℕ, term m) - 4 * Real.exp (3 * u) * ∑ m ∈ Finset.range K, term m = _
    rw [← mul_sub, hsplit]
  rw [hphi_diff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (Real.exp_pos _)]
  have htsum_le : |∑' j : ℕ, term (K + j)| ≤
      2 * ((K + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2) := by
    calc |∑' j : ℕ, term (K + j)| = ‖∑' j : ℕ, term (K + j)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j : ℕ, ‖term (K + j)‖ := norm_tsum_le_tsum_norm hsum_tail_norm
      _ ≤ ∑' j : ℕ, (((K + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ j :=
          hsum_tail_norm.tsum_le_tsum (fun j => by simpa [Real.norm_eq_abs] using hterm_tail j) hgeom
      _ = (((K + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2)) * (1 - 1 / 2 : ℝ)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 2 * ((K + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2) := by norm_num; ring
  calc 4 * Real.exp (3 * u) * |∑' j : ℕ, term (K + j)|
      ≤ 4 * Real.exp (3 * u) * (2 * ((K + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2)) := by
        gcongr
    _ = 8 * ((K + 1 : ℕ) : ℝ) * Real.exp (3 * u) * Real.exp (-(Real.pi / 5) * ((K + 1 : ℕ) : ℝ) ^ 2) := by ring


public theorem dhH_deriv2_le_M2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4)
    {z : ℂ} (hz_re : 4806 / 10 ≤ z.re) (hz_im : |z.im| ≤ 1 / 4) :
    ‖deriv (deriv (dhH t)) z‖ ≤ 1 / (10 : ℝ) ^ 69 := by
  let F : ℂ → ℂ := fun w => w ^ 2 * Complex.exp ((t : ℂ) * w ^ 2) * dhPhiEven w * Complex.exp (I * z * w)
  have hF_hol : DifferentiableOn ℂ F {w : ℂ | |w.im| ≤ 7 / 20} := by
    refine DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul
      (differentiable_id.pow 2).differentiableOn ?_) dhPhiEven_differentiableOn) ?_
    · exact ((differentiable_id.pow 2).const_mul (t : ℂ)).cexp.differentiableOn
    · exact ((differentiable_id.const_mul (I * z)).cexp).differentiableOn
  have hF_pt : ∀ w : ℂ, |w.im| ≤ 7 / 20 →
      ‖F w‖ ≤ (2688 * Real.exp (-z.re * w.im)) * Real.exp (-|w.re|) := by
    intro w hw
    have hphi := dhPhiEven_strip_bound hw
    have htw : ‖Complex.exp ((t : ℂ) * w ^ 2)‖ ≤ Real.exp (w.re ^ 2 / 4) := by
      rw [Complex.norm_exp]
      have hre : ((t : ℂ) * w ^ 2).re = t * (w.re ^ 2 - w.im ^ 2) := by simp [sq, Complex.mul_re]
      rw [hre]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    have hizw : ‖Complex.exp (I * z * w)‖ ≤ Real.exp (-z.re * w.im) * Real.exp (|w.re| / 4) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      have hre : (I * z * w).re = -(z.re * w.im + z.im * w.re) := by
        simp [Complex.mul_re, Complex.mul_im]; ring
      rw [hre]; apply Real.exp_le_exp.mpr
      have h1 : -(z.im * w.re) ≤ |w.re| / 4 := by
        have h2 : |-(z.im * w.re)| ≤ |w.re| / 4 := by
          rw [abs_neg, abs_mul]; nlinarith [abs_nonneg w.re]
        exact (le_abs_self _).trans h2
      linarith
    have hw2 : ‖w ^ 2‖ ≤ 2 * Real.exp |w.re| := by
      rw [norm_pow, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg w), Complex.normSq_apply]
      have hwim2 : w.im * w.im ≤ 1 / 4 := by
        have h1 : |w.im| ^ 2 ≤ (7 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw 2
        rw [sq_abs] at h1; nlinarith
      have h2 := exp_ge_deg4 (abs_nonneg w.re)
      have hsq : w.re * w.re = |w.re| ^ 2 := by rw [sq_abs]; ring
      nlinarith [abs_nonneg w.re, pow_nonneg (abs_nonneg w.re) 3, pow_nonneg (abs_nonneg w.re) 4]
    have hpoly := poly_sub_exp4_le (abs_nonneg w.re)
    have hre_sq : |w.re| ^ 2 = w.re ^ 2 := sq_abs w.re
    have hmain : Real.exp (w.re ^ 2 / 4) * Real.exp (3 * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|)) *
        Real.exp (|w.re| / 4) * Real.exp |w.re| ≤ 21 * Real.exp (-|w.re|) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      have hsplit : Real.exp (w.re ^ 2 / 4 + (3 * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|)) +
          |w.re| / 4 + |w.re|) =
          Real.exp (|w.re| ^ 2 / 4 + (21 / 4 : ℝ) * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|)) *
          Real.exp (-|w.re|) := by
        rw [← Real.exp_add, hre_sq]; congr 1; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hpoly).trans exp_three_lt_21.le) (Real.exp_pos _).le
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖w ^ 2‖ * ‖Complex.exp ((t : ℂ) * w ^ 2)‖ * ‖dhPhiEven w‖ * ‖Complex.exp (I * z * w)‖
        ≤ (2 * Real.exp |w.re|) * Real.exp (w.re ^ 2 / 4) *
          (64 * Real.exp (3 * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|))) *
          (Real.exp (-z.re * w.im) * Real.exp (|w.re| / 4)) := by gcongr
      _ = (128 * Real.exp (-z.re * w.im)) *
          (Real.exp (w.re ^ 2 / 4) * Real.exp (3 * |w.re| - (104 / 1000 : ℝ) * Real.exp (4 * |w.re|)) *
            Real.exp (|w.re| / 4) * Real.exp |w.re|) := by ring
      _ ≤ (128 * Real.exp (-z.re * w.im)) * (21 * Real.exp (-|w.re|)) := by gcongr
      _ = (2688 * Real.exp (-z.re * w.im)) * Real.exp (-|w.re|) := by ring
  have hF_strip : ∀ w : ℂ, |w.im| ≤ 7 / 20 →
      ‖F w‖ ≤ (2688 * Real.exp (|z.re| * (7 / 20))) * Real.exp (-(1 : ℝ) * |w.re|) := by
    intro w hw
    have h1 := hF_pt w hw
    have h2 : -z.re * w.im ≤ |z.re| * (7 / 20) := by
      have hab : |-z.re * w.im| ≤ |z.re| * (7 / 20) := by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      exact (le_abs_self _).trans hab
    rw [neg_one_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)) (Real.exp_pos _).le)
  have hderiv2_eq : deriv (deriv (dhH t)) z = -(∫ u : ℝ, F (u : ℂ)) := by
    have hfun1 : dhH t = fun w => 2 * heatF dhPhi t w := funext (dhH_eq_two_mul_heatF t)
    have hfun2 : deriv (dhH t) = fun w => 2 * deriv (heatF dhPhi t) w := by
      ext w
      rw [hfun1]
      exact (deriv_const_mul (2 : ℂ) (heatF_hasDerivAt dhPhi_heatKernel t w).differentiableAt)
    have hd2 : deriv (deriv (dhH t)) z =
        2 * ∫ u in Set.Ioi (0 : ℝ), -(((Real.exp (t * u ^ 2) * dhPhi u * u ^ 2 : ℝ) : ℂ)) * Complex.cos (z * (u : ℂ)) := by
      rw [hfun2, deriv_const_mul (2 : ℂ) (heatF_deriv_hasDerivAt dhPhi_heatKernel t z).differentiableAt,
        heatF_deriv2_eq dhPhi_heatKernel]
    rw [hd2]
    have hF_int : Integrable (fun u : ℝ => F (u : ℂ)) volume := by
      have hcont : Continuous (fun u : ℝ => F (u : ℂ)) :=
        hF_hol.continuousOn.comp_continuous continuous_ofReal (fun u => by simp; norm_num)
      refine (integrable_exp_neg_abs_one.1.const_mul (2688 * Real.exp (|z.re| * (7 / 20)))).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
      simpa using hF_strip (u : ℂ) (by simp; norm_num)
    have hF_split : (∫ u : ℝ, F (u : ℂ)) =
        (∫ u in Set.Iic (0 : ℝ), F (u : ℂ)) + (∫ u in Set.Ioi (0 : ℝ), F (u : ℂ)) := by
      have hunion : (Set.Iic (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ) = Set.univ := by
        ext x; simp
      have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) :=
        Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2
      rw [← setIntegral_univ, ← hunion,
          setIntegral_union hdisj measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn]
    have hneg_Iic : (∫ u in Set.Iic (0 : ℝ), F (u : ℂ)) = ∫ u in Set.Ioi (0 : ℝ), F ((-u : ℝ) : ℂ) := by
      have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun u : ℝ => F (u : ℂ))
      rw [neg_zero] at hcomp; exact hcomp.symm
    have hsum_F : (∫ u : ℝ, F (u : ℂ)) = ∫ u in Set.Ioi (0 : ℝ), (F (u : ℂ) + F ((-u : ℝ) : ℂ)) := by
      rw [hF_split, hneg_Iic, add_comm]
      have hF_neg_int : IntegrableOn (fun u : ℝ => F ((-u : ℝ) : ℂ)) (Set.Ioi 0) volume :=
        hF_int.comp_neg.integrableOn
      rw [← integral_add hF_int.integrableOn hF_neg_int]
    have hpair : ∀ u : ℝ, F (u : ℂ) + F ((-u : ℝ) : ℂ) =
        2 * ((u : ℂ) ^ 2 * ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))) := by
      intro u
      dsimp [F]
      rw [Complex.ofReal_neg, neg_sq, dhPhiEven_even, dhPhiEven_ofReal]
      have hcos : Complex.exp (I * z * (u : ℂ)) + Complex.exp (I * z * -(u : ℂ)) =
          2 * Complex.cos (z * (u : ℂ)) := by
        rw [Complex.cos]
        have h1 : I * z * (u : ℂ) = z * (u : ℂ) * I := by ring
        have h2 : I * z * -(u : ℂ) = -(z * (u : ℂ) * I) := by ring
        rw [h1, h2]; ring
      push_cast
      linear_combination ((u : ℂ) ^ 2 * Complex.exp ((t : ℂ) * (u : ℂ) ^ 2) * (dhPhi u : ℂ)) * hcos
    rw [hsum_F]
    simp_rw [hpair, integral_const_mul]
    rw [← mul_neg, ← integral_neg]
    congr 1; congr 1; ext u; push_cast; ring
  have hshift := contour_shift_eq F (7 / 20) (7 / 20) (2688 * Real.exp (|z.re| * (7 / 20))) 1
    (by rw [abs_of_pos (by norm_num)]) (by positivity) (by norm_num) hF_hol hF_strip
  rw [hderiv2_eq, norm_neg, hshift]
  have hline_pt : ∀ v : ℝ,
      ‖F ((v : ℂ) + (7 / 20 : ℝ) * I)‖ ≤ (2688 * Real.exp (-4806 / 10 * (7 / 20))) * Real.exp (-|v|) := by
    intro v
    have h1 := hF_pt ((v : ℂ) + (7 / 20 : ℝ) * I) (by simp; norm_num)
    have hre : ((v : ℂ) + (7 / 20 : ℝ) * I).re = v := by simp
    have him : ((v : ℂ) + (7 / 20 : ℝ) * I).im = 7 / 20 := by simp
    rw [hre, him] at h1
    have h2 : -z.re * (7 / 20) ≤ -4806 / 10 * (7 / 20) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)) (Real.exp_pos _).le)
  have hline_int : Integrable (fun v : ℝ => ‖F ((v : ℂ) + (7 / 20 : ℝ) * I)‖) volume := by
    have hcont : Continuous (fun v : ℝ => F ((v : ℂ) + (7 / 20 : ℝ) * I)) :=
      hF_hol.continuousOn.comp_continuous (continuous_ofReal.add continuous_const) (fun v => by simp; norm_num)
    refine (integrable_exp_neg_abs_one.1.const_mul (2688 * Real.exp (-4806 / 10 * (7 / 20)))).mono'
      hcont.norm.aestronglyMeasurable (Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hline_pt v)
  have hbound6000 : ‖∫ v : ℝ, F ((v : ℂ) + (7 / 20 : ℝ) * I)‖ ≤ 5376 * Real.exp (-4806 / 10 * (7 / 20)) := by
    calc ‖∫ v : ℝ, F ((v : ℂ) + (7 / 20 : ℝ) * I)‖
        ≤ ∫ v : ℝ, ‖F ((v : ℂ) + (7 / 20 : ℝ) * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, (2688 * Real.exp (-4806 / 10 * (7 / 20))) * Real.exp (-|v|) :=
          integral_mono hline_int (integrable_exp_neg_abs_one.1.const_mul _) hline_pt
      _ = (2688 * Real.exp (-4806 / 10 * (7 / 20))) * ∫ v : ℝ, Real.exp (-|v|) := integral_const_mul _ _
      _ = (2688 * Real.exp (-4806 / 10 * (7 / 20))) * 2 := by rw [integrable_exp_neg_abs_one.2]
      _ = 5376 * Real.exp (-4806 / 10 * (7 / 20)) := by ring
  have hexp_168 : (5376 : ℝ) * (10 : ℝ) ^ 69 ≤ Real.exp (4806 / 10 * (7 / 20)) := by
    have he1 : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (5376 : ℝ) * (10 : ℝ) ^ 69 ≤ (271828 / 100000 : ℝ) ^ 168 := by norm_num
    have h168 : (271828 / 100000 : ℝ) ^ 168 ≤ Real.exp (168 : ℝ) := by
      rw [show Real.exp (168 : ℝ) = Real.exp 1 ^ 168 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) he1 168
    exact (hpow.trans h168).trans (Real.exp_le_exp.mpr (by norm_num))
  calc ‖∫ v : ℝ, F ((v : ℂ) + (7 / 20 : ℝ) * I)‖
      ≤ 5376 * Real.exp (-4806 / 10 * (7 / 20)) := hbound6000
    _ = 5376 / Real.exp (4806 / 10 * (7 / 20)) := by
        rw [show -4806 / 10 * (7 / 20 : ℝ) = -(4806 / 10 * (7 / 20)) by ring, Real.exp_neg, ← div_eq_mul_inv]
    _ ≤ 1 / (10 : ℝ) ^ 69 := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        linarith

end DavenportHeilbronnDBN
