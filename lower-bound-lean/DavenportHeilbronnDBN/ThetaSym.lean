module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import DavenportHeilbronnDBN.EvalSlice3
import DavenportHeilbronnDBN.EvalSlice4


namespace DavenportHeilbronnDBN

open Complex Real Set Filter Topology

public noncomputable def dhKappa : ℝ :=
  (Real.sqrt (((10 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * Real.sqrt ((5 : ℕ) : ℝ)) - ((2 : ℕ) : ℝ)) /
  (Real.sqrt ((5 : ℕ) : ℝ) - 1)

public noncomputable def dhCoeff (n : ℕ) : ℝ :=
  if n % 5 = 1 then 1
  else if n % 5 = 2 then dhKappa
  else if n % 5 = 3 then -dhKappa
  else if n % 5 = 4 then -1
  else 0

public noncomputable def dhPhi (u : ℝ) : ℝ :=
  ((4 : ℕ) : ℝ) * Real.exp (((3 : ℕ) : ℝ) * u) * ∑' m : ℕ,
    let n : ℕ := m + 1
    (n : ℝ) * dhCoeff n * Real.exp (-(Real.pi * (n : ℝ) ^ 2 / ((5 : ℕ) : ℝ)) * Real.exp (((4 : ℕ) : ℝ) * u))

public noncomputable def dhH (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ,
    ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))

public noncomputable def t0Bound : ℝ :=
  ((230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218141782180005804588917640053949 : ℕ) : ℝ) /
  ((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ)


private theorem sqrt5_bounds : (2.236 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.237 := by
  constructor
  · calc (2.236 : ℝ) = Real.sqrt (2.236 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · calc Real.sqrt 5 < Real.sqrt (2.237 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2.237 := Real.sqrt_sq (by norm_num)

public theorem dhKappa_bounds : 0 < dhKappa ∧ dhKappa < 1 := by
  unfold dhKappa; simp only [Nat.cast_ofNat]
  have hs5 := sqrt5_bounds
  have hden : 0 < Real.sqrt 5 - 1 := by linarith
  have hrad_gt4 : (4 : ℝ) < 10 - 2 * Real.sqrt 5 := by linarith
  have hrad_lt9 : 10 - 2 * Real.sqrt 5 < (Real.sqrt 5 + 1) ^ 2 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsq_gt2 : (2 : ℝ) < Real.sqrt (10 - 2 * Real.sqrt 5) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (10 - 2 * Real.sqrt 5) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq_lt : Real.sqrt (10 - 2 * Real.sqrt 5) < Real.sqrt 5 + 1 := by
    calc Real.sqrt (10 - 2 * Real.sqrt 5)
        < Real.sqrt ((Real.sqrt 5 + 1) ^ 2) := Real.sqrt_lt_sqrt (by linarith) hrad_lt9
      _ = Real.sqrt 5 + 1 := Real.sqrt_sq (by linarith)
  constructor
  · exact div_pos (by linarith) hden
  · rw [div_lt_one hden]; linarith

public theorem abs_dhCoeff_le_one (n : ℕ) : |dhCoeff n| ≤ 1 := by
  have hk := dhKappa_bounds
  unfold dhCoeff
  split_ifs
  · norm_num
  · rw [abs_of_pos hk.1]; linarith
  · rw [abs_neg, abs_of_pos hk.1]; linarith
  · norm_num
  · norm_num

private noncomputable def dhCoeffZ (n : ℤ) : ℝ :=
  match n % 5 with
  | 1 => 1
  | 2 => dhKappa
  | 3 => -dhKappa
  | 4 => -1
  | _ => 0

private theorem dhCoeffZ_ofNat (n : ℕ) : dhCoeffZ (n : ℤ) = dhCoeff n := by
  unfold dhCoeffZ dhCoeff
  have hmod : (n : ℤ) % 5 = ((n % 5 : ℕ) : ℤ) := by omega
  have hlt : n % 5 < 5 := Nat.mod_lt n (by omega)
  rw [hmod]
  interval_cases (n % 5) <;> simp

private theorem dhCoeffZ_neg (n : ℤ) : dhCoeffZ (-n) = -dhCoeffZ n := by
  unfold dhCoeffZ
  have hlt : 0 ≤ n % 5 ∧ n % 5 < 5 := ⟨Int.emod_nonneg n (by omega), Int.emod_lt_of_pos n (by omega)⟩
  have h0 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h0 with h | h | h | h | h <;>
    (have hneg : (-n) % 5 = (5 - n % 5) % 5 := by omega) <;>
    simp [h, hneg]

private theorem sin_two_pi_div_five :
    Real.sin (2 * Real.pi / 5) = Real.sqrt (10 + 2 * Real.sqrt 5) / 4 := by
  have hc1 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hc2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    rw [h2, Real.cos_two_mul, hc1]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsin_pos : 0 ≤ Real.sin (2 * Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : Real.sin (2 * Real.pi / 5) ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    rw [hc2] at h1
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hrad_nn : 0 ≤ 10 + 2 * Real.sqrt 5 := by positivity
  calc Real.sin (2 * Real.pi / 5)
      = Real.sqrt (Real.sin (2 * Real.pi / 5) ^ 2) := (Real.sqrt_sq hsin_pos).symm
    _ = Real.sqrt ((10 + 2 * Real.sqrt 5) / 16) := by rw [hsq]
    _ = Real.sqrt (10 + 2 * Real.sqrt 5) / Real.sqrt 16 := Real.sqrt_div hrad_nn 16
    _ = Real.sqrt (10 + 2 * Real.sqrt 5) / 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sin_four_pi_div_five :
    Real.sin (4 * Real.pi / 5) = Real.sqrt (10 - 2 * Real.sqrt 5) / 4 := by
  have hpi : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [hpi, Real.sin_pi_sub]
  have hc1 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hsin_pos : 0 ≤ Real.sin (Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : Real.sin (Real.pi / 5) ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [hc1] at h1
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hrad_nn : 0 ≤ 10 - 2 * Real.sqrt 5 := by linarith [sqrt5_bounds.2]
  calc Real.sin (Real.pi / 5)
      = Real.sqrt (Real.sin (Real.pi / 5) ^ 2) := (Real.sqrt_sq hsin_pos).symm
    _ = Real.sqrt ((10 - 2 * Real.sqrt 5) / 16) := by rw [hsq]
    _ = Real.sqrt (10 - 2 * Real.sqrt 5) / Real.sqrt 16 := Real.sqrt_div hrad_nn 16
    _ = Real.sqrt (10 - 2 * Real.sqrt 5) / 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem dhKappa_eig_identities :
    2 * (Real.sin (2 * Real.pi / 5) + dhKappa * Real.sin (4 * Real.pi / 5)) = Real.sqrt 5 ∧
    2 * (Real.sin (4 * Real.pi / 5) - dhKappa * Real.sin (2 * Real.pi / 5)) = Real.sqrt 5 * dhKappa := by
  rw [sin_two_pi_div_five, sin_four_pi_div_five]
  unfold dhKappa; simp only [Nat.cast_ofNat]
  set s5 : ℝ := Real.sqrt 5
  set a : ℝ := Real.sqrt (10 + 2 * s5)
  set b : ℝ := Real.sqrt (10 - 2 * s5)
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ha_nn : 0 ≤ 10 + 2 * s5 := by positivity
  have hb_nn : 0 ≤ 10 - 2 * s5 := by linarith [sqrt5_bounds.2]
  have ha_sq : a ^ 2 = 10 + 2 * s5 := Real.sq_sqrt ha_nn
  have hb_sq : b ^ 2 = 10 - 2 * s5 := Real.sq_sqrt hb_nn
  have hab : a * b = 4 * s5 := by
    have hnn : 0 ≤ a * b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h4nn : 0 ≤ 4 * s5 := by positivity
    have hsq : (a * b) ^ 2 = (4 * s5) ^ 2 := by
      calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
        _ = (10 + 2 * s5) * (10 - 2 * s5) := by rw [ha_sq, hb_sq]
        _ = 100 - 4 * s5 ^ 2 := by ring
        _ = 100 - 4 * 5 := by rw [hs5_sq]
        _ = 16 * 5 := by norm_num
        _ = 16 * s5 ^ 2 := by rw [hs5_sq]
        _ = (4 * s5) ^ 2 := by ring
    nlinarith
  have hden : s5 - 1 ≠ 0 := by linarith [sqrt5_bounds.1]
  constructor
  · field_simp [hden]
    nlinarith [hs5_sq, ha_sq, hb_sq, hab]
  · field_simp [hden]
    nlinarith [hs5_sq, ha_sq, hb_sq, hab]

private theorem dhCoeffZ_fourier_sum (n : ℤ) :
    (1 : ℂ) * Complex.exp (-2 * Real.pi * I * (1 : ℂ) * (n : ℂ) / 5) +
    (dhKappa : ℂ) * Complex.exp (-2 * Real.pi * I * (2 : ℂ) * (n : ℂ) / 5) +
    (-(dhKappa : ℂ)) * Complex.exp (-2 * Real.pi * I * (3 : ℂ) * (n : ℂ) / 5) +
    (-1 : ℂ) * Complex.exp (-2 * Real.pi * I * (4 : ℂ) * (n : ℂ) / 5) =
    -I * (Real.sqrt 5 : ℂ) * (dhCoeffZ n : ℂ) := by
  have hpair : ∀ (x : ℝ),
      Complex.exp (-((x : ℂ) * I)) - Complex.exp ((x : ℂ) * I) = -2 * I * (Real.sin x : ℂ) := by
    intro x
    rw [Complex.ofReal_sin, Complex.sin]
    ring_nf; rw [Complex.I_sq]; ring
  have hperiod : ∀ (r : ℤ),
      Complex.exp (-2 * Real.pi * I * ((5 - r : ℤ) : ℂ) * (n : ℂ) / 5) =
      Complex.exp (2 * Real.pi * I * (r : ℂ) * (n : ℂ) / 5) := by
    intro r
    have hdiff : -2 * Real.pi * I * ((5 - r : ℤ) : ℂ) * (n : ℂ) / 5 =
        2 * Real.pi * I * (r : ℂ) * (n : ℂ) / 5 + ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h4 := hperiod 1
  have h3 := hperiod 2
  have h4' : Complex.exp (-2 * Real.pi * I * (4 : ℂ) * (n : ℂ) / 5) =
      Complex.exp (2 * Real.pi * I * (1 : ℂ) * (n : ℂ) / 5) := by
    simpa [show ((5 - 1 : ℤ) : ℂ) = (4 : ℂ) by norm_num] using h4
  have h3' : Complex.exp (-2 * Real.pi * I * (3 : ℂ) * (n : ℂ) / 5) =
      Complex.exp (2 * Real.pi * I * (2 : ℂ) * (n : ℂ) / 5) := by
    simpa [show ((5 - 2 : ℤ) : ℂ) = (3 : ℂ) by norm_num] using h3
  rw [h4', h3']
  have he1 : Complex.exp (-2 * Real.pi * I * (1 : ℂ) * (n : ℂ) / 5) -
      Complex.exp (2 * Real.pi * I * (1 : ℂ) * (n : ℂ) / 5) =
      -2 * I * (Real.sin (2 * Real.pi * (n : ℝ) / 5) : ℂ) := by
    have h0 := hpair (2 * Real.pi * (n : ℝ) / 5)
    have ha : -(((2 * Real.pi * (n : ℝ) / 5 : ℝ) : ℂ) * I) =
        -2 * Real.pi * I * (1 : ℂ) * (n : ℂ) / 5 := by push_cast; ring
    have hb : (((2 * Real.pi * (n : ℝ) / 5 : ℝ) : ℂ) * I) =
        2 * Real.pi * I * (1 : ℂ) * (n : ℂ) / 5 := by push_cast; ring
    rwa [ha, hb] at h0
  have he2 : Complex.exp (-2 * Real.pi * I * (2 : ℂ) * (n : ℂ) / 5) -
      Complex.exp (2 * Real.pi * I * (2 : ℂ) * (n : ℂ) / 5) =
      -2 * I * (Real.sin (4 * Real.pi * (n : ℝ) / 5) : ℂ) := by
    have h0 := hpair (4 * Real.pi * (n : ℝ) / 5)
    have ha : -(((4 * Real.pi * (n : ℝ) / 5 : ℝ) : ℂ) * I) =
        -2 * Real.pi * I * (2 : ℂ) * (n : ℂ) / 5 := by push_cast; ring
    have hb : (((4 * Real.pi * (n : ℝ) / 5 : ℝ) : ℂ) * I) =
        2 * Real.pi * I * (2 : ℂ) * (n : ℂ) / 5 := by push_cast; ring
    rwa [ha, hb] at h0
  have hsum :
      (1 : ℂ) * Complex.exp (-2 * Real.pi * I * (1 : ℂ) * (n : ℂ) / 5) +
      (dhKappa : ℂ) * Complex.exp (-2 * Real.pi * I * (2 : ℂ) * (n : ℂ) / 5) +
      (-(dhKappa : ℂ)) * Complex.exp (2 * Real.pi * I * (2 : ℂ) * (n : ℂ) / 5) +
      (-1 : ℂ) * Complex.exp (2 * Real.pi * I * (1 : ℂ) * (n : ℂ) / 5) =
      -I * ((2 * (Real.sin (2 * Real.pi * (n : ℝ) / 5) +
        dhKappa * Real.sin (4 * Real.pi * (n : ℝ) / 5)) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
    linear_combination he1 + (dhKappa : ℂ) * he2
  rw [hsum]
  suffices hreal : 2 * (Real.sin (2 * Real.pi * (n : ℝ) / 5) +
      dhKappa * Real.sin (4 * Real.pi * (n : ℝ) / 5)) = Real.sqrt 5 * dhCoeffZ n by
    rw [hreal]; push_cast; ring
  have hdiv : n = 5 * (n / 5) + n % 5 := (Int.mul_ediv_add_emod n 5).symm
  set q : ℤ := n / 5
  set r : ℤ := n % 5
  have hsin1 : Real.sin (2 * Real.pi * (n : ℝ) / 5) = Real.sin (2 * Real.pi * (r : ℝ) / 5) := by
    have hnR : (n : ℝ) = 5 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    rw [hnR, show 2 * Real.pi * (5 * (q : ℝ) + (r : ℝ)) / 5 =
      2 * Real.pi * (r : ℝ) / 5 + (q : ℤ) * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  have hsin2 : Real.sin (4 * Real.pi * (n : ℝ) / 5) = Real.sin (4 * Real.pi * (r : ℝ) / 5) := by
    have hnR : (n : ℝ) = 5 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    rw [hnR, show 4 * Real.pi * (5 * (q : ℝ) + (r : ℝ)) / 5 =
      4 * Real.pi * (r : ℝ) / 5 + ((2 * q : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hsin1, hsin2]
  have heig := dhKappa_eig_identities
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
    have h1 := Int.emod_nonneg n (by omega : (5 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < 5)
    dsimp [r]; omega
  unfold dhCoeffZ
  have hmod_r : n % 5 = r := rfl
  rw [hmod_r]
  rcases hr_cases with hr | hr | hr | hr | hr
  · rw [hr]; simp
  · rw [hr]; simpa [mul_one] using heig.1
  · rw [hr]
    have h8 : 4 * Real.pi * (2 : ℝ) / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
    have h4 : 2 * Real.pi * (2 : ℝ) / 5 = 4 * Real.pi / 5 := by ring
    rw [show ((2 : ℤ) : ℝ) = (2 : ℝ) by norm_num, h4, h8, Real.sin_add_int_mul_two_pi, Real.sin_neg]
    simpa [mul_neg, sub_eq_add_neg] using heig.2
  · rw [hr]
    have h6 : 2 * Real.pi * (3 : ℝ) / 5 = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
    have h12 : 4 * Real.pi * (3 : ℝ) / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [show ((3 : ℤ) : ℝ) = (3 : ℝ) by norm_num, h6, h12,
      Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_neg]
    change 2 * (-Real.sin (4 * Real.pi / 5) + dhKappa * Real.sin (2 * Real.pi / 5)) = Real.sqrt 5 * (-dhKappa)
    linarith [heig.2]
  · rw [hr]
    have h8 : 2 * Real.pi * (4 : ℝ) / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
    have h16 : 4 * Real.pi * (4 : ℝ) / 5 = -(4 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [show ((4 : ℤ) : ℝ) = (4 : ℝ) by norm_num, h8, h16,
      Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_neg]
    change 2 * (-Real.sin (2 * Real.pi / 5) + dhKappa * -Real.sin (4 * Real.pi / 5)) = Real.sqrt 5 * (-1)
    linarith [heig.1]


private theorem summable_poly_exp_nat (c : ℝ) (hc : 0 < c) (p : ℕ) :
    Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * ((m + 1 : ℕ) : ℝ))) := by
  have h1 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ p * Real.exp (-(c / 2) * ((m + 1 : ℕ) : ℝ))) *
      Real.exp (-(c / 2) * ((m + 1 : ℕ) : ℝ))) := by
    have hbd : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ p * Real.exp (-(c / 2) * ((m + 1 : ℕ) : ℝ)) ≤
        (Nat.factorial p : ℝ) / (c / 2) ^ p := by
      intro m
      have hx : 0 ≤ (c / 2) * ((m + 1 : ℕ) : ℝ) := by positivity
      have hterm := Real.pow_div_factorial_le_exp ((c / 2) * ((m + 1 : ℕ) : ℝ)) hx p
      have hpos_e : 0 < Real.exp ((c / 2) * ((m + 1 : ℕ) : ℝ)) := Real.exp_pos _
      have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      have hc2_pos : (0 : ℝ) < (c / 2) ^ p := pow_pos (div_pos hc two_pos) p
      rw [show -(c / 2) * ((m + 1 : ℕ) : ℝ) = -((c / 2) * ((m + 1 : ℕ) : ℝ)) by ring, Real.exp_neg]
      rw [mul_inv_le_iff₀ hpos_e, div_mul_eq_mul_div, le_div_iff₀ hc2_pos]
      rw [mul_pow, div_le_iff₀ hfac_pos] at hterm
      nlinarith
    have hgeom : Summable (fun m : ℕ =>
        ((Nat.factorial p : ℝ) / (c / 2) ^ p) * (Real.exp (-(c / 2))) ^ (m + 1)) := by
      have h0 : Summable (fun m : ℕ => (Real.exp (-(c / 2))) ^ m) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      have h1' := h0.mul_left (Real.exp (-(c / 2)))
      have h2' : (fun m : ℕ => Real.exp (-(c / 2)) * (Real.exp (-(c / 2))) ^ m) =
          (fun m : ℕ => (Real.exp (-(c / 2))) ^ (m + 1)) := by ext m; rw [pow_succ']
      rw [h2'] at h1'
      exact h1'.mul_left _
    refine hgeom.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    have hexp : Real.exp (-(c / 2) * ((m + 1 : ℕ) : ℝ)) = (Real.exp (-(c / 2))) ^ (m + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc (((m + 1 : ℕ) : ℝ) ^ p * Real.exp (-(c / 2) * ((m + 1 : ℕ) : ℝ))) *
          Real.exp (-(c / 2) * ((m + 1 : ℕ) : ℝ))
        ≤ ((Nat.factorial p : ℝ) / (c / 2) ^ p) * Real.exp (-(c / 2) * ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hbd m) (Real.exp_pos _).le
      _ = ((Nat.factorial p : ℝ) / (c / 2) ^ p) * (Real.exp (-(c / 2))) ^ (m + 1) := by rw [hexp]
  refine h1.congr (fun m => ?_)
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem summable_poly_exp_int {c : ℝ} (hc : 0 < c) (M : ℝ) (hM : 0 ≤ M) :
    Summable (fun n : ℤ => (|(n : ℝ)| + M) * Real.exp (-c * (n : ℝ) ^ 2 + M * |(n : ℝ)|)) := by
  have hhalf : 0 < c / 2 := div_pos hc two_pos
  set C : ℝ := Real.exp (M ^ 2 / (2 * c))
  have hnat : Summable (fun n : ℕ => ((n : ℝ) + M) * Real.exp (-c * (n : ℝ) ^ 2 + M * (n : ℝ))) := by
    have hdom : Summable (fun n : ℕ => (C * (1 + M)) * (((n + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ)))) :=
      (summable_poly_exp_nat (c / 2) hhalf 1).mul_left _
    have hdom' : Summable (fun n : ℕ => (C * (1 + M) * Real.exp (c / 2)) *
        (((n + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ)))) :=
      (summable_poly_exp_nat (c / 2) hhalf 1).mul_left _
    refine hdom'.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    have hquad : -c * (n : ℝ) ^ 2 + M * (n : ℝ) ≤ -(c / 2) * (n : ℝ) ^ 2 + M ^ 2 / (2 * c) := by
      have hsq : 0 ≤ (Real.sqrt (c / 2) * (n : ℝ) - M / (2 * Real.sqrt (c / 2))) ^ 2 := sq_nonneg _
      have hsqrt_sq : Real.sqrt (c / 2) ^ 2 = c / 2 := Real.sq_sqrt hhalf.le
      have hne : Real.sqrt (c / 2) ≠ 0 := (Real.sqrt_pos.mpr hhalf).ne'
      have hexp : (Real.sqrt (c / 2) * (n : ℝ) - M / (2 * Real.sqrt (c / 2))) ^ 2 =
          (c / 2) * (n : ℝ) ^ 2 - M * (n : ℝ) + M ^ 2 / (2 * c) := by
        field_simp [hne]; rw [hsqrt_sq]; ring
      linarith
    have hlin : (n : ℝ) + M ≤ (1 + M) * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hexp_le : Real.exp (-c * (n : ℝ) ^ 2 + M * (n : ℝ)) ≤
        C * Real.exp (c / 2) * Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ)) := by
      dsimp [C]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast; nlinarith
    calc ((n : ℝ) + M) * Real.exp (-c * (n : ℝ) ^ 2 + M * (n : ℝ))
        ≤ ((1 + M) * ((n + 1 : ℕ) : ℝ)) * (C * Real.exp (c / 2) * Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul hlin hexp_le (Real.exp_pos _).le (by positivity)
      _ = (C * (1 + M) * Real.exp (c / 2)) * (((n + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ))) := by
          ring
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · exact hnat.congr (fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])
  · exact hnat.congr (fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])

private theorem tsum_mul_exp_neg_quadratic {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    (∑' n : ℤ, (n : ℂ) * Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))) =
    (-I / (a ^ (1 / 2 : ℂ) * a)) *
      ∑' n : ℤ, ((n : ℂ) + I * b) * Complex.exp (-Real.pi / a * ((n : ℂ) + I * b) ^ 2) := by
  have ha_ne : a ≠ 0 := by intro h; rw [h, Complex.zero_re] at ha; linarith
  have hinv_re : 0 < (1 / a).re := by
    rw [one_div, Complex.inv_re]
    exact div_pos ha (Complex.normSq_pos.mpr ha_ne)
  set R : ℝ := ‖b‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg b]
  have hb_mem : b ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR_pos
  let fL : ℤ → ℂ → ℂ := fun n z => Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * z * (n : ℂ))
  let fL' : ℤ → ℂ → ℂ := fun n z => (2 * Real.pi * (n : ℂ)) * fL n z
  have hfL_deriv : ∀ n z, HasDerivAt (fL n) (fL' n z) z := by
    intro n z
    have h1 : HasDerivAt (fun w : ℂ => -Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * w * (n : ℂ))
        (2 * Real.pi * (n : ℂ)) z := by
      have hmul : HasDerivAt (fun w : ℂ => 2 * Real.pi * w * (n : ℂ)) (2 * Real.pi * 1 * (n : ℂ)) z :=
        ((hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ))).mul_const (n : ℂ)
      simpa using hmul.const_add (-Real.pi * a * (n : ℂ) ^ 2)
    simpa [fL, fL', mul_comm] using h1.cexp
  have hL_bound : ∀ n : ℤ, ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖fL' n z‖ ≤ (2 * Real.pi) * ((|(n : ℝ)| + 2 * Real.pi * R) *
        Real.exp (-(Real.pi * a.re) * (n : ℝ) ^ 2 + (2 * Real.pi * R) * |(n : ℝ)|)) := by
    intro n z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    dsimp [fL', fL]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, Complex.norm_exp]
    have hre : (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * z * (n : ℂ)).re ≤
        -(Real.pi * a.re) * (n : ℝ) ^ 2 + (2 * Real.pi * R) * |(n : ℝ)| := by
      have h1 : (-Real.pi * a * (n : ℂ) ^ 2).re = -(Real.pi * a.re) * (n : ℝ) ^ 2 := by
        have : -Real.pi * a * (n : ℂ) ^ 2 = ((-(Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ) * a := by
          push_cast; ring
        rw [this, Complex.re_ofReal_mul]; ring
      have h2 : (2 * Real.pi * z * (n : ℂ)).re ≤ (2 * Real.pi * R) * |(n : ℝ)| := by
        calc (2 * Real.pi * z * (n : ℂ)).re
            ≤ ‖2 * Real.pi * z * (n : ℂ)‖ := Complex.re_le_norm _
          _ = 2 * Real.pi * ‖z‖ * |(n : ℝ)| := by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                  Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
          _ ≤ 2 * Real.pi * R * |(n : ℝ)| := by gcongr
      rw [Complex.add_re, h1]; linarith
    have hn_le : |(n : ℝ)| ≤ |(n : ℝ)| + 2 * Real.pi * R := by linarith [mul_pos (mul_pos two_pos Real.pi_pos) hR_pos]
    calc 2 * Real.pi * |(n : ℝ)| * Real.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * z * (n : ℂ)).re
        ≤ 2 * Real.pi * (|(n : ℝ)| + 2 * Real.pi * R) *
          Real.exp (-(Real.pi * a.re) * (n : ℝ) ^ 2 + (2 * Real.pi * R) * |(n : ℝ)|) := by
          gcongr
      _ = 2 * Real.pi * ((|(n : ℝ)| + 2 * Real.pi * R) *
          Real.exp (-(Real.pi * a.re) * (n : ℝ) ^ 2 + (2 * Real.pi * R) * |(n : ℝ)|)) := by ring
  have hL_u : Summable (fun n : ℤ => (2 * Real.pi) * ((|(n : ℝ)| + 2 * Real.pi * R) *
      Real.exp (-(Real.pi * a.re) * (n : ℝ) ^ 2 + (2 * Real.pi * R) * |(n : ℝ)|))) :=
    (summable_poly_exp_int (mul_pos Real.pi_pos ha) (2 * Real.pi * R) (by positivity)).mul_left _
  have hL_sum0 : Summable (fun n : ℤ => fL n 0) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => (|(n : ℝ)| + 1) *
      Real.exp (-(Real.pi * a.re) * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|))
      (summable_poly_exp_int (mul_pos Real.pi_pos ha) 1 (by norm_num)) (fun n => ?_)
    dsimp [fL]
    rw [mul_zero, zero_mul, add_zero, Complex.norm_exp]
    have hre : (-Real.pi * a * (n : ℂ) ^ 2).re = -(Real.pi * a.re) * (n : ℝ) ^ 2 := by
      have : -Real.pi * a * (n : ℂ) ^ 2 = ((-(Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ) * a := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]; ring
    rw [hre]
    calc Real.exp (-(Real.pi * a.re) * (n : ℝ) ^ 2)
        = 1 * Real.exp (-(Real.pi * a.re) * (n : ℝ) ^ 2) := (one_mul _).symm
      _ ≤ (|(n : ℝ)| + 1) * Real.exp (-(Real.pi * a.re) * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|) := by
          gcongr
          · linarith [abs_nonneg (n : ℝ)]
          · linarith [abs_nonneg (n : ℝ)]
  have hDerivL : HasDerivAt (fun z : ℂ => ∑' n : ℤ, fL n z) (∑' n : ℤ, fL' n b) b :=
    hasDerivAt_tsum_of_isPreconnected hL_u Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected (fun n z _ => hfL_deriv n z) hL_bound h0_mem hL_sum0 hb_mem
  let fR : ℤ → ℂ → ℂ := fun n z => Complex.exp (-Real.pi / a * ((n : ℂ) + I * z) ^ 2)
  let fR' : ℤ → ℂ → ℂ := fun n z => (-2 * Real.pi * I / a * ((n : ℂ) + I * z)) * fR n z
  have hfR_deriv : ∀ n z, HasDerivAt (fR n) (fR' n z) z := by
    intro n z
    have hlin : HasDerivAt (fun w : ℂ => (n : ℂ) + I * w) I z := by
      simpa using ((hasDerivAt_id z).const_mul I).const_add (n : ℂ)
    have hsq : HasDerivAt (fun w : ℂ => ((n : ℂ) + I * w) ^ 2) (2 * ((n : ℂ) + I * z) * I) z := by
      have hm := hlin.mul hlin
      convert hm using 1
      · ext w; dsimp only [Pi.mul_apply]; ring
      · ring
    have harg : HasDerivAt (fun w : ℂ => -Real.pi / a * ((n : ℂ) + I * w) ^ 2)
        (-Real.pi / a * (2 * ((n : ℂ) + I * z) * I)) z := hsq.const_mul (-Real.pi / a)
    have hexp := harg.cexp
    convert hexp using 1
    dsimp [fR', fR]; ring
  set cinv : ℝ := Real.pi * (1 / a).re
  have hcinv : 0 < cinv := mul_pos Real.pi_pos hinv_re
  set M_R : ℝ := max R (2 * Real.pi / ‖a‖ * R)
  have hMR_nn : 0 ≤ M_R := le_trans hR_pos.le (le_max_left _ _)
  set C_R : ℝ := (2 * Real.pi / ‖a‖) * Real.exp (Real.pi / ‖a‖ * R ^ 2)
  have hR_bound : ∀ n : ℤ, ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖fR' n z‖ ≤ C_R * ((|(n : ℝ)| + M_R) * Real.exp (-cinv * (n : ℝ) ^ 2 + M_R * |(n : ℝ)|)) := by
    intro n z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    dsimp [fR', fR]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp]
    have hnz : ‖(n : ℂ) + I * z‖ ≤ |(n : ℝ)| + M_R := by
      calc ‖(n : ℂ) + I * z‖ ≤ ‖(n : ℂ)‖ + ‖I * z‖ := norm_add_le _ _
        _ = |(n : ℝ)| + ‖z‖ := by rw [Complex.norm_intCast, norm_mul, Complex.norm_I, one_mul]
        _ ≤ |(n : ℝ)| + R := by linarith
        _ ≤ |(n : ℝ)| + M_R := by linarith [le_max_left R (2 * Real.pi / ‖a‖ * R)]
    have hre : (-Real.pi / a * ((n : ℂ) + I * z) ^ 2).re ≤
        -cinv * (n : ℝ) ^ 2 + M_R * |(n : ℝ)| + Real.pi / ‖a‖ * R ^ 2 := by
      have hsplit : -Real.pi / a * ((n : ℂ) + I * z) ^ 2 =
          ((-(Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ) * (1 / a) +
          (-Real.pi / a * (2 * (n : ℂ) * (I * z) + (I * z) ^ 2)) := by
        push_cast; ring
      rw [hsplit, Complex.add_re, Complex.re_ofReal_mul]
      have h1 : -(Real.pi * (n : ℝ) ^ 2) * (1 / a).re = -cinv * (n : ℝ) ^ 2 := by dsimp [cinv]; ring
      have h2 : (-Real.pi / a * (2 * (n : ℂ) * (I * z) + (I * z) ^ 2)).re ≤
          M_R * |(n : ℝ)| + Real.pi / ‖a‖ * R ^ 2 := by
        calc (-Real.pi / a * (2 * (n : ℂ) * (I * z) + (I * z) ^ 2)).re
            ≤ ‖-Real.pi / a * (2 * (n : ℂ) * (I * z) + (I * z) ^ 2)‖ := Complex.re_le_norm _
          _ = (Real.pi / ‖a‖) * ‖2 * (n : ℂ) * (I * z) + (I * z) ^ 2‖ := by
              rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          _ ≤ (Real.pi / ‖a‖) * (2 * |(n : ℝ)| * R + R ^ 2) := by
              gcongr
              calc ‖2 * (n : ℂ) * (I * z) + (I * z) ^ 2‖
                  ≤ ‖2 * (n : ℂ) * (I * z)‖ + ‖(I * z) ^ 2‖ := norm_add_le _ _
                _ = 2 * |(n : ℝ)| * ‖z‖ + ‖z‖ ^ 2 := by
                    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_intCast,
                        Complex.norm_I, one_mul, norm_pow, norm_mul, Complex.norm_I, one_mul]
                _ ≤ 2 * |(n : ℝ)| * R + R ^ 2 := by gcongr
          _ = (2 * Real.pi / ‖a‖ * R) * |(n : ℝ)| + Real.pi / ‖a‖ * R ^ 2 := by ring
          _ ≤ M_R * |(n : ℝ)| + Real.pi / ‖a‖ * R ^ 2 := by
              gcongr; exact le_max_right _ _
      linarith
    have hexp_le : Real.exp (-Real.pi / a * ((n : ℂ) + I * z) ^ 2).re ≤
        Real.exp (Real.pi / ‖a‖ * R ^ 2) * Real.exp (-cinv * (n : ℝ) ^ 2 + M_R * |(n : ℝ)|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc (2 * Real.pi / ‖a‖) * ‖(n : ℂ) + I * z‖ * Real.exp (-Real.pi / a * ((n : ℂ) + I * z) ^ 2).re
        ≤ (2 * Real.pi / ‖a‖) * (|(n : ℝ)| + M_R) *
          (Real.exp (Real.pi / ‖a‖ * R ^ 2) * Real.exp (-cinv * (n : ℝ) ^ 2 + M_R * |(n : ℝ)|)) := by
          gcongr
      _ = C_R * ((|(n : ℝ)| + M_R) * Real.exp (-cinv * (n : ℝ) ^ 2 + M_R * |(n : ℝ)|)) := by
          dsimp [C_R]; ring
  have hR_u : Summable (fun n : ℤ => C_R * ((|(n : ℝ)| + M_R) *
      Real.exp (-cinv * (n : ℝ) ^ 2 + M_R * |(n : ℝ)|))) :=
    (summable_poly_exp_int hcinv M_R hMR_nn).mul_left _
  have hR_sum0 : Summable (fun n : ℤ => fR n 0) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => (|(n : ℝ)| + 1) *
      Real.exp (-cinv * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|))
      (summable_poly_exp_int hcinv 1 (by norm_num)) (fun n => ?_)
    dsimp [fR]
    rw [mul_zero, add_zero, Complex.norm_exp]
    have hre : (-Real.pi / a * (n : ℂ) ^ 2).re = -cinv * (n : ℝ) ^ 2 := by
      have : -Real.pi / a * (n : ℂ) ^ 2 = ((-(Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ) * (1 / a) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul]; dsimp [cinv]; ring
    rw [hre]
    calc Real.exp (-cinv * (n : ℝ) ^ 2) = 1 * Real.exp (-cinv * (n : ℝ) ^ 2) := (one_mul _).symm
      _ ≤ (|(n : ℝ)| + 1) * Real.exp (-cinv * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|) := by
          gcongr <;> linarith [abs_nonneg (n : ℝ)]
  have hDerivR0 : HasDerivAt (fun z : ℂ => ∑' n : ℤ, fR n z) (∑' n : ℤ, fR' n b) b :=
    hasDerivAt_tsum_of_isPreconnected hR_u Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected (fun n z _ => hfR_deriv n z) hR_bound h0_mem hR_sum0 hb_mem
  have hDerivR : HasDerivAt (fun z : ℂ => 1 / a ^ (1 / 2 : ℂ) * ∑' n : ℤ, fR n z)
      (1 / a ^ (1 / 2 : ℂ) * ∑' n : ℤ, fR' n b) b := hDerivR0.const_mul _
  have hfun_eq : (fun z : ℂ => ∑' n : ℤ, fL n z) = (fun z : ℂ => 1 / a ^ (1 / 2 : ℂ) * ∑' n : ℤ, fR n z) := by
    ext z; exact Complex.tsum_exp_neg_quadratic ha z
  rw [hfun_eq] at hDerivL
  have heq := hDerivL.unique hDerivR
  have hL_fac : (∑' n : ℤ, fL' n b) = (2 * (Real.pi : ℂ)) *
      ∑' n : ℤ, (n : ℂ) * Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ)) := by
    rw [← tsum_mul_left]; congr 1; ext n; dsimp [fL', fL]; ring
  have hR_fac : (∑' n : ℤ, fR' n b) = (-2 * (Real.pi : ℂ) * I / a) *
      ∑' n : ℤ, ((n : ℂ) + I * b) * Complex.exp (-Real.pi / a * ((n : ℂ) + I * b) ^ 2) := by
    rw [← tsum_mul_left]; congr 1; ext n; dsimp [fR', fR]; ring
  rw [hL_fac, hR_fac] at heq
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  apply mul_left_cancel₀ h2pi_ne
  rw [heq]
  have ha12_ne : a ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero ha_ne]; exact Complex.exp_ne_zero _
  field_simp [ha_ne, ha12_ne, h2pi_ne]


public noncomputable def dhPhiC (w : ℂ) : ℂ :=
  4 * Complex.exp (3 * w) * ∑' m : ℕ,
    let n : ℕ := m + 1
    (n : ℂ) * (dhCoeff n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w))

public theorem dhPhiC_ofReal (u : ℝ) : dhPhiC (u : ℂ) = (dhPhi u : ℂ) := by
  unfold dhPhiC dhPhi
  simp only [Nat.cast_ofNat]
  push_cast
  rfl

private def boxStrip (R a : ℝ) : Set ℂ :=
  {w : ℂ | |w.re| < R ∧ |w.im| < a}

private theorem isOpen_boxStrip (R a : ℝ) : IsOpen (boxStrip R a) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

private theorem boxStrip_exp4_bounds {R a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 8)
    {w : ℂ} (hw : w ∈ boxStrip R a) :
    Real.exp (-4 * R) * Real.cos (4 * a) ≤ (Complex.exp (4 * w)).re ∧
    ‖Complex.exp (3 * w)‖ ≤ Real.exp (3 * R) := by
  have hwre : -R < w.re ∧ w.re < R := abs_lt.mp hw.1
  have hwim : -a < w.im ∧ w.im < a := abs_lt.mp hw.2
  constructor
  · rw [Complex.exp_re]
    have hre4 : (4 * w).re = 4 * w.re := by simp
    have him4 : (4 * w).im = 4 * w.im := by simp
    rw [hre4, him4]
    have hcos_pos : 0 < Real.cos (4 * a) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos_le : Real.cos (4 * a) ≤ Real.cos (4 * w.im) := by
      rw [← Real.cos_abs (4 * w.im)]
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨abs_nonneg _, by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hw.2]⟩
      · exact ⟨by linarith, by linarith⟩
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hw.2]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hcos_le hcos_pos.le (Real.exp_pos _).le
  · rw [Complex.norm_exp]
    have hre3 : (3 * w).re = 3 * w.re := by simp
    rw [hre3]; exact Real.exp_le_exp.mpr (by linarith)

public theorem dhPhiC_differentiableOn :
    DifferentiableOn ℂ dhPhiC {w : ℂ | |w.im| < Real.pi / 8} := by
  intro w0 hw0
  change |w0.im| < Real.pi / 8 at hw0
  set R : ℝ := |w0.re| + 1
  set a : ℝ := (|w0.im| + Real.pi / 8) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [abs_nonneg w0.im, Real.pi_pos]
  have ha : a < Real.pi / 8 := by dsimp [a]; linarith [hw0]
  have hw0_mem : w0 ∈ boxStrip R a := ⟨by dsimp [R]; linarith, by dsimp [a]; linarith [hw0]⟩
  set c : ℝ := (Real.pi / 5) * (Real.exp (-4 * R) * Real.cos (4 * a))
  have hc : 0 < c := mul_pos (div_pos Real.pi_pos (by norm_num))
    (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩))
  have hsum_u : Summable (fun m : ℕ =>
      (4 * Real.exp (3 * R)) * (((m + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-c * ((m + 1 : ℕ) : ℝ)))) :=
    (summable_poly_exp_nat c hc 1).mul_left _
  have hdiff_box : DifferentiableOn ℂ
      (fun w : ℂ => ∑' m : ℕ,
        let n : ℕ := m + 1
        4 * Complex.exp (3 * w) * ((n : ℂ) * (dhCoeff n : ℂ) *
          Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w))))
      (boxStrip R a) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum_u
      (fun m => by fun_prop) (isOpen_boxStrip R a) (fun m w hw => ?_)
    have hb := boxStrip_exp4_bounds ha0 ha hw
    set n : ℕ := m + 1
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hexp_re : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w)).re ≤ -c * (n : ℝ) := by
      have hrew : -((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w) =
          ((-(Real.pi * (n : ℝ) ^ 2 / 5) : ℝ) : ℂ) * Complex.exp (4 * w) := by push_cast; ring
      rw [hrew, Complex.re_ofReal_mul]
      have h1 : c * (n : ℝ) ≤ (Real.pi * (n : ℝ) ^ 2 / 5) * (Complex.exp (4 * w)).re := by
        calc c * (n : ℝ) = (Real.pi * (n : ℝ) / 5) * (Real.exp (-4 * R) * Real.cos (4 * a)) := by
              dsimp [c]; ring
          _ ≤ (Real.pi * (n : ℝ) ^ 2 / 5) * (Complex.exp (4 * w)).re := by
              have hcos_pos : 0 < Real.cos (4 * a) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
              apply mul_le_mul _ hb.1 (mul_nonneg (Real.exp_pos _).le hcos_pos.le) (by positivity)
              gcongr
      linarith
    dsimp only
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs]
    have hcoeff : |dhCoeff n| ≤ 1 := abs_dhCoeff_le_one n
    have hexp_norm : ‖Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w))‖ ≤
        Real.exp (-c * (n : ℝ)) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hexp_re
    calc 4 * ‖Complex.exp (3 * w)‖ * ((n : ℝ) * |dhCoeff n| *
            ‖Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w))‖)
        ≤ 4 * Real.exp (3 * R) * ((n : ℝ) * 1 * Real.exp (-c * (n : ℝ))) := by
          gcongr
          exact hb.2
      _ = (4 * Real.exp (3 * R)) * ((n : ℝ) ^ 1 * Real.exp (-c * (n : ℝ))) := by ring
  have heq : (fun w : ℂ => ∑' m : ℕ,
      let n : ℕ := m + 1
      4 * Complex.exp (3 * w) * ((n : ℂ) * (dhCoeff n : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 / 5) * Complex.exp (4 * w)))) = dhPhiC := by
    ext w; unfold dhPhiC; rw [tsum_mul_left]
  rw [heq] at hdiff_box
  exact (hdiff_box.differentiableAt ((isOpen_boxStrip R a).mem_nhds hw0_mem)).differentiableWithinAt

private theorem exp4_re_pos {w : ℂ} (hw : |w.im| < Real.pi / 8) :
    0 < (Complex.exp (4 * w)).re := by
  rw [Complex.exp_re]
  have hre : (4 * w).re = 4 * w.re := by simp
  have him : (4 * w).im = 4 * w.im := by simp
  rw [hre, him]
  have hab := abs_lt.mp hw
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private theorem cpow_inv_five_exp4 {w : ℂ} (hw : |w.im| < Real.pi / 8) :
    (1 / (5 * Complex.exp (4 * w))) ^ (1 / 2 : ℂ) = 1 / ((Real.sqrt 5 : ℂ) * Complex.exp (2 * w)) := by
  have harg : (1 / (5 * Complex.exp (4 * w))) =
      Complex.exp ((-(Real.log 5) : ℝ) - 4 * w) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp,
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    push_cast; field_simp [Complex.exp_ne_zero (4 * w)]
  rw [harg, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
  have him : (((-(Real.log 5) : ℝ) : ℂ) - 4 * w).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hab := abs_lt.mp hw
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero, zero_sub]
    constructor <;> linarith
  rw [Complex.log_exp him.1 him.2]
  have hmul : (((-(Real.log 5) : ℝ) : ℂ) - 4 * w) * (1 / 2 : ℂ) =
      ((-(Real.log 5 / 2) : ℝ) : ℂ) + (-(2 * w)) := by push_cast; ring
  rw [hmul, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_neg]
  have hs5 : Real.exp (Real.log 5 / 2) = Real.sqrt 5 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]; congr 1; ring
  rw [hs5]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne',
    Complex.exp_ne_zero (2 * w)]

public theorem dhPhiC_even {w : ℂ} (hw : |w.im| < Real.pi / 8) :
    dhPhiC (-w) = dhPhiC w := by
  set t : ℂ := Complex.exp (4 * w)
  have ht_re : 0 < t.re := exp4_re_pos hw
  have ht_ne : t ≠ 0 := Complex.exp_ne_zero _
  set a : ℂ := 1 / (5 * t)
  have ha_re : 0 < a.re := by
    dsimp [a]
    rw [one_div, Complex.inv_re]
    have h5t : (5 * t).re = 5 * t.re := by simp
    rw [h5t]
    exact div_pos (mul_pos (by norm_num) ht_re) (Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) ht_ne))
  have ha_inv : 1 / a = 5 * t := by dsimp [a]; field_simp [ht_ne]
  have ha_half : a ^ (1 / 2 : ℂ) = 1 / ((Real.sqrt 5 : ℂ) * Complex.exp (2 * w)) :=
    cpow_inv_five_exp4 hw
  have hpref : -I / (a ^ (1 / 2 : ℂ) * a) = -I * (5 * (Real.sqrt 5 : ℂ) * Complex.exp (6 * w)) := by
    rw [ha_half]; dsimp [a, t]
    have hexp6 : Complex.exp (2 * w) * Complex.exp (4 * w) = Complex.exp (6 * w) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hs5_ne : (Real.sqrt 5 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
    field_simp [hs5_ne, Complex.exp_ne_zero (2 * w), Complex.exp_ne_zero (4 * w)]
    rw [show w * 4 = 4 * w by ring, show w * 6 = 6 * w by ring, ← hexp6]
  have hpoiss_r : ∀ r : ℤ,
      (∑' n : ℤ, (n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w)) *
        Complex.exp (-2 * Real.pi * I * (r : ℂ) * (n : ℂ) / 5)) =
      (-I * (Real.sqrt 5 : ℂ) * Complex.exp (6 * w)) *
        ∑' m : ℤ, ((5 * m + r : ℤ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * ((5 * m + r : ℤ) : ℂ) ^ 2 / 5 * t) := by
    intro r
    have h0 := tsum_mul_exp_neg_quadratic ha_re (-I * ((r : ℂ) / 5))
    rw [hpref] at h0
    have hL_eq : (fun n : ℤ => (n : ℂ) * Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 +
        2 * Real.pi * (-I * ((r : ℂ) / 5)) * (n : ℂ))) =
        (fun n : ℤ => (n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w)) *
          Complex.exp (-2 * Real.pi * I * (r : ℂ) * (n : ℂ) / 5)) := by
      ext n
      rw [mul_assoc ((n : ℂ)), ← Complex.exp_add]
      congr 2
      have hinv_t : Complex.exp (-4 * w) = 1 / t := by
        dsimp [t]; rw [show -4 * w = -(4 * w) by ring, Complex.exp_neg, one_div]
      rw [hinv_t]; dsimp [a]; field_simp [ht_ne]
    have hR_eq : (fun m : ℤ => ((m : ℂ) + I * (-I * ((r : ℂ) / 5))) *
        Complex.exp (-Real.pi / a * ((m : ℂ) + I * (-I * ((r : ℂ) / 5))) ^ 2)) =
        (fun m : ℤ => (1 / 5 : ℂ) * (((5 * m + r : ℤ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * ((5 * m + r : ℤ) : ℂ) ^ 2 / 5 * t))) := by
      ext m
      have hIi : I * (-I * ((r : ℂ) / 5)) = (r : ℂ) / 5 := by
        calc I * (-I * ((r : ℂ) / 5)) = -(I * I) * ((r : ℂ) / 5) := by ring
          _ = -(-1) * ((r : ℂ) / 5) := by rw [Complex.I_mul_I]
          _ = (r : ℂ) / 5 := by ring
      rw [hIi, show -Real.pi / a = -(Real.pi : ℂ) * (1 / a) by ring, ha_inv]
      have hmr : (m : ℂ) + (r : ℂ) / 5 = ((5 * m + r : ℤ) : ℂ) / 5 := by push_cast; ring
      rw [hmr]
      have hexp_eq : -(Real.pi : ℂ) * (5 * t) * (((5 * m + r : ℤ) : ℂ) / 5) ^ 2 =
          -(Real.pi : ℂ) * ((5 * m + r : ℤ) : ℂ) ^ 2 / 5 * t := by ring
      rw [hexp_eq]; ring
    rw [hL_eq, hR_eq, tsum_mul_left] at h0
    rw [h0]; ring
  have hsum_L : ∀ r : ℤ, Summable (fun n : ℤ =>
      (n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w)) *
        Complex.exp (-2 * Real.pi * I * (r : ℂ) * (n : ℂ) / 5)) := by
    intro r
    have hre_neg : 0 < (Complex.exp (-4 * w)).re := by
      have hw' : |(-w).im| < Real.pi / 8 := by simpa using hw
      simpa [show 4 * (-w) = -4 * w by ring] using exp4_re_pos hw'
    set c' : ℝ := Real.pi / 5 * (Complex.exp (-4 * w)).re
    have hc' : 0 < c' := mul_pos (div_pos Real.pi_pos (by norm_num)) hre_neg
    refine Summable.of_norm_bounded (g := fun n : ℤ => (|(n : ℝ)| + 1) * Real.exp (-c' * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|))
      (summable_poly_exp_int hc' 1 (by norm_num)) (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w)).re = -c' * (n : ℝ) ^ 2 := by
      have : -(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w) =
          ((-(Real.pi * (n : ℝ) ^ 2 / 5) : ℝ) : ℂ) * Complex.exp (-4 * w) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]; dsimp [c']; ring
    have hre2 : (-2 * Real.pi * I * (r : ℂ) * (n : ℂ) / 5).re = 0 := by
      have : -2 * (Real.pi : ℂ) * I * (r : ℂ) * (n : ℂ) / 5 =
          ((-2 * Real.pi * (r : ℝ) * (n : ℝ) / 5 : ℝ) : ℂ) * I := by push_cast; ring
      rw [this]; simp
    rw [hre1, hre2, Real.exp_zero, mul_one]
    exact mul_le_mul (by linarith [abs_nonneg (n : ℝ)])
      (Real.exp_le_exp.mpr (by linarith [abs_nonneg (n : ℝ)]))
      (Real.exp_pos _).le (by linarith [abs_nonneg (n : ℝ)])
  have hsum_Z : ∀ z : ℂ, |z.im| < Real.pi / 8 → Summable (fun n : ℤ =>
      (n : ℂ) * (dhCoeffZ n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (4 * z))) := by
    intro z hz
    set c' : ℝ := Real.pi / 5 * (Complex.exp (4 * z)).re
    have hc' : 0 < c' := mul_pos (div_pos Real.pi_pos (by norm_num)) (exp4_re_pos hz)
    refine Summable.of_norm_bounded (g := fun n : ℤ => (|(n : ℝ)| + 1) * Real.exp (-c' * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|))
      (summable_poly_exp_int hc' 1 (by norm_num)) (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hcoeff : |dhCoeffZ n| ≤ 1 := by
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
      · rw [dhCoeffZ_ofNat]; exact abs_dhCoeff_le_one k
      · rw [dhCoeffZ_neg, abs_neg, dhCoeffZ_ofNat]; exact abs_dhCoeff_le_one k
    have hre1 : (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (4 * z)).re = -c' * (n : ℝ) ^ 2 := by
      have : -(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (4 * z) =
          ((-(Real.pi * (n : ℝ) ^ 2 / 5) : ℝ) : ℂ) * Complex.exp (4 * z) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]; dsimp [c']; ring
    rw [hre1]
    have h1 : |(n : ℝ)| * |dhCoeffZ n| ≤ |(n : ℝ)| + 1 := by nlinarith [abs_nonneg (n : ℝ)]
    exact mul_le_mul h1 (Real.exp_le_exp.mpr (by linarith [abs_nonneg (n : ℝ)]))
      (Real.exp_pos _).le (by linarith [abs_nonneg (n : ℝ)])
  let G : ℤ → ℂ := fun n =>
    (n : ℂ) * (dhCoeffZ n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * t)
  have hG_sum : Summable G := hsum_Z w hw
  have hG_split : (∑' n : ℤ, G n) =
      (1 : ℂ) * (∑' m : ℤ, ((5 * m + 1 : ℤ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * ((5 * m + 1 : ℤ) : ℂ) ^ 2 / 5 * t)) +
      (dhKappa : ℂ) * (∑' m : ℤ, ((5 * m + 2 : ℤ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * ((5 * m + 2 : ℤ) : ℂ) ^ 2 / 5 * t)) +
      (-(dhKappa : ℂ)) * (∑' m : ℤ, ((5 * m + 3 : ℤ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * ((5 * m + 3 : ℤ) : ℂ) ^ 2 / 5 * t)) +
      (-1 : ℂ) * (∑' m : ℤ, ((5 * m + 4 : ℤ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * ((5 * m + 4 : ℤ) : ℂ) ^ 2 / 5 * t)) := by
    let e : Fin 5 × ℤ ≃ ℤ :=
      { toFun := fun p => 5 * p.2 + (p.1 : ℤ)
        invFun := fun n => (⟨(n % 5).toNat, by
          have h1 := Int.emod_nonneg n (by omega : (5 : ℤ) ≠ 0)
          have h2 := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < 5)
          omega⟩, n / 5)
        left_inv := fun ⟨r, m⟩ => by
          ext
          · dsimp; have hr := r.isLt; omega
          · dsimp; omega
        right_inv := fun n => by
          dsimp
          have h1 := Int.emod_nonneg n (by omega : (5 : ℤ) ≠ 0)
          have h2 := Int.mul_ediv_add_emod n 5
          omega }
    have hGe : Summable (fun p : Fin 5 × ℤ => G (e p)) := (e.summable_iff).mpr hG_sum
    rw [← e.tsum_eq G]
    have hcur : (∑' p : Fin 5 × ℤ, G (e p)) = ∑ r : Fin 5, ∑' m : ℤ, G (e (r, m)) := by
      rw [Summable.tsum_prod' hGe (fun r => hGe.comp_injective (i := fun m : ℤ => (r, m)) (fun _ _ h => (Prod.mk.inj h).2))]
      exact tsum_fintype _
    rw [hcur, Fin.sum_univ_five]
    have hcoeff_r : ∀ (m : ℤ) (r : ℕ), r < 5 → dhCoeffZ (5 * m + (r : ℤ)) = dhCoeff r := by
      intro m r hr
      unfold dhCoeffZ dhCoeff
      have hmod : (5 * m + (r : ℤ)) % 5 = (r : ℤ) := by omega
      have hmodN : r % 5 = r := Nat.mod_eq_of_lt hr
      rw [hmod, hmodN]; interval_cases r <;> rfl
    have h0 : (∑' m : ℤ, G (e (0, m))) = 0 := by
      have : (fun m : ℤ => G (e (0, m))) = fun _ => 0 := by
        ext m; dsimp [G, e]
        have hcr : dhCoeffZ (5 * m + 0) = 0 := by simpa [dhCoeff] using hcoeff_r m 0 (by omega)
        rw [hcr]; simp
      rw [this, tsum_zero]
    have hterm : ∀ (r : Fin 5), (∑' m : ℤ, G (e (r, m))) =
        (dhCoeff r.1 : ℂ) * ∑' m : ℤ, ((5 * m + (r.1 : ℤ) : ℤ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * ((5 * m + (r.1 : ℤ) : ℤ) : ℂ) ^ 2 / 5 * t) := by
      intro r
      rw [← tsum_mul_left]; congr 1; ext m; dsimp [G, e]
      rw [hcoeff_r m r.1 r.2]; push_cast; ring
    rw [h0, zero_add, hterm 1, hterm 2, hterm 3, hterm 4]
    unfold dhCoeff; norm_num
  have hcomb :
      (-I * (Real.sqrt 5 : ℂ)) * (∑' n : ℤ,
        (n : ℂ) * (dhCoeffZ n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w))) =
      (-I * (Real.sqrt 5 : ℂ) * Complex.exp (6 * w)) * (∑' n : ℤ, G n) := by
    have hL_comb :
        (1 : ℂ) * (∑' n : ℤ, (n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w)) *
          Complex.exp (-2 * Real.pi * I * (1 : ℂ) * (n : ℂ) / 5)) +
        (dhKappa : ℂ) * (∑' n : ℤ, (n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w)) *
          Complex.exp (-2 * Real.pi * I * (2 : ℂ) * (n : ℂ) / 5)) +
        (-(dhKappa : ℂ)) * (∑' n : ℤ, (n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w)) *
          Complex.exp (-2 * Real.pi * I * (3 : ℂ) * (n : ℂ) / 5)) +
        (-1 : ℂ) * (∑' n : ℤ, (n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w)) *
          Complex.exp (-2 * Real.pi * I * (4 : ℂ) * (n : ℂ) / 5)) =
        (-I * (Real.sqrt 5 : ℂ)) * (∑' n : ℤ,
          (n : ℂ) * (dhCoeffZ n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w))) := by
      have s1 := (hsum_L 1).mul_left (1 : ℂ)
      have s2 := (hsum_L 2).mul_left (dhKappa : ℂ)
      have s3 := (hsum_L 3).mul_left (-(dhKappa : ℂ))
      have s4 := (hsum_L 4).mul_left (-1 : ℂ)
      push_cast at s1 s2 s3 s4
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3, ← ((s1.add s2).add s3).tsum_add s4]
      congr 1; ext n
      have hf := dhCoeffZ_fourier_sum n
      linear_combination (n : ℂ) * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w)) * hf
    rw [← hL_comb, hG_split]
    have p1 := hpoiss_r 1; have p2 := hpoiss_r 2; have p3 := hpoiss_r 3; have p4 := hpoiss_r 4
    push_cast at p1 p2 p3 p4 ⊢
    linear_combination (1 : ℂ) * p1 + (dhKappa : ℂ) * p2 + (-(dhKappa : ℂ)) * p3 + (-1 : ℂ) * p4
  have hfac_ne : (-I * (Real.sqrt 5 : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne')
  have hZ_sym : (∑' n : ℤ, (n : ℂ) * (dhCoeffZ n : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (-4 * w))) =
      Complex.exp (6 * w) * (∑' n : ℤ, G n) := by
    apply mul_left_cancel₀ hfac_ne
    simpa [mul_assoc] using hcomb
  have hZ_to_nat : ∀ z : ℂ, |z.im| < Real.pi / 8 →
      (∑' n : ℤ, (n : ℂ) * (dhCoeffZ n : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (4 * z))) =
      2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (dhCoeff (m + 1) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 / 5 * Complex.exp (4 * z)) := by
    intro z hz
    have hsz := hsum_Z z hz
    have hnat : Summable (fun n : ℕ => ((n : ℂ) * (dhCoeffZ (n : ℤ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (4 * z)))) :=
      (summable_int_iff_summable_nat_and_neg.mp hsz).1
    have hneg : Summable (fun n : ℕ => (((-(n : ℤ) : ℤ) : ℂ) * (dhCoeffZ (-(n : ℤ)) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * ((-(n : ℤ) : ℤ) : ℂ) ^ 2 / 5 * Complex.exp (4 * z)))) :=
      (summable_int_iff_summable_nat_and_neg.mp hsz).2
    rw [hnat.tsum_of_nat_of_neg hneg]
    have hshift1 : (∑' n : ℕ, (n : ℂ) * (dhCoeffZ (n : ℤ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / 5 * Complex.exp (4 * z))) =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (dhCoeff (m + 1) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 / 5 * Complex.exp (4 * z)) := by
      rw [hnat.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      congr 1; ext m; rw [dhCoeffZ_ofNat]
    have hshift2 : (∑' n : ℕ, (((-(n : ℤ) : ℤ) : ℂ) * (dhCoeffZ (-(n : ℤ)) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * ((-(n : ℤ) : ℤ) : ℂ) ^ 2 / 5 * Complex.exp (4 * z)))) =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (dhCoeff (m + 1) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 / 5 * Complex.exp (4 * z)) := by
      rw [← hshift1]; congr 1; ext n; rw [dhCoeffZ_neg]; push_cast; rw [neg_sq]; ring
    simp only [Int.cast_natCast, Int.cast_zero, zero_mul, sub_zero]
    rw [hshift1, hshift2]; ring
  have hw_neg : |(-w).im| < Real.pi / 8 := by simpa using hw
  have h1 := hZ_to_nat (-w) hw_neg
  have h2 := hZ_to_nat w hw
  have h4neg : 4 * (-w) = -4 * w := by ring
  rw [h4neg] at h1
  unfold dhPhiC
  have h3neg : 3 * (-w) = -3 * w := by ring
  rw [h3neg, h4neg]
  have hexp_mul : Complex.exp (-3 * w) * Complex.exp (6 * w) = Complex.exp (3 * w) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hnat_sym : (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (dhCoeff (m + 1) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 / 5 * Complex.exp (-4 * w))) =
      Complex.exp (6 * w) * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (dhCoeff (m + 1) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 / 5 * Complex.exp (4 * w)) := by
    have h2eq : (∑' n : ℤ, G n) = 2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (dhCoeff (m + 1) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 / 5 * Complex.exp (4 * w)) := h2
    rw [h1, h2eq] at hZ_sym
    linear_combination hZ_sym / 2
  dsimp only
  simp_rw [← neg_div, ← neg_mul]
  rw [hnat_sym]
  linear_combination 4 * (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (dhCoeff (m + 1) : ℂ) *
    Complex.exp (-(Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 / 5 * Complex.exp (4 * w))) * hexp_mul

end DavenportHeilbronnDBN
