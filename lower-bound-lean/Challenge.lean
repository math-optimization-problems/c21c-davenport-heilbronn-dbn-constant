module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lower Bound on the Davenport-Heilbronn de Bruijn-Newman Constant

Defines the Davenport-Heilbronn coefficient parameter `dhKappa = (√(10 - 2√5) - 2) / (√5 - 1)`,
the odd period-5 coefficient sequence `dhCoeff`, the heat-flow kernel `dhPhi`, and the
heat-evolved completed Davenport-Heilbronn function
`dhH t z = ∫ u : ℝ, exp (t u²) * dhPhi u * cos (z u) du`.

Proves that at the 150-digit rational parameter `t0Bound`, `dhH t0Bound` possesses a simple
non-real zero strictly in the upper half-plane, and hence any real threshold `t` above which
`dhH s` has only real zeros satisfies `t0Bound < t`.
-/

namespace DavenportHeilbronnDBN

/-- Davenport-Heilbronn mixing parameter `κ = (√(10 - 2√5) - 2) / (√5 - 1)`. -/
public noncomputable def dhKappa : ℝ :=
  (Real.sqrt (((10 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * Real.sqrt ((5 : ℕ) : ℝ)) - ((2 : ℕ) : ℝ)) /
  (Real.sqrt ((5 : ℕ) : ℝ) - 1)

/-- Odd period-5 sequence `(a_0, a_1, a_2, a_3, a_4) = (0, 1, κ, -κ, -1)`. -/
public noncomputable def dhCoeff (n : ℕ) : ℝ :=
  if n % 5 = 1 then 1
  else if n % 5 = 2 then dhKappa
  else if n % 5 = 3 then -dhKappa
  else if n % 5 = 4 then -1
  else 0

/-- Heat-flow kernel `Φ(u) = 4 e^{3u} ∑_{n ≥ 1} n a_n exp(-(π n² / 5) e^{4u})`. -/
public noncomputable def dhPhi (u : ℝ) : ℝ :=
  ((4 : ℕ) : ℝ) * Real.exp (((3 : ℕ) : ℝ) * u) * ∑' m : ℕ,
    let n : ℕ := m + 1
    (n : ℝ) * dhCoeff n * Real.exp (-(Real.pi * (n : ℝ) ^ 2 / ((5 : ℕ) : ℝ)) * Real.exp (((4 : ℕ) : ℝ) * u))

/-- Heat-evolved completed Davenport-Heilbronn function `H_t(z) = ∫_{-∞}^∞ e^{t u²} Φ(u) cos(z u) du`. -/
public noncomputable def dhH (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ,
    ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))

/-- Exact 150-digit rational lower bound `t₀ = 23060736...53949 / 10^150`. -/
public noncomputable def t0Bound : ℝ :=
  ((230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218141782180005804588917640053949 : ℕ) : ℝ) /
  ((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ)

public section

/-- Existence of a simple non-real zero of `dhH t0Bound` strictly in the upper half-plane. -/
theorem dh_nonreal_simple_zero :
    ∃ z : ℂ, dhH t0Bound z = 0 ∧ deriv (dhH t0Bound) z ≠ 0 ∧ 0 < z.im := by
  sorry

/-- Any threshold `t` above which `dhH s` has only real zeros satisfies `t0Bound < t`. -/
theorem dh_eventual_real_zeros_threshold (t : ℝ)
    (h : ∀ s ≥ t, ∀ z : ℂ, dhH s z = 0 → z.im = 0) :
    t0Bound < t := by
  sorry

end

end DavenportHeilbronnDBN
