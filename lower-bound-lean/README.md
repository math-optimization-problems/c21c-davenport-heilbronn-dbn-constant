# Davenport-Heilbronn de Bruijn-Newman Constant (`C_21c >= 0.230607361896454...`) — Lower Bound in Lean 4.36.0

Lean 4.36.0 + Mathlib v4.36.0 formalization certifying a 150-digit rational lower bound on the non-real zero threshold of the heat-evolved Davenport-Heilbronn function (`teorth/optimizationproblems` constant `21c`):

$$t_0 = \frac{230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218141782180005804588917640053949}{10^{150}} = 0.230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218141782180005804588917640053949.$$

## Proof Architecture

1. **Period-5 eigenvector identity and odd Gaussian Poisson symmetry (`DavenportHeilbronnDBN/ThetaSym.lean`)**:
   - Proves the sine eigenvector identities for $\kappa = (\sqrt{10 - 2\sqrt{5}} - 2)/(\sqrt{5} - 1)$ and the odd period-5 sequence $(a_0, a_1, a_2, a_3, a_4) = (0, 1, \kappa, -\kappa, -1)$ directly from Mathlib's `Real.cos_pi_div_five`.
   - Differentiates Mathlib's complex shifted Gaussian Poisson summation (`Complex.tsum_exp_neg_quadratic`) termwise to prove that the complex heat-flow kernel `DavenportHeilbronnDBN.dhPhiC` is holomorphic and even ($\Phi(-w) = \Phi(w)$) on $\{\lvert\operatorname{Im} w\rvert < \pi/8\}$.
2. **Analytic strip quadrature error and shifted-contour second-derivative bound (`DavenportHeilbronnDBN/HeatIntegral.lean`, `DavenportHeilbronnDBN/TrapezoidError.lean`, `DavenportHeilbronnDBN/AnalyticBounds.lean`)**:
   - Proves `DavenportHeilbronnDBN.trapezoid_halfline_error` for even holomorphic functions with exponential horizontal decay on $\{\lvert\operatorname{Im} w\rvert \le a\}$ via Poisson summation and Cauchy contour shifting.
   - Establishes `DavenportHeilbronnDBN.dhPhi_heatKernel` (yielding first and second parametric derivatives of `DavenportHeilbronnDBN.dhH`), strip bounds on $\{\lvert\operatorname{Im} w\rvert \le 7/20\}$ for $0 \le t \le 1/4$, $|\operatorname{Re} z| \le 481$, $|\operatorname{Im} z| \le 1/4$, discrete tail bounds for $U = N h \ge 7/4$, geometric theta truncation bounds for $n > K \ge 10$, and the shifted-contour second-derivative bound $\|H''_t(z)\| \le 10^{-69}$ on $\{\operatorname{Re} z \ge 480.6,\; |\operatorname{Im} z| \le 1/4\}$ via `DavenportHeilbronnDBN.contour_shift_eq`.
3. **Outward-rounded fixed-point interval arithmetic (`DavenportHeilbronnDBN/IntervalArith.lean`, `IntervalSound.lean`, `IntervalAtanExp.lean`, `IntervalTranscendental.lean`)**:
   - Implements parameterized $P$-bit integer interval arithmetic (algebraic operations, square root, Machin $\pi$, range-reduced $\exp$, $\cos$, $\sin$, $\cosh$, $\sinh$) and proves soundness against real values.
4. **Kernel-checked evaluation and Newton-Kantorovich disk enclosure (`DavenportHeilbronnDBN/EvalOps.lean`, `EvalConst.lean`, `EvalSlice0.lean`–`EvalSlice4.lean`, `EvalSound.lean`, `NewtonDisk.lean`, `Solution.lean`)**:
   - Evaluates the $631$-node trapezoidal rule ($h = 1/360$, $U = 7/4$, $n_{\theta} = 32$) at $P = 960$ bits across $5$ Mathlib-free slices for `dhH t0Bound z0Val` and `deriv (dhH t0Bound) z0Val`.
   - Certifies $\|H_{t_0}(z_0)\| + 10^{-69} r^2 < \|H'_{t_0}(z_0)\| r$ with $r = 10^{-92} < \operatorname{Im}(z_0)$ and applies the Newton-Kantorovich argument (`DavenportHeilbronnDBN.exists_uhp_simple_zero_in_closedBall`) to obtain a simple zero strictly in $\{\operatorname{Im} z > 0\}$.

## Scope & Limitations

- `Solution.lean` and all `DavenportHeilbronnDBN/*.lean` modules contain zero `sorry`s; `Challenge.lean` contains two comparator placeholder `sorry`s for the target theorem statements.
- `comparator.json` configures module and axiom comparison between `Challenge` and `Solution`.
- The Lean theorems directly prove `DavenportHeilbronnDBN.dh_nonreal_simple_zero` and `DavenportHeilbronnDBN.dh_eventual_real_zeros_threshold` for the heat-flow integral `dhH` (giving `t0Bound < t` for any real threshold `t` above which `dhH s` has only real zeros for all `s >= t`, hence the infimum satisfies `C_21c >= t0Bound`). Concluding the strict inequality `C_21c > t0Bound` relies outside Lean on stability of simple non-real zeros in `t` (or attainability of the threshold).
- Identifying `dhH 0 z` with the Davenport-Heilbronn function via the Mellin transform and applying de Bruijn monotonicity to equate the real-zero threshold with $C_{21c}$ rely on background results from de Bruijn (1950), Newman (1976), and the unreviewed Dale James Raymond (Dec 2026) preprint (`doi:10.5281/zenodo.24765246`).
- Note that `dhH` integrates over $\mathbb{R}$ (using evenness, `dhH = 2 * heatF`), whereas the companion `C_21b` package integrates over $(0, \infty)$; the zero sets coincide.
- Prior table entries in `teorth/optimizationproblems` (Nakul Tiruviluamala, Dec 2026, 120-digit lower bound; Dale James Raymond, Dec 2026, upper bound `0.230607361896454609860659507486*`) are marked `*`. This package is unreviewed.

## Building

```bash
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

Licensed under the Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International License (`CC-BY-NC-SA-4.0`). See `../LICENSE` for the license text.
