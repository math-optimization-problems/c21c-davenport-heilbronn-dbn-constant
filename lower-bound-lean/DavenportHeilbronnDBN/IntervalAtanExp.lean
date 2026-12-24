module

public import DavenportHeilbronnDBN.IntervalSound
import all DavenportHeilbronnDBN.IntervalSound
import all DavenportHeilbronnDBN.IntervalArith
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential

namespace DavenportHeilbronnDBN

open Filter Topology

public theorem alternating_sum_bounds {a : ℕ → ℝ} {L : ℝ}
    (_ha_nn : ∀ k, 0 ≤ a k)
    (ha_anti : Antitone a)
    (hsum : HasSum (fun k => (-1 : ℝ) ^ k * a k) L) :
    ∀ n : ℕ,
      let S := ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k
      if n % 2 == 0 then S ≤ L ∧ L ≤ S + a n
      else S - a n ≤ L ∧ L ≤ S := by
  have hS_tend : Tendsto (fun m => ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k) atTop (𝓝 L) :=
    hsum.tendsto_sum_nat
  have hstep_even : ∀ n j : ℕ, n % 2 = 0 →
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k) ≤
      (∑ k ∈ Finset.range (n + 2 * j), (-1 : ℝ) ^ k * a k) := by
    intro n j hn
    induction j with
    | zero => simp
    | succ j ih =>
      have heq : ∑ k ∈ Finset.range (n + 2 * (j + 1)), (-1 : ℝ) ^ k * a k =
          (∑ k ∈ Finset.range (n + 2 * j), (-1 : ℝ) ^ k * a k) +
          ((-1 : ℝ) ^ (n + 2 * j) * a (n + 2 * j) + (-1 : ℝ) ^ (n + 2 * j + 1) * a (n + 2 * j + 1)) := by
        rw [show n + 2 * (j + 1) = (n + 2 * j + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      have hpe : (-1 : ℝ) ^ (n + 2 * j) = 1 :=
        Even.neg_one_pow (by rw [Nat.even_iff]; omega)
      have hpo : (-1 : ℝ) ^ (n + 2 * j + 1) = -1 :=
        Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
      rw [heq, hpe, hpo]
      have hle := ha_anti (Nat.le_succ (n + 2 * j))
      linarith
  have hstep_odd : ∀ n j : ℕ, n % 2 = 1 →
      (∑ k ∈ Finset.range (n + 2 * j), (-1 : ℝ) ^ k * a k) ≤
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k) := by
    intro n j hn
    induction j with
    | zero => simp
    | succ j ih =>
      have heq : ∑ k ∈ Finset.range (n + 2 * (j + 1)), (-1 : ℝ) ^ k * a k =
          (∑ k ∈ Finset.range (n + 2 * j), (-1 : ℝ) ^ k * a k) +
          ((-1 : ℝ) ^ (n + 2 * j) * a (n + 2 * j) + (-1 : ℝ) ^ (n + 2 * j + 1) * a (n + 2 * j + 1)) := by
        rw [show n + 2 * (j + 1) = (n + 2 * j + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      have hpo : (-1 : ℝ) ^ (n + 2 * j) = -1 :=
        Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
      have hpe : (-1 : ℝ) ^ (n + 2 * j + 1) = 1 :=
        Even.neg_one_pow (by rw [Nat.even_iff]; omega)
      rw [heq, hpo, hpe]
      have hle := ha_anti (Nat.le_succ (n + 2 * j))
      linarith
  intro n
  have hsub_tend : Tendsto (fun j : ℕ => ∑ k ∈ Finset.range (n + 2 * j), (-1 : ℝ) ^ k * a k) atTop (𝓝 L) :=
    hS_tend.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩))
  have hsub_tend1 : Tendsto (fun j : ℕ => ∑ k ∈ Finset.range (n + 1 + 2 * j), (-1 : ℝ) ^ k * a k) atTop (𝓝 L) :=
    hS_tend.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩))
  by_cases hn : n % 2 == 0
  · rw [ite_eq_left hn]
    have hne : n % 2 = 0 := beq_iff_eq.mp hn
    have hno : (n + 1) % 2 = 1 := by omega
    have hlo : (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k) ≤ L :=
      ge_of_tendsto hsub_tend (Eventually.of_forall fun j => hstep_even n j hne)
    have hhi : L ≤ (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * a k) :=
      le_of_tendsto hsub_tend1 (Eventually.of_forall fun j => hstep_odd (n + 1) j hno)
    have hpe : (-1 : ℝ) ^ n = 1 := Even.neg_one_pow (by rw [Nat.even_iff]; omega)
    rw [Finset.sum_range_succ, hpe, one_mul] at hhi
    exact ⟨hlo, hhi⟩
  · rw [ite_eq_right hn]
    have hno : n % 2 = 1 := by have := beq_iff_eq.not.mp hn; omega
    have hne : (n + 1) % 2 = 0 := by omega
    have hhi : L ≤ (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k) :=
      le_of_tendsto hsub_tend (Eventually.of_forall fun j => hstep_odd n j hno)
    have hlo : (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * a k) ≤ L :=
      ge_of_tendsto hsub_tend1 (Eventually.of_forall fun j => hstep_even (n + 1) j hne)
    have hpo : (-1 : ℝ) ^ n = -1 := Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
    rw [Finset.sum_range_succ, hpo, neg_one_mul] at hlo
    exact ⟨by linarith, hhi⟩

public theorem geom_tail_bound {f : ℕ → ℝ} {L B : ℝ} {n : ℕ}
    (_hB : 0 ≤ B)
    (hsum : HasSum f L)
    (hdecay : ∀ k : ℕ, |f (n + k)| ≤ (1 / 2 : ℝ) ^ k * B) :
    |L - ∑ k ∈ Finset.range n, f k| ≤ 2 * B := by
  have hshift : HasSum (fun k => f (n + k)) (L - ∑ k ∈ Finset.range n, f k) := by
    have h := (hasSum_nat_add_iff' n).mpr hsum
    simpa [Nat.add_comm] using h
  have hgeo : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k * B) (2 * B) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right B
    norm_num at h
    exact h
  have hnorm_sum : HasSum (fun k => |f (n + k)|) (∑' k, |f (n + k)|) :=
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdecay hgeo.summable).hasSum
  have h1 : |L - ∑ k ∈ Finset.range n, f k| ≤ ∑' k, |f (n + k)| := by
    rw [← hshift.tsum_eq]
    have hns : Summable (fun k => ‖f (n + k)‖) := by
      simpa only [Real.norm_eq_abs] using hnorm_sum.summable
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
  have h2 : ∑' k, |f (n + k)| ≤ 2 * B := by
    rw [← hgeo.tsum_eq]
    exact hnorm_sum.summable.tsum_le_tsum hdecay hgeo.summable
  exact h1.trans h2

private theorem atanInvAux_spec {cfg : IvCfg} (hc : cfg.Valid) (m : Int) (hm : 2 ≤ m)
    (k : Nat) (mpow : Int) (hmpow : (mpow : ℝ) = (m : ℝ) ^ (2 * k + 1))
    (lo hi : Int)
    (hlo : (lo : ℝ) ≤ (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (1 / ((m : ℝ) ^ (2 * j + 1) * (2 * j + 1 : ℝ)))) * (cfg.S : ℝ))
    (hhi : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (1 / ((m : ℝ) ^ (2 * j + 1) * (2 * j + 1 : ℝ)))) * (cfg.S : ℝ) ≤ (hi : ℝ))
    (n : Nat) :
    memIv cfg (Real.arctan ((m : ℝ)⁻¹)) (atanInvAux cfg.S (m * m) k mpow lo hi n) := by
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hminv_norm : ‖(m : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hsum_atan : HasSum (fun j : ℕ => (-1 : ℝ) ^ j * (1 / ((m : ℝ) ^ (2 * j + 1) * (2 * j + 1 : ℝ))))
      (Real.arctan (m : ℝ)⁻¹) := by
    have h := Real.hasSum_arctan hminv_norm
    refine h.congr_fun fun j => ?_
    rw [inv_pow, mul_div_assoc, one_div, mul_inv, div_eq_mul_inv]
    push_cast; ring
  have hanti : Antitone (fun j : ℕ => 1 / ((m : ℝ) ^ (2 * j + 1) * (2 * j + 1 : ℝ))) := by
    refine antitone_nat_of_succ_le fun j => ?_
    apply one_div_le_one_div_of_le (by positivity)
    have hp : (m : ℝ) ^ (2 * j + 1) ≤ (m : ℝ) ^ (2 * (j + 1) + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hl : (2 * (j : ℝ) + 1) ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
    exact mul_le_mul hp hl (by positivity) (by positivity)
  induction n generalizing k mpow lo hi with
  | zero =>
    unfold atanInvAux
    dsimp only
    have hden_pos : (0 : Int) < mpow * (2 * k + 1 : Nat) := by
      have hmp : (0 : ℝ) < (mpow : ℝ) := by rw [hmpow]; positivity
      have hmpI : (0 : Int) < mpow := by exact_mod_cast hmp
      exact mul_pos hmpI (by omega)
    have hden_eq : ((mpow * (2 * k + 1 : Nat) : Int) : ℝ) = (m : ℝ) ^ (2 * k + 1) * (2 * k + 1 : ℝ) := by
      rw [Int.cast_mul, hmpow]; push_cast; rfl
    have hrem : 1 / ((m : ℝ) ^ (2 * k + 1) * (2 * k + 1 : ℝ)) * (cfg.S : ℝ) ≤
        ((cdiv cfg.S (mpow * (2 * k + 1 : Nat)) : Int) : ℝ) := by
      have h := real_div_le_cdiv cfg.S (mpow * (2 * k + 1 : Nat)) hden_pos
      rw [hden_eq] at h
      simpa [one_div, div_eq_mul_inv, mul_comm] using h
    have hbnd := alternating_sum_bounds (fun _ => by positivity) hanti hsum_atan k
    by_cases hp : k % 2 == 1
    · rw [ite_eq_left hp]
      have hnot : (k % 2 == 0) = false := by
        have := beq_iff_eq.mp hp; exact beq_false_of_ne (by omega)
      rw [hnot] at hbnd; simp only [Bool.false_eq_true, ↓reduceIte] at hbnd
      unfold memIv; dsimp only; rw [Int.cast_sub]
      have h1 : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (1 / ((m : ℝ) ^ (2 * j + 1) * (2 * j + 1 : ℝ)))) * (cfg.S : ℝ) -
          1 / ((m : ℝ) ^ (2 * k + 1) * (2 * k + 1 : ℝ)) * (cfg.S : ℝ) ≤ Real.arctan (m : ℝ)⁻¹ * (cfg.S : ℝ) := by
        rw [← sub_mul]; exact mul_le_mul_of_nonneg_right hbnd.1 hS.le
      have h2 : Real.arctan (m : ℝ)⁻¹ * (cfg.S : ℝ) ≤
          (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (1 / ((m : ℝ) ^ (2 * j + 1) * (2 * j + 1 : ℝ)))) * (cfg.S : ℝ) :=
        mul_le_mul_of_nonneg_right hbnd.2 hS.le
      exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hp]
      have hev : (k % 2 == 0) = true := by
        have := beq_iff_eq.not.mp hp; exact beq_iff_eq.mpr (by omega)
      rw [hev] at hbnd; simp only [↓reduceIte] at hbnd
      unfold memIv; dsimp only; rw [Int.cast_add]
      have h1 : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (1 / ((m : ℝ) ^ (2 * j + 1) * (2 * j + 1 : ℝ)))) * (cfg.S : ℝ) ≤
          Real.arctan (m : ℝ)⁻¹ * (cfg.S : ℝ) :=
        mul_le_mul_of_nonneg_right hbnd.1 hS.le
      have h2 : Real.arctan (m : ℝ)⁻¹ * (cfg.S : ℝ) ≤
          (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (1 / ((m : ℝ) ^ (2 * j + 1) * (2 * j + 1 : ℝ)))) * (cfg.S : ℝ) +
          1 / ((m : ℝ) ^ (2 * k + 1) * (2 * k + 1 : ℝ)) * (cfg.S : ℝ) := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hbnd.2 hS.le
      exact ⟨by linarith, by linarith⟩
  | succ n ih =>
    unfold atanInvAux
    dsimp only
    set den : Int := mpow * (2 * k + 1 : Nat)
    have hden_pos : (0 : Int) < den := by
      have hmp : (0 : ℝ) < (mpow : ℝ) := by rw [hmpow]; positivity
      have hmpI : (0 : Int) < mpow := by exact_mod_cast hmp
      exact mul_pos hmpI (by omega)
    have hden_eq : (den : ℝ) = (m : ℝ) ^ (2 * k + 1) * (2 * k + 1 : ℝ) := by
      dsimp [den]; rw [Int.cast_mul, hmpow]; push_cast; rfl
    have halo : ((cfg.S / den : Int) : ℝ) ≤ 1 / ((m : ℝ) ^ (2 * k + 1) * (2 * k + 1 : ℝ)) * (cfg.S : ℝ) := by
      have h := ediv_le_real_div cfg.S den hden_pos
      rw [hden_eq] at h
      simpa [one_div, div_eq_mul_inv, mul_comm] using h
    have hahi : 1 / ((m : ℝ) ^ (2 * k + 1) * (2 * k + 1 : ℝ)) * (cfg.S : ℝ) ≤ ((cdiv cfg.S den : Int) : ℝ) := by
      have h := real_div_le_cdiv cfg.S den hden_pos
      rw [hden_eq] at h
      simpa [one_div, div_eq_mul_inv, mul_comm] using h
    have hmpow' : ((mpow * (m * m) : Int) : ℝ) = (m : ℝ) ^ (2 * (k + 1) + 1) := by
      rw [Int.cast_mul, Int.cast_mul, hmpow, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      ring
    apply ih (k + 1) (mpow * (m * m)) hmpow'
      (if k % 2 == 1 then lo - cdiv cfg.S den else lo + cfg.S / den)
      (if k % 2 == 1 then hi - cfg.S / den else hi + cdiv cfg.S den)
    · by_cases hp : k % 2 == 1
      · rw [ite_eq_left hp]
        have hpo : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (by rw [Nat.odd_iff]; exact beq_iff_eq.mp hp)
        rw [Finset.sum_range_succ, hpo, neg_one_mul, add_mul, neg_mul, Int.cast_sub]; linarith
      · rw [ite_eq_right hp]
        have hpe : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (by rw [Nat.even_iff]; have := beq_iff_eq.not.mp hp; omega)
        rw [Finset.sum_range_succ, hpe, one_mul, add_mul, Int.cast_add]; linarith
    · by_cases hp : k % 2 == 1
      · rw [ite_eq_left hp]
        have hpo : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (by rw [Nat.odd_iff]; exact beq_iff_eq.mp hp)
        rw [Finset.sum_range_succ, hpo, neg_one_mul, add_mul, neg_mul, Int.cast_sub]; linarith
      · rw [ite_eq_right hp]
        have hpe : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (by rw [Nat.even_iff]; have := beq_iff_eq.not.mp hp; omega)
        rw [Finset.sum_range_succ, hpe, one_mul, add_mul, Int.cast_add]; linarith

public theorem memIv_atanInv {cfg : IvCfg} (hc : cfg.Valid) {m : Int} (hm : 2 ≤ m) (nTerms : Nat) :
    memIv cfg (Real.arctan ((m : ℝ)⁻¹)) (atanInv cfg m nTerms) := by
  unfold atanInv
  exact atanInvAux_spec hc m hm 0 m (by simp) 0 0 (by simp) (by simp) nTerms

private theorem ne_odd_pi_div_two_of_abs_lt {x : ℝ} (h1 : -(Real.pi / 2) < x) (h2 : x < Real.pi / 2) :
    ∀ k : ℤ, x ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 := by
  intro k heq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lt : (2 * (k : ℝ) + 1) < 1 := by nlinarith
  have hk_gt : -1 < (2 * (k : ℝ) + 1) := by nlinarith
  have hk0 : (k : ℝ) < 0 := by linarith
  have hk1 : (-1 : ℝ) < (k : ℝ) := by linarith
  have hki0 : k < 0 := by exact_mod_cast hk0
  have hki1 : -1 < k := by exact_mod_cast hk1
  omega

private theorem machin_pi :
    Real.pi = 16 * Real.arctan ((5 : ℝ)⁻¹) - 4 * Real.arctan ((239 : ℝ)⁻¹) := by
  set a : ℝ := Real.arctan (5 : ℝ)⁻¹
  set b : ℝ := Real.arctan (239 : ℝ)⁻¹
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < a := Real.arctan_pos.mpr (by norm_num)
  have ha_lt : a < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)
  have hb_pos : 0 < b := Real.arctan_pos.mpr (by norm_num)
  have hb_lt : b < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)
  have hta : Real.tan a = 1 / 5 := by dsimp [a]; rw [Real.tan_arctan]; norm_num
  have htb : Real.tan b = 1 / 239 := by dsimp [b]; rw [Real.tan_arctan]; norm_num
  have hna := ne_odd_pi_div_two_of_abs_lt (x := a) (by linarith) (by linarith)
  have ht2a : Real.tan (2 * a) = 5 / 12 := by
    rw [two_mul, Real.tan_add' ⟨hna, hna⟩, hta]; norm_num
  have h2a_lt : 2 * a < Real.pi / 4 := by
    have hlt : 2 * a < Real.pi / 2 := by linarith
    have hgt : -(Real.pi / 2) < 2 * a := by linarith
    rw [← Real.arctan_tan hgt hlt, ht2a, ← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  have hn2a := ne_odd_pi_div_two_of_abs_lt (x := 2 * a) (by linarith) (by linarith)
  have ht4a : Real.tan (4 * a) = 120 / 119 := by
    rw [show 4 * a = 2 * a + 2 * a by ring, Real.tan_add' ⟨hn2a, hn2a⟩, ht2a]; norm_num
  have hn4a := ne_odd_pi_div_two_of_abs_lt (x := 4 * a) (by linarith) (by linarith)
  have hnb := ne_odd_pi_div_two_of_abs_lt (x := b) (by linarith) (by linarith)
  have ht_machin : Real.tan (4 * a - b) = 1 := by
    rw [Real.tan_sub' ⟨hn4a, hnb⟩, ht4a, htb]; norm_num
  have h4ab_eq : 4 * a - b = Real.pi / 4 := by
    have hgt : -(Real.pi / 2) < 4 * a - b := by linarith
    have hlt : 4 * a - b < Real.pi / 2 := by linarith
    rw [← Real.arctan_tan hgt hlt, ht_machin, Real.arctan_one]
  linarith

public theorem memIv_computePi {cfg : IvCfg} (hc : cfg.Valid) (nTerms : Nat) :
    memIv cfg Real.pi (computePi cfg nTerms) := by
  unfold computePi
  have h5 := memIv_mulInt (memIv_atanInv hc (by omega : (2 : Int) ≤ 5) nTerms) 16
  have h239 := memIv_mulInt (memIv_atanInv hc (by omega : (2 : Int) ≤ 239) nTerms) 4
  have hsub := memIv_sub h5 h239
  have heq : Real.arctan ((5 : Int) : ℝ)⁻¹ * ((16 : Int) : ℝ) -
      Real.arctan ((239 : Int) : ℝ)⁻¹ * ((4 : Int) : ℝ) = Real.pi := by
    push_cast; linarith [machin_pi]
  rwa [heq] at hsub


private theorem real_hasSum_exp (x : ℝ) :
    HasSum (fun m : ℕ => x ^ m / (Nat.factorial m : ℝ)) (Real.exp x) := by
  have h : HasSum (fun m : ℕ => x ^ m / (Nat.factorial m : ℝ)) (NormedSpace.exp x) :=
    NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h

private theorem exp_term_decay {x : ℝ} (hx : |x| ≤ 1 / 4) (j k : ℕ) (hj : 1 ≤ j) :
    |x ^ (j + k) / (Nat.factorial (j + k) : ℝ)| ≤
      (1 / 2 : ℝ) ^ k * |x ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)| := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul]
    have hfac : (Nat.factorial j : ℝ) = (j : ℝ) * (Nat.factorial (j - 1) : ℝ) := by
      have hf : Nat.factorial j = j * Nat.factorial (j - 1) := by
        cases j with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      exact_mod_cast hf
    have hpow : |x| ^ j = |x| ^ (j - 1) * |x| := by
      cases j with
      | zero => omega
      | succ m => simp [pow_succ]
    have hf0 : (0 : ℝ) < (Nat.factorial (j - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf1 : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [abs_div, abs_div, abs_pow, abs_pow, abs_of_pos hf1, abs_of_pos hf0, hpow, hfac]
    rw [div_le_div_iff₀ (by rw [← hfac]; exact hf1) hf0]
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hnn : 0 ≤ |x| ^ (j - 1) := pow_nonneg (abs_nonneg x) _
    calc |x| ^ (j - 1) * |x| * (Nat.factorial (j - 1) : ℝ)
        ≤ |x| ^ (j - 1) * 1 * (Nat.factorial (j - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hnn) hf0.le
      _ ≤ |x| ^ (j - 1) * ((j : ℝ) * (Nat.factorial (j - 1) : ℝ)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (by nlinarith) hnn
  | succ k ih =>
    have hstep : |x ^ (j + (k + 1)) / (Nat.factorial (j + (k + 1)) : ℝ)| ≤
        (1 / 2 : ℝ) * |x ^ (j + k) / (Nat.factorial (j + k) : ℝ)| := by
      have hfac : (Nat.factorial (j + (k + 1)) : ℝ) = ((j + k + 1 : ℕ) : ℝ) * (Nat.factorial (j + k) : ℝ) := by
        have hf : Nat.factorial (j + (k + 1)) = (j + k + 1) * Nat.factorial (j + k) := by
          rw [show j + (k + 1) = (j + k) + 1 by omega, Nat.factorial_succ]
        exact_mod_cast hf
      have hf0 : (0 : ℝ) < (Nat.factorial (j + k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hf1 : (0 : ℝ) < (Nat.factorial (j + (k + 1)) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [abs_div, abs_div, abs_pow, abs_pow, abs_of_pos hf1, abs_of_pos hf0]
      have hpow : |x| ^ (j + (k + 1)) = |x| ^ (j + k) * |x| := by
        rw [show j + (k + 1) = (j + k) + 1 by omega, pow_succ]
      have hnn : 0 ≤ |x| ^ (j + k) := pow_nonneg (abs_nonneg x) _
      rw [hpow, hfac]
      rw [show (1 / 2 : ℝ) * (|x| ^ (j + k) / (Nat.factorial (j + k) : ℝ)) =
          ((1 / 2 : ℝ) * |x| ^ (j + k)) / (Nat.factorial (j + k) : ℝ) by ring]
      rw [div_le_div_iff₀ (by rw [← hfac]; exact hf1) hf0]
      have hge1 : (1 : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + k + 1)
      calc |x| ^ (j + k) * |x| * (Nat.factorial (j + k) : ℝ)
          ≤ |x| ^ (j + k) * (1 / 2) * (Nat.factorial (j + k) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hnn) hf0.le
        _ ≤ (1 / 2 * |x| ^ (j + k)) * (((j + k + 1 : ℕ) : ℝ) * (Nat.factorial (j + k) : ℝ)) := by
            have heq : |x| ^ (j + k) * (1 / 2) * (Nat.factorial (j + k) : ℝ) =
                (1 / 2 * |x| ^ (j + k)) * (1 * (Nat.factorial (j + k) : ℝ)) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    calc |x ^ (j + (k + 1)) / (Nat.factorial (j + (k + 1)) : ℝ)|
        ≤ (1 / 2 : ℝ) * |x ^ (j + k) / (Nat.factorial (j + k) : ℝ)| := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * |x ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) * |x ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)| := by
          rw [pow_succ']; ring

private theorem expSmallAux_spec {cfg : IvCfg} (hc : cfg.Valid) {x : Int}
    (hx : |x| * 4 ≤ cfg.S)
    (j : Nat) (hj : 1 ≤ j)
    (tlo thi lo hi : Int)
    (htlo : (tlo : ℝ) ≤ ((x : ℝ) / (cfg.S : ℝ)) ^ (j - 1) / (Nat.factorial (j - 1) : ℝ) * (cfg.S : ℝ))
    (hthi : ((x : ℝ) / (cfg.S : ℝ)) ^ (j - 1) / (Nat.factorial (j - 1) : ℝ) * (cfg.S : ℝ) ≤ (thi : ℝ))
    (hlo : (lo : ℝ) ≤ (∑ m ∈ Finset.range j, ((x : ℝ) / (cfg.S : ℝ)) ^ m / (Nat.factorial m : ℝ)) * (cfg.S : ℝ))
    (hhi : (∑ m ∈ Finset.range j, ((x : ℝ) / (cfg.S : ℝ)) ^ m / (Nat.factorial m : ℝ)) * (cfg.S : ℝ) ≤ (hi : ℝ))
    (n : Nat) :
    memIv cfg (Real.exp ((x : ℝ) / (cfg.S : ℝ))) (expSmallAux cfg.S x j tlo thi lo hi n) := by
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hS_int : (0 : Int) < cfg.S := by exact_mod_cast hS
  set xr : ℝ := (x : ℝ) / (cfg.S : ℝ)
  have hxr_abs : |xr| ≤ 1 / 4 := by
    dsimp [xr]
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have hxR : (|x| : ℝ) * 4 ≤ (cfg.S : ℝ) := by exact_mod_cast hx
    linarith
  induction n generalizing j tlo thi lo hi with
  | zero =>
    unfold expSmallAux
    dsimp only
    unfold memIv
    set B : Int := max (max (-tlo) tlo) (max (-thi) thi)
    have ht_abs : |xr ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)| * (cfg.S : ℝ) ≤ (B : ℝ) := by
      have h1 : -(B : ℝ) ≤ (tlo : ℝ) := by
        have : -tlo ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
        have : (-(tlo : ℝ)) ≤ (B : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (thi : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
      have h3 : |xr ^ (j - 1) / (Nat.factorial (j - 1) : ℝ) * (cfg.S : ℝ)| ≤ (B : ℝ) :=
        abs_le.mpr ⟨h1.trans htlo, hthi.trans h2⟩
      rwa [abs_mul, abs_of_pos hS] at h3
    have htail := geom_tail_bound (abs_nonneg _) (real_hasSum_exp xr)
      (fun k => exp_term_decay hxr_abs j k hj)
    have hdiff : |Real.exp xr * (cfg.S : ℝ) -
        (∑ m ∈ Finset.range j, xr ^ m / (Nat.factorial m : ℝ)) * (cfg.S : ℝ)| ≤
        ((2 * B + 2 : Int) : ℝ) := by
      rw [← sub_mul, abs_mul, abs_of_pos hS]
      have h1 := mul_le_mul_of_nonneg_right htail hS.le
      push_cast; linarith
    have hd := abs_le.mp hdiff
    push_cast at hd
    constructor
    · push_cast; exact max_le (by positivity) (by linarith)
    · push_cast; linarith
  | succ n ih =>
    unfold expSmallAux
    dsimp only
    have hden_pos : (0 : Int) < (j : Nat) * cfg.S := mul_pos (by omega) hS_int
    have hterm_eq : xr ^ j / (Nat.factorial j : ℝ) * (cfg.S : ℝ) =
        (xr ^ (j - 1) / (Nat.factorial (j - 1) : ℝ) * (cfg.S : ℝ) * (x : ℝ)) / (((j : Nat) * cfg.S : Int) : ℝ) := by
      have hfac : (Nat.factorial j : ℝ) = (j : ℝ) * (Nat.factorial (j - 1) : ℝ) := by
        have hf : Nat.factorial j = j * Nat.factorial (j - 1) := by
          cases j with | zero => omega | succ m => simp [Nat.factorial_succ]
        exact_mod_cast hf
      have hpow : xr ^ j = xr ^ (j - 1) * xr := by
        cases j with | zero => omega | succ m => simp [pow_succ]
      have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf0 : (Nat.factorial (j - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hpow, hfac]; dsimp [xr]; push_cast; field_simp [hjR, hf0, hS.ne']
    have hstep_mem :
        ((if x ≥ 0 then (tlo * x) / ((j : Nat) * cfg.S) else (thi * x) / ((j : Nat) * cfg.S) : Int) : ℝ) ≤
          xr ^ j / (Nat.factorial j : ℝ) * (cfg.S : ℝ) ∧
        xr ^ j / (Nat.factorial j : ℝ) * (cfg.S : ℝ) ≤
          ((if x ≥ 0 then cdiv (thi * x) ((j : Nat) * cfg.S) else cdiv (tlo * x) ((j : Nat) * cfg.S) : Int) : ℝ) := by
      rw [hterm_eq]
      have hdenR : (0 : ℝ) < (((j : Nat) * cfg.S : Int) : ℝ) := by exact_mod_cast hden_pos
      by_cases hx0 : x ≥ 0
      · rw [ite_eq_left hx0, ite_eq_left hx0]
        have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
        constructor
        · exact (ediv_le_real_div (tlo * x) _ hden_pos).trans
            (div_le_div_of_nonneg_right (by rw [Int.cast_mul]; exact mul_le_mul_of_nonneg_right htlo hxR) hdenR.le)
        · exact (div_le_div_of_nonneg_right (by rw [Int.cast_mul]; exact mul_le_mul_of_nonneg_right hthi hxR) hdenR.le).trans
            (real_div_le_cdiv (thi * x) _ hden_pos)
      · rw [ite_eq_right hx0, ite_eq_right hx0]
        have hxR : (x : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hx0)
        constructor
        · exact (ediv_le_real_div (thi * x) _ hden_pos).trans
            (div_le_div_of_nonneg_right (by rw [Int.cast_mul]; exact mul_le_mul_of_nonpos_right hthi hxR) hdenR.le)
        · exact (div_le_div_of_nonneg_right (by rw [Int.cast_mul]; exact mul_le_mul_of_nonpos_right htlo hxR) hdenR.le).trans
            (real_div_le_cdiv (tlo * x) _ hden_pos)
    apply ih (j + 1) (by omega)
      (if x ≥ 0 then (tlo * x) / ((j : Nat) * cfg.S) else (thi * x) / ((j : Nat) * cfg.S))
      (if x ≥ 0 then cdiv (thi * x) ((j : Nat) * cfg.S) else cdiv (tlo * x) ((j : Nat) * cfg.S))
      (lo + (if x ≥ 0 then (tlo * x) / ((j : Nat) * cfg.S) else (thi * x) / ((j : Nat) * cfg.S)))
      (hi + (if x ≥ 0 then cdiv (thi * x) ((j : Nat) * cfg.S) else cdiv (tlo * x) ((j : Nat) * cfg.S)))
    · simpa using hstep_mem.1
    · simpa using hstep_mem.2
    · rw [Finset.sum_range_succ, add_mul, Int.cast_add]; linarith [hstep_mem.1]
    · rw [Finset.sum_range_succ, add_mul, Int.cast_add]; linarith [hstep_mem.2]

public theorem memIv_expSmallPt {cfg : IvCfg} (hc : cfg.Valid) {x : Int}
    (hx : |x| * 4 ≤ cfg.S) (nTerms : Nat) :
    memIv cfg (Real.exp ((x : ℝ) / (cfg.S : ℝ))) (expSmallPt cfg x nTerms) := by
  unfold expSmallPt
  exact expSmallAux_spec hc hx 1 le_rfl cfg.S cfg.S cfg.S cfg.S
    (by simp) (by simp) (by simp) (by simp) nTerms


end DavenportHeilbronnDBN
