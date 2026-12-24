module

public import DavenportHeilbronnDBN.IntervalArith
import all DavenportHeilbronnDBN.IntervalArith
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt
import DavenportHeilbronnDBN.AnalyticBounds


namespace DavenportHeilbronnDBN

public def memIv (cfg : IvCfg) (x : ℝ) (iv : Iv) : Prop :=
  (iv.1 : ℝ) ≤ x * (cfg.S : ℝ) ∧ x * (cfg.S : ℝ) ≤ (iv.2 : ℝ)

public def IvCfg.Valid (cfg : IvCfg) : Prop :=
  cfg.S = (2 : Int) ^ cfg.P ∧ cfg.S2 = cfg.S * cfg.S

public theorem IvCfg.valid_mk (p : Nat) : (mkIvCfg p).Valid := by
  unfold Valid mkIvCfg
  dsimp only
  exact ⟨by rw [Int.shiftLeft_eq, one_mul], rfl⟩

public theorem ivCfg_S_pos {cfg : IvCfg} (hc : cfg.Valid) : (0 : ℝ) < (cfg.S : ℝ) := by
  rw [hc.1]; push_cast; positivity

public theorem ivCfg_S_eq_pow {cfg : IvCfg} (hc : cfg.Valid) : (cfg.S : ℝ) = (2 : ℝ) ^ cfg.P := by
  rw [hc.1]; push_cast; rfl

public theorem ediv_le_real_div (a b : Int) (hb : 0 < b) :
    ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmod : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
  have hdm : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have hle : (a / b) * b ≤ a := by linarith
  exact_mod_cast hle

public theorem real_div_le_cdiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : Int) : ℝ) := by
  unfold cdiv
  have h := ediv_le_real_div (-a) b hb
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

public theorem memIv_fromInt {cfg : IvCfg} (hc : cfg.Valid) (n : Int) :
    memIv cfg (n : ℝ) (ivFromInt cfg n) := by
  unfold memIv ivFromInt
  have hsh : (n <<< cfg.P : Int) = n * cfg.S := by rw [Int.shiftLeft_eq, hc.1]
  simp only [hsh, Int.cast_mul]
  exact ⟨le_rfl, le_rfl⟩

public theorem memIv_fromRat {cfg : IvCfg} (hc : cfg.Valid) (num den : Int) (hden : 0 < den) :
    memIv cfg ((num : ℝ) / (den : ℝ)) (ivFromRat cfg num den) := by
  unfold memIv ivFromRat
  have hsh : (num <<< cfg.P : Int) = num * cfg.S := by rw [Int.shiftLeft_eq, hc.1]
  dsimp only
  rw [hsh]
  have h1 := ediv_le_real_div (num * cfg.S) den hden
  have h2 := real_div_le_cdiv (num * cfg.S) den hden
  have heq : ((num * cfg.S : Int) : ℝ) / (den : ℝ) = (num : ℝ) / (den : ℝ) * (cfg.S : ℝ) := by
    push_cast; ring
  rw [heq] at h1 h2
  exact ⟨h1, h2⟩

public theorem memIv_add {cfg : IvCfg} {x y : ℝ} {a b : Iv}
    (ha : memIv cfg x a) (hb : memIv cfg y b) :
    memIv cfg (x + y) (ivAdd a b) := by
  unfold ivAdd; unfold memIv at ha hb ⊢
  push_cast
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

public theorem memIv_sub {cfg : IvCfg} {x y : ℝ} {a b : Iv}
    (ha : memIv cfg x a) (hb : memIv cfg y b) :
    memIv cfg (x - y) (ivSub a b) := by
  unfold ivSub; unfold memIv at ha hb ⊢
  push_cast
  exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

public theorem memIv_neg {cfg : IvCfg} {x : ℝ} {a : Iv} (ha : memIv cfg x a) :
    memIv cfg (-x) (ivNeg a) := by
  unfold ivNeg; unfold memIv at ha ⊢
  push_cast
  exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

public theorem memIv_mulInt {cfg : IvCfg} {x : ℝ} {a : Iv} (ha : memIv cfg x a) (k : Int) :
    memIv cfg (x * (k : ℝ)) (ivMulInt a k) := by
  unfold ivMulInt; unfold memIv at ha ⊢
  by_cases hk : k ≥ 0
  · rw [ite_eq_left hk]
    have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only; push_cast
    exact ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
  · rw [ite_eq_right hk]
    have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    dsimp only; push_cast
    exact ⟨by nlinarith [ha.2], by nlinarith [ha.1]⟩

public theorem memIv_divInt {cfg : IvCfg} {x : ℝ} {a : Iv} (ha : memIv cfg x a)
    {k : Int} (hk : k ≠ 0) :
    memIv cfg (x / (k : ℝ)) (ivDivInt a k) := by
  unfold ivDivInt; unfold memIv at ha ⊢
  by_cases hpos : k > 0
  · rw [ite_eq_left hpos]
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hpos
    dsimp only
    have h1 := ediv_le_real_div a.1 k hpos
    have h2 := real_div_le_cdiv a.2 k hpos
    have hdiv1 : (a.1 : ℝ) / (k : ℝ) ≤ x / (k : ℝ) * (cfg.S : ℝ) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right ha.1 hkR.le
    have hdiv2 : x / (k : ℝ) * (cfg.S : ℝ) ≤ (a.2 : ℝ) / (k : ℝ) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right ha.2 hkR.le
    exact ⟨h1.trans hdiv1, hdiv2.trans h2⟩
  · rw [ite_eq_right hpos]
    have hneg : k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk
    rw [ite_eq_left hneg]
    have hnk : 0 < -k := neg_pos.mpr hneg
    have hnkR : (0 : ℝ) < ((-k : Int) : ℝ) := by exact_mod_cast hnk
    dsimp only; push_cast
    have h1 := real_div_le_cdiv a.2 (-k) hnk
    have h2 := ediv_le_real_div a.1 (-k) hnk
    have heq : x / (k : ℝ) * (cfg.S : ℝ) = -(x * (cfg.S : ℝ) / ((-k : Int) : ℝ)) := by
      push_cast; field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk]
    rw [heq]
    have hd1 : x * (cfg.S : ℝ) / ((-k : Int) : ℝ) ≤ (a.2 : ℝ) / ((-k : Int) : ℝ) :=
      div_le_div_of_nonneg_right ha.2 hnkR.le
    have hd2 : (a.1 : ℝ) / ((-k : Int) : ℝ) ≤ x * (cfg.S : ℝ) / ((-k : Int) : ℝ) :=
      div_le_div_of_nonneg_right ha.1 hnkR.le
    exact ⟨by linarith [hd1.trans h1], by linarith [h2.trans hd2]⟩

public theorem memIv_widen {cfg : IvCfg} {x : ℝ} {a : Iv} {rad : Int}
    (ha : memIv cfg x a) (hrad : 0 ≤ rad) :
    memIv cfg x (ivWiden a rad) := by
  unfold ivWiden; unfold memIv at ha ⊢
  have hrR : (0 : ℝ) ≤ (rad : ℝ) := by exact_mod_cast hrad
  push_cast
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

public theorem memIv_widen_err {cfg : IvCfg} (hc : cfg.Valid) {x y : ℝ} {a : Iv} {rad : Int}
    (ha : memIv cfg x a) (herr : |x - y| * (cfg.S : ℝ) ≤ (rad : ℝ)) :
    memIv cfg y (ivWiden a rad) := by
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  unfold ivWiden; unfold memIv at ha ⊢
  have h1 : |(x - y) * (cfg.S : ℝ)| ≤ (rad : ℝ) := by
    rwa [abs_mul, abs_of_pos hS]
  have h2 := abs_le.mp h1
  push_cast
  exact ⟨by linarith [ha.1, h2.2], by linarith [ha.2, h2.1]⟩

public theorem memIv_mul {cfg : IvCfg} (hc : cfg.Valid) {x y : ℝ} {a b : Iv}
    (ha : memIv cfg x a) (hb : memIv cfg y b) :
    memIv cfg (x * y) (ivMul cfg a b) := by
  unfold ivMul; unfold memIv at ha hb ⊢
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hS_int : 0 < cfg.S := by exact_mod_cast hS
  dsimp only
  set xS := x * (cfg.S : ℝ)
  set yS := y * (cfg.S : ℝ)
  have hprod_lo : ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) : Int) : ℝ) ≤ xS * yS := by
    push_cast
    have h1 : min (min ((a.1 : ℝ) * (b.1 : ℝ)) ((a.1 : ℝ) * (b.2 : ℝ)))
        (min ((a.2 : ℝ) * (b.1 : ℝ)) ((a.2 : ℝ) * (b.2 : ℝ))) ≤ xS * yS := by
      by_cases hy : 0 ≤ yS
      · have hxa : (a.1 : ℝ) * yS ≤ xS * yS := mul_le_mul_of_nonneg_right ha.1 hy
        by_cases ha1 : 0 ≤ (a.1 : ℝ)
        · have hab : (a.1 : ℝ) * (b.1 : ℝ) ≤ (a.1 : ℝ) * yS := mul_le_mul_of_nonneg_left hb.1 ha1
          exact (le_trans (min_le_left _ _) (min_le_left _ _)).trans (hab.trans hxa)
        · have hab : (a.1 : ℝ) * (b.2 : ℝ) ≤ (a.1 : ℝ) * yS := mul_le_mul_of_nonpos_left hb.2 (le_of_not_ge ha1)
          exact (le_trans (min_le_left _ _) (min_le_right _ _)).trans (hab.trans hxa)
      · have hxa : (a.2 : ℝ) * yS ≤ xS * yS := mul_le_mul_of_nonpos_right ha.2 (le_of_not_ge hy)
        by_cases ha2 : 0 ≤ (a.2 : ℝ)
        · have hab : (a.2 : ℝ) * (b.1 : ℝ) ≤ (a.2 : ℝ) * yS := mul_le_mul_of_nonneg_left hb.1 ha2
          exact (le_trans (min_le_right _ _) (min_le_left _ _)).trans (hab.trans hxa)
        · have hab : (a.2 : ℝ) * (b.2 : ℝ) ≤ (a.2 : ℝ) * yS := mul_le_mul_of_nonpos_left hb.2 (le_of_not_ge ha2)
          exact (le_trans (min_le_right _ _) (min_le_right _ _)).trans (hab.trans hxa)
    exact h1
  have hprod_hi : xS * yS ≤ ((max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) : Int) : ℝ) := by
    push_cast
    by_cases hy : 0 ≤ yS
    · have hxa : xS * yS ≤ (a.2 : ℝ) * yS := mul_le_mul_of_nonneg_right ha.2 hy
      by_cases ha2 : 0 ≤ (a.2 : ℝ)
      · have hab : (a.2 : ℝ) * yS ≤ (a.2 : ℝ) * (b.2 : ℝ) := mul_le_mul_of_nonneg_left hb.2 ha2
        exact (hxa.trans hab).trans (le_trans (le_max_right _ _) (le_max_right _ _))
      · have hab : (a.2 : ℝ) * yS ≤ (a.2 : ℝ) * (b.1 : ℝ) := mul_le_mul_of_nonpos_left hb.1 (le_of_not_ge ha2)
        exact (hxa.trans hab).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hxa : xS * yS ≤ (a.1 : ℝ) * yS := mul_le_mul_of_nonpos_right ha.1 (le_of_not_ge hy)
      by_cases ha1 : 0 ≤ (a.1 : ℝ)
      · have hab : (a.1 : ℝ) * yS ≤ (a.1 : ℝ) * (b.2 : ℝ) := mul_le_mul_of_nonneg_left hb.2 ha1
        exact (hxa.trans hab).trans (le_trans (le_max_right _ _) (le_max_left _ _))
      · have hab : (a.1 : ℝ) * yS ≤ (a.1 : ℝ) * (b.1 : ℝ) := mul_le_mul_of_nonpos_left hb.1 (le_of_not_ge ha1)
        exact (hxa.trans hab).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hxy : x * y * (cfg.S : ℝ) = (xS * yS) / (cfg.S : ℝ) := by
    dsimp [xS, yS]; field_simp [hS.ne']
  rw [hxy]
  exact ⟨(ediv_le_real_div _ cfg.S hS_int).trans (div_le_div_of_nonneg_right hprod_lo hS.le),
         (div_le_div_of_nonneg_right hprod_hi hS.le).trans (real_div_le_cdiv _ cfg.S hS_int)⟩

public theorem memIv_sqr {cfg : IvCfg} (hc : cfg.Valid) {x : ℝ} {a : Iv}
    (ha : memIv cfg x a) :
    memIv cfg (x ^ 2) (ivSqr cfg a) := by
  unfold ivSqr; unfold memIv at ha ⊢
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hS_int : 0 < cfg.S := by exact_mod_cast hS
  have hxsq : x ^ 2 * (cfg.S : ℝ) = (x * (cfg.S : ℝ)) * (x * (cfg.S : ℝ)) / (cfg.S : ℝ) := by
    field_simp [hS.ne']
  by_cases h1 : a.1 ≥ 0
  · rw [ite_eq_left h1]; dsimp only; rw [hxsq]
    have ha1R : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast h1
    have hlo : ((a.1 * a.1 : Int) : ℝ) ≤ (x * (cfg.S : ℝ)) * (x * (cfg.S : ℝ)) := by
      push_cast; nlinarith [ha.1]
    have hhi : (x * (cfg.S : ℝ)) * (x * (cfg.S : ℝ)) ≤ ((a.2 * a.2 : Int) : ℝ) := by
      push_cast; nlinarith [ha.1, ha.2]
    exact ⟨(ediv_le_real_div _ cfg.S hS_int).trans (div_le_div_of_nonneg_right hlo hS.le),
           (div_le_div_of_nonneg_right hhi hS.le).trans (real_div_le_cdiv _ cfg.S hS_int)⟩
  · rw [ite_eq_right h1]
    by_cases h2 : a.2 ≤ 0
    · rw [ite_eq_left h2]; dsimp only; rw [hxsq]
      have ha2R : (a.2 : ℝ) ≤ 0 := by exact_mod_cast h2
      have hlo : ((a.2 * a.2 : Int) : ℝ) ≤ (x * (cfg.S : ℝ)) * (x * (cfg.S : ℝ)) := by
        push_cast; nlinarith [ha.2]
      have hhi : (x * (cfg.S : ℝ)) * (x * (cfg.S : ℝ)) ≤ ((a.1 * a.1 : Int) : ℝ) := by
        push_cast; nlinarith [ha.1, ha.2]
      exact ⟨(ediv_le_real_div _ cfg.S hS_int).trans (div_le_div_of_nonneg_right hlo hS.le),
             (div_le_div_of_nonneg_right hhi hS.le).trans (real_div_le_cdiv _ cfg.S hS_int)⟩
    · rw [ite_eq_right h2]; dsimp only; rw [hxsq]
      set m : Int := max (-a.1) a.2
      have hm1 : -(m : ℝ) ≤ (a.1 : ℝ) := by
        have : -a.1 ≤ m := le_max_left _ _
        have : (-(a.1 : ℝ)) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      have hm2 : (a.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right (-a.1) a.2)
      have hhi : (x * (cfg.S : ℝ)) * (x * (cfg.S : ℝ)) ≤ ((m * m : Int) : ℝ) := by
        push_cast; nlinarith [ha.1, ha.2]
      exact ⟨by simp; exact div_nonneg (mul_self_nonneg _) hS.le,
             (div_le_div_of_nonneg_right hhi hS.le).trans (real_div_le_cdiv _ cfg.S hS_int)⟩

public theorem memIv_abs {cfg : IvCfg} (hc : cfg.Valid) {x : ℝ} {a : Iv} (ha : memIv cfg x a) :
    memIv cfg |x| (ivAbs a) := by
  unfold ivAbs; unfold memIv at ha ⊢
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  by_cases h1 : a.1 ≥ 0
  · rw [ite_eq_left h1]
    have ha1 : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast h1
    have hx : 0 ≤ x := by nlinarith [ha.1]
    rwa [abs_of_nonneg hx]
  · rw [ite_eq_right h1]
    by_cases h2 : a.2 ≤ 0
    · rw [ite_eq_left h2]; dsimp only; push_cast
      have ha2 : (a.2 : ℝ) ≤ 0 := by exact_mod_cast h2
      have hx : x ≤ 0 := by nlinarith [ha.2]
      rw [abs_of_nonpos hx]; exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
    · rw [ite_eq_right h2]; dsimp only; push_cast
      constructor
      · positivity
      · rw [show |x| * (cfg.S : ℝ) = |x * (cfg.S : ℝ)| by rw [abs_mul, abs_of_pos hS]]
        rw [abs_le]
        exact ⟨by linarith [le_max_left (-(a.1 : ℝ)) (a.2 : ℝ), ha.1],
               by linarith [le_max_right (-(a.1 : ℝ)) (a.2 : ℝ), ha.2]⟩

public theorem memIv_inv {cfg : IvCfg} (hc : cfg.Valid) {x : ℝ} {b : Iv}
    (hb : memIv cfg x b) (hnz : ivNonZero b = true) :
    memIv cfg x⁻¹ (ivInv cfg b) := by
  unfold ivInv; unfold memIv at hb ⊢
  unfold ivNonZero at hnz
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hS2 : (cfg.S2 : ℝ) = (cfg.S : ℝ) * (cfg.S : ℝ) := by rw [hc.2]; push_cast; rfl
  by_cases hpos : b.1 > 0
  · rw [ite_eq_left hpos]; dsimp only
    have hb1 : (0 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hpos
    have hb12 : b.1 ≤ b.2 := by exact_mod_cast (hb.1.trans hb.2)
    have hb2_int : 0 < b.2 := lt_of_lt_of_le hpos hb12
    have hb2 : (0 : ℝ) < (b.2 : ℝ) := by exact_mod_cast hb2_int
    have hx : 0 < x := by nlinarith [hb.1]
    have hlo : (cfg.S2 : ℝ) / (b.2 : ℝ) ≤ x⁻¹ * (cfg.S : ℝ) := by
      rw [hS2, div_le_iff₀ hb2]
      have : (cfg.S : ℝ) * (cfg.S : ℝ) = x⁻¹ * (cfg.S : ℝ) * (x * (cfg.S : ℝ)) := by
        field_simp [hx.ne']
      rw [this]; exact mul_le_mul_of_nonneg_left hb.2 (by positivity)
    have hhi : x⁻¹ * (cfg.S : ℝ) ≤ (cfg.S2 : ℝ) / (b.1 : ℝ) := by
      rw [hS2, le_div_iff₀ hb1]
      have : (cfg.S : ℝ) * (cfg.S : ℝ) = x⁻¹ * (cfg.S : ℝ) * (x * (cfg.S : ℝ)) := by
        field_simp [hx.ne']
      rw [this]; exact mul_le_mul_of_nonneg_left hb.1 (by positivity)
    exact ⟨(ediv_le_real_div cfg.S2 b.2 hb2_int).trans hlo,
           hhi.trans (real_div_le_cdiv cfg.S2 b.1 hpos)⟩
  · rw [ite_eq_right hpos]
    have hneg : b.2 < 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnz
      exact hnz.resolve_left hpos
    rw [ite_eq_left hneg]; dsimp only; push_cast
    have hb12 : b.1 ≤ b.2 := by exact_mod_cast (hb.1.trans hb.2)
    have hnb2_int : 0 < -b.2 := by omega
    have hnb1_int : 0 < -b.1 := by omega
    have hnb2 : (0 : ℝ) < ((-b.2 : Int) : ℝ) := by exact_mod_cast hnb2_int
    have hnb1 : (0 : ℝ) < ((-b.1 : Int) : ℝ) := by exact_mod_cast hnb1_int
    have hx : x < 0 := by
      have : (b.2 : ℝ) < 0 := by exact_mod_cast hneg
      nlinarith [hb.2]
    have h1 := real_div_le_cdiv cfg.S2 (-b.2) hnb2_int
    have h2 := ediv_le_real_div cfg.S2 (-b.1) hnb1_int
    have hlo : -x⁻¹ * (cfg.S : ℝ) ≤ (cfg.S2 : ℝ) / ((-b.2 : Int) : ℝ) := by
      rw [hS2, le_div_iff₀ hnb2]
      have : (cfg.S : ℝ) * (cfg.S : ℝ) = (-x⁻¹ * (cfg.S : ℝ)) * (-(x * (cfg.S : ℝ))) := by
        field_simp [hx.ne]
      rw [this]
      have : ((-b.2 : Int) : ℝ) ≤ -(x * (cfg.S : ℝ)) := by push_cast; linarith [hb.2]
      exact mul_le_mul_of_nonneg_left this (by
        have : 0 < -x⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hx)
        positivity)
    have hhi : (cfg.S2 : ℝ) / ((-b.1 : Int) : ℝ) ≤ -x⁻¹ * (cfg.S : ℝ) := by
      rw [hS2, div_le_iff₀ hnb1]
      have : (cfg.S : ℝ) * (cfg.S : ℝ) = (-x⁻¹ * (cfg.S : ℝ)) * (-(x * (cfg.S : ℝ))) := by
        field_simp [hx.ne]
      rw [this]
      have : -(x * (cfg.S : ℝ)) ≤ ((-b.1 : Int) : ℝ) := by push_cast; linarith [hb.1]
      exact mul_le_mul_of_nonneg_left this (by
        have : 0 < -x⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hx)
        positivity)
    exact ⟨by linarith [hlo.trans h1], by linarith [h2.trans hhi]⟩

public theorem memIv_div {cfg : IvCfg} (hc : cfg.Valid) {x y : ℝ} {a b : Iv}
    (ha : memIv cfg x a) (hb : memIv cfg y b) (hnz : ivNonZero b = true) :
    memIv cfg (x / y) (ivDiv cfg a b) := by
  rw [div_eq_mul_inv]
  exact memIv_mul hc ha (memIv_inv hc hb hnz)

public theorem memIv_pow2Sqr {cfg : IvCfg} (hc : cfg.Valid) (k : Nat) {x : ℝ} {a : Iv}
    (ha : memIv cfg x a) :
    memIv cfg (x ^ (2 ^ k)) (ivPow2Sqr cfg k a) := by
  induction k generalizing x a with
  | zero => simpa [ivPow2Sqr] using ha
  | succ k ih =>
    unfold ivPow2Sqr
    have h2 : x ^ (2 ^ (k + 1)) = (x ^ 2) ^ (2 ^ k) := by
      rw [← pow_mul, pow_succ']
    rw [h2]
    exact ih (memIv_sqr hc ha)

public def memCIv (cfg : IvCfg) (z : ℂ) (re im : Iv) : Prop :=
  memIv cfg z.re re ∧ memIv cfg z.im im

public theorem memIv_cAbs {cfg : IvCfg} (hc : cfg.Valid) {z : ℂ} {re im : Iv}
    (hz : memCIv cfg z re im) :
    memIv cfg ‖z‖ (ivCAbs re im) := by
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hra := memIv_abs hc hz.1
  have hia := memIv_abs hc hz.2
  unfold ivCAbs
  dsimp only
  set ra := ivAbs re
  set ia := ivAbs im
  have hra_nn : (0 : Int) ≤ ra.1 := by
    dsimp [ra, ivAbs]
    split_ifs <;> omega
  have hia_nn : (0 : Int) ≤ ia.1 := by
    dsimp [ia, ivAbs]
    split_ifs <;> omega
  have hra12 : ra.1 ≤ ra.2 := by exact_mod_cast (hra.1.trans hra.2)
  have hia12 : ia.1 ≤ ia.2 := by exact_mod_cast (hia.1.trans hia.2)
  have hsumLo_nn : 0 ≤ ra.1 * ra.1 + ia.1 * ia.1 := by nlinarith
  have hsumHi_nn : 0 ≤ ra.2 * ra.2 + ia.2 * ia.2 := by nlinarith
  have hnorm_sq : (‖z‖ * (cfg.S : ℝ)) ^ 2 = (|z.re| * (cfg.S : ℝ)) ^ 2 + (|z.im| * (cfg.S : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
  have hlo_sq : ((ra.1 * ra.1 + ia.1 * ia.1).toNat : ℝ) ≤ (‖z‖ * (cfg.S : ℝ)) ^ 2 := by
    have hcast : ((ra.1 * ra.1 + ia.1 * ia.1).toNat : ℝ) = ((ra.1 * ra.1 + ia.1 * ia.1 : Int) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hsumLo_nn]
    rw [hcast, hnorm_sq]; push_cast
    have h1 : (0 : ℝ) ≤ (ra.1 : ℝ) := by exact_mod_cast hra_nn
    have h2 : (0 : ℝ) ≤ (ia.1 : ℝ) := by exact_mod_cast hia_nn
    nlinarith [hra.1, hia.1]
  have hhi_sq : (‖z‖ * (cfg.S : ℝ)) ^ 2 ≤ ((ra.2 * ra.2 + ia.2 * ia.2).toNat : ℝ) := by
    have hcast : ((ra.2 * ra.2 + ia.2 * ia.2).toNat : ℝ) = ((ra.2 * ra.2 + ia.2 * ia.2 : Int) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hsumHi_nn]
    rw [hcast, hnorm_sq]; push_cast
    have h1 : (0 : ℝ) ≤ (ra.1 : ℝ) := by exact_mod_cast hra_nn
    have h2 : (0 : ℝ) ≤ (ia.1 : ℝ) := by exact_mod_cast hia_nn
    nlinarith [hra.1, hra.2, hia.1, hia.2]
  unfold memIv
  constructor
  · have h1 : isqrtNat (ra.1 * ra.1 + ia.1 * ia.1).toNat * isqrtNat (ra.1 * ra.1 + ia.1 * ia.1).toNat ≤
        (ra.1 * ra.1 + ia.1 * ia.1).toNat := Nat.sqrt_le _
    have h2 : ((isqrtNat (ra.1 * ra.1 + ia.1 * ia.1).toNat : Nat) : ℝ) ^ 2 ≤ (‖z‖ * (cfg.S : ℝ)) ^ 2 := by
      have : ((isqrtNat (ra.1 * ra.1 + ia.1 * ia.1).toNat : Nat) : ℝ) ^ 2 ≤
          ((ra.1 * ra.1 + ia.1 * ia.1).toNat : ℝ) := by rw [sq]; exact_mod_cast h1
      exact this.trans hlo_sq
    have hnn1 : 0 ≤ ((isqrtNat (ra.1 * ra.1 + ia.1 * ia.1).toNat : Nat) : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ ‖z‖ * (cfg.S : ℝ) := by positivity
    simpa [Int.cast_natCast] using (by nlinarith : ((isqrtNat (ra.1 * ra.1 + ia.1 * ia.1).toNat : Nat) : ℝ) ≤ ‖z‖ * (cfg.S : ℝ))
  · have hceil : ∀ n : Nat, n ≤ isqrtCeilNat n * isqrtCeilNat n := fun n => by
      unfold isqrtCeilNat; dsimp only; split
      · rename_i h; exact le_of_eq (beq_iff_eq.mp h).symm
      · exact le_of_lt (Nat.lt_succ_sqrt n)
    have h2 : (‖z‖ * (cfg.S : ℝ)) ^ 2 ≤ ((isqrtCeilNat (ra.2 * ra.2 + ia.2 * ia.2).toNat : Nat) : ℝ) ^ 2 := by
      have : ((ra.2 * ra.2 + ia.2 * ia.2).toNat : ℝ) ≤
          ((isqrtCeilNat (ra.2 * ra.2 + ia.2 * ia.2).toNat : Nat) : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast hceil _
      exact hhi_sq.trans this
    have hnn1 : 0 ≤ ‖z‖ * (cfg.S : ℝ) := by positivity
    have hnn2 : 0 ≤ ((isqrtCeilNat (ra.2 * ra.2 + ia.2 * ia.2).toNat : Nat) : ℝ) := Nat.cast_nonneg _
    simpa [Int.cast_natCast] using (by nlinarith : ‖z‖ * (cfg.S : ℝ) ≤ ((isqrtCeilNat (ra.2 * ra.2 + ia.2 * ia.2).toNat : Nat) : ℝ))

end DavenportHeilbronnDBN
