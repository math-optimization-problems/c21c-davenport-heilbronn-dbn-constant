module

public import DavenportHeilbronnDBN.AnalyticBounds
import all DavenportHeilbronnDBN.AnalyticBounds
import all DavenportHeilbronnDBN.ThetaSym
public import DavenportHeilbronnDBN.EvalOps
import all DavenportHeilbronnDBN.EvalOps
public import DavenportHeilbronnDBN.EvalConst
import all DavenportHeilbronnDBN.EvalConst
public import DavenportHeilbronnDBN.EvalSlice0
import all DavenportHeilbronnDBN.EvalSlice0
public import DavenportHeilbronnDBN.EvalSlice1
import all DavenportHeilbronnDBN.EvalSlice1
public import DavenportHeilbronnDBN.EvalSlice2
import all DavenportHeilbronnDBN.EvalSlice2
public import DavenportHeilbronnDBN.EvalSlice3
import all DavenportHeilbronnDBN.EvalSlice3
public import DavenportHeilbronnDBN.EvalSlice4
import all DavenportHeilbronnDBN.EvalSlice4
public import DavenportHeilbronnDBN.IntervalTranscendental
import all DavenportHeilbronnDBN.IntervalSound
import all DavenportHeilbronnDBN.IntervalArith


namespace DavenportHeilbronnDBN

open Complex Real


private theorem cdiv_le_of_mul_le {a b q : Int} (hb : 0 < b) (h : a ≤ q * b) :
    cdiv a b ≤ q := by
  unfold cdiv
  have h1 : -q * b ≤ -a := by linarith
  have h2 : -q ≤ (-a) / b := (Int.le_ediv_iff_mul_le hb).mpr h1
  omega

private theorem expSmallAux_bounds (S x : Int) (hS : 0 < S) (hx0 : 0 ≤ x) (hx : 2 * x ≤ S)
    (j : Nat) (hj : 1 ≤ j) (tlo thi lo hi : Int) (htlo0 : 0 ≤ tlo) (htle : tlo ≤ thi) (n : Nat) :
    0 ≤ (expSmallAux S x j tlo thi lo hi n).1 ∧
      (expSmallAux S x j tlo thi lo hi n).2 ≤ hi + 2 * thi + 3 * (n : Int) + 2 := by
  induction n generalizing j tlo thi lo hi with
  | zero =>
    unfold expSmallAux
    dsimp only
    constructor
    · exact le_max_left 0 _
    · have hmtlo : max (-tlo) tlo = tlo := max_eq_right (by omega)
      have hmthi : max (-thi) thi = thi := max_eq_right (by omega)
      have hmax : max tlo thi = thi := max_eq_right htle
      rw [hmtlo, hmthi, hmax]; omega
  | succ n ih =>
    unfold expSmallAux
    dsimp only
    simp only [ge_iff_le, hx0, ↓reduceIte]
    set den : Int := (j : Nat) * S
    have hden : 0 < den := mul_pos (by exact_mod_cast hj) hS
    have hnlo0 : 0 ≤ (tlo * x) / den := Int.ediv_nonneg (mul_nonneg htlo0 hx0) hden.le
    have htx_le : tlo * x ≤ thi * x := mul_le_mul_of_nonneg_right htle hx0
    have hnlo_le : (tlo * x) / den ≤ cdiv (thi * x) den := by
      have h1 : (tlo * x) / den ≤ (thi * x) / den := Int.ediv_le_ediv hden htx_le
      have h2 : (thi * x) / den ≤ cdiv (thi * x) den := by
        unfold cdiv
        have hd1 := Int.mul_ediv_add_emod (thi * x) den
        have hd2 := Int.mul_ediv_add_emod (-(thi * x)) den
        have hm1 := Int.emod_nonneg (thi * x) hden.ne'
        have hm2 := Int.emod_nonneg (-(thi * x)) hden.ne'
        have hm3 := Int.emod_lt_of_pos (thi * x) hden
        have hm4 := Int.emod_lt_of_pos (-(thi * x)) hden
        nlinarith
      exact h1.trans h2
    have hnhi_le : cdiv (thi * x) den ≤ thi / 2 + 1 := by
      apply cdiv_le_of_mul_le hden
      have h1 : 2 * (thi * x) ≤ thi * den := by
        dsimp [den]
        have hj1 : (1 : Int) ≤ (j : Int) := by exact_mod_cast hj
        have hthi0 : 0 ≤ thi := htlo0.trans htle
        have hSj : S ≤ (j : Int) * S := by nlinarith
        nlinarith
      have h2 : thi ≤ 2 * (thi / 2 + 1) := by omega
      nlinarith
    have hrec := ih (j + 1) (by omega) ((tlo * x) / den) (cdiv (thi * x) den)
      (lo + (tlo * x) / den) (hi + cdiv (thi * x) den) hnlo0 hnlo_le
    refine ⟨hrec.1, hrec.2.trans ?_⟩
    push_cast; omega

private theorem expSmallPt_bounds {cfg : IvCfg} (hc : cfg.Valid) (hS16 : 65536 ≤ cfg.S)
    {x : Int} (hx0 : 0 ≤ x) (hx : x ≤ cfg.S / 32 + 1) {nTerms : Nat} (hn1 : 1 ≤ nTerms) (hn128 : nTerms ≤ 128) :
    0 ≤ (expSmallPt cfg x nTerms).1 ∧ 0 ≤ (expSmallPt cfg x nTerms).2 ∧
      ((expSmallPt cfg x nTerms).2 : ℝ) ≤ (111 / 100 : ℝ) * (cfg.S : ℝ) := by
  cases nTerms with
  | zero => omega
  | succ m =>
    unfold expSmallPt expSmallAux
    dsimp only
    simp only [ge_iff_le, hx0, ↓reduceIte, Nat.cast_one, one_mul]
    have hSpos : 0 < cfg.S := by
      have := ivCfg_S_pos hc; exact_mod_cast this
    have hSx : (cfg.S * x) / cfg.S = x := Int.mul_ediv_cancel_left x hSpos.ne'
    have hSxc : cdiv (cfg.S * x) cfg.S = x := by
      unfold cdiv
      rw [show -(cfg.S * x) = cfg.S * (-x) by ring, Int.mul_ediv_cancel_left (-x) hSpos.ne', neg_neg]
    rw [hSx, hSxc]
    have hrec := expSmallAux_bounds cfg.S x hSpos hx0 (by omega) 2 (by omega) x x (cfg.S + x) (cfg.S + x) hx0 le_rfl m
    have hhi0 : 0 ≤ (expSmallAux cfg.S x 2 x x (cfg.S + x) (cfg.S + x) m).2 := by
      have haux : ∀ (j : Nat) (tlo thi lo hi : Int) (n : Nat),
          1 ≤ j → 0 ≤ tlo → tlo ≤ thi → 0 ≤ hi → 0 ≤ (expSmallAux cfg.S x j tlo thi lo hi n).2 := by
        intro j tlo thi lo hi n
        induction n generalizing j tlo thi lo hi with
        | zero =>
          intro _ ht0 htl hhi0; unfold expSmallAux; dsimp only
          have : 0 ≤ max (max (-tlo) tlo) (max (-thi) thi) :=
            le_trans (by omega : 0 ≤ thi) (le_trans (le_max_right _ _) (le_max_right _ _))
          omega
        | succ n ihn =>
          intro hj ht0 htl hhi0; unfold expSmallAux; dsimp only
          simp only [ge_iff_le, hx0, ↓reduceIte]
          set den : Int := (j : Nat) * cfg.S
          have hden : 0 < den := mul_pos (by exact_mod_cast hj) hSpos
          have hnlo0 : 0 ≤ (tlo * x) / den := Int.ediv_nonneg (mul_nonneg ht0 hx0) hden.le
          have hle : (tlo * x) / den ≤ cdiv (thi * x) den := by
            have h1 : (tlo * x) / den ≤ (thi * x) / den := Int.ediv_le_ediv hden (mul_le_mul_of_nonneg_right htl hx0)
            have h2 : (thi * x) / den ≤ cdiv (thi * x) den := by
              unfold cdiv
              have hd1 := Int.mul_ediv_add_emod (thi * x) den
              have hd2 := Int.mul_ediv_add_emod (-(thi * x)) den
              have hm1 := Int.emod_nonneg (thi * x) hden.ne'
              have hm2 := Int.emod_nonneg (-(thi * x)) hden.ne'
              have hm3 := Int.emod_lt_of_pos (thi * x) hden
              have hm4 := Int.emod_lt_of_pos (-(thi * x)) hden
              nlinarith
            exact h1.trans h2
          exact ihn (j + 1) _ _ _ _ (by omega) hnlo0 hle (by omega)
      exact haux 2 x x (cfg.S + x) (cfg.S + x) m (by omega) hx0 le_rfl (by omega)
    refine ⟨hrec.1, hhi0, ?_⟩
    have hhi : (expSmallAux cfg.S x 2 x x (cfg.S + x) (cfg.S + x) m).2 ≤
        cfg.S + 3 * (cfg.S / 32 + 1) + 383 := by
      have hm : (m : Int) ≤ 127 := by omega
      omega
    have hhiR : ((expSmallAux cfg.S x 2 x x (cfg.S + x) (cfg.S + x) m).2 : ℝ) ≤
        (cfg.S : ℝ) + 3 * ((cfg.S : ℝ) / 32 + 1) + 383 := by
      have hdiv : ((cfg.S / 32 : Int) : ℝ) ≤ (cfg.S : ℝ) / 32 := by
        have := ediv_le_real_div cfg.S 32 (by norm_num)
        simpa using this
      have h1 : ((expSmallAux cfg.S x 2 x x (cfg.S + x) (cfg.S + x) m).2 : ℝ) ≤
          (cfg.S : ℝ) + 3 * (((cfg.S / 32 : Int) : ℝ) + 1) + 383 := by exact_mod_cast hhi
      linarith
    have hS16R : (65536 : ℝ) ≤ (cfg.S : ℝ) := by exact_mod_cast hS16
    linarith

private theorem expShift_le (lim ax : Int) (m fuel k : Nat) (hax : (ax >>> m) ≤ lim)
    (hkm : k ≤ m) (hf : m - k ≤ fuel) :
    expShift lim ax fuel k ≤ m := by
  induction fuel generalizing k with
  | zero => unfold expShift; omega
  | succ f ih =>
    unfold expShift
    by_cases h : (ax >>> k) ≤ lim
    · simp [h, hkm]
    · simp only [h, ↓reduceIte]
      have hklt : k < m := by
        by_contra hge
        have hkeq : k = m := by omega
        subst hkeq; exact h hax
      exact ih (k + 1) (by omega) (by omega)

private theorem cfg_S_ge_65536 {cfg : IvCfg} (hc : cfg.Valid) (hP : 16 ≤ cfg.P) :
    65536 ≤ cfg.S := by
  rw [hc.1]
  have h1 : (2 : Int) ^ 16 ≤ (2 : Int) ^ cfg.P := pow_le_pow_right₀ (by norm_num) hP
  norm_num at h1; exact h1

private theorem cfg_S_div_32 {cfg : IvCfg} (hc : cfg.Valid) (hP : 16 ≤ cfg.P) :
    cfg.S = 32 * (cfg.S / 32) := by
  rw [hc.1]
  have hsplit : (2 : Int) ^ cfg.P = 32 * (2 : Int) ^ (cfg.P - 5) := by
    rw [show (32 : Int) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
  rw [hsplit, Int.mul_ediv_cancel_left _ (by norm_num)]

private theorem cfg_lim_big {cfg : IvCfg} (hc : cfg.Valid) (hP : 16 ≤ cfg.P) :
    (1000000000000000 : Int) * cfg.S ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := by
  have hSpos : 0 < cfg.S := by have := ivCfg_S_pos hc; exact_mod_cast this
  have hsh : cfg.S = 32 * (cfg.S >>> 5) := by
    rw [Int.shiftRight_eq_div_pow]
    have h32 : (((2 : ℕ) ^ 5 : ℕ) : Int) = 32 := by norm_num
    rw [h32]
    exact cfg_S_div_32 hc hP
  have hsh0 : 0 < cfg.S >>> 5 := by omega
  have h264 : (2 : Int) ^ 64 = 18446744073709551616 := by norm_num
  rw [h264]
  omega

private theorem int_shiftLeft_P {cfg : IvCfg} (hc : cfg.Valid) (n : Int) :
    (n <<< cfg.P) = n * cfg.S := by
  rw [hc.1, Int.shiftLeft_eq]

private theorem ivSqr_hi_bound {cfg : IvCfg} (hc : cfg.Valid) (hS16 : 65536 ≤ cfg.S)
    {a : Iv} {C : ℝ} (ha0 : 0 ≤ a.1) (ha2 : 0 ≤ a.2) (hC : 0 ≤ C) (haC : (a.2 : ℝ) ≤ C * (cfg.S : ℝ)) :
    0 ≤ (ivSqr cfg a).1 ∧ 0 ≤ (ivSqr cfg a).2 ∧ ((ivSqr cfg a).2 : ℝ) ≤ (C ^ 2 + 1 / 65536) * (cfg.S : ℝ) := by
  unfold ivSqr
  simp only [ge_iff_le, ha0, ↓reduceIte]
  have hSpos : 0 < cfg.S := by have := ivCfg_S_pos hc; exact_mod_cast this
  have hSR : (0 : ℝ) < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hS16R : (65536 : ℝ) ≤ (cfg.S : ℝ) := by exact_mod_cast hS16
  refine ⟨Int.ediv_nonneg (mul_nonneg ha0 ha0) hSpos.le, ?_, ?_⟩
  · have h1 : (a.2 * a.2) / cfg.S ≤ cdiv (a.2 * a.2) cfg.S := by
      unfold cdiv
      have hd1 := Int.mul_ediv_add_emod (a.2 * a.2) cfg.S
      have hd2 := Int.mul_ediv_add_emod (-(a.2 * a.2)) cfg.S
      have hm1 := Int.emod_nonneg (a.2 * a.2) hSpos.ne'
      have hm2 := Int.emod_nonneg (-(a.2 * a.2)) hSpos.ne'
      have hm3 := Int.emod_lt_of_pos (a.2 * a.2) hSpos
      have hm4 := Int.emod_lt_of_pos (-(a.2 * a.2)) hSpos
      nlinarith
    exact (Int.ediv_nonneg (mul_nonneg ha2 ha2) hSpos.le).trans h1
  · have hcdiv_le : (cdiv (a.2 * a.2) cfg.S : ℝ) ≤ (a.2 : ℝ) * (a.2 : ℝ) / (cfg.S : ℝ) + 1 := by
      have h1 : cdiv (a.2 * a.2) cfg.S ≤ (a.2 * a.2) / cfg.S + 1 := by
        unfold cdiv
        have hd1 := Int.mul_ediv_add_emod (a.2 * a.2) cfg.S
        have hd2 := Int.mul_ediv_add_emod (-(a.2 * a.2)) cfg.S
        have hm1 := Int.emod_nonneg (a.2 * a.2) hSpos.ne'
        have hm2 := Int.emod_nonneg (-(a.2 * a.2)) hSpos.ne'
        have hm3 := Int.emod_lt_of_pos (a.2 * a.2) hSpos
        have hm4 := Int.emod_lt_of_pos (-(a.2 * a.2)) hSpos
        nlinarith
      have h2 := ediv_le_real_div (a.2 * a.2) cfg.S hSpos
      have h1R : (cdiv (a.2 * a.2) cfg.S : ℝ) ≤ ((a.2 * a.2 / cfg.S : Int) : ℝ) + 1 := by exact_mod_cast h1
      push_cast at h2; linarith
    have ha2_nn : (0 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast ha2
    have ha2_sq : (a.2 : ℝ) * (a.2 : ℝ) ≤ C ^ 2 * (cfg.S : ℝ) * (cfg.S : ℝ) := by
      have := mul_le_mul haC haC ha2_nn (mul_nonneg hC hSR.le)
      linarith
    have hdiv_le : (a.2 : ℝ) * (a.2 : ℝ) / (cfg.S : ℝ) ≤ C ^ 2 * (cfg.S : ℝ) := by
      rw [div_le_iff₀ hSR]; linarith
    have h1_le : (1 : ℝ) ≤ (1 / 65536 : ℝ) * (cfg.S : ℝ) := by linarith
    linarith

private theorem ivPow2Sqr_le_eight {cfg : IvCfg} (hc : cfg.Valid) (hS16 : 65536 ≤ cfg.S)
    {a : Iv} (ha0 : 0 ≤ a.1) (ha2 : 0 ≤ a.2) (haC : (a.2 : ℝ) ≤ (111 / 100 : ℝ) * (cfg.S : ℝ))
    {k : Nat} (hk : k ≤ 8) :
    0 ≤ (ivPow2Sqr cfg k a).1 ∧ 0 ≤ (ivPow2Sqr cfg k a).2 ∧
      ((ivPow2Sqr cfg k a).2 : ℝ) ≤ (5000000000000 : ℝ) * (cfg.S : ℝ) := by
  have step := fun {b : Iv} {C : ℝ} (hb0 : 0 ≤ b.1) (hb2 : 0 ≤ b.2) (hC : 0 ≤ C) (hbC : (b.2 : ℝ) ≤ C * (cfg.S : ℝ)) =>
    ivSqr_hi_bound hc hS16 hb0 hb2 hC hbC
  have hSR : (0 : ℝ) ≤ (cfg.S : ℝ) := (ivCfg_S_pos hc).le
  have h1 := step ha0 ha2 (by norm_num) haC
  have h1' : ((ivSqr cfg a).2 : ℝ) ≤ (124 / 100 : ℝ) * (cfg.S : ℝ) := h1.2.2.trans (by nlinarith)
  have h2 := step h1.1 h1.2.1 (by norm_num) h1'
  have h2' : ((ivSqr cfg (ivSqr cfg a)).2 : ℝ) ≤ (154 / 100 : ℝ) * (cfg.S : ℝ) := h2.2.2.trans (by nlinarith)
  have h3 := step h2.1 h2.2.1 (by norm_num) h2'
  have h3' : ((ivSqr cfg _).2 : ℝ) ≤ (238 / 100 : ℝ) * (cfg.S : ℝ) := h3.2.2.trans (by nlinarith)
  have h4 := step h3.1 h3.2.1 (by norm_num) h3'
  have h4' : ((ivSqr cfg _).2 : ℝ) ≤ (57 / 10 : ℝ) * (cfg.S : ℝ) := h4.2.2.trans (by nlinarith)
  have h5 := step h4.1 h4.2.1 (by norm_num) h4'
  have h5' : ((ivSqr cfg _).2 : ℝ) ≤ (33 : ℝ) * (cfg.S : ℝ) := h5.2.2.trans (by nlinarith)
  have h6 := step h5.1 h5.2.1 (by norm_num) h5'
  have h6' : ((ivSqr cfg _).2 : ℝ) ≤ (1090 : ℝ) * (cfg.S : ℝ) := h6.2.2.trans (by nlinarith)
  have h7 := step h6.1 h6.2.1 (by norm_num) h6'
  have h7' : ((ivSqr cfg _).2 : ℝ) ≤ (2000000 : ℝ) * (cfg.S : ℝ) := h7.2.2.trans (by nlinarith)
  have h8 := step h7.1 h7.2.1 (by norm_num) h7'
  have h8' : ((ivSqr cfg _).2 : ℝ) ≤ (5000000000000 : ℝ) * (cfg.S : ℝ) := h8.2.2.trans (by nlinarith)
  interval_cases k
  · exact ⟨ha0, ha2, haC.trans (by nlinarith)⟩
  · exact ⟨h1.1, h1.2.1, h1'.trans (by nlinarith)⟩
  · exact ⟨h2.1, h2.2.1, h2'.trans (by nlinarith)⟩
  · exact ⟨h3.1, h3.2.1, h3'.trans (by nlinarith)⟩
  · exact ⟨h4.1, h4.2.1, h4'.trans (by nlinarith)⟩
  · exact ⟨h5.1, h5.2.1, h5'.trans (by nlinarith)⟩
  · exact ⟨h6.1, h6.2.1, h6'.trans (by nlinarith)⟩
  · exact ⟨h7.1, h7.2.1, h7'.trans (by nlinarith)⟩
  · exact ⟨h8.1, h8.2.1, h8'⟩

private theorem expPt_nonneg_le {cfg : IvCfg} (hc : cfg.Valid) (hP : 16 ≤ cfg.P)
    (hxc : 0 ≤ cfg.xCut) {x : Int} (hx0 : 0 ≤ x) (hx8 : x ≤ 8 * cfg.S + 1)
    {nTerms : Nat} (hn1 : 1 ≤ nTerms) (hn128 : nTerms ≤ 128) :
    0 ≤ (expPt cfg x nTerms).1 ∧ 0 ≤ (expPt cfg x nTerms).2 ∧
      ((expPt cfg x nTerms).2 : ℝ) ≤ (5000000000000 : ℝ) * (cfg.S : ℝ) := by
  have hS16 : 65536 ≤ cfg.S := cfg_S_ge_65536 hc hP
  have hSpos : 0 < cfg.S := by omega
  have hSR : (0 : ℝ) < (cfg.S : ℝ) := ivCfg_S_pos hc
  unfold expPt
  by_cases hxz : x = 0
  · subst hxz
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨hSpos.le, hSpos.le, by nlinarith⟩
  · have hbz : (x == 0) = false := by simp [hxz]
    have hnotcut : ¬(x ≤ -(cfg.xCut <<< cfg.P)) := by
      have hneg : -(cfg.xCut <<< cfg.P) ≤ 0 := by
        rw [int_shiftLeft_P hc]; nlinarith
      omega
    simp only [hbz, Bool.false_eq_true, ↓reduceIte, hnotcut, show ¬(x < 0) by omega]
    set k := expShift (cfg.S >>> 5) x 64 0
    have hshift8 : (x >>> 8) ≤ (cfg.S >>> 5) := by
      rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
      have hS32 := cfg_S_div_32 hc hP
      have hdiv : (8 * cfg.S + 1) / (2 : Int) ^ 8 ≤ cfg.S / (2 : Int) ^ 5 := by
        norm_num; omega
      exact (Int.ediv_le_ediv (by norm_num) hx8).trans hdiv
    have hk8 : k ≤ 8 := expShift_le (cfg.S >>> 5) x 8 64 0 hshift8 (by omega) (by omega)
    have hshift_k : (x >>> k) ≤ (cfg.S >>> 5) := by
      have haux : ∀ (fuel k0 : Nat), (x >>> (k0 + fuel)) ≤ (cfg.S >>> 5) →
          (x >>> expShift (cfg.S >>> 5) x fuel k0) ≤ (cfg.S >>> 5) := by
        intro fuel
        induction fuel with
        | zero => intro k0 h; simpa [expShift] using h
        | succ f ih =>
          intro k0 h
          unfold expShift
          by_cases htest : (x >>> k0) ≤ (cfg.S >>> 5)
          · simp [htest]
          · simp only [htest, ↓reduceIte]
            exact ih (k0 + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 f] using h)
      apply haux 64 0
      rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
      have h1 : x / (2 : Int) ^ (0 + 64) ≤ x / (2 : Int) ^ 8 := by
        have hq0 : 0 ≤ x / (2 : Int) ^ (0 + 64) := Int.ediv_nonneg hx0 (by positivity)
        have hmul : (x / (2 : Int) ^ (0 + 64)) * (2 : Int) ^ (0 + 64) ≤ x :=
          Int.ediv_mul_le x (by norm_num)
        have hpow : (2 : Int) ^ 8 ≤ (2 : Int) ^ (0 + 64) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact (Int.le_ediv_iff_mul_le (by norm_num)).mpr (le_trans (mul_le_mul_of_nonneg_left hpow hq0) hmul)
      have h2 : x / (2 : Int) ^ 8 ≤ cfg.S / (2 : Int) ^ 5 := by
        rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow] at hshift8; exact hshift8
      exact h1.trans h2
    have h2k_pos : (0 : Int) < (1 : Int) <<< k := by
      rw [Int.shiftLeft_eq, one_mul]; positivity
    have hylo0 : 0 ≤ x / ((1 : Int) <<< k) := Int.ediv_nonneg hx0 h2k_pos.le
    have hylo_le : x / ((1 : Int) <<< k) ≤ cfg.S / 32 := by
      rw [Int.shiftLeft_eq, one_mul]
      rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow] at hshift_k
      norm_num at hshift_k; exact hshift_k
    have hyhi0 : 0 ≤ cdiv x ((1 : Int) <<< k) := by
      have h1 : x / ((1 : Int) <<< k) ≤ cdiv x ((1 : Int) <<< k) := by
        unfold cdiv
        have hd1 := Int.mul_ediv_add_emod x ((1 : Int) <<< k)
        have hd2 := Int.mul_ediv_add_emod (-x) ((1 : Int) <<< k)
        have hm1 := Int.emod_nonneg x h2k_pos.ne'
        have hm2 := Int.emod_nonneg (-x) h2k_pos.ne'
        have hm3 := Int.emod_lt_of_pos x h2k_pos
        have hm4 := Int.emod_lt_of_pos (-x) h2k_pos
        nlinarith
      exact hylo0.trans h1
    have hyhi_le : cdiv x ((1 : Int) <<< k) ≤ cfg.S / 32 + 1 := by
      have h1 : cdiv x ((1 : Int) <<< k) ≤ x / ((1 : Int) <<< k) + 1 := by
        unfold cdiv
        have hd1 := Int.mul_ediv_add_emod x ((1 : Int) <<< k)
        have hd2 := Int.mul_ediv_add_emod (-x) ((1 : Int) <<< k)
        have hm1 := Int.emod_nonneg x h2k_pos.ne'
        have hm2 := Int.emod_nonneg (-x) h2k_pos.ne'
        have hm3 := Int.emod_lt_of_pos x h2k_pos
        have hm4 := Int.emod_lt_of_pos (-x) h2k_pos
        nlinarith
      omega
    have hlo_b := expSmallPt_bounds hc hS16 hylo0 (by omega) hn1 hn128
    have hhi_b := expSmallPt_bounds hc hS16 hyhi0 hyhi_le hn1 hn128
    exact ivPow2Sqr_le_eight hc hS16
      (a := ((expSmallPt cfg (x / ((1 : Int) <<< k)) nTerms).1,
             (expSmallPt cfg (cdiv x ((1 : Int) <<< k)) nTerms).2))
      hlo_b.1 hhi_b.2.1 hhi_b.2.2 hk8


private theorem memIv_dhPhiLoop {cfg : IvCfg} (hc : cfg.Valid)
    {qVal : ℝ} {kap q2 : Iv} (hkap : memIv cfg dhKappa kap) (hq2 : memIv cfg (qVal ^ 2) q2) :
    ∀ (m n : Nat) (E D acc : Iv) (accVal : ℝ),
      1 ≤ n →
      memIv cfg (qVal ^ ((n - 1) ^ 2)) E →
      memIv cfg (qVal ^ (2 * n - 1)) D →
      memIv cfg accVal acc →
      memIv cfg (accVal + ∑ j ∈ Finset.range m, ((n + j : ℕ) : ℝ) * dhCoeff (n + j) * qVal ^ ((n + j) ^ 2))
        (dhPhiLoop cfg kap q2 m n E D acc) := by
  intro m
  induction m with
  | zero =>
    intro n E D acc accVal _ _ _ hacc
    simpa [dhPhiLoop] using hacc
  | succ m ih =>
    intro n E D acc accVal hn hE hD hacc
    unfold dhPhiLoop
    dsimp only
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hE' : memIv cfg (qVal ^ ((k + 1) ^ 2)) (ivMul cfg E D) := by
      have hm := memIv_mul hc hE hD
      have hexp : qVal ^ ((k + 1 - 1) ^ 2) * qVal ^ (2 * (k + 1) - 1) = qVal ^ ((k + 1) ^ 2) := by
        rw [← pow_add]; congr 1
        have h1 : k + 1 - 1 = k := by omega
        have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h1, h2]; ring
      rwa [hexp] at hm
    have hD' : memIv cfg (qVal ^ (2 * (k + 1 + 1) - 1)) (ivMul cfg D q2) := by
      have hm := memIv_mul hc hD hq2
      have hexp : qVal ^ (2 * (k + 1) - 1) * qVal ^ 2 = qVal ^ (2 * (k + 1 + 1) - 1) := by
        rw [← pow_add]; congr 1
      rwa [hexp] at hm
    set E' := ivMul cfg E D
    set D' := ivMul cfg D q2
    set acc' :=
      if (k + 1) % 5 == 1 then ivAdd acc (ivMulInt E' ((k + 1 : Nat) : Int))
      else if (k + 1) % 5 == 2 then ivAdd acc (ivMulInt (ivMul cfg kap E') ((k + 1 : Nat) : Int))
      else if (k + 1) % 5 == 3 then ivSub acc (ivMulInt (ivMul cfg kap E') ((k + 1 : Nat) : Int))
      else if (k + 1) % 5 == 4 then ivSub acc (ivMulInt E' ((k + 1 : Nat) : Int))
      else acc
    have hacc' : memIv cfg (accVal + ((k + 1 : ℕ) : ℝ) * dhCoeff (k + 1) * qVal ^ ((k + 1) ^ 2)) acc' := by
      have hrem : (k + 1) % 5 = 0 ∨ (k + 1) % 5 = 1 ∨ (k + 1) % 5 = 2 ∨ (k + 1) % 5 = 3 ∨ (k + 1) % 5 = 4 := by
        omega
      rcases hrem with h0 | h1 | h2 | h3 | h4
      · have hacc_eq : acc' = acc := by dsimp [acc']; rw [h0]; rfl
        have hc0 : dhCoeff (k + 1) = 0 := by unfold dhCoeff; rw [h0]; simp
        rw [hacc_eq, hc0]; simpa using hacc
      · have hacc_eq : acc' = ivAdd acc (ivMulInt E' ((k + 1 : Nat) : Int)) := by
          dsimp [acc']; rw [h1]; rfl
        have hc1 : dhCoeff (k + 1) = 1 := by unfold dhCoeff; rw [h1]; simp
        rw [hacc_eq, hc1]
        have hm := memIv_mulInt hE' ((k + 1 : Nat) : Int)
        have heq : qVal ^ ((k + 1) ^ 2) * (((k + 1 : Nat) : Int) : ℝ) =
            ((k + 1 : ℕ) : ℝ) * 1 * qVal ^ ((k + 1) ^ 2) := by push_cast; ring
        rw [heq] at hm
        exact memIv_add hacc hm
      · have hacc_eq : acc' = ivAdd acc (ivMulInt (ivMul cfg kap E') ((k + 1 : Nat) : Int)) := by
          dsimp [acc']; rw [h2]; rfl
        have hc2 : dhCoeff (k + 1) = dhKappa := by unfold dhCoeff; rw [h2]; simp
        rw [hacc_eq, hc2]
        have hm := memIv_mulInt (memIv_mul hc hkap hE') ((k + 1 : Nat) : Int)
        have heq : dhKappa * qVal ^ ((k + 1) ^ 2) * (((k + 1 : Nat) : Int) : ℝ) =
            ((k + 1 : ℕ) : ℝ) * dhKappa * qVal ^ ((k + 1) ^ 2) := by push_cast; ring
        rw [heq] at hm
        exact memIv_add hacc hm
      · have hacc_eq : acc' = ivSub acc (ivMulInt (ivMul cfg kap E') ((k + 1 : Nat) : Int)) := by
          dsimp [acc']; rw [h3]; rfl
        have hc3 : dhCoeff (k + 1) = -dhKappa := by unfold dhCoeff; rw [h3]; simp
        rw [hacc_eq, hc3]
        have hm := memIv_mulInt (memIv_mul hc hkap hE') ((k + 1 : Nat) : Int)
        have hsub := memIv_sub hacc hm
        have heq : accVal - dhKappa * qVal ^ ((k + 1) ^ 2) * (((k + 1 : Nat) : Int) : ℝ) =
            accVal + ((k + 1 : ℕ) : ℝ) * (-dhKappa) * qVal ^ ((k + 1) ^ 2) := by push_cast; ring
        rwa [heq] at hsub
      · have hacc_eq : acc' = ivSub acc (ivMulInt E' ((k + 1 : Nat) : Int)) := by
          dsimp [acc']; rw [h4]; rfl
        have hc4 : dhCoeff (k + 1) = -1 := by unfold dhCoeff; rw [h4]; simp
        rw [hacc_eq, hc4]
        have hm := memIv_mulInt hE' ((k + 1 : Nat) : Int)
        have hsub := memIv_sub hacc hm
        have heq : accVal - qVal ^ ((k + 1) ^ 2) * (((k + 1 : Nat) : Int) : ℝ) =
            accVal + ((k + 1 : ℕ) : ℝ) * (-1) * qVal ^ ((k + 1) ^ 2) := by push_cast; ring
        rwa [heq] at hsub
    have hrec := ih (k + 1 + 1) E' D' acc'
      (accVal + ((k + 1 : ℕ) : ℝ) * dhCoeff (k + 1) * qVal ^ ((k + 1) ^ 2))
      (by omega) (by simpa using hE') hD' hacc'
    have hsum : accVal + ∑ j ∈ Finset.range (m + 1),
        ((k + 1 + j : ℕ) : ℝ) * dhCoeff (k + 1 + j) * qVal ^ ((k + 1 + j) ^ 2) =
        (accVal + ((k + 1 : ℕ) : ℝ) * dhCoeff (k + 1) * qVal ^ ((k + 1) ^ 2)) +
        ∑ j ∈ Finset.range m, ((k + 1 + 1 + j : ℕ) : ℝ) * dhCoeff (k + 1 + 1 + j) * qVal ^ ((k + 1 + 1 + j) ^ 2) := by
      rw [Finset.sum_range_succ']
      have hidx : ∀ j : ℕ, k + 1 + (j + 1) = k + 1 + 1 + j := fun j => by omega
      have hsum_congr : (∑ j ∈ Finset.range m,
            ((k + 1 + (j + 1) : ℕ) : ℝ) * dhCoeff (k + 1 + (j + 1)) * qVal ^ ((k + 1 + (j + 1)) ^ 2)) =
          ∑ j ∈ Finset.range m,
            ((k + 1 + 1 + j : ℕ) : ℝ) * dhCoeff (k + 1 + 1 + j) * qVal ^ ((k + 1 + 1 + j) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => by rw [hidx j]
      rw [hsum_congr, Nat.add_zero]
      ring
    rw [hsum]
    exact hrec


private theorem cos_mul_ofReal_re_im (x y u : ℝ) :
    (Complex.cos (((x : ℂ) + (y : ℂ) * I) * (u : ℂ))).re = Real.cos (x * u) * Real.cosh (y * u) ∧
    (Complex.cos (((x : ℂ) + (y : ℂ) * I) * (u : ℂ))).im = -(Real.sin (x * u) * Real.sinh (y * u)) := by
  have heq : ((x : ℂ) + (y : ℂ) * I) * (u : ℂ) = ((x * u : ℝ) : ℂ) + ((y * u : ℝ) : ℂ) * I := by
    push_cast; ring
  have h1 : Complex.cos (((x : ℂ) + (y : ℂ) * I) * (u : ℂ)) =
      (((Real.cos (x * u) * Real.cosh (y * u) : ℝ) : ℂ) +
       ((-(Real.sin (x * u) * Real.sinh (y * u)) : ℝ) : ℂ) * I) := by
    rw [heq, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [h1]
  constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring

private theorem sin_mul_ofReal_re_im (x y u : ℝ) :
    (Complex.sin (((x : ℂ) + (y : ℂ) * I) * (u : ℂ))).re = Real.sin (x * u) * Real.cosh (y * u) ∧
    (Complex.sin (((x : ℂ) + (y : ℂ) * I) * (u : ℂ))).im = Real.cos (x * u) * Real.sinh (y * u) := by
  have heq : ((x : ℂ) + (y : ℂ) * I) * (u : ℂ) = ((x * u : ℝ) : ℂ) + ((y * u : ℝ) : ℂ) * I := by
    push_cast; ring
  have h1 : Complex.sin (((x : ℂ) + (y : ℂ) * I) * (u : ℂ)) =
      (((Real.sin (x * u) * Real.cosh (y * u) : ℝ) : ℂ) +
       ((Real.cos (x * u) * Real.sinh (y * u) : ℝ) : ℂ) * I) := by
    rw [heq, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [h1]
  constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring

private noncomputable def dhPhiTrunc (u : ℝ) : ℝ :=
  4 * Real.exp (3 * u) * ∑ m ∈ Finset.range nTheta,
    ((m + 1 : ℕ) : ℝ) * dhCoeff (m + 1) *
      Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * u))

private noncomputable def nodeWeight (k : ℕ) : ℝ :=
  if k = 0 then 1 / (step : ℝ) else 2 / (step : ℝ)

private noncomputable def nodeHTrunc (t : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  let u : ℝ := (k : ℝ) / (step : ℝ)
  ((nodeWeight k * Real.exp (t * u ^ 2) * dhPhiTrunc u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))

private noncomputable def nodeHpTrunc (t : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  let u : ℝ := (k : ℝ) / (step : ℝ);
  (-((nodeWeight k * Real.exp (t * u ^ 2) * dhPhiTrunc u * u : ℝ) : ℂ)) * Complex.sin (z * (u : ℂ))

private theorem memIv_dhNodeIv {cfg : IvCfg} (hc : cfg.Valid) (hP : 16 ≤ cfg.P)
    (hxcut : cfg.xCut = ((5 * cfg.P) / 7 + 2 : Nat))
    {halfPi pi5 kap tIv xIv yIv : Iv} {t x y : ℝ}
    (hhpi : memIv cfg (Real.pi / 2) halfPi)
    (hpi5 : memIv cfg (Real.pi / 5) pi5) (hpi5_0 : 0 ≤ pi5.1) (hpi5_1 : pi5.2 ≤ cfg.S)
    (hkap : memIv cfg dhKappa kap)
    (ht : memIv cfg t tIv) (ht0 : 0 ≤ tIv.1) (ht1 : tIv.2 ≤ cfg.S)
    (hx : memIv cfg x xIv) (hy : memIv cfg y yIv)
    (hy_small : |y| * (7 / 4 : ℝ) ≤ 1 / 2)
    {k : Nat} (hk : k ≤ nNodes) :
    let res := dhNodeIv cfg halfPi pi5 kap tIv xIv yIv k
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    memCIv cfg (nodeHTrunc t z k) res.1 res.2.1 ∧
      memCIv cfg (nodeHpTrunc t z k) res.2.2.1 res.2.2.2 := by
  have hSpos : 0 < cfg.S := by have := ivCfg_S_pos hc; exact_mod_cast this
  have hSR : (0 : ℝ) < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hS16 : 65536 ≤ cfg.S := cfg_S_ge_65536 hc hP
  have hlim_big : (1000000000000000 : Int) * cfg.S ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := cfg_lim_big hc hP
  have hxc0 : 0 ≤ cfg.xCut := by rw [hxcut]; exact Int.natCast_nonneg _
  have hstep_pos : (0 : Int) < (step : Int) := by decide +kernel
  have hstepR : (0 : ℝ) < (step : ℝ) := by unfold step; norm_num
  have hk_step : (k : Int) ≤ 2 * (step : Int) := by
    have : k ≤ 630 := hk
    unfold step; omega
  unfold dhNodeIv
  dsimp only
  set uVal : ℝ := (k : ℝ) / (step : ℝ)
  have hu_nn : 0 ≤ uVal := by positivity
  have hu_le_74 : uVal ≤ 7 / 4 := by
    dsimp [uVal]
    have hkR : (k : ℝ) ≤ 630 := by exact_mod_cast hk
    unfold step; linarith
  set u := ivFromRat cfg (k : Int) (step : Int)
  have hu_mem : memIv cfg uVal u := by
    simpa [uVal, u] using memIv_fromRat hc (k : Int) (step : Int) hstep_pos
  have hu_b : 0 ≤ u.1 ∧ u.2 ≤ 2 * cfg.S := by
    dsimp [u, ivFromRat]
    rw [int_shiftLeft_P hc]
    have hle : (k : Int) * cfg.S ≤ (2 * cfg.S) * (step : Int) := by nlinarith
    exact ⟨Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg k) hSpos.le) hstep_pos.le,
           cdiv_le_of_mul_le hstep_pos hle⟩
  have hu12 : u.1 ≤ u.2 := by exact_mod_cast (hu_mem.1.trans hu_mem.2)
  set u2 := ivSqr cfg u
  have hu2_mem : memIv cfg (uVal ^ 2) u2 := memIv_sqr hc hu_mem
  have hu2_b : 0 ≤ u2.1 ∧ u2.2 ≤ 4 * cfg.S := by
    dsimp [u2, ivSqr]
    simp only [ge_iff_le, hu_b.1, ↓reduceIte]
    refine ⟨Int.ediv_nonneg (mul_nonneg hu_b.1 hu_b.1) hSpos.le, cdiv_le_of_mul_le hSpos ?_⟩
    nlinarith
  have hu4_mem : memIv cfg (4 * uVal) (ivMulInt u 4) := by
    simpa [mul_comm] using memIv_mulInt hu_mem 4
  have hu4_b : 0 ≤ (ivMulInt u 4).1 ∧ (ivMulInt u 4).2 ≤ 8 * cfg.S := by
    dsimp [ivMulInt]; exact ⟨by omega, by omega⟩
  have hu4_12 : (ivMulInt u 4).1 ≤ (ivMulInt u 4).2 := by exact_mod_cast (hu4_mem.1.trans hu4_mem.2)
  have hu4_lo : |(ivMulInt u 4).1| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := by
    rw [abs_of_nonneg hu4_b.1]; linarith [hu4_12, hu4_b.2, hlim_big, hSpos]
  have hu4_hi : |(ivMulInt u 4).2| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := by
    rw [abs_of_nonneg (hu4_b.1.trans hu4_12)]; linarith [hu4_b.2, hlim_big, hSpos]
  set e4u := expIv cfg (ivMulInt u 4) nExp
  have he4u_mem : memIv cfg (Real.exp (4 * uVal)) e4u :=
    memIv_expIv hc (by omega) hxcut hu4_mem hu4_lo hu4_hi nExp
  have he4u_b : 0 ≤ e4u.1 ∧ 0 ≤ e4u.2 ∧ (e4u.2 : ℝ) ≤ (5000000000000 : ℝ) * (cfg.S : ℝ) := by
    have h1 := expPt_nonneg_le hc hP hxc0 hu4_b.1 (by omega) (nTerms := nExp) (by unfold nExp; omega) (by unfold nExp; omega)
    have h2 := expPt_nonneg_le hc hP hxc0 (hu4_b.1.trans hu4_12) (by omega) (nTerms := nExp) (by unfold nExp; omega) (by unfold nExp; omega)
    exact ⟨h1.1, h2.2.1, h2.2.2⟩
  have hu3_mem : memIv cfg (3 * uVal) (ivMulInt u 3) := by
    simpa [mul_comm] using memIv_mulInt hu_mem 3
  have hu3_b : 0 ≤ (ivMulInt u 3).1 ∧ (ivMulInt u 3).2 ≤ 6 * cfg.S := by
    dsimp [ivMulInt]; exact ⟨by omega, by omega⟩
  have hu3_12 : (ivMulInt u 3).1 ≤ (ivMulInt u 3).2 := by exact_mod_cast (hu3_mem.1.trans hu3_mem.2)
  have hu3_lo : |(ivMulInt u 3).1| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := by
    rw [abs_of_nonneg hu3_b.1]; linarith [hu3_12, hu3_b.2, hlim_big, hSpos]
  have hu3_hi : |(ivMulInt u 3).2| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := by
    rw [abs_of_nonneg (hu3_b.1.trans hu3_12)]; linarith [hu3_b.2, hlim_big, hSpos]
  set e3u := expIv cfg (ivMulInt u 3) nExp
  have he3u_mem : memIv cfg (Real.exp (3 * uVal)) e3u :=
    memIv_expIv hc (by omega) hxcut hu3_mem hu3_lo hu3_hi nExp
  set cVal : ℝ := Real.pi / 5 * Real.exp (4 * uVal)
  set c := ivMul cfg pi5 e4u
  have hc_mem : memIv cfg cVal c := memIv_mul hc hpi5 he4u_mem
  have hc_b : 0 ≤ c.1 ∧ c.2 ≤ 5000000000000 * cfg.S := by
    have hpi12 : pi5.1 ≤ pi5.2 := by exact_mod_cast (hpi5.1.trans hpi5.2)
    have hpi2_0 : 0 ≤ pi5.2 := hpi5_0.trans hpi12
    have hpi1_le : pi5.1 ≤ cfg.S := hpi12.trans hpi5_1
    have he12 : e4u.1 ≤ e4u.2 := by exact_mod_cast (he4u_mem.1.trans he4u_mem.2)
    have he2_int : e4u.2 ≤ 5000000000000 * cfg.S := by exact_mod_cast he4u_b.2.2
    have he1_int : e4u.1 ≤ 5000000000000 * cfg.S := he12.trans he2_int
    dsimp [c, ivMul]
    have hlo0 : 0 ≤ min (min (pi5.1 * e4u.1) (pi5.1 * e4u.2)) (min (pi5.2 * e4u.1) (pi5.2 * e4u.2)) := by
      simp only [le_min_iff]
      exact ⟨⟨mul_nonneg hpi5_0 he4u_b.1, mul_nonneg hpi5_0 he4u_b.2.1⟩,
             ⟨mul_nonneg hpi2_0 he4u_b.1, mul_nonneg hpi2_0 he4u_b.2.1⟩⟩
    have hhi : max (max (pi5.1 * e4u.1) (pi5.1 * e4u.2)) (max (pi5.2 * e4u.1) (pi5.2 * e4u.2)) ≤
        (5000000000000 * cfg.S) * cfg.S := by
      have hcomm : (5000000000000 * cfg.S) * cfg.S = cfg.S * (5000000000000 * cfg.S) := by ring
      rw [hcomm]
      simp only [max_le_iff]
      exact ⟨⟨mul_le_mul hpi1_le he1_int he4u_b.1 hSpos.le,
              mul_le_mul hpi1_le he2_int he4u_b.2.1 hSpos.le⟩,
             ⟨mul_le_mul hpi5_1 he1_int he4u_b.1 hSpos.le,
              mul_le_mul hpi5_1 he2_int he4u_b.2.1 hSpos.le⟩⟩
    exact ⟨Int.ediv_nonneg hlo0 hSpos.le, cdiv_le_of_mul_le hSpos hhi⟩
  have hc12 : c.1 ≤ c.2 := by exact_mod_cast (hc_mem.1.trans hc_mem.2)
  have hnc_lo : |(ivNeg c).1| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := by
    dsimp [ivNeg]; rw [abs_neg, abs_of_nonneg (hc_b.1.trans hc12)]; linarith [hc_b.2, hlim_big, hSpos]
  have hnc_hi : |(ivNeg c).2| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := by
    dsimp [ivNeg]; rw [abs_neg, abs_of_nonneg hc_b.1]; linarith [hc12, hc_b.2, hlim_big, hSpos]
  set qVal : ℝ := Real.exp (-cVal)
  set q := expIv cfg (ivNeg c) nExp
  have hq_mem : memIv cfg qVal q :=
    memIv_expIv hc (by omega) hxcut (memIv_neg hc_mem) hnc_lo hnc_hi nExp
  set q2 := ivSqr cfg q
  have hq2_mem : memIv cfg (qVal ^ 2) q2 := memIv_sqr hc hq_mem
  set s := dhPhiLoop cfg kap q2 nTheta 1 (cfg.S, cfg.S) q (0, 0)
  have hs_mem : memIv cfg
      (∑ m ∈ Finset.range nTheta, ((m + 1 : ℕ) : ℝ) * dhCoeff (m + 1) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * uVal))) s := by
    have hloop := memIv_dhPhiLoop hc hkap hq2_mem nTheta 1 (cfg.S, cfg.S) q (0, 0) 0
      le_rfl (by simp [memIv]) (by simpa using hq_mem) (by simp [memIv])
    rw [zero_add] at hloop
    have hsum_eq : (∑ j ∈ Finset.range nTheta, ((1 + j : ℕ) : ℝ) * dhCoeff (1 + j) * qVal ^ ((1 + j) ^ 2)) =
        ∑ m ∈ Finset.range nTheta, ((m + 1 : ℕ) : ℝ) * dhCoeff (m + 1) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * uVal)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcomm : 1 + m = m + 1 := by omega
      rw [hcomm]
      congr 1
      dsimp [qVal, cVal]
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rwa [hsum_eq] at hloop
  set fac : Int := if k == 0 then 4 else 8
  set w := ivDivInt (ivMulInt (ivMul cfg e3u s) fac) (step : Int)
  have hw_mem : memIv cfg (nodeWeight k * dhPhiTrunc uVal) w := by
    have hm := memIv_divInt (memIv_mulInt (memIv_mul hc he3u_mem hs_mem) fac) hstep_pos.ne'
    have hweq : Real.exp (3 * uVal) *
        (∑ m ∈ Finset.range nTheta, ((m + 1 : ℕ) : ℝ) * dhCoeff (m + 1) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 / 5) * Real.exp (4 * uVal))) *
        (fac : ℝ) / ((step : Int) : ℝ) = nodeWeight k * dhPhiTrunc uVal := by
      unfold nodeWeight dhPhiTrunc
      by_cases hk0 : k = 0
      · subst hk0
        have hfac : (fac : ℝ) = 4 := by dsimp [fac]; norm_num
        rw [ite_eq_left rfl, hfac]; push_cast; ring
      · have hfac : (fac : ℝ) = 8 := by dsimp [fac]; simp [hk0]
        rw [ite_eq_right hk0, hfac]; push_cast; ring
    rwa [hweq] at hm
  set tu2 := ivMul cfg tIv u2
  have htu2_mem : memIv cfg (t * uVal ^ 2) tu2 := memIv_mul hc ht hu2_mem
  have htu2_b : 0 ≤ tu2.1 ∧ tu2.2 ≤ 4 * cfg.S := by
    have ht12 : tIv.1 ≤ tIv.2 := by exact_mod_cast (ht.1.trans ht.2)
    have ht2_0 : 0 ≤ tIv.2 := ht0.trans ht12
    have ht1_le : tIv.1 ≤ cfg.S := ht12.trans ht1
    have hu212 : u2.1 ≤ u2.2 := by exact_mod_cast (hu2_mem.1.trans hu2_mem.2)
    have hu22_0 : 0 ≤ u2.2 := hu2_b.1.trans hu212
    have hu21_le : u2.1 ≤ 4 * cfg.S := hu212.trans hu2_b.2
    dsimp [tu2, ivMul]
    have hlo0 : 0 ≤ min (min (tIv.1 * u2.1) (tIv.1 * u2.2)) (min (tIv.2 * u2.1) (tIv.2 * u2.2)) := by
      simp only [le_min_iff]
      exact ⟨⟨mul_nonneg ht0 hu2_b.1, mul_nonneg ht0 hu22_0⟩,
             ⟨mul_nonneg ht2_0 hu2_b.1, mul_nonneg ht2_0 hu22_0⟩⟩
    have hhi : max (max (tIv.1 * u2.1) (tIv.1 * u2.2)) (max (tIv.2 * u2.1) (tIv.2 * u2.2)) ≤ (4 * cfg.S) * cfg.S := by
      have hcomm : (4 * cfg.S) * cfg.S = cfg.S * (4 * cfg.S) := by ring
      rw [hcomm]
      simp only [max_le_iff]
      exact ⟨⟨mul_le_mul ht1_le hu21_le hu2_b.1 hSpos.le,
              mul_le_mul ht1_le hu2_b.2 hu22_0 hSpos.le⟩,
             ⟨mul_le_mul ht1 hu21_le hu2_b.1 hSpos.le,
              mul_le_mul ht1 hu2_b.2 hu22_0 hSpos.le⟩⟩
    exact ⟨Int.ediv_nonneg hlo0 hSpos.le, cdiv_le_of_mul_le hSpos hhi⟩
  have htu2_12 : tu2.1 ≤ tu2.2 := by exact_mod_cast (htu2_mem.1.trans htu2_mem.2)
  have htu2_lo : |tu2.1| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := by
    rw [abs_of_nonneg htu2_b.1]; linarith [htu2_12, htu2_b.2, hlim_big, hSpos]
  have htu2_hi : |tu2.2| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := by
    rw [abs_of_nonneg (htu2_b.1.trans htu2_12)]; linarith [htu2_b.2, hlim_big, hSpos]
  have hetu2_mem : memIv cfg (Real.exp (t * uVal ^ 2)) (expIv cfg tu2 nExp) :=
    memIv_expIv hc (by omega) hxcut htu2_mem htu2_lo htu2_hi nExp
  set baseVal : ℝ := nodeWeight k * Real.exp (t * uVal ^ 2) * dhPhiTrunc uVal
  set base := ivMul cfg w (expIv cfg tu2 nExp)
  have hbase_mem : memIv cfg baseVal base := by
    have hm := memIv_mul hc hw_mem hetu2_mem
    have heq : nodeWeight k * dhPhiTrunc uVal * Real.exp (t * uVal ^ 2) = baseVal := by
      dsimp [baseVal]; ring
    rwa [heq] at hm
  have hcs := memIv_cosSin hc hhpi (memIv_mul hc hx hu_mem) nCos
  have hyu_small : |y * uVal| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hu_nn]
    exact (mul_le_mul_of_nonneg_left hu_le_74 (abs_nonneg y)).trans hy_small
  have hchsh := memIv_coshSinhSmall hc (memIv_mul hc hy hu_mem) hyu_small nCosh
  set bu := ivMul cfg base u
  have hbu_mem : memIv cfg (baseVal * uVal) bu := memIv_mul hc hbase_mem hu_mem
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hcos_ri := cos_mul_ofReal_re_im x y uVal
  have hsin_ri := sin_mul_ofReal_re_im x y uVal
  constructor
  · refine ⟨?_, ?_⟩
    · have hre : (nodeHTrunc t z k).re = baseVal * (Real.cos (x * uVal) * Real.cosh (y * uVal)) := by
        unfold nodeHTrunc; dsimp only [baseVal, uVal, z]
        rw [Complex.re_ofReal_mul, hcos_ri.1]
      rw [hre]; exact memIv_mul hc hbase_mem (memIv_mul hc hcs.1 hchsh.1)
    · have him : (nodeHTrunc t z k).im = -(baseVal * (Real.sin (x * uVal) * Real.sinh (y * uVal))) := by
        unfold nodeHTrunc; dsimp only [baseVal, uVal, z]
        rw [Complex.im_ofReal_mul, hcos_ri.2]; ring
      rw [him]; exact memIv_neg (memIv_mul hc hbase_mem (memIv_mul hc hcs.2 hchsh.2))
  · refine ⟨?_, ?_⟩
    · have hre : (nodeHpTrunc t z k).re = -(baseVal * uVal * (Real.sin (x * uVal) * Real.cosh (y * uVal))) := by
        unfold nodeHpTrunc; dsimp only [baseVal, uVal, z]
        rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, hsin_ri.1]
      rw [hre]; exact memIv_neg (memIv_mul hc hbu_mem (memIv_mul hc hcs.2 hchsh.1))
    · have him : (nodeHpTrunc t z k).im = -(baseVal * uVal * (Real.cos (x * uVal) * Real.sinh (y * uVal))) := by
        unfold nodeHpTrunc; dsimp only [baseVal, uVal, z]
        rw [neg_mul, Complex.neg_im, Complex.im_ofReal_mul, hsin_ri.2]
      rw [him]; exact memIv_neg (memIv_mul hc hbu_mem (memIv_mul hc hcs.1 hchsh.2))

private theorem memIv_dhSumRange {cfg : IvCfg} (hc : cfg.Valid) (hP : 16 ≤ cfg.P)
    (hxcut : cfg.xCut = ((5 * cfg.P) / 7 + 2 : Nat))
    {halfPi pi5 kap tIv xIv yIv : Iv} {t x y : ℝ}
    (hhpi : memIv cfg (Real.pi / 2) halfPi)
    (hpi5 : memIv cfg (Real.pi / 5) pi5) (hpi5_0 : 0 ≤ pi5.1) (hpi5_1 : pi5.2 ≤ cfg.S)
    (hkap : memIv cfg dhKappa kap)
    (ht : memIv cfg t tIv) (ht0 : 0 ≤ tIv.1) (ht1 : tIv.2 ≤ cfg.S)
    (hx : memIv cfg x xIv) (hy : memIv cfg y yIv)
    (hy_small : |y| * (7 / 4 : ℝ) ≤ 1 / 2) :
    ∀ (len start : Nat) (accVal : ℂ × ℂ) (acc : Iv × Iv × Iv × Iv),
      start + len ≤ nNodes + 1 →
      memCIv cfg accVal.1 acc.1 acc.2.1 →
      memCIv cfg accVal.2 acc.2.2.1 acc.2.2.2 →
      let res := dhSumRange cfg halfPi pi5 kap tIv xIv yIv start len acc
      let z : ℂ := (x : ℂ) + (y : ℂ) * I
      memCIv cfg (accVal.1 + ∑ k ∈ Finset.Ico start (start + len), nodeHTrunc t z k) res.1 res.2.1 ∧
        memCIv cfg (accVal.2 + ∑ k ∈ Finset.Ico start (start + len), nodeHpTrunc t z k) res.2.2.1 res.2.2.2 := by
  intro len
  induction len with
  | zero =>
    intro start accVal acc _ hacc1 hacc2
    simp only [dhSumRange, add_zero, Finset.Ico_self, Finset.sum_empty]
    exact ⟨hacc1, hacc2⟩
  | succ len ih =>
    intro start accVal acc hbound hacc1 hacc2
    unfold dhSumRange
    dsimp only
    have hnode := memIv_dhNodeIv hc hP hxcut hhpi hpi5 hpi5_0 hpi5_1 hkap ht ht0 ht1 hx hy hy_small
      (k := start) (by omega)
    dsimp only at hnode
    set v := dhNodeIv cfg halfPi pi5 kap tIv xIv yIv start
    set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hacc1' : memCIv cfg (accVal.1 + nodeHTrunc t z start) (ivAdd acc.1 v.1) (ivAdd acc.2.1 v.2.1) :=
      ⟨by rw [Complex.add_re]; exact memIv_add hacc1.1 hnode.1.1,
       by rw [Complex.add_im]; exact memIv_add hacc1.2 hnode.1.2⟩
    have hacc2' : memCIv cfg (accVal.2 + nodeHpTrunc t z start) (ivAdd acc.2.2.1 v.2.2.1) (ivAdd acc.2.2.2 v.2.2.2) :=
      ⟨by rw [Complex.add_re]; exact memIv_add hacc2.1 hnode.2.1,
       by rw [Complex.add_im]; exact memIv_add hacc2.2 hnode.2.2⟩
    have hrec := ih (start + 1) (accVal.1 + nodeHTrunc t z start, accVal.2 + nodeHpTrunc t z start)
      (ivAdd acc.1 v.1, ivAdd acc.2.1 v.2.1, ivAdd acc.2.2.1 v.2.2.1, ivAdd acc.2.2.2 v.2.2.2)
      (by omega) hacc1' hacc2'
    dsimp only at hrec ⊢
    have hsplit : ∀ f : ℕ → ℂ,
        accVal.1 + ∑ k ∈ Finset.Ico start (start + (len + 1)), f k =
        (accVal.1 + f start) + ∑ k ∈ Finset.Ico (start + 1) (start + 1 + len), f k := by
      intro f
      have h1 : start + (len + 1) = start + 1 + len := by omega
      rw [h1, Finset.sum_eq_sum_Ico_succ_bot (by omega : start < start + 1 + len)]
      ring
    have hsplit2 : ∀ f : ℕ → ℂ,
        accVal.2 + ∑ k ∈ Finset.Ico start (start + (len + 1)), f k =
        (accVal.2 + f start) + ∑ k ∈ Finset.Ico (start + 1) (start + 1 + len), f k := by
      intro f
      have h1 : start + (len + 1) = start + 1 + len := by omega
      rw [h1, Finset.sum_eq_sum_Ico_succ_bot (by omega : start < start + 1 + len)]
      ring
    rw [hsplit, hsplit2]
    exact hrec


public noncomputable def x0Val : ℝ := (x0Num : ℝ) / (x0Den : ℝ)
public noncomputable def y0Val : ℝ := (y0Num : ℝ) / (y0Den : ℝ)
public noncomputable def z0Val : ℂ := (x0Val : ℂ) + (y0Val : ℂ) * I
public noncomputable def rVal : ℝ := (1 : ℝ) / (rDen : ℝ)
public noncomputable def M2Val : ℝ := (1 : ℝ) / (10 : ℝ) ^ 69

private def add4 (a b : Iv × Iv × Iv × Iv) : Iv × Iv × Iv × Iv :=
  (ivAdd a.1 b.1, ivAdd a.2.1 b.2.1, ivAdd a.2.2.1 b.2.2.1, ivAdd a.2.2.2 b.2.2.2)

public def totSum960 : Iv × Iv × Iv × Iv :=
  add4 (add4 (add4 (add4 chunk0Lit chunk1Lit) chunk2Lit) chunk3Lit) chunk4Lit

public def hr960 : Iv := ivWiden totSum960.1 quadErr960Lit.2
public def hi960 : Iv := ivWiden totSum960.2.1 quadErr960Lit.2
public def dhr960 : Iv := ivWiden totSum960.2.2.1 quadErr960Lit.2
public def dhi960 : Iv := ivWiden totSum960.2.2.2 quadErr960Lit.2

public def hAbs960 : Iv := ivCAbs hr960 hi960
public def hpAbs960 : Iv := ivCAbs dhr960 dhi960

public def rIv960 : Iv := ivFromRat cfg960 1 rDen
public def m2Iv960 : Iv := ivFromRat cfg960 1 ((10 : Int) ^ 69)

private noncomputable def eThetaBound : ℝ :=
  (7 / 4 : ℝ) ^ 2 * (64 * ((nTheta + 1 : ℕ) : ℝ)) *
    Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
    Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))

private theorem memIv_pi960 : memIv cfg960 Real.pi pi960Lit := by
  rw [← pi960Lit_eq]; exact memIv_computePi (IvCfg.valid_mk P) nPi

private theorem memIv_halfPi960 : memIv cfg960 (Real.pi / 2) halfPi960Lit := by
  rw [← halfPi960Lit_eq]; simpa using memIv_divInt memIv_pi960 (by norm_num : (2 : Int) ≠ 0)

private theorem memIv_pi5960 : memIv cfg960 (Real.pi / 5) pi5960Lit := by
  rw [← pi5960Lit_eq]; simpa using memIv_divInt memIv_pi960 (by norm_num : (5 : Int) ≠ 0)

private theorem memIv_kappa960 : memIv cfg960 dhKappa kappa960Lit := by
  have hc960 : cfg960.Valid := IvCfg.valid_mk P
  rw [← kappa960Lit_eq]
  unfold dhKappa computeKappa
  simp only [Nat.cast_ofNat]
  have h5 : memIv cfg960 (5 : ℝ) (ivFromInt cfg960 5) := by simpa using memIv_fromInt hc960 5
  have hs5 : memIv cfg960 (Real.sqrt 5) (ivSqrt cfg960 (ivFromInt cfg960 5)) :=
    memIv_sqrt hc960 h5 (by decide +kernel)
  have h2s5 : memIv cfg960 (2 * Real.sqrt 5) (ivMulInt (ivSqrt cfg960 (ivFromInt cfg960 5)) 2) := by
    simpa [mul_comm] using memIv_mulInt hs5 2
  have h10sub : memIv cfg960 (10 - 2 * Real.sqrt 5)
      (ivSub (ivFromInt cfg960 10) (ivMulInt (ivSqrt cfg960 (ivFromInt cfg960 5)) 2)) :=
    memIv_sub (by simpa using memIv_fromInt hc960 10) h2s5
  have hnum : memIv cfg960 (Real.sqrt (10 - 2 * Real.sqrt 5) - 2)
      (ivSub (ivSqrt cfg960 (ivSub (ivFromInt cfg960 10) (ivMulInt (ivSqrt cfg960 (ivFromInt cfg960 5)) 2)))
        (ivFromInt cfg960 2)) :=
    memIv_sub (memIv_sqrt hc960 h10sub (by decide +kernel)) (by simpa using memIv_fromInt hc960 2)
  have hden : memIv cfg960 (Real.sqrt 5 - 1)
      (ivSub (ivSqrt cfg960 (ivFromInt cfg960 5)) (ivFromInt cfg960 1)) :=
    memIv_sub hs5 (by simpa using memIv_fromInt hc960 1)
  exact memIv_div hc960 hnum hden (by decide +kernel)

private theorem memIv_dhQuadErr960 :
    memIv cfg960 (eThetaBound + dhTrapPoissErr step (7 / 4)) quadErr960Lit := by
  have hc960 : cfg960.Valid := IvCfg.valid_mk P
  have hP6 : 6 ≤ cfg960.P := by decide +kernel
  have hxcut : cfg960.xCut = ((5 * cfg960.P) / 7 + 2 : Nat) := rfl
  rw [← quadErr960Lit_eq]
  unfold dhQuadErrIv eThetaBound dhTrapPoissErr
  dsimp only
  have ha : memIv cfg960 (7 / 20 : ℝ) (ivFromRat cfg960 7 20) := by
    simpa using memIv_fromRat hc960 7 20 (by norm_num)
  have hu : memIv cfg960 (7 / 4 : ℝ) (ivFromRat cfg960 7 4) := by
    simpa using memIv_fromRat hc960 7 4 (by norm_num)
  have hu2 : memIv cfg960 ((7 / 4 : ℝ) ^ 2) (ivSqr cfg960 (ivFromRat cfg960 7 4)) :=
    memIv_sqr hc960 hu
  set nt1 : Int := ((nTheta + 1 : Nat) : Int)
  have hcoef : memIv cfg960 ((7 / 4 : ℝ) ^ 2 * (64 * ((nTheta + 1 : ℕ) : ℝ)))
      (ivMulInt (ivSqr cfg960 (ivFromRat cfg960 7 4)) (64 * nt1)) := by
    have hm := memIv_mulInt hu2 (64 * nt1)
    have heq : (7 / 4 : ℝ) ^ 2 * ((64 * nt1 : Int) : ℝ) = (7 / 4 : ℝ) ^ 2 * (64 * ((nTheta + 1 : ℕ) : ℝ)) := by
      dsimp [nt1]; push_cast; ring
    rwa [heq] at hm
  have harg1 : memIv cfg960 (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4)
      (ivAdd (ivMulInt (ivFromRat cfg960 7 4) 3) (ivDivInt (ivSqr cfg960 (ivFromRat cfg960 7 4)) 4)) := by
    have h1 : memIv cfg960 (3 * (7 / 4 : ℝ)) (ivMulInt (ivFromRat cfg960 7 4) 3) := by
      simpa [mul_comm] using memIv_mulInt hu 3
    have h2 : memIv cfg960 ((7 / 4 : ℝ) ^ 2 / 4) (ivDivInt (ivSqr cfg960 (ivFromRat cfg960 7 4)) 4) := by
      simpa using memIv_divInt hu2 (by norm_num : (4 : Int) ≠ 0)
    exact memIv_add h1 h2
  have hexp1 : memIv cfg960 (Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4))
      (expIv cfg960 (ivAdd (ivMulInt (ivFromRat cfg960 7 4) 3)
        (ivDivInt (ivSqr cfg960 (ivFromRat cfg960 7 4)) 4)) nExp) :=
    memIv_expIv hc960 hP6 hxcut harg1 (by decide +kernel) (by decide +kernel) nExp
  have harg2 : memIv cfg960 (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))
      (ivNeg (ivMulInt pi5960Lit (nt1 * nt1))) := by
    have hm := memIv_neg (memIv_mulInt memIv_pi5960 (nt1 * nt1))
    have heq : -(Real.pi / 5 * ((nt1 * nt1 : Int) : ℝ)) =
        -(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))) := by
      dsimp [nt1]; push_cast; ring
    rwa [heq] at hm
  have hexp2 : memIv cfg960 (Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ)))))
      (expIv cfg960 (ivNeg (ivMulInt pi5960Lit (nt1 * nt1))) nExp) :=
    memIv_expIv hc960 hP6 hxcut harg2 (by decide +kernel) (by decide +kernel) nExp
  have heTheta : memIv cfg960
      ((7 / 4 : ℝ) ^ 2 * (64 * ((nTheta + 1 : ℕ) : ℝ)) *
        Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
        Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ)))))
      (ivMul cfg960
        (ivMul cfg960 (ivMulInt (ivSqr cfg960 (ivFromRat cfg960 7 4)) (64 * nt1))
          (expIv cfg960 (ivAdd (ivMulInt (ivFromRat cfg960 7 4) 3)
            (ivDivInt (ivSqr cfg960 (ivFromRat cfg960 7 4)) 4)) nExp))
        (expIv cfg960 (ivNeg (ivMulInt pi5960Lit (nt1 * nt1))) nExp)) :=
    memIv_mul hc960 (memIv_mul hc960 hcoef hexp1) hexp2
  have h4U : memIv cfg960 (4 * (7 / 4 : ℝ)) (ivMulInt (ivFromRat cfg960 7 4) 4) := by
    simpa [mul_comm] using memIv_mulInt hu 4
  have he4U : memIv cfg960 (Real.exp (4 * (7 / 4 : ℝ))) (expIv cfg960 (ivMulInt (ivFromRat cfg960 7 4) 4) nExp) :=
    memIv_expIv hc960 hP6 hxcut h4U (by decide +kernel) (by decide +kernel) nExp
  have hargTail : memIv cfg960 (4 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4 - Real.pi / 5 * Real.exp (4 * (7 / 4 : ℝ)))
      (ivSub (ivAdd (ivMulInt (ivFromRat cfg960 7 4) 4) (ivDivInt (ivSqr cfg960 (ivFromRat cfg960 7 4)) 4))
        (ivMul cfg960 pi5960Lit (expIv cfg960 (ivMulInt (ivFromRat cfg960 7 4) 4) nExp))) :=
    memIv_sub (memIv_add h4U (by simpa using memIv_divInt hu2 (by norm_num : (4 : Int) ≠ 0)))
      (memIv_mul hc960 memIv_pi5960 he4U)
  have heTail : memIv cfg960 (64 * Real.exp (4 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4 - Real.pi / 5 * Real.exp (4 * (7 / 4 : ℝ))))
      (ivMulInt (expIv cfg960 (ivSub (ivAdd (ivMulInt (ivFromRat cfg960 7 4) 4)
        (ivDivInt (ivSqr cfg960 (ivFromRat cfg960 7 4)) 4))
        (ivMul cfg960 pi5960Lit (expIv cfg960 (ivMulInt (ivFromRat cfg960 7 4) 4) nExp))) nExp) 64) := by
    have hm := memIv_mulInt (memIv_expIv hc960 hP6 hxcut hargTail (by decide +kernel) (by decide +kernel) nExp) 64
    simpa [mul_comm] using hm
  have hargPoiss : memIv cfg960 ((481 - 2 * Real.pi * (step : ℝ)) * (7 / 20 : ℝ))
      (ivMul cfg960 (ivSub (ivFromInt cfg960 481) (ivMulInt pi960Lit (2 * (step : Int)))) (ivFromRat cfg960 7 20)) := by
    have h2p : memIv cfg960 (2 * Real.pi * (step : ℝ)) (ivMulInt pi960Lit (2 * (step : Int))) := by
      have hm := memIv_mulInt memIv_pi960 (2 * (step : Int))
      have heq : Real.pi * ((2 * (step : Int) : Int) : ℝ) = 2 * Real.pi * (step : ℝ) := by push_cast; ring
      rwa [heq] at hm
    exact memIv_mul hc960 (memIv_sub (by simpa using memIv_fromInt hc960 481) h2p) ha
  have hePoiss : memIv cfg960 (6001 * Real.exp ((481 - 2 * Real.pi * (step : ℝ)) * (7 / 20 : ℝ)))
      (ivMulInt (expIv cfg960 (ivMul cfg960 (ivSub (ivFromInt cfg960 481)
        (ivMulInt pi960Lit (2 * (step : Int)))) (ivFromRat cfg960 7 20)) nExp) 6001) := by
    have hm := memIv_mulInt (memIv_expIv hc960 hP6 hxcut hargPoiss (by decide +kernel) (by decide +kernel) nExp) 6001
    simpa [mul_comm] using hm
  have htot := memIv_add (memIv_add heTheta heTail) hePoiss
  rwa [add_assoc] at htot

private theorem t0Bound_eq_rat : t0Bound = (t0Num : ℝ) / (t0Den : ℝ) := by
  unfold t0Bound t0Num t0Den; norm_num

private theorem t0_bounds : 0 ≤ t0Bound ∧ t0Bound ≤ 1 / 4 := by
  rw [t0Bound_eq_rat]; unfold t0Num t0Den; constructor <;> norm_num

private theorem z0_bounds : |z0Val.re| ≤ 481 ∧ |z0Val.im| ≤ 1 / 4 := by
  have hre : z0Val.re = x0Val := by simp [z0Val]
  have him : z0Val.im = y0Val := by simp [z0Val]
  rw [hre, him]; unfold x0Val y0Val x0Num x0Den y0Num y0Den
  constructor <;> norm_num

public theorem rVal_pos : 0 < rVal := by unfold rVal rDen; norm_num
public theorem M2Val_nonneg : 0 ≤ M2Val := by unfold M2Val; positivity
public theorem rVal_lt_y0 : rVal < z0Val.im := by
  have him : z0Val.im = y0Val := by simp [z0Val]
  rw [him]; unfold rVal y0Val rDen y0Num y0Den; norm_num

public theorem dh_deriv2_le_M2Val (z : ℂ) (hz : z ∈ Metric.closedBall z0Val rVal) :
    ‖deriv (deriv (dhH t0Bound)) z‖ ≤ M2Val := by
  have hdist : ‖z - z0Val‖ ≤ rVal := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hre_diff : |z.re - x0Val| ≤ rVal := by
    have : z.re - x0Val = (z - z0Val).re := by simp [z0Val]
    rw [this]; exact (Complex.abs_re_le_norm _).trans hdist
  have him_diff : |z.im - y0Val| ≤ rVal := by
    have : z.im - y0Val = (z - z0Val).im := by simp [z0Val]
    rw [this]; exact (Complex.abs_im_le_norm _).trans hdist
  have hz_re : 4806 / 10 ≤ z.re := by
    have h1 : 4806 / 10 + rVal ≤ x0Val := by unfold x0Val rVal x0Num x0Den rDen; norm_num
    have h2 := (abs_le.mp hre_diff).1
    linarith
  have hz_im : |z.im| ≤ 1 / 4 := by
    have h1 : |y0Val| + rVal ≤ 1 / 4 := by unfold y0Val rVal y0Num y0Den rDen; norm_num
    have h2 : |z.im| ≤ |z.im - y0Val| + |y0Val| := by
      have := abs_add_le (z.im - y0Val) y0Val; simpa using this
    linarith
  exact dhH_deriv2_le_M2 t0_bounds.1 t0_bounds.2 hz_re hz_im

private theorem trunc_diff_H_and_Hp (t : ℝ) (z : ℂ)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (hz_im : |z.im| * (7 / 4 : ℝ) ≤ 1 / 2) :
    let h : ℝ := 1 / (step : ℝ)
    let fH : ℝ → ℂ := fun u => ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))
    let fHp : ℝ → ℂ := fun u => -(u : ℂ) * ((Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.sin (z * (u : ℂ))
    let trapH : ℂ := (h : ℂ) * fH 0 + 2 * (h : ℂ) * ∑ k ∈ Finset.range nNodes, fH (((k + 1 : ℕ) : ℝ) * h)
    let trapHp : ℂ := (h : ℂ) * fHp 0 + 2 * (h : ℂ) * ∑ k ∈ Finset.range nNodes, fHp (((k + 1 : ℕ) : ℝ) * h)
    ‖(∑ k ∈ Finset.range 631, nodeHTrunc t z k) - trapH‖ ≤ eThetaBound ∧
      ‖(∑ k ∈ Finset.range 631, nodeHpTrunc t z k) - trapHp‖ ≤ eThetaBound := by
  intro h fH fHp trapH trapHp
  have hExp_yz : ∀ u : ℝ, 0 ≤ u → u ≤ 7 / 4 → Real.exp (|z.im| * u) ≤ 2 := by
    intro u hu0 hu74
    have h1 : |z.im| * u ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hu74 (abs_nonneg _)).trans hz_im
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.exp_le_exp.mpr h1).trans h2
  constructor
  · let gH : ℕ → ℂ := fun k =>
      let u : ℝ := (k : ℝ) / (step : ℝ);
      ((nodeWeight k * Real.exp (t * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))
    have htrap_eq : trapH = ∑ k ∈ Finset.range 631, gH k := by
      rw [Finset.sum_range_succ']
      dsimp only [trapH, gH, fH, nodeWeight, h, nNodes]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero, zero_div]
      rw [Finset.mul_sum]
      have hsum_k : (∑ k ∈ Finset.range 630,
          2 * ((1 / (step : ℝ) : ℝ) : ℂ) *
            (((Real.exp (t * (((k + 1 : ℕ) : ℝ) * (1 / (step : ℝ))) ^ 2) *
              dhPhi (((k + 1 : ℕ) : ℝ) * (1 / (step : ℝ))) : ℝ) : ℂ) *
            Complex.cos (z * ((((k + 1 : ℕ) : ℝ) * (1 / (step : ℝ)) : ℝ) : ℂ)))) =
          ∑ k ∈ Finset.range 630,
            (((2 / (step : ℝ)) * Real.exp (t * (((k + 1 : ℕ) : ℝ) / (step : ℝ)) ^ 2) *
              dhPhi (((k + 1 : ℕ) : ℝ) / (step : ℝ)) : ℝ) : ℂ) *
            Complex.cos (z * ((((k + 1 : ℕ) : ℝ) / (step : ℝ) : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hu_eq : ((k + 1 : ℕ) : ℝ) * (1 / (step : ℝ)) = ((k + 1 : ℕ) : ℝ) / (step : ℝ) := by ring
        rw [hu_eq]; push_cast; ring
      rw [hsum_k]; push_cast; ring
    rw [htrap_eq, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range 631,
        ‖nodeHTrunc t z k - gH k‖ ≤
          nodeWeight k * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) := by
      intro k hk
      simp only [Finset.mem_range] at hk
      set u : ℝ := (k : ℝ) / (step : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu74 : u ≤ 7 / 4 := by
        dsimp [u]; unfold step
        have : (k : ℝ) ≤ 630 := by exact_mod_cast (by omega : k ≤ 630)
        linarith
      have hdiff : nodeHTrunc t z k - gH k =
          ((nodeWeight k * Real.exp (t * u ^ 2) * (dhPhiTrunc u - dhPhi u) : ℝ) : ℂ) *
            Complex.cos (z * (u : ℂ)) := by
        dsimp [nodeHTrunc, gH, u]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by unfold nodeWeight; split_ifs <;> (unfold step; positivity)),
          abs_of_pos (Real.exp_pos _), abs_sub_comm]
      have htr := dhPhi_trunc_err hu0 (by unfold nTheta; omega : 10 ≤ nTheta)
      have htr' : |dhPhi u - dhPhiTrunc u| ≤
          8 * ((nTheta + 1 : ℕ) : ℝ) * Real.exp (3 * (7 / 4 : ℝ)) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ)))) := by
        refine htr.trans ?_
        have hsq : -(Real.pi / 5) * ((nTheta + 1 : ℕ) : ℝ) ^ 2 =
            -(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))) := by ring
        rw [hsq]
        gcongr
      have htu : Real.exp (t * u ^ 2) ≤ Real.exp ((7 / 4 : ℝ) ^ 2 / 4) := by
        apply Real.exp_le_exp.mpr
        have hu2 : u ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu74 2
        nlinarith
      have hcos : ‖Complex.cos (z * (u : ℂ))‖ ≤ 2 :=
        (norm_cos_mul_ofReal_le z hu0).trans (hExp_yz u hu0 hu74)
      have hnw : 0 ≤ nodeWeight k := by unfold nodeWeight; split_ifs <;> (unfold step; positivity)
      calc nodeWeight k * Real.exp (t * u ^ 2) * |dhPhi u - dhPhiTrunc u| * ‖Complex.cos (z * (u : ℂ))‖
          ≤ nodeWeight k * Real.exp ((7 / 4 : ℝ) ^ 2 / 4) *
            (8 * ((nTheta + 1 : ℕ) : ℝ) * Real.exp (3 * (7 / 4 : ℝ)) *
              Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) * 2 := by gcongr
        _ = nodeWeight k * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            (Real.exp (3 * (7 / 4 : ℝ)) * Real.exp ((7 / 4 : ℝ) ^ 2 / 4)) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) := by ring
        _ = nodeWeight k * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) := by
            rw [← Real.exp_add]
    have hwsum : (∑ k ∈ Finset.range 631, nodeWeight k) ≤ 4 * (7 / 4 : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ']
      have h1 : nodeWeight 0 = 1 / 360 := by unfold nodeWeight step; norm_num
      have h2 : ∀ k ∈ Finset.range 630, nodeWeight (k + 1) = 2 / 360 := by
        intro k _; unfold nodeWeight step; norm_num
      rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    calc ‖∑ k ∈ Finset.range 631, (nodeHTrunc t z k - gH k)‖
        ≤ ∑ k ∈ Finset.range 631, ‖nodeHTrunc t z k - gH k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range 631, nodeWeight k * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range 631, nodeWeight k) * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * (7 / 4 : ℝ) ^ 2) * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) := by gcongr
      _ = eThetaBound := by unfold eThetaBound; ring
  · let gHp : ℕ → ℂ := fun k =>
      let u : ℝ := (k : ℝ) / (step : ℝ);
      (-((nodeWeight k * Real.exp (t * u ^ 2) * dhPhi u * u : ℝ) : ℂ)) * Complex.sin (z * (u : ℂ))
    have htrap_eq : trapHp = ∑ k ∈ Finset.range 631, gHp k := by
      rw [Finset.sum_range_succ']
      dsimp only [trapHp, gHp, fHp, nodeWeight, h, nNodes]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero, zero_div]
      rw [Finset.mul_sum]
      have hsum_k : (∑ k ∈ Finset.range 630,
          2 * ((1 / (step : ℝ) : ℝ) : ℂ) *
            (-((((k + 1 : ℕ) : ℝ) * (1 / (step : ℝ)) : ℝ) : ℂ) *
              ((Real.exp (t * (((k + 1 : ℕ) : ℝ) * (1 / (step : ℝ))) ^ 2) *
                dhPhi (((k + 1 : ℕ) : ℝ) * (1 / (step : ℝ))) : ℝ) : ℂ) *
            Complex.sin (z * ((((k + 1 : ℕ) : ℝ) * (1 / (step : ℝ)) : ℝ) : ℂ)))) =
          ∑ k ∈ Finset.range 630,
            (-(((2 / (step : ℝ)) * Real.exp (t * (((k + 1 : ℕ) : ℝ) / (step : ℝ)) ^ 2) *
              dhPhi (((k + 1 : ℕ) : ℝ) / (step : ℝ)) * (((k + 1 : ℕ) : ℝ) / (step : ℝ)) : ℝ) : ℂ)) *
            Complex.sin (z * ((((k + 1 : ℕ) : ℝ) / (step : ℝ) : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hu_eq : ((k + 1 : ℕ) : ℝ) * (1 / (step : ℝ)) = ((k + 1 : ℕ) : ℝ) / (step : ℝ) := by ring
        rw [hu_eq]; push_cast; ring
      rw [hsum_k]; push_cast; ring
    rw [htrap_eq, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range 631,
        ‖nodeHpTrunc t z k - gHp k‖ ≤
          (nodeWeight k * ((k : ℝ) / (step : ℝ))) * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) := by
      intro k hk
      simp only [Finset.mem_range] at hk
      set u : ℝ := (k : ℝ) / (step : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu74 : u ≤ 7 / 4 := by
        dsimp [u]; unfold step
        have : (k : ℝ) ≤ 630 := by exact_mod_cast (by omega : k ≤ 630)
        linarith
      have hdiff : nodeHpTrunc t z k - gHp k =
          (-((nodeWeight k * Real.exp (t * u ^ 2) * (dhPhiTrunc u - dhPhi u) * u : ℝ) : ℂ)) *
            Complex.sin (z * (u : ℂ)) := by
        dsimp [nodeHpTrunc, gHp, u]; push_cast; ring
      rw [hdiff, neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by unfold nodeWeight; split_ifs <;> (unfold step; positivity)),
          abs_of_pos (Real.exp_pos _), abs_of_nonneg hu0, abs_sub_comm]
      have htr := dhPhi_trunc_err hu0 (by unfold nTheta; omega : 10 ≤ nTheta)
      have htr' : |dhPhi u - dhPhiTrunc u| ≤
          8 * ((nTheta + 1 : ℕ) : ℝ) * Real.exp (3 * (7 / 4 : ℝ)) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ)))) := by
        refine htr.trans ?_
        have hsq : -(Real.pi / 5) * ((nTheta + 1 : ℕ) : ℝ) ^ 2 =
            -(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))) := by ring
        rw [hsq]
        gcongr
      have htu : Real.exp (t * u ^ 2) ≤ Real.exp ((7 / 4 : ℝ) ^ 2 / 4) := by
        apply Real.exp_le_exp.mpr
        have hu2 : u ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu74 2
        nlinarith
      have hsin : ‖Complex.sin (z * (u : ℂ))‖ ≤ 2 :=
        (norm_sin_mul_ofReal_le z hu0).trans (hExp_yz u hu0 hu74)
      have hnw : 0 ≤ nodeWeight k := by unfold nodeWeight; split_ifs <;> (unfold step; positivity)
      calc nodeWeight k * Real.exp (t * u ^ 2) * |dhPhi u - dhPhiTrunc u| * u * ‖Complex.sin (z * (u : ℂ))‖
          ≤ nodeWeight k * Real.exp ((7 / 4 : ℝ) ^ 2 / 4) *
            (8 * ((nTheta + 1 : ℕ) : ℝ) * Real.exp (3 * (7 / 4 : ℝ)) *
              Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) * u * 2 := by gcongr
        _ = (nodeWeight k * u) * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            (Real.exp (3 * (7 / 4 : ℝ)) * Real.exp ((7 / 4 : ℝ) ^ 2 / 4)) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) := by ring
        _ = (nodeWeight k * u) * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) := by
            rw [← Real.exp_add]
    have hwsum : (∑ k ∈ Finset.range 631, nodeWeight k * ((k : ℝ) / (step : ℝ))) ≤ 4 * (7 / 4 : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ']
      have hle : ∀ k ∈ Finset.range 630, nodeWeight (k + 1) * (((k + 1 : ℕ) : ℝ) / (step : ℝ)) ≤ (2 / 360) * (7 / 4) := by
        intro k hk
        simp only [Finset.mem_range] at hk
        have hnw : nodeWeight (k + 1) = 2 / 360 := by unfold nodeWeight step; norm_num
        have hu : ((k + 1 : ℕ) : ℝ) / (step : ℝ) ≤ 7 / 4 := by
          unfold step
          have : ((k + 1 : ℕ) : ℝ) ≤ 630 := by exact_mod_cast (by omega : k + 1 ≤ 630)
          linarith
        rw [hnw]; linarith
      calc (∑ k ∈ Finset.range 630, nodeWeight (k + 1) * (((k + 1 : ℕ) : ℝ) / (step : ℝ))) +
            nodeWeight 0 * (((0 : ℕ) : ℝ) / (step : ℝ))
          ≤ (∑ _k ∈ Finset.range 630, ((2 / 360 : ℝ) * (7 / 4))) + 0 := by
            have := Finset.sum_le_sum hle; simp only [Nat.cast_zero, zero_div, mul_zero]; linarith
        _ = 630 * ((2 / 360 : ℝ) * (7 / 4)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
        _ ≤ 4 * (7 / 4 : ℝ) ^ 2 := by norm_num
    calc ‖∑ k ∈ Finset.range 631, (nodeHpTrunc t z k - gHp k)‖
        ≤ ∑ k ∈ Finset.range 631, ‖nodeHpTrunc t z k - gHp k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range 631, (nodeWeight k * ((k : ℝ) / (step : ℝ))) * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range 631, nodeWeight k * ((k : ℝ) / (step : ℝ))) * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * (7 / 4 : ℝ) ^ 2) * (16 * ((nTheta + 1 : ℕ) : ℝ) *
            Real.exp (3 * (7 / 4 : ℝ) + (7 / 4 : ℝ) ^ 2 / 4) *
            Real.exp (-(Real.pi / 5 * (((nTheta + 1 : ℕ) : ℝ) * ((nTheta + 1 : ℕ) : ℝ))))) := by gcongr
      _ = eThetaBound := by unfold eThetaBound; ring

public theorem dh_hAbs_and_hpAbs_enclosure :
    memIv cfg960 ‖dhH t0Bound z0Val‖ hAbs960 ∧
      memIv cfg960 ‖deriv (dhH t0Bound) z0Val‖ hpAbs960 := by
  have hc960 : cfg960.Valid := IvCfg.valid_mk P
  have hS960 : (0 : ℝ) < (cfg960.S : ℝ) := ivCfg_S_pos hc960
  have ht_mem : memIv cfg960 t0Bound tIvLit := by
    rw [← tIvLit_eq, t0Bound_eq_rat]; exact memIv_fromRat hc960 t0Num t0Den (by decide +kernel)
  have hx_mem : memIv cfg960 x0Val xIvLit := by
    rw [← xIvLit_eq]; exact memIv_fromRat hc960 x0Num x0Den (by decide +kernel)
  have hy_mem : memIv cfg960 y0Val yIvLit := by
    rw [← yIvLit_eq]; exact memIv_fromRat hc960 y0Num y0Den (by decide +kernel)
  have hpi5_0 : 0 ≤ pi5960Lit.1 := by decide +kernel
  have hpi5_1 : pi5960Lit.2 ≤ cfg960.S := by decide +kernel
  have ht0_iv : 0 ≤ tIvLit.1 := by decide +kernel
  have ht1_iv : tIvLit.2 ≤ cfg960.S := by decide +kernel
  have hy_small : |y0Val| * (7 / 4 : ℝ) ≤ 1 / 2 := by
    unfold y0Val y0Num y0Den; norm_num
  have hzero_acc : memCIv cfg960 (0 : ℂ) (0, 0) (0, 0) :=
    ⟨by simp [memIv], by simp [memIv]⟩
  have hc0 := memIv_dhSumRange hc960 (by decide +kernel) rfl memIv_halfPi960 memIv_pi5960 hpi5_0 hpi5_1
    memIv_kappa960 ht_mem ht0_iv ht1_iv hx_mem hy_mem hy_small 127 0 (0, 0) ((0, 0), (0, 0), (0, 0), (0, 0))
    (by decide +kernel) hzero_acc hzero_acc
  have hc1 := memIv_dhSumRange hc960 (by decide +kernel) rfl memIv_halfPi960 memIv_pi5960 hpi5_0 hpi5_1
    memIv_kappa960 ht_mem ht0_iv ht1_iv hx_mem hy_mem hy_small 126 127 (0, 0) ((0, 0), (0, 0), (0, 0), (0, 0))
    (by decide +kernel) hzero_acc hzero_acc
  have hc2 := memIv_dhSumRange hc960 (by decide +kernel) rfl memIv_halfPi960 memIv_pi5960 hpi5_0 hpi5_1
    memIv_kappa960 ht_mem ht0_iv ht1_iv hx_mem hy_mem hy_small 126 253 (0, 0) ((0, 0), (0, 0), (0, 0), (0, 0))
    (by decide +kernel) hzero_acc hzero_acc
  have hc3 := memIv_dhSumRange hc960 (by decide +kernel) rfl memIv_halfPi960 memIv_pi5960 hpi5_0 hpi5_1
    memIv_kappa960 ht_mem ht0_iv ht1_iv hx_mem hy_mem hy_small 126 379 (0, 0) ((0, 0), (0, 0), (0, 0), (0, 0))
    (by decide +kernel) hzero_acc hzero_acc
  have hc4 := memIv_dhSumRange hc960 (by decide +kernel) rfl memIv_halfPi960 memIv_pi5960 hpi5_0 hpi5_1
    memIv_kappa960 ht_mem ht0_iv ht1_iv hx_mem hy_mem hy_small 126 505 (0, 0) ((0, 0), (0, 0), (0, 0), (0, 0))
    (by decide +kernel) hzero_acc hzero_acc
  dsimp only at hc0 hc1 hc2 hc3 hc4
  rw [chunk0_eq] at hc0; rw [chunk1_eq] at hc1; rw [chunk2_eq] at hc2; rw [chunk3_eq] at hc3; rw [chunk4_eq] at hc4
  simp only [zero_add] at hc0 hc1 hc2 hc3 hc4
  have haddC : ∀ {a b : ℂ} {ar ai br bi : Iv},
      memCIv cfg960 a ar ai → memCIv cfg960 b br bi → memCIv cfg960 (a + b) (ivAdd ar br) (ivAdd ai bi) :=
    fun ha hb => ⟨by rw [Complex.add_re]; exact memIv_add ha.1 hb.1,
                  by rw [Complex.add_im]; exact memIv_add ha.2 hb.2⟩
  set sumHTrunc : ℂ := ∑ k ∈ Finset.range 631, nodeHTrunc t0Bound z0Val k
  set sumHpTrunc : ℂ := ∑ k ∈ Finset.range 631, nodeHpTrunc t0Bound z0Val k
  have hsum_full_H : memCIv cfg960 sumHTrunc totSum960.1 totSum960.2.1 := by
    have h01 := haddC hc0.1 hc1.1
    have h02 := haddC h01 hc2.1
    have h03 := haddC h02 hc3.1
    have h04 := haddC h03 hc4.1
    have hcat : (∑ k ∈ Finset.Ico 0 127, nodeHTrunc t0Bound z0Val k) +
        (∑ k ∈ Finset.Ico 127 253, nodeHTrunc t0Bound z0Val k) +
        (∑ k ∈ Finset.Ico 253 379, nodeHTrunc t0Bound z0Val k) +
        (∑ k ∈ Finset.Ico 379 505, nodeHTrunc t0Bound z0Val k) +
        (∑ k ∈ Finset.Ico 505 631, nodeHTrunc t0Bound z0Val k) = sumHTrunc := by
      rw [Finset.sum_Ico_consecutive (nodeHTrunc t0Bound z0Val) (by omega : 0 ≤ 127) (by omega : 127 ≤ 253),
          Finset.sum_Ico_consecutive (nodeHTrunc t0Bound z0Val) (by omega : 0 ≤ 253) (by omega : 253 ≤ 379),
          Finset.sum_Ico_consecutive (nodeHTrunc t0Bound z0Val) (by omega : 0 ≤ 379) (by omega : 379 ≤ 505),
          Finset.sum_Ico_consecutive (nodeHTrunc t0Bound z0Val) (by omega : 0 ≤ 505) (by omega : 505 ≤ 631),
          Nat.Ico_zero_eq_range]
    rwa [← hcat]
  have hsum_full_Hp : memCIv cfg960 sumHpTrunc totSum960.2.2.1 totSum960.2.2.2 := by
    have h01 := haddC hc0.2 hc1.2
    have h02 := haddC h01 hc2.2
    have h03 := haddC h02 hc3.2
    have h04 := haddC h03 hc4.2
    have hcat : (∑ k ∈ Finset.Ico 0 127, nodeHpTrunc t0Bound z0Val k) +
        (∑ k ∈ Finset.Ico 127 253, nodeHpTrunc t0Bound z0Val k) +
        (∑ k ∈ Finset.Ico 253 379, nodeHpTrunc t0Bound z0Val k) +
        (∑ k ∈ Finset.Ico 379 505, nodeHpTrunc t0Bound z0Val k) +
        (∑ k ∈ Finset.Ico 505 631, nodeHpTrunc t0Bound z0Val k) = sumHpTrunc := by
      rw [Finset.sum_Ico_consecutive (nodeHpTrunc t0Bound z0Val) (by omega : 0 ≤ 127) (by omega : 127 ≤ 253),
          Finset.sum_Ico_consecutive (nodeHpTrunc t0Bound z0Val) (by omega : 0 ≤ 253) (by omega : 253 ≤ 379),
          Finset.sum_Ico_consecutive (nodeHpTrunc t0Bound z0Val) (by omega : 0 ≤ 379) (by omega : 379 ≤ 505),
          Finset.sum_Ico_consecutive (nodeHpTrunc t0Bound z0Val) (by omega : 0 ≤ 505) (by omega : 505 ≤ 631),
          Nat.Ico_zero_eq_range]
    rwa [← hcat]
  set h : ℝ := 1 / (step : ℝ)
  let fH : ℝ → ℂ := fun u => ((Real.exp (t0Bound * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.cos (z0Val * (u : ℂ))
  let fHp : ℝ → ℂ := fun u => -(u : ℂ) * ((Real.exp (t0Bound * u ^ 2) * dhPhi u : ℝ) : ℂ) * Complex.sin (z0Val * (u : ℂ))
  set trapH : ℂ := (h : ℂ) * fH 0 + 2 * (h : ℂ) * ∑ k ∈ Finset.range nNodes, fH (((k + 1 : ℕ) : ℝ) * h)
  set trapHp : ℂ := (h : ℂ) * fHp 0 + 2 * (h : ℂ) * ∑ k ∈ Finset.range nNodes, fHp (((k + 1 : ℕ) : ℝ) * h)
  have htrunc := trunc_diff_H_and_Hp t0Bound z0Val t0_bounds.1 t0_bounds.2 (by simpa [z0Val] using hy_small)
  have htrunc_H : ‖sumHTrunc - trapH‖ ≤ eThetaBound := htrunc.1
  have htrunc_Hp : ‖sumHpTrunc - trapHp‖ ≤ eThetaBound := htrunc.2
  have hU_eq : (nNodes : ℝ) / (step : ℝ) = 7 / 4 := by unfold nNodes step; norm_num
  have herr_H := dhH_trapezoid_err t0_bounds.1 t0_bounds.2 z0_bounds.1 z0_bounds.2
    (step := step) (N := nNodes) (by unfold step; omega) (by rw [hU_eq])
  have herr_Hp := dhH_deriv_trapezoid_err t0_bounds.1 t0_bounds.2 z0_bounds.1 z0_bounds.2
    (step := step) (N := nNodes) (by unfold step; omega) (by rw [hU_eq])
  dsimp only at herr_H herr_Hp
  rw [hU_eq] at herr_H herr_Hp
  have hqe_le : (eThetaBound + dhTrapPoissErr step (7 / 4)) * (cfg960.S : ℝ) ≤ (quadErr960Lit.2 : ℝ) :=
    memIv_dhQuadErr960.2
  have htot_H : ‖sumHTrunc - dhH t0Bound z0Val‖ ≤ eThetaBound + dhTrapPoissErr step (7 / 4) := by
    have hsplit : sumHTrunc - dhH t0Bound z0Val = (sumHTrunc - trapH) + (trapH - dhH t0Bound z0Val) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add htrunc_H herr_H)
  have htot_Hp : ‖sumHpTrunc - deriv (dhH t0Bound) z0Val‖ ≤ eThetaBound + dhTrapPoissErr step (7 / 4) := by
    have hsplit : sumHpTrunc - deriv (dhH t0Bound) z0Val =
        (sumHpTrunc - trapHp) + (trapHp - deriv (dhH t0Bound) z0Val) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add htrunc_Hp herr_Hp)
  have hH_mem : memCIv cfg960 (dhH t0Bound z0Val) hr960 hi960 := by
    refine ⟨memIv_widen_err hc960 hsum_full_H.1 ?_, memIv_widen_err hc960 hsum_full_H.2 ?_⟩
    · have h1 : |sumHTrunc.re - (dhH t0Bound z0Val).re| ≤ eThetaBound + dhTrapPoissErr step (7 / 4) :=
        (Complex.abs_re_le_norm (sumHTrunc - dhH t0Bound z0Val)).trans htot_H
      exact (mul_le_mul_of_nonneg_right h1 hS960.le).trans hqe_le
    · have h1 : |sumHTrunc.im - (dhH t0Bound z0Val).im| ≤ eThetaBound + dhTrapPoissErr step (7 / 4) :=
        (Complex.abs_im_le_norm (sumHTrunc - dhH t0Bound z0Val)).trans htot_H
      exact (mul_le_mul_of_nonneg_right h1 hS960.le).trans hqe_le
  have hHp_mem : memCIv cfg960 (deriv (dhH t0Bound) z0Val) dhr960 dhi960 := by
    refine ⟨memIv_widen_err hc960 hsum_full_Hp.1 ?_, memIv_widen_err hc960 hsum_full_Hp.2 ?_⟩
    · have h1 : |sumHpTrunc.re - (deriv (dhH t0Bound) z0Val).re| ≤ eThetaBound + dhTrapPoissErr step (7 / 4) :=
        (Complex.abs_re_le_norm (sumHpTrunc - deriv (dhH t0Bound) z0Val)).trans htot_Hp
      exact (mul_le_mul_of_nonneg_right h1 hS960.le).trans hqe_le
    · have h1 : |sumHpTrunc.im - (deriv (dhH t0Bound) z0Val).im| ≤ eThetaBound + dhTrapPoissErr step (7 / 4) :=
        (Complex.abs_im_le_norm (sumHpTrunc - deriv (dhH t0Bound) z0Val)).trans htot_Hp
      exact (mul_le_mul_of_nonneg_right h1 hS960.le).trans hqe_le
  exact ⟨memIv_cAbs hc960 hH_mem, memIv_cAbs hc960 hHp_mem⟩

public theorem dh_newton_contraction_holds :
    ‖dhH t0Bound z0Val‖ + M2Val * rVal ^ 2 < ‖deriv (dhH t0Bound) z0Val‖ * rVal := by
  have hc960 : cfg960.Valid := IvCfg.valid_mk P
  have hS960 : (0 : ℝ) < (cfg960.S : ℝ) := ivCfg_S_pos hc960
  have hEnc := dh_hAbs_and_hpAbs_enclosure
  have hr_mem : memIv cfg960 rVal rIv960 := by
    unfold rVal rIv960; simpa using memIv_fromRat hc960 1 rDen (by decide +kernel)
  have hM2_mem : memIv cfg960 M2Val m2Iv960 := by
    unfold M2Val m2Iv960
    have h := memIv_fromRat hc960 1 ((10 : Int) ^ 69) (by positivity)
    have heq : ((1 : Int) : ℝ) / (((10 : Int) ^ 69 : Int) : ℝ) = (1 : ℝ) / (10 : ℝ) ^ 69 := by
      push_cast; norm_num
    rwa [heq] at h
  have hlhs_mem : memIv cfg960 (‖dhH t0Bound z0Val‖ + M2Val * rVal ^ 2)
      (ivAdd hAbs960 (ivMul cfg960 m2Iv960 (ivSqr cfg960 rIv960))) :=
    memIv_add hEnc.1 (memIv_mul hc960 hM2_mem (memIv_sqr hc960 hr_mem))
  have hrhs_mem : memIv cfg960 (‖deriv (dhH t0Bound) z0Val‖ * rVal)
      (ivMul cfg960 hpAbs960 rIv960) :=
    memIv_mul hc960 hEnc.2 hr_mem
  have hstrict : (ivAdd hAbs960 (ivMul cfg960 m2Iv960 (ivSqr cfg960 rIv960))).2 <
      (ivMul cfg960 hpAbs960 rIv960).1 := by decide +kernel
  have hstrictR : ((ivAdd hAbs960 (ivMul cfg960 m2Iv960 (ivSqr cfg960 rIv960))).2 : ℝ) <
      ((ivMul cfg960 hpAbs960 rIv960).1 : ℝ) := by exact_mod_cast hstrict
  have hmul_lt : (‖dhH t0Bound z0Val‖ + M2Val * rVal ^ 2) * (cfg960.S : ℝ) <
      (‖deriv (dhH t0Bound) z0Val‖ * rVal) * (cfg960.S : ℝ) :=
    lt_of_le_of_lt hlhs_mem.2 (lt_of_lt_of_le hstrictR hrhs_mem.1)
  exact lt_of_mul_lt_mul_right hmul_lt hS960.le

end DavenportHeilbronnDBN
