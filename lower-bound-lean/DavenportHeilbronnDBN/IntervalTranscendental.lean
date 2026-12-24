module

public import DavenportHeilbronnDBN.IntervalAtanExp
import all DavenportHeilbronnDBN.IntervalSound
import all DavenportHeilbronnDBN.IntervalArith
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric


namespace DavenportHeilbronnDBN


private theorem nat_le_sq_isqrtCeilNat (n : Nat) : n ≤ isqrtCeilNat n * isqrtCeilNat n := by
  unfold isqrtCeilNat
  dsimp only
  split
  · rename_i h
    exact le_of_eq (beq_iff_eq.mp h).symm
  · exact le_of_lt (Nat.lt_succ_sqrt n)

public theorem memIv_sqrt {cfg : IvCfg} (hc : cfg.Valid) {x : ℝ} {a : Iv}
    (ha : memIv cfg x a) (h0 : 0 ≤ a.1) :
    memIv cfg (Real.sqrt x) (ivSqrt cfg a) := by
  unfold ivSqrt
  have hnotneg : ¬ a.1 < 0 := not_lt.mpr h0
  rw [ite_eq_right hnotneg]
  dsimp only
  unfold memIv at ha ⊢
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hS_int : (0 : Int) < cfg.S := by
    have : (0 : ℝ) < (cfg.S : ℝ) := hS
    exact_mod_cast this
  have hx0 : 0 ≤ x := by
    have h1 : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast h0
    nlinarith [ha.1]
  have ha12 : a.1 ≤ a.2 := by
    have : (a.1 : ℝ) ≤ (a.2 : ℝ) := ha.1.trans ha.2
    exact_mod_cast this
  have hshift1 : (a.1 <<< cfg.P : Int) = a.1 * cfg.S := by
    rw [Int.shiftLeft_eq, hc.1]
  have hshift2 : (a.2 <<< cfg.P : Int) = a.2 * cfg.S := by
    rw [Int.shiftLeft_eq, hc.1]
  have hnlo_nn : 0 ≤ a.1 <<< cfg.P := by
    rw [hshift1]; exact mul_nonneg h0 hS_int.le
  have hnhi_nn : 0 ≤ a.2 <<< cfg.P := by
    rw [hshift2]; exact mul_nonneg (h0.trans ha12) hS_int.le
  have hnlo_R : ((a.1 <<< cfg.P).toNat : ℝ) = (a.1 : ℝ) * (cfg.S : ℝ) := by
    have : (((a.1 <<< cfg.P).toNat : Int) : ℝ) = ((a.1 <<< cfg.P : Int) : ℝ) := by
      rw [Int.toNat_of_nonneg hnlo_nn]
    rw [← Int.cast_natCast, this, hshift1, Int.cast_mul]
  have hnhi_R : ((a.2 <<< cfg.P).toNat : ℝ) = (a.2 : ℝ) * (cfg.S : ℝ) := by
    have : (((a.2 <<< cfg.P).toNat : Int) : ℝ) = ((a.2 <<< cfg.P : Int) : ℝ) := by
      rw [Int.toNat_of_nonneg hnhi_nn]
    rw [← Int.cast_natCast, this, hshift2, Int.cast_mul]
  have hsq_eq : (Real.sqrt x * (cfg.S : ℝ)) ^ 2 = x * (cfg.S : ℝ) * (cfg.S : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hx0]; ring
  constructor
  · have hlo_sq : ((isqrtNat (a.1 <<< cfg.P).toNat : Nat) : ℝ) ^ 2 ≤ (Real.sqrt x * (cfg.S : ℝ)) ^ 2 := by
      rw [hsq_eq]
      have h1 : isqrtNat (a.1 <<< cfg.P).toNat * isqrtNat (a.1 <<< cfg.P).toNat ≤ (a.1 <<< cfg.P).toNat :=
        Nat.sqrt_le _
      have h2 : ((isqrtNat (a.1 <<< cfg.P).toNat : Nat) : ℝ) ^ 2 ≤ ((a.1 <<< cfg.P).toNat : ℝ) := by
        rw [sq]; exact_mod_cast h1
      rw [hnlo_R] at h2
      nlinarith [ha.1, hS]
    have hnn : 0 ≤ Real.sqrt x * (cfg.S : ℝ) := mul_nonneg (Real.sqrt_nonneg x) hS.le
    have := abs_le_of_sq_le_sq' (by nlinarith [hlo_sq]) hnn
    simpa [Int.cast_natCast] using this.2
  · have hhi_sq : (Real.sqrt x * (cfg.S : ℝ)) ^ 2 ≤ ((isqrtCeilNat (a.2 <<< cfg.P).toNat : Nat) : ℝ) ^ 2 := by
      rw [hsq_eq]
      have h1 := nat_le_sq_isqrtCeilNat (a.2 <<< cfg.P).toNat
      have h2 : ((a.2 <<< cfg.P).toNat : ℝ) ≤ ((isqrtCeilNat (a.2 <<< cfg.P).toNat : Nat) : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast h1
      rw [hnhi_R] at h2
      nlinarith [ha.2, hS]
    have hnn1 : 0 ≤ Real.sqrt x * (cfg.S : ℝ) := mul_nonneg (Real.sqrt_nonneg x) hS.le
    have hnn2 : 0 ≤ ((isqrtCeilNat (a.2 <<< cfg.P).toNat : Nat) : ℝ) := Nat.cast_nonneg _
    have hle : Real.sqrt x * (cfg.S : ℝ) ≤ ((isqrtCeilNat (a.2 <<< cfg.P).toNat : Nat) : ℝ) := by
      nlinarith [hhi_sq]
    simpa [Int.cast_natCast] using hle


private theorem exp_underflow_le_inv_S' {cfg : IvCfg} (hc : cfg.Valid)
    (hxcut : cfg.xCut = ((5 * cfg.P) / 7 + 2 : Nat)) {x : Int}
    (hx : x ≤ -(cfg.xCut <<< cfg.P)) :
    Real.exp ((x : ℝ) / (cfg.S : ℝ)) * (cfg.S : ℝ) ≤ 1 := by
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hS_pow : (cfg.S : ℝ) = (2 : ℝ) ^ cfg.P := ivCfg_S_eq_pow hc
  have hshift : (cfg.xCut <<< cfg.P : Int) = cfg.xCut * cfg.S := by
    rw [Int.shiftLeft_eq, hc.1]
  have hxR : (x : ℝ) / (cfg.S : ℝ) ≤ -(cfg.xCut : ℝ) := by
    rw [div_le_iff₀ hS]
    have hx' : (x : ℝ) ≤ -((cfg.xCut : ℝ) * (cfg.S : ℝ)) := by
      have : x ≤ -(cfg.xCut * cfg.S) := by rwa [← hshift]
      exact_mod_cast this
    linarith
  have he5 : (2 : ℝ) ^ (7 : ℕ) ≤ Real.exp 5 := by
    have hs : ∑ m ∈ Finset.range 8, (5 : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp 5 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 8
    have hval : (2 : ℝ) ^ (7 : ℕ) ≤ ∑ m ∈ Finset.range 8, (5 : ℝ) ^ m / (Nat.factorial m : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hval.trans hs
  have hcut_ge : 5 * cfg.P ≤ 7 * ((5 * cfg.P) / 7 + 2) := by omega
  have hS_le : (cfg.S : ℝ) ≤ Real.exp (cfg.xCut : ℝ) := by
    rw [hS_pow, hxcut]
    have h1 : (2 : ℝ) ^ (5 * cfg.P) ≤ (2 : ℝ) ^ (7 * ((5 * cfg.P) / 7 + 2)) :=
      pow_le_pow_right₀ (by norm_num) hcut_ge
    have h2 : ((2 : ℝ) ^ (7 : ℕ)) ^ ((5 * cfg.P) / 7 + 2) ≤ (Real.exp 5) ^ ((5 * cfg.P) / 7 + 2) :=
      pow_le_pow_left₀ (by norm_num) he5 _
    have h3 : (2 : ℝ) ^ (7 * ((5 * cfg.P) / 7 + 2)) = ((2 : ℝ) ^ (7 : ℕ)) ^ ((5 * cfg.P) / 7 + 2) := by
      rw [← pow_mul]
    have h4 : (Real.exp 5) ^ ((5 * cfg.P) / 7 + 2) = Real.exp (5 * (((5 * cfg.P) / 7 + 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h5 : (2 : ℝ) ^ (5 * cfg.P) = ((2 : ℝ) ^ cfg.P) ^ (5 : ℕ) := by rw [← pow_mul, mul_comm]
    have h6 : Real.exp (5 * (((5 * cfg.P) / 7 + 2 : ℕ) : ℝ)) =
        (Real.exp (((5 * cfg.P) / 7 + 2 : ℕ) : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.exp_nat_mul]; congr 1
    have hpow : ((2 : ℝ) ^ cfg.P) ^ (5 : ℕ) ≤ (Real.exp (((5 * cfg.P) / 7 + 2 : ℕ) : ℝ)) ^ (5 : ℕ) := by
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (Real.exp_pos _).le hpow
  calc Real.exp ((x : ℝ) / (cfg.S : ℝ)) * (cfg.S : ℝ)
      ≤ Real.exp (-(cfg.xCut : ℝ)) * Real.exp (cfg.xCut : ℝ) :=
        mul_le_mul (Real.exp_le_exp.mpr hxR) hS_le hS.le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

private theorem expShift_le (lim ax : Int) (fuel k : Nat)
    (h : ax >>> (k + fuel) ≤ lim) :
    ax >>> (expShift lim ax fuel k) ≤ lim := by
  induction fuel generalizing k with
  | zero =>
    simpa [expShift] using h
  | succ f ih =>
    unfold expShift
    split
    · assumption
    · apply ih (k + 1)
      have : k + 1 + f = k + (f + 1) := by omega
      rwa [this]

private theorem int_shiftRight_nonneg_eq_ediv (a : Int) (_ha : 0 ≤ a) (k : Nat) :
    a >>> k = a / ((2 : Int) ^ k) := by
  rw [Int.shiftRight_eq_div_pow]
  push_cast
  rfl

public theorem memIv_expPt {cfg : IvCfg} (hc : cfg.Valid) (hP : 6 ≤ cfg.P)
    (hxcut : cfg.xCut = ((5 * cfg.P) / 7 + 2 : Nat)) {x : Int}
    (hx_hi : |x| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64) (nTerms : Nat) :
    memIv cfg (Real.exp ((x : ℝ) / (cfg.S : ℝ))) (expPt cfg x nTerms) := by
  unfold expPt
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hS_int : (0 : Int) < cfg.S := by
    have : (0 : ℝ) < (cfg.S : ℝ) := hS
    exact_mod_cast this
  by_cases hx0 : x == 0
  · rw [ite_eq_left hx0]
    have hxeq : x = 0 := beq_iff_eq.mp hx0
    subst hxeq
    unfold memIv
    simp
  · rw [ite_eq_right hx0]
    by_cases hcut : x ≤ -(cfg.xCut <<< cfg.P)
    · rw [ite_eq_left hcut]
      unfold memIv
      constructor
      · simp; positivity
      · simpa using exp_underflow_le_inv_S' hc hxcut hcut
    · rw [ite_eq_right hcut]
      dsimp only
      set ax : Int := if x < 0 then -x else x
      have hax_eq : ax = |x| := by
        dsimp [ax]; split_ifs with h
        · exact (abs_of_neg h).symm
        · exact (abs_of_nonneg (not_lt.mp h)).symm
      have hax_nn : 0 ≤ ax := by rw [hax_eq]; exact abs_nonneg x
      have hlim_eq : cfg.S >>> 5 = cfg.S / 32 := by
        simpa using int_shiftRight_nonneg_eq_ediv cfg.S hS_int.le 5
      have hax64 : ax >>> (0 + 64) ≤ cfg.S >>> 5 := by
        rw [Nat.zero_add, int_shiftRight_nonneg_eq_ediv ax hax_nn 64]
        have h264 : (0 : Int) < (2 : Int) ^ 64 := by positivity
        rw [Int.ediv_le_iff_le_mul h264]
        have : ax ≤ (cfg.S >>> 5) * (2 : Int) ^ 64 := by rwa [hax_eq]
        omega
      set k : Nat := expShift (cfg.S >>> 5) ax 64 0
      have hk_le : ax >>> k ≤ cfg.S >>> 5 := expShift_le (cfg.S >>> 5) ax 64 0 hax64
      have h2k_eq : ((1 : Int) <<< k) = (2 : Int) ^ k := by
        rw [Int.shiftLeft_eq, one_mul]
      have h2k_pos : (0 : Int) < (2 : Int) ^ k := by positivity
      have hax_div : ax / ((2 : Int) ^ k) ≤ cfg.S / 32 := by
        rw [← int_shiftRight_nonneg_eq_ediv ax hax_nn k, ← hlim_eq]; exact hk_le
      have hax_lt : ax < (cfg.S / 32 + 1) * (2 : Int) ^ k := by
        have hmod := Int.emod_lt_of_pos ax h2k_pos
        have hdm := Int.mul_ediv_add_emod ax ((2 : Int) ^ k)
        have h1 : (2 : Int) ^ k * (ax / (2 : Int) ^ k) ≤ (2 : Int) ^ k * (cfg.S / 32) :=
          mul_le_mul_of_nonneg_left hax_div h2k_pos.le
        linarith only [hmod, hdm, h1]
      have hS64 : (64 : Int) ≤ cfg.S := by
        have h1 : (2 : Int) ^ 6 ≤ (2 : Int) ^ cfg.P :=
          pow_le_pow_right₀ (by norm_num) hP
        rw [hc.1]; linarith only [h1]
      set d : Int := (1 : Int) <<< k
      have hd_eq : d = (2 : Int) ^ k := h2k_eq
      have hd_pos : 0 < d := by rw [hd_eq]; exact h2k_pos
      set ylo : Int := x / d
      set yhi : Int := cdiv x d
      have hylo_le : (ylo : ℝ) ≤ (x : ℝ) / (d : ℝ) := ediv_le_real_div x d hd_pos
      have hyhi_ge : (x : ℝ) / (d : ℝ) ≤ (yhi : ℝ) := real_div_le_cdiv x d hd_pos
      have hylo_abs : |ylo| * 4 ≤ cfg.S := by
        have h1 : -((cfg.S / 32 + 1) * d) < x := by rw [hd_eq]; linarith [(abs_le.mp (le_of_eq hax_eq.symm)).1, hax_lt]
        have h2 : x < (cfg.S / 32 + 1) * d := by rw [hd_eq]; linarith [(abs_le.mp (le_of_eq hax_eq.symm)).2, hax_lt]
        have hmod := Int.emod_lt_of_pos x hd_pos
        have hmod0 := Int.emod_nonneg x (ne_of_gt hd_pos)
        have hdm : d * ylo + x % d = x := Int.mul_ediv_add_emod x d
        have hlo_ge : -(cfg.S / 32 + 1) ≤ ylo := by
          by_contra hlt
          have hmul : d * ylo ≤ d * (-(cfg.S / 32 + 2)) := mul_le_mul_of_nonneg_left (by omega) hd_pos.le
          linarith only [hmul, h1, hmod, hdm]
        have hlo_le : ylo ≤ cfg.S / 32 := by
          by_contra hlt
          have hmul : d * (cfg.S / 32 + 1) ≤ d * ylo := mul_le_mul_of_nonneg_left (by omega) hd_pos.le
          linarith only [hmul, h2, hmod0, hdm]
        have habs : |ylo| ≤ cfg.S / 32 + 1 := abs_le.mpr ⟨hlo_ge, by omega⟩
        omega
      have hyhi_abs : |yhi| * 4 ≤ cfg.S := by
        have h1 : -((cfg.S / 32 + 1) * d) < x := by rw [hd_eq]; linarith [(abs_le.mp (le_of_eq hax_eq.symm)).1, hax_lt]
        have h2 : x < (cfg.S / 32 + 1) * d := by rw [hd_eq]; linarith [(abs_le.mp (le_of_eq hax_eq.symm)).2, hax_lt]
        have hmod := Int.emod_lt_of_pos (-x) hd_pos
        have hmod0 := Int.emod_nonneg (-x) (ne_of_gt hd_pos)
        have hdm : d * ((-x) / d) + (-x) % d = -x := Int.mul_ediv_add_emod (-x) d
        have hyhi_def : yhi = -((-x) / d) := rfl
        have hhi_ge : -(cfg.S / 32) ≤ yhi := by
          by_contra hlt
          have hmul : d * (cfg.S / 32 + 1) ≤ d * ((-x) / d) := mul_le_mul_of_nonneg_left (by omega) hd_pos.le
          linarith only [hmul, h1, hmod0, hdm]
        have hhi_le : yhi ≤ cfg.S / 32 + 1 := by
          by_contra hlt
          have hmul : d * ((-x) / d) ≤ d * (-(cfg.S / 32 + 2)) := mul_le_mul_of_nonneg_left (by omega) hd_pos.le
          linarith only [hmul, h2, hmod, hdm]
        have habs : |yhi| ≤ cfg.S / 32 + 1 := abs_le.mpr ⟨by omega, hhi_le⟩
        omega
      have hmem_lo := memIv_expSmallPt hc hylo_abs nTerms
      have hmem_hi := memIv_expSmallPt hc hyhi_abs nTerms
      set u : ℝ := (x : ℝ) / (cfg.S : ℝ) / ((2 : ℝ) ^ k)
      have hu_ge : (ylo : ℝ) / (cfg.S : ℝ) ≤ u := by
        dsimp [u]
        rw [div_right_comm]
        have : (ylo : ℝ) ≤ (x : ℝ) / ((2 : ℝ) ^ k) := by
          simpa [hd_eq, Int.cast_pow] using hylo_le
        exact div_le_div_of_nonneg_right this hS.le
      have hu_le : u ≤ (yhi : ℝ) / (cfg.S : ℝ) := by
        dsimp [u]
        rw [div_right_comm]
        have : (x : ℝ) / ((2 : ℝ) ^ k) ≤ (yhi : ℝ) := by
          simpa [hd_eq, Int.cast_pow] using hyhi_ge
        exact div_le_div_of_nonneg_right this hS.le
      have hbase : memIv cfg (Real.exp u) ((expSmallPt cfg ylo nTerms).1, (expSmallPt cfg yhi nTerms).2) := by
        unfold memIv at hmem_lo hmem_hi ⊢
        constructor
        · exact hmem_lo.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_ge) hS.le)
        · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) hS.le).trans hmem_hi.2
      have hpow := memIv_pow2Sqr hc k hbase
      have hexp_eq : (Real.exp u) ^ (2 ^ k) = Real.exp ((x : ℝ) / (cfg.S : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [u]
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        push_cast
        field_simp [h2k_ne]
      rwa [hexp_eq] at hpow

public theorem memIv_expIv {cfg : IvCfg} (hc : cfg.Valid) (hP : 6 ≤ cfg.P)
    (hxcut : cfg.xCut = ((5 * cfg.P) / 7 + 2 : Nat)) {x : ℝ} {a : Iv}
    (ha : memIv cfg x a)
    (hlo_hi : |a.1| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64)
    (hhi_hi : |a.2| ≤ (cfg.S >>> 5) * (2 : Int) ^ 64)
    (nTerms : Nat) :
    memIv cfg (Real.exp x) (expIv cfg a nTerms) := by
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have h1 := memIv_expPt hc hP hxcut hlo_hi nTerms
  have h2 := memIv_expPt hc hP hxcut hhi_hi nTerms
  unfold expIv
  unfold memIv at ha h1 h2 ⊢
  have hx1 : (a.1 : ℝ) / (cfg.S : ℝ) ≤ x := (div_le_iff₀ hS).mpr ha.1
  have hx2 : x ≤ (a.2 : ℝ) / (cfg.S : ℝ) := (le_div_iff₀ hS).mpr ha.2
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx1) hS.le),
         (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx2) hS.le).trans h2.2⟩


private theorem cos_term_antitone {u : ℝ} (hu : |u| ≤ 1) :
    Antitone (fun k : ℕ => u ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_eq : (Nat.factorial (2 * (k + 1)) : ℝ) =
      ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
    have : Nat.factorial (2 * (k + 1)) = (2 * k + 2) * (2 * k + 1) * Nat.factorial (2 * k) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    exact_mod_cast this
  have hpow_eq : u ^ (2 * (k + 1)) = u ^ (2 * k) * u ^ 2 := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
  have hu2k_nn : 0 ≤ u ^ (2 * k) := by
    rw [pow_mul]; positivity
  rw [hpow_eq, hfac_eq]
  have hden_ge : (1 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 2)
    have h2 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
    nlinarith
  have hden_pos : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
    positivity
  rw [div_le_div_iff₀ hden_pos hfac_pos]
  calc u ^ (2 * k) * u ^ 2 * (Nat.factorial (2 * k) : ℝ)
      ≤ u ^ (2 * k) * 1 * (Nat.factorial (2 * k) : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hu2k_nn) hfac_pos.le
    _ ≤ u ^ (2 * k) * (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ)) := by
        rw [mul_one, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hu2k_nn

private theorem sin_term_antitone {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Antitone (fun k : ℕ => u ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_eq : (Nat.factorial (2 * (k + 1) + 1) : ℝ) =
      ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
    have : Nat.factorial (2 * (k + 1) + 1) = (2 * k + 3) * (2 * k + 2) * Nat.factorial (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
          show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, mul_assoc]
    exact_mod_cast this
  have hpow_eq : u ^ (2 * (k + 1) + 1) = u ^ (2 * k + 1) * u ^ 2 := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
  have hu2k_nn : 0 ≤ u ^ (2 * k + 1) := pow_nonneg hu0 _
  rw [hpow_eq, hfac_eq]
  have hden_ge : (1 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 3)
    have h2 : (1 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 2)
    nlinarith
  have hden_pos : (0 : ℝ) < ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
    positivity
  rw [div_le_div_iff₀ hden_pos hfac_pos]
  calc u ^ (2 * k + 1) * u ^ 2 * (Nat.factorial (2 * k + 1) : ℝ)
      ≤ u ^ (2 * k + 1) * 1 * (Nat.factorial (2 * k + 1) : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hu2k_nn) hfac_pos.le
    _ ≤ u ^ (2 * k + 1) * (((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ)) := by
        rw [mul_one, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hu2k_nn

private theorem cosSinRedAux_spec {cfg : IvCfg} (hc : cfg.Valid) {r : Int}
    (hr : |r| ≤ cfg.S) {r2 : Iv} (hr2 : memIv cfg (((r : ℝ) / (cfg.S : ℝ)) ^ 2) r2)
    (k : Nat) (hk : 1 ≤ k) (tc ts : Iv) (clo chi slo shi : Int)
    (htc : memIv cfg (((r : ℝ) / (cfg.S : ℝ)) ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ)) tc)
    (hts : memIv cfg (((r : ℝ) / (cfg.S : ℝ)) ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ)) ts)
    (hclo : (clo : ℝ) ≤ (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * ((r : ℝ) / (cfg.S : ℝ)) ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) * (cfg.S : ℝ))
    (hchi : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * ((r : ℝ) / (cfg.S : ℝ)) ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) * (cfg.S : ℝ) ≤ (chi : ℝ))
    (hslo : (slo : ℝ) ≤ (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * ((r : ℝ) / (cfg.S : ℝ)) ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) * (cfg.S : ℝ))
    (hshi : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * ((r : ℝ) / (cfg.S : ℝ)) ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) * (cfg.S : ℝ) ≤ (shi : ℝ))
    (n : Nat) :
    let res := cosSinRedAux cfg r2 k tc ts clo chi slo shi n
    memIv cfg (Real.cos ((r : ℝ) / (cfg.S : ℝ))) res.1 ∧
    memIv cfg (Real.sin ((r : ℝ) / (cfg.S : ℝ))) res.2 := by
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  set u : ℝ := (r : ℝ) / (cfg.S : ℝ)
  have hu_abs : |u| ≤ 1 := by
    dsimp [u]
    rw [abs_div, abs_of_pos hS, div_le_one hS]
    exact_mod_cast hr
  induction n generalizing k tc ts clo chi slo shi with
  | zero =>
    unfold cosSinRedAux
    dsimp only
    constructor
    ·
      have hanti := cos_term_antitone hu_abs
      have hsum : HasSum (fun j : ℕ => (-1 : ℝ) ^ j * (u ^ (2 * j) / (Nat.factorial (2 * j) : ℝ))) (Real.cos u) := by
        simpa [mul_div_assoc] using Real.hasSum_cos u
      have hnn : ∀ j : ℕ, 0 ≤ u ^ (2 * j) / (Nat.factorial (2 * j) : ℝ) := fun j => by
        apply div_nonneg
        · rw [pow_mul]; positivity
        · exact Nat.cast_nonneg _
      have hbnd := alternating_sum_bounds hnn hanti hsum k
      have herr_le : |Real.cos u - ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)| ≤
          u ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ) := by
        have hstep : u ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) ≤
            u ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ) :=
          hanti (Nat.sub_le k 1)
        have hS_eq : ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (u ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) =
            ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j) / (Nat.factorial (2 * j) : ℝ) := by
          congr 1; ext j; ring
        rw [hS_eq] at hbnd
        by_cases hp : k % 2 == 0
        · rw [ite_eq_left hp] at hbnd
          rw [abs_le]; constructor <;> linarith [hnn k, hstep]
        · rw [ite_eq_right hp] at hbnd
          rw [abs_le]; constructor <;> linarith [hnn k, hstep]
      have hrem_ge : u ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ) * (cfg.S : ℝ) ≤
          ((max (max (-tc.1) tc.1) (max (-tc.2) tc.2) + 2 : Int) : ℝ) := by
        unfold memIv at htc
        have h1 : (tc.2 : ℝ) ≤ (max (max (-tc.1) tc.1) (max (-tc.2) tc.2) : Int) := by
          exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
        push_cast at h1 ⊢; linarith [htc.2]
      have hdiff : |Real.cos u * (cfg.S : ℝ) -
          (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) * (cfg.S : ℝ)| ≤
          ((max (max (-tc.1) tc.1) (max (-tc.2) tc.2) + 2 : Int) : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos hS]
        exact (mul_le_mul_of_nonneg_right herr_le hS.le).trans hrem_ge
      unfold memIv
      have hcos_bnd : -(cfg.S : ℝ) ≤ Real.cos u * (cfg.S : ℝ) ∧ Real.cos u * (cfg.S : ℝ) ≤ (cfg.S : ℝ) :=
        ⟨by nlinarith [Real.neg_one_le_cos u], by nlinarith [Real.cos_le_one u]⟩
      have hd := abs_le.mp hdiff
      push_cast at hd
      constructor
      · push_cast; exact max_le hcos_bnd.1 (by linarith)
      · push_cast; exact le_min hcos_bnd.2 (by linarith)
    ·
      have herr_le : |Real.sin u - ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)| ≤
          |u ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ)| := by
        have hv_nn : 0 ≤ |u| := abs_nonneg u
        have hanti := sin_term_antitone hv_nn hu_abs
        have hnn : ∀ j : ℕ, 0 ≤ |u| ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ) := fun j => by positivity
        have hsum_abs : HasSum (fun j : ℕ => (-1 : ℝ) ^ j * (|u| ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ))) (Real.sin |u|) := by
          simpa [mul_div_assoc] using Real.hasSum_sin |u|
        have hbnd := alternating_sum_bounds hnn hanti hsum_abs k
        have hstep : |u| ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) ≤
            |u| ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ) :=
          hanti (Nat.sub_le k 1)
        have hS_eq : ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (|u| ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) =
            ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * |u| ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ) := by
          congr 1; ext j; ring
        rw [hS_eq] at hbnd
        have habs_diff : |Real.sin |u| - ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * |u| ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)| ≤
            |u| ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ) := by
          by_cases hp : k % 2 == 0
          · rw [ite_eq_left hp] at hbnd; rw [abs_le]; constructor <;> linarith [hnn k, hstep]
          · rw [ite_eq_right hp] at hbnd; rw [abs_le]; constructor <;> linarith [hnn k, hstep]
        have hrhs : |u ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ)| =
            |u| ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ) := by
          have hfpos : (0 : ℝ) < (Nat.factorial (2 * (k - 1) + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          rw [abs_div, abs_pow, abs_of_pos hfpos]
        rw [hrhs]
        by_cases hu0 : 0 ≤ u
        · simpa [abs_of_nonneg hu0] using habs_diff
        · have hun : u < 0 := not_le.mp hu0
          have habs_u : |u| = -u := abs_of_neg hun
          have hsin_neg : Real.sin |u| = -Real.sin u := by rw [habs_u, Real.sin_neg]
          have hsum_neg : ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * |u| ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ) =
              -(∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            congr 1; ext j
            rw [habs_u, Odd.neg_pow ⟨j, rfl⟩]; ring
          rw [hsin_neg, hsum_neg] at habs_diff
          have hneg : -Real.sin u - -(∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) =
              -(Real.sin u - ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) := by ring
          rw [hneg, abs_neg] at habs_diff
          exact habs_diff
      have hrem_ge : |u ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ)| * (cfg.S : ℝ) ≤
          ((max (max (-ts.1) ts.1) (max (-ts.2) ts.2) + 2 : Int) : ℝ) := by
        unfold memIv at hts
        set B : Int := max (max (-ts.1) ts.1) (max (-ts.2) ts.2)
        have h1 : -(B : ℝ) ≤ (ts.1 : ℝ) := by
          have : -ts.1 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
          have : (-(ts.1 : ℝ)) ≤ (B : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (ts.2 : ℝ) ≤ (B : ℝ) := by
          exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
        have h3 : |u ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ) * (cfg.S : ℝ)| ≤ (B : ℝ) :=
          abs_le.mpr ⟨h1.trans hts.1, hts.2.trans h2⟩
        rw [abs_mul, abs_of_pos hS] at h3
        push_cast; linarith
      have hdiff : |Real.sin u * (cfg.S : ℝ) -
          (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) * (cfg.S : ℝ)| ≤
          ((max (max (-ts.1) ts.1) (max (-ts.2) ts.2) + 2 : Int) : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos hS]
        exact (mul_le_mul_of_nonneg_right herr_le hS.le).trans hrem_ge
      unfold memIv
      have hsin_bnd : -(cfg.S : ℝ) ≤ Real.sin u * (cfg.S : ℝ) ∧ Real.sin u * (cfg.S : ℝ) ≤ (cfg.S : ℝ) :=
        ⟨by nlinarith [Real.neg_one_le_sin u], by nlinarith [Real.sin_le_one u]⟩
      have hd := abs_le.mp hdiff
      push_cast at hd
      constructor
      · push_cast; exact max_le hsin_bnd.1 (by linarith)
      · push_cast; exact le_min hsin_bnd.2 (by linarith)
  | succ n ih =>
    unfold cosSinRedAux
    dsimp only
    set dc : Int := ((2 * k - 1 : Nat) * (2 * k : Nat) : Int)
    set ds : Int := ((2 * k : Nat) * (2 * k + 1 : Nat) : Int)
    have hdc_pos : (0 : Int) < dc := by dsimp [dc]; exact mul_pos (by omega) (by omega)
    have hds_pos : (0 : Int) < ds := by dsimp [ds]; exact mul_pos (by omega) (by omega)
    set tc' := ivDivInt (ivMul cfg tc r2) dc
    set ts' := ivDivInt (ivMul cfg ts r2) ds
    have htc' : memIv cfg (u ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) tc' := by
      have hm := memIv_divInt (memIv_mul hc htc hr2) hdc_pos.ne'
      have heq : u ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ) * u ^ 2 / (dc : ℝ) =
          u ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
        have hfac : (Nat.factorial (2 * k) : ℝ) = (dc : ℝ) * (Nat.factorial (2 * (k - 1)) : ℝ) := by
          have h1 : 2 * k = (2 * k - 1) + 1 := by omega
          have h2 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
          have hf : Nat.factorial (2 * k) = (2 * k) * (2 * k - 1) * Nat.factorial (2 * (k - 1)) := by
            conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
            rw [← h2, ← h1]; ring
          dsimp [dc]
          have : Nat.factorial (2 * k) = ((2 * k - 1) * (2 * k)) * Nat.factorial (2 * (k - 1)) := by
            rw [hf]; ring
          exact_mod_cast this
        have hpow : u ^ (2 * (k - 1)) * u ^ 2 = u ^ (2 * k) := by
          rw [← pow_add]; congr 1; omega
        have hdcR : (dc : ℝ) ≠ 0 := by exact_mod_cast hdc_pos.ne'
        have hfac0 : (Nat.factorial (2 * (k - 1)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac, ← hpow]; field_simp [hdcR, hfac0]
      rwa [heq] at hm
    have hts' : memIv cfg (u ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) ts' := by
      have hm := memIv_divInt (memIv_mul hc hts hr2) hds_pos.ne'
      have heq : u ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ) * u ^ 2 / (ds : ℝ) =
          u ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) := by
        have hfac : (Nat.factorial (2 * k + 1) : ℝ) = (ds : ℝ) * (Nat.factorial (2 * (k - 1) + 1) : ℝ) := by
          have hf : Nat.factorial (2 * k + 1) = (2 * k + 1) * (2 * k) * Nat.factorial (2 * (k - 1) + 1) := by
            rw [Nat.factorial_succ, show 2 * k = (2 * (k - 1) + 1) + 1 by omega, Nat.factorial_succ]
            rw [show 2 * (k - 1) + 1 + 1 = 2 * k by omega]; ring
          dsimp [ds]
          have : Nat.factorial (2 * k + 1) = ((2 * k) * (2 * k + 1)) * Nat.factorial (2 * (k - 1) + 1) := by
            rw [hf]; ring
          exact_mod_cast this
        have hpow : u ^ (2 * (k - 1) + 1) * u ^ 2 = u ^ (2 * k + 1) := by
          rw [← pow_add]; congr 1; omega
        have hdsR : (ds : ℝ) ≠ 0 := by exact_mod_cast hds_pos.ne'
        have hfac0 : (Nat.factorial (2 * (k - 1) + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac, ← hpow]; field_simp [hdsR, hfac0]
      rwa [heq] at hm
    by_cases hp : k % 2 == 1
    · rw [ite_eq_left hp]
      have hpo : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (by rw [Nat.odd_iff]; exact beq_iff_eq.mp hp)
      apply ih (k + 1) (by omega) tc' ts' (clo - tc'.2) (chi - tc'.1) (slo - ts'.2) (shi - ts'.1)
      · simpa using htc'
      · simpa using hts'
      · rw [Finset.sum_range_succ, hpo, neg_one_mul, neg_div, add_mul, neg_mul, Int.cast_sub]; unfold memIv at htc'; linarith [htc'.2]
      · rw [Finset.sum_range_succ, hpo, neg_one_mul, neg_div, add_mul, neg_mul, Int.cast_sub]; unfold memIv at htc'; linarith [htc'.1]
      · rw [Finset.sum_range_succ, hpo, neg_one_mul, neg_div, add_mul, neg_mul, Int.cast_sub]; unfold memIv at hts'; linarith [hts'.2]
      · rw [Finset.sum_range_succ, hpo, neg_one_mul, neg_div, add_mul, neg_mul, Int.cast_sub]; unfold memIv at hts'; linarith [hts'.1]
    · rw [ite_eq_right hp]
      have hpe : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (by rw [Nat.even_iff]; have := beq_iff_eq.not.mp hp; omega)
      apply ih (k + 1) (by omega) tc' ts' (clo + tc'.1) (chi + tc'.2) (slo + ts'.1) (shi + ts'.2)
      · simpa using htc'
      · simpa using hts'
      · rw [Finset.sum_range_succ, hpe, one_mul, add_mul, Int.cast_add]; unfold memIv at htc'; linarith [htc'.1]
      · rw [Finset.sum_range_succ, hpe, one_mul, add_mul, Int.cast_add]; unfold memIv at htc'; linarith [htc'.2]
      · rw [Finset.sum_range_succ, hpe, one_mul, add_mul, Int.cast_add]; unfold memIv at hts'; linarith [hts'.1]
      · rw [Finset.sum_range_succ, hpe, one_mul, add_mul, Int.cast_add]; unfold memIv at hts'; linarith [hts'.2]

public theorem memIv_cosSinRedPt {cfg : IvCfg} (hc : cfg.Valid) {r : Int}
    (hr : |r| ≤ cfg.S) (nTerms : Nat) :
    let res := cosSinRedPt cfg r nTerms
    memIv cfg (Real.cos ((r : ℝ) / (cfg.S : ℝ))) res.1 ∧
    memIv cfg (Real.sin ((r : ℝ) / (cfg.S : ℝ))) res.2 := by
  unfold cosSinRedPt
  dsimp only
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  have hri : memIv cfg ((r : ℝ) / (cfg.S : ℝ)) (r, r) := by
    unfold memIv; rw [div_mul_cancel₀ _ hS.ne']; exact ⟨le_rfl, le_rfl⟩
  have hr2 : memIv cfg (((r : ℝ) / (cfg.S : ℝ)) ^ 2) (ivSqr cfg (r, r)) := memIv_sqr hc hri
  exact cosSinRedAux_spec hc hr hr2 1 le_rfl (cfg.S, cfg.S) (r, r) cfg.S cfg.S r r
    (by unfold memIv; simp) (by simpa using hri)
    (by simp) (by simp)
    (by simp [div_mul_cancel₀ _ hS.ne']) (by simp [div_mul_cancel₀ _ hS.ne']) nTerms

public theorem memIv_cosSin {cfg : IvCfg} (hc : cfg.Valid) {halfPi x : Iv}
    {u : ℝ} (hpi : memIv cfg (Real.pi / 2) halfPi) (hx : memIv cfg u x) (nTerms : Nat) :
    let res := cosSin cfg halfPi x nTerms
    memIv cfg (Real.cos u) res.1 ∧ memIv cfg (Real.sin u) res.2 := by
  unfold cosSin
  dsimp only
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  set mid : Int := (x.1 + x.2) / 2
  set hpm : Int := (halfPi.1 + halfPi.2) / 2
  set q : Int := if mid ≥ 0 then (mid + hpm / 2) / hpm else -((-mid + hpm / 2) / hpm)
  set r : Iv := ivSub x (ivMulInt halfPi q)
  have hr_mem : memIv cfg (u - (q : ℝ) * (Real.pi / 2)) r := by
    have hq := memIv_mulInt hpi q
    simpa [mul_comm] using memIv_sub hx hq
  by_cases hbad : (r.1 < -cfg.S || r.2 > cfg.S) = true
  · rw [ite_eq_left hbad]
    dsimp only
    constructor
    · unfold memIv; push_cast; constructor <;> nlinarith [Real.neg_one_le_cos u, Real.cos_le_one u]
    · unfold memIv; push_cast; constructor <;> nlinarith [Real.neg_one_le_sin u, Real.sin_le_one u]
  · rw [ite_eq_right hbad]
    have hr_bounds : -cfg.S ≤ r.1 ∧ r.2 ≤ cfg.S := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
      exact ⟨hbad.1, hbad.2⟩
    have hr12 : r.1 ≤ r.2 := by
      have : (r.1 : ℝ) ≤ (r.2 : ℝ) := hr_mem.1.trans hr_mem.2
      exact_mod_cast this
    have hr1_abs : |r.1| ≤ cfg.S := abs_le.mpr ⟨hr_bounds.1, hr12.trans hr_bounds.2⟩
    set v : ℝ := u - (q : ℝ) * (Real.pi / 2)
    set v0 : ℝ := (r.1 : ℝ) / (cfg.S : ℝ)
    have hcs0 := memIv_cosSinRedPt hc hr1_abs nTerms
    set cs0 := cosSinRedPt cfg r.1 nTerms
    set rad : Int := r.2 - r.1
    have hdiff_v : |v - v0| ≤ (rad : ℝ) / (cfg.S : ℝ) := by
      unfold memIv at hr_mem
      have h1 : v0 ≤ v := (div_le_iff₀ hS).mpr hr_mem.1
      have h2 : v - v0 ≤ (rad : ℝ) / (cfg.S : ℝ) := by
        rw [show v - v0 = (v * (cfg.S : ℝ) - (r.1 : ℝ)) / (cfg.S : ℝ) by dsimp [v0]; field_simp [hS.ne']]
        rw [div_le_div_iff_of_pos_right hS]
        dsimp [rad]; push_cast; linarith [hr_mem.2]
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      exact h2
    have hcos_v : memIv cfg (Real.cos v) (max (-cfg.S) (cs0.1.1 - rad), min cfg.S (cs0.1.2 + rad)) := by
      have hlip := (Real.abs_cos_sub_cos_le v v0).trans hdiff_v
      have hlipS : |Real.cos v * (cfg.S : ℝ) - Real.cos v0 * (cfg.S : ℝ)| ≤ (rad : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos hS]
        exact (mul_le_mul_of_nonneg_right hlip hS.le).trans (by rw [div_mul_cancel₀ _ hS.ne'])
      have hd := abs_le.mp hlipS
      have h0 := hcs0.1
      unfold memIv at h0 ⊢
      constructor
      · push_cast; exact max_le (by nlinarith [Real.neg_one_le_cos v]) (by linarith [h0.1])
      · push_cast; exact le_min (by nlinarith [Real.cos_le_one v]) (by linarith [h0.2])
    have hsin_v : memIv cfg (Real.sin v) (max (-cfg.S) (cs0.2.1 - rad), min cfg.S (cs0.2.2 + rad)) := by
      have hlip := (Real.abs_sin_sub_sin_le v v0).trans hdiff_v
      have hlipS : |Real.sin v * (cfg.S : ℝ) - Real.sin v0 * (cfg.S : ℝ)| ≤ (rad : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos hS]
        exact (mul_le_mul_of_nonneg_right hlip hS.le).trans (by rw [div_mul_cancel₀ _ hS.ne'])
      have hd := abs_le.mp hlipS
      have h0 := hcs0.2
      unfold memIv at h0 ⊢
      constructor
      · push_cast; exact max_le (by nlinarith [Real.neg_one_le_sin v]) (by linarith [h0.1])
      · push_cast; exact le_min (by nlinarith [Real.sin_le_one v]) (by linarith [h0.2])
    set cr : Iv := (max (-cfg.S) (cs0.1.1 - rad), min cfg.S (cs0.1.2 + rad))
    set sr : Iv := (max (-cfg.S) (cs0.2.1 - rad), min cfg.S (cs0.2.2 + rad))
    set rem : Int := ((q % 4) + 4) % 4
    have hq_decomp : ∃ m : Int, q = 4 * m + rem := by
      refine ⟨(q - rem) / 4, ?_⟩
      dsimp [rem]; omega
    obtain ⟨m, hqm⟩ := hq_decomp
    have hu_eq : u = (v + (rem : ℝ) * (Real.pi / 2)) + (m : ℝ) * (2 * Real.pi) := by
      have hqmR : (q : ℝ) = 4 * (m : ℝ) + (rem : ℝ) := by exact_mod_cast hqm
      dsimp [v]; rw [hqmR]; ring
    have hcos_red : Real.cos u = Real.cos (v + (rem : ℝ) * (Real.pi / 2)) := by
      rw [hu_eq, Real.cos_add_int_mul_two_pi]
    have hsin_red : Real.sin u = Real.sin (v + (rem : ℝ) * (Real.pi / 2)) := by
      rw [hu_eq, Real.sin_add_int_mul_two_pi]
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by dsimp [rem]; omega
    rcases hrem_cases with h0 | h1 | h2 | h3
    · rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]
      rw [hcos_red, hsin_red, h0]; simpa using And.intro hcos_v hsin_v
    · rw [h1]; simp only [show ((1 : Int) == 0) = false by decide +kernel, beq_self_eq_true, ↓reduceIte]
      rw [hcos_red, hsin_red, h1]
      simpa [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] using And.intro (memIv_neg hsin_v) hcos_v
    · rw [h2]; simp only [show ((2 : Int) == 0) = false by decide +kernel, show ((2 : Int) == 1) = false by decide +kernel,
        beq_self_eq_true, ↓reduceIte]
      rw [hcos_red, hsin_red, h2]
      have hc2 : Real.cos (v + (2 : Int) * (Real.pi / 2)) = -Real.cos v := by
        rw [show v + ((2 : Int) : ℝ) * (Real.pi / 2) = v + Real.pi by push_cast; ring, Real.cos_add_pi]
      have hs2 : Real.sin (v + (2 : Int) * (Real.pi / 2)) = -Real.sin v := by
        rw [show v + ((2 : Int) : ℝ) * (Real.pi / 2) = v + Real.pi by push_cast; ring, Real.sin_add_pi]
      rw [hc2, hs2]
      exact ⟨memIv_neg hcos_v, memIv_neg hsin_v⟩
    · rw [h3]; simp only [show ((3 : Int) == 0) = false by decide +kernel, show ((3 : Int) == 1) = false by decide +kernel,
        show ((3 : Int) == 2) = false by decide +kernel]
      rw [hcos_red, hsin_red, h3]
      have hc3 : Real.cos (v + (3 : Int) * (Real.pi / 2)) = Real.sin v := by
        rw [show v + ((3 : Int) : ℝ) * (Real.pi / 2) = (v + Real.pi) + Real.pi / 2 by push_cast; ring,
            Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
      have hs3 : Real.sin (v + (3 : Int) * (Real.pi / 2)) = -Real.cos v := by
        rw [show v + ((3 : Int) : ℝ) * (Real.pi / 2) = (v + Real.pi) + Real.pi / 2 by push_cast; ring,
            Real.sin_add_pi_div_two, Real.cos_add_pi]
      rw [hc3, hs3]
      exact ⟨hsin_v, memIv_neg hcos_v⟩


private theorem cosh_term_decay {v : ℝ} (hv : |v| ≤ 1 / 2) (k m : ℕ) (hk : 1 ≤ k) :
    |v ^ (2 * (k + m)) / (Nat.factorial (2 * (k + m)) : ℝ)| ≤
      (1 / 2 : ℝ) ^ m * |v ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ)| := by
  have hv2 : v ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs v, abs_nonneg v]
  induction m with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul]
    have hfac_eq : (Nat.factorial (2 * k) : ℝ) =
        ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * (Nat.factorial (2 * (k - 1)) : ℝ) := by
      have hf : Nat.factorial (2 * k) = (2 * k) * (2 * k - 1) * Nat.factorial (2 * (k - 1)) := by
        have h1 : 2 * k = (2 * k - 1) + 1 := by omega
        have h2 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
        rw [← h2, ← h1]; ring
      exact_mod_cast hf
    have hpow_eq : v ^ (2 * k) = v ^ (2 * (k - 1)) * v ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hnn1 : 0 ≤ v ^ (2 * (k - 1)) := by rw [pow_mul]; positivity
    have hnn2 : 0 ≤ v ^ (2 * k) := by rw [pow_mul]; positivity
    have hfac0 : (0 : ℝ) < (Nat.factorial (2 * (k - 1)) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac1 : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [abs_of_nonneg (div_nonneg hnn2 hfac1.le), abs_of_nonneg (div_nonneg hnn1 hfac0.le),
        hpow_eq, hfac_eq, div_le_div_iff₀ (by rw [← hfac_eq]; exact hfac1) hfac0]
    have hden : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
      have h2 : (1 : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k - 1)
      nlinarith
    calc v ^ (2 * (k - 1)) * v ^ 2 * (Nat.factorial (2 * (k - 1)) : ℝ)
        ≤ v ^ (2 * (k - 1)) * 1 * (Nat.factorial (2 * (k - 1)) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hnn1) hfac0.le
      _ ≤ v ^ (2 * (k - 1)) * (((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * (Nat.factorial (2 * (k - 1)) : ℝ)) := by
          rw [mul_one, mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hnn1
  | succ m ih =>
    have hstep : |v ^ (2 * (k + (m + 1))) / (Nat.factorial (2 * (k + (m + 1))) : ℝ)| ≤
        (1 / 2 : ℝ) * |v ^ (2 * (k + m)) / (Nat.factorial (2 * (k + m)) : ℝ)| := by
      have hpow_eq : v ^ (2 * (k + (m + 1))) = v ^ (2 * (k + m)) * v ^ 2 := by
        rw [← pow_add]; congr 1
      have hfac_eq : (Nat.factorial (2 * (k + (m + 1))) : ℝ) =
          ((2 * (k + m) + 2 : ℕ) : ℝ) * ((2 * (k + m) + 1 : ℕ) : ℝ) * (Nat.factorial (2 * (k + m)) : ℝ) := by
        have hf : Nat.factorial (2 * (k + (m + 1))) =
            (2 * (k + m) + 2) * (2 * (k + m) + 1) * Nat.factorial (2 * (k + m)) := by
          rw [show 2 * (k + (m + 1)) = (2 * (k + m) + 1) + 1 by omega, Nat.factorial_succ,
              Nat.factorial_succ, mul_assoc]
        exact_mod_cast hf
      have hnn1 : 0 ≤ v ^ (2 * (k + m)) := by rw [pow_mul]; positivity
      have hnn2 : 0 ≤ v ^ (2 * (k + (m + 1))) := by rw [pow_mul]; positivity
      have hfac0 : (0 : ℝ) < (Nat.factorial (2 * (k + m)) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hfac1 : (0 : ℝ) < (Nat.factorial (2 * (k + (m + 1))) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [abs_of_nonneg (div_nonneg hnn2 hfac1.le), abs_of_nonneg (div_nonneg hnn1 hfac0.le),
          hpow_eq, hfac_eq]
      have hden : (1 : ℝ) ≤ ((2 * (k + m) + 2 : ℕ) : ℝ) * ((2 * (k + m) + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((2 * (k + m) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (k + m) + 2)
        have h2 : (1 : ℝ) ≤ ((2 * (k + m) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (k + m) + 1)
        nlinarith
      rw [show (1 / 2 : ℝ) * (v ^ (2 * (k + m)) / (Nat.factorial (2 * (k + m)) : ℝ)) =
          ((1 / 2 : ℝ) * v ^ (2 * (k + m))) / (Nat.factorial (2 * (k + m)) : ℝ) by ring]
      rw [div_le_div_iff₀ (by rw [← hfac_eq]; exact hfac1) hfac0]
      calc v ^ (2 * (k + m)) * v ^ 2 * (Nat.factorial (2 * (k + m)) : ℝ)
          ≤ v ^ (2 * (k + m)) * (1 / 2) * (Nat.factorial (2 * (k + m)) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hnn1) hfac0.le
        _ ≤ 1 / 2 * v ^ (2 * (k + m)) * (((2 * (k + m) + 2 : ℕ) : ℝ) * ((2 * (k + m) + 1 : ℕ) : ℝ) * (Nat.factorial (2 * (k + m)) : ℝ)) := by
            have heq : v ^ (2 * (k + m)) * (1 / 2) * (Nat.factorial (2 * (k + m)) : ℝ) =
                (1 / 2 * v ^ (2 * (k + m))) * (1 * (Nat.factorial (2 * (k + m)) : ℝ)) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    calc |v ^ (2 * (k + (m + 1))) / (Nat.factorial (2 * (k + (m + 1))) : ℝ)|
        ≤ (1 / 2 : ℝ) * |v ^ (2 * (k + m)) / (Nat.factorial (2 * (k + m)) : ℝ)| := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * |v ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ)|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (m + 1) * |v ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ)| := by
          rw [pow_succ']; ring

private theorem sinh_term_decay {v : ℝ} (hv : |v| ≤ 1 / 2) (k m : ℕ) (hk : 1 ≤ k) :
    |v ^ (2 * (k + m) + 1) / (Nat.factorial (2 * (k + m) + 1) : ℝ)| ≤
      (1 / 2 : ℝ) ^ m * |v ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ)| := by
  have hv2 : |v| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg v]
  induction m with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul]
    have hfac_eq : (Nat.factorial (2 * k + 1) : ℝ) =
        ((2 * k + 1 : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ) * (Nat.factorial (2 * (k - 1) + 1) : ℝ) := by
      have hf : Nat.factorial (2 * k + 1) = (2 * k + 1) * (2 * k) * Nat.factorial (2 * (k - 1) + 1) := by
        rw [Nat.factorial_succ, show 2 * k = (2 * (k - 1) + 1) + 1 by omega, Nat.factorial_succ]
        rw [show 2 * (k - 1) + 1 + 1 = 2 * k by omega]; ring
      exact_mod_cast hf
    have hfac0 : (0 : ℝ) < (Nat.factorial (2 * (k - 1) + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac1 : (0 : ℝ) < (Nat.factorial (2 * k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [abs_div, abs_div, abs_pow, abs_pow, abs_of_pos hfac1, abs_of_pos hfac0]
    have hpow_eq : |v| ^ (2 * k + 1) = |v| ^ (2 * (k - 1) + 1) * |v| ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hnn1 : 0 ≤ |v| ^ (2 * (k - 1) + 1) := pow_nonneg (abs_nonneg v) _
    rw [hpow_eq, hfac_eq, div_le_div_iff₀ (by rw [← hfac_eq]; exact hfac1) hfac0]
    have hden : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
      have h2 : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
      nlinarith
    calc |v| ^ (2 * (k - 1) + 1) * |v| ^ 2 * (Nat.factorial (2 * (k - 1) + 1) : ℝ)
        ≤ |v| ^ (2 * (k - 1) + 1) * 1 * (Nat.factorial (2 * (k - 1) + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hnn1) hfac0.le
      _ ≤ |v| ^ (2 * (k - 1) + 1) * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ) * (Nat.factorial (2 * (k - 1) + 1) : ℝ)) := by
          rw [mul_one, mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hnn1
  | succ m ih =>
    have hstep : |v ^ (2 * (k + (m + 1)) + 1) / (Nat.factorial (2 * (k + (m + 1)) + 1) : ℝ)| ≤
        (1 / 2 : ℝ) * |v ^ (2 * (k + m) + 1) / (Nat.factorial (2 * (k + m) + 1) : ℝ)| := by
      have hfac_eq : (Nat.factorial (2 * (k + (m + 1)) + 1) : ℝ) =
          ((2 * (k + m) + 3 : ℕ) : ℝ) * ((2 * (k + m) + 2 : ℕ) : ℝ) * (Nat.factorial (2 * (k + m) + 1) : ℝ) := by
        have hf : Nat.factorial (2 * (k + (m + 1)) + 1) =
            (2 * (k + m) + 3) * (2 * (k + m) + 2) * Nat.factorial (2 * (k + m) + 1) := by
          rw [show 2 * (k + (m + 1)) + 1 = (2 * (k + m) + 2) + 1 by omega, Nat.factorial_succ,
              show 2 * (k + m) + 2 = (2 * (k + m) + 1) + 1 by omega, Nat.factorial_succ, mul_assoc]
        exact_mod_cast hf
      have hfac0 : (0 : ℝ) < (Nat.factorial (2 * (k + m) + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hfac1 : (0 : ℝ) < (Nat.factorial (2 * (k + (m + 1)) + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [abs_div, abs_div, abs_pow, abs_pow, abs_of_pos hfac1, abs_of_pos hfac0]
      have hpow_eq : |v| ^ (2 * (k + (m + 1)) + 1) = |v| ^ (2 * (k + m) + 1) * |v| ^ 2 := by
        rw [← pow_add]; congr 1
      have hnn1 : 0 ≤ |v| ^ (2 * (k + m) + 1) := pow_nonneg (abs_nonneg v) _
      rw [hpow_eq, hfac_eq]
      have hden : (1 : ℝ) ≤ ((2 * (k + m) + 3 : ℕ) : ℝ) * ((2 * (k + m) + 2 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((2 * (k + m) + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (k + m) + 3)
        have h2 : (1 : ℝ) ≤ ((2 * (k + m) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (k + m) + 2)
        nlinarith
      rw [show (1 / 2 : ℝ) * (|v| ^ (2 * (k + m) + 1) / (Nat.factorial (2 * (k + m) + 1) : ℝ)) =
          ((1 / 2 : ℝ) * |v| ^ (2 * (k + m) + 1)) / (Nat.factorial (2 * (k + m) + 1) : ℝ) by ring]
      rw [div_le_div_iff₀ (by rw [← hfac_eq]; exact hfac1) hfac0]
      calc |v| ^ (2 * (k + m) + 1) * |v| ^ 2 * (Nat.factorial (2 * (k + m) + 1) : ℝ)
          ≤ |v| ^ (2 * (k + m) + 1) * (1 / 2) * (Nat.factorial (2 * (k + m) + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hnn1) hfac0.le
        _ ≤ 1 / 2 * |v| ^ (2 * (k + m) + 1) * (((2 * (k + m) + 3 : ℕ) : ℝ) * ((2 * (k + m) + 2 : ℕ) : ℝ) * (Nat.factorial (2 * (k + m) + 1) : ℝ)) := by
            have heq : |v| ^ (2 * (k + m) + 1) * (1 / 2) * (Nat.factorial (2 * (k + m) + 1) : ℝ) =
                (1 / 2 * |v| ^ (2 * (k + m) + 1)) * (1 * (Nat.factorial (2 * (k + m) + 1) : ℝ)) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    calc |v ^ (2 * (k + (m + 1)) + 1) / (Nat.factorial (2 * (k + (m + 1)) + 1) : ℝ)|
        ≤ (1 / 2 : ℝ) * |v ^ (2 * (k + m) + 1) / (Nat.factorial (2 * (k + m) + 1) : ℝ)| := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * |v ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ)|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (m + 1) * |v ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ)| := by
          rw [pow_succ']; ring

private theorem coshSinhAux_spec {cfg : IvCfg} (hc : cfg.Valid) {v : ℝ}
    (hv : |v| ≤ 1 / 2) {y2 : Iv} (hy2 : memIv cfg (v ^ 2) y2)
    (k : Nat) (hk : 1 ≤ k) (tc ts ch sh : Iv)
    (htc : memIv cfg (v ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ)) tc)
    (hts : memIv cfg (v ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ)) ts)
    (hch : memIv cfg (∑ j ∈ Finset.range k, v ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) ch)
    (hsh : memIv cfg (∑ j ∈ Finset.range k, v ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) sh)
    (n : Nat) :
    let res := coshSinhAux cfg y2 k tc ts ch sh n
    memIv cfg (Real.cosh v) res.1 ∧ memIv cfg (Real.sinh v) res.2 := by
  have hS : 0 < (cfg.S : ℝ) := ivCfg_S_pos hc
  induction n generalizing k tc ts ch sh with
  | zero =>
    unfold coshSinhAux
    dsimp only
    constructor
    · have htail := geom_tail_bound (abs_nonneg _) (Real.hasSum_cosh v)
        (fun m => cosh_term_decay hv k m hk)
      set Bc : Int := max (max (-tc.1) tc.1) (max (-tc.2) tc.2)
      have hBc : |v ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ)| * (cfg.S : ℝ) ≤ (Bc : ℝ) := by
        unfold memIv at htc
        have h1 : -(Bc : ℝ) ≤ (tc.1 : ℝ) := by
          have : -tc.1 ≤ Bc := le_trans (le_max_left _ _) (le_max_left _ _)
          have : (-(tc.1 : ℝ)) ≤ (Bc : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (tc.2 : ℝ) ≤ (Bc : ℝ) := by
          exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
        have h3 := abs_le.mpr ⟨h1.trans htc.1, htc.2.trans h2⟩
        rwa [abs_mul, abs_of_pos hS] at h3
      have herr : |Real.cosh v - ∑ j ∈ Finset.range k, v ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)| * (cfg.S : ℝ) ≤
          ((2 * Bc + 2 : Int) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right htail hS.le
        push_cast; linarith
      exact memIv_widen_err hc hch (by rwa [abs_sub_comm] at herr)
    · have htail := geom_tail_bound (abs_nonneg _) (Real.hasSum_sinh v)
        (fun m => sinh_term_decay hv k m hk)
      set Bs : Int := max (max (-ts.1) ts.1) (max (-ts.2) ts.2)
      have hBs : |v ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ)| * (cfg.S : ℝ) ≤ (Bs : ℝ) := by
        unfold memIv at hts
        have h1 : -(Bs : ℝ) ≤ (ts.1 : ℝ) := by
          have : -ts.1 ≤ Bs := le_trans (le_max_left _ _) (le_max_left _ _)
          have : (-(ts.1 : ℝ)) ≤ (Bs : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (ts.2 : ℝ) ≤ (Bs : ℝ) := by
          exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
        have h3 := abs_le.mpr ⟨h1.trans hts.1, hts.2.trans h2⟩
        rwa [abs_mul, abs_of_pos hS] at h3
      have herr : |Real.sinh v - ∑ j ∈ Finset.range k, v ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)| * (cfg.S : ℝ) ≤
          ((2 * Bs + 2 : Int) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right htail hS.le
        push_cast; linarith
      exact memIv_widen_err hc hsh (by rwa [abs_sub_comm] at herr)
  | succ n ih =>
    unfold coshSinhAux
    dsimp only
    set dc : Int := ((2 * k - 1 : Nat) * (2 * k : Nat) : Int)
    set ds : Int := ((2 * k : Nat) * (2 * k + 1 : Nat) : Int)
    have hdc_pos : (0 : Int) < dc := by dsimp [dc]; exact mul_pos (by omega) (by omega)
    have hds_pos : (0 : Int) < ds := by dsimp [ds]; exact mul_pos (by omega) (by omega)
    set tc' := ivDivInt (ivMul cfg tc y2) dc
    set ts' := ivDivInt (ivMul cfg ts y2) ds
    have htc' : memIv cfg (v ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) tc' := by
      have hm := memIv_divInt (memIv_mul hc htc hy2) hdc_pos.ne'
      have heq : v ^ (2 * (k - 1)) / (Nat.factorial (2 * (k - 1)) : ℝ) * v ^ 2 / (dc : ℝ) =
          v ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
        have hfac : (Nat.factorial (2 * k) : ℝ) = (dc : ℝ) * (Nat.factorial (2 * (k - 1)) : ℝ) := by
          have h1 : 2 * k = (2 * k - 1) + 1 := by omega
          have h2 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
          have hf : Nat.factorial (2 * k) = (2 * k) * (2 * k - 1) * Nat.factorial (2 * (k - 1)) := by
            conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
            rw [← h2, ← h1]; ring
          dsimp [dc]
          have : Nat.factorial (2 * k) = ((2 * k - 1) * (2 * k)) * Nat.factorial (2 * (k - 1)) := by
            rw [hf]; ring
          exact_mod_cast this
        have hpow : v ^ (2 * (k - 1)) * v ^ 2 = v ^ (2 * k) := by
          rw [← pow_add]; congr 1; omega
        have hdcR : (dc : ℝ) ≠ 0 := by exact_mod_cast hdc_pos.ne'
        have hfac0 : (Nat.factorial (2 * (k - 1)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac, ← hpow]; field_simp [hdcR, hfac0]
      rwa [heq] at hm
    have hts' : memIv cfg (v ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) ts' := by
      have hm := memIv_divInt (memIv_mul hc hts hy2) hds_pos.ne'
      have heq : v ^ (2 * (k - 1) + 1) / (Nat.factorial (2 * (k - 1) + 1) : ℝ) * v ^ 2 / (ds : ℝ) =
          v ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) := by
        have hfac : (Nat.factorial (2 * k + 1) : ℝ) = (ds : ℝ) * (Nat.factorial (2 * (k - 1) + 1) : ℝ) := by
          have hf : Nat.factorial (2 * k + 1) = (2 * k + 1) * (2 * k) * Nat.factorial (2 * (k - 1) + 1) := by
            rw [Nat.factorial_succ, show 2 * k = (2 * (k - 1) + 1) + 1 by omega, Nat.factorial_succ]
            rw [show 2 * (k - 1) + 1 + 1 = 2 * k by omega]; ring
          dsimp [ds]
          have : Nat.factorial (2 * k + 1) = ((2 * k) * (2 * k + 1)) * Nat.factorial (2 * (k - 1) + 1) := by
            rw [hf]; ring
          exact_mod_cast this
        have hpow : v ^ (2 * (k - 1) + 1) * v ^ 2 = v ^ (2 * k + 1) := by
          rw [← pow_add]; congr 1; omega
        have hdsR : (ds : ℝ) ≠ 0 := by exact_mod_cast hds_pos.ne'
        have hfac0 : (Nat.factorial (2 * (k - 1) + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac, ← hpow]; field_simp [hdsR, hfac0]
      rwa [heq] at hm
    apply ih (k + 1) (by omega) tc' ts' (ivAdd ch tc') (ivAdd sh ts')
    · simpa using htc'
    · simpa using hts'
    · rw [Finset.sum_range_succ]; exact memIv_add hch htc'
    · rw [Finset.sum_range_succ]; exact memIv_add hsh hts'

public theorem memIv_coshSinhSmall {cfg : IvCfg} (hc : cfg.Valid) {v : ℝ} {y : Iv}
    (hy : memIv cfg v y) (hv : |v| ≤ 1 / 2) (nTerms : Nat) :
    let res := coshSinhSmall cfg y nTerms
    memIv cfg (Real.cosh v) res.1 ∧ memIv cfg (Real.sinh v) res.2 := by
  unfold coshSinhSmall
  dsimp only
  have hy2 : memIv cfg (v ^ 2) (ivSqr cfg y) := memIv_sqr hc hy
  exact coshSinhAux_spec hc hv hy2 1 le_rfl (cfg.S, cfg.S) y (cfg.S, cfg.S) y
    (by unfold memIv; simp) (by simpa using hy)
    (by unfold memIv; simp) (by simpa using hy) nTerms

end DavenportHeilbronnDBN
