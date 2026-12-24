module


namespace DavenportHeilbronnDBN

public structure IvCfg where
  P : Nat
  S : Int
  S2 : Int
  xCut : Int
  deriving Repr

public abbrev Iv := Int × Int

public def mkIvCfg (p : Nat) : IvCfg :=
  let s : Int := (1 : Int) <<< p
  { P := p, S := s, S2 := s * s, xCut := ((5 * p) / 7 + 2 : Nat) }

@[inline] public def cdiv (a b : Int) : Int :=
  -((-a) / b)

@[inline] public def ivFromInt (cfg : IvCfg) (n : Int) : Iv :=
  let v := n <<< cfg.P
  (v, v)

@[inline] public def ivFromRat (cfg : IvCfg) (num den : Int) : Iv :=
  let snum := num <<< cfg.P
  (snum / den, cdiv snum den)

@[inline] public def ivAdd (a b : Iv) : Iv :=
  (a.1 + b.1, a.2 + b.2)

@[inline] public def ivSub (a b : Iv) : Iv :=
  (a.1 - b.2, a.2 - b.1)

@[inline] public def ivNeg (a : Iv) : Iv :=
  (-a.2, -a.1)

@[inline] public def ivMulInt (a : Iv) (k : Int) : Iv :=
  if k ≥ 0 then (a.1 * k, a.2 * k) else (a.2 * k, a.1 * k)

@[inline] public def ivDivInt (a : Iv) (k : Int) : Iv :=
  if k > 0 then (a.1 / k, cdiv a.2 k)
  else if k < 0 then (-cdiv a.2 (-k), -(a.1 / (-k)))
  else (0, 0)

@[inline] public def ivMul (cfg : IvCfg) (a b : Iv) : Iv :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (lo / cfg.S, cdiv hi cfg.S)

@[inline] public def ivSqr (cfg : IvCfg) (a : Iv) : Iv :=
  if a.1 ≥ 0 then ((a.1 * a.1) / cfg.S, cdiv (a.2 * a.2) cfg.S)
  else if a.2 ≤ 0 then ((a.2 * a.2) / cfg.S, cdiv (a.1 * a.1) cfg.S)
  else
    let m := max (-a.1) a.2
    (0, cdiv (m * m) cfg.S)

@[inline] public def ivNonZero (b : Iv) : Bool :=
  (0 < b.1) || (b.2 < 0)

@[inline] public def ivInv (cfg : IvCfg) (b : Iv) : Iv :=
  if b.1 > 0 then (cfg.S2 / b.2, cdiv cfg.S2 b.1)
  else if b.2 < 0 then (-cdiv cfg.S2 (-b.2), -(cfg.S2 / (-b.1)))
  else (0, 0)

@[inline] public def ivDiv (cfg : IvCfg) (a b : Iv) : Iv :=
  ivMul cfg a (ivInv cfg b)

@[inline] public def ivAbs (a : Iv) : Iv :=
  if a.1 ≥ 0 then a
  else if a.2 ≤ 0 then (-a.2, -a.1)
  else (0, max (-a.1) a.2)

@[inline] public def ivWiden (a : Iv) (rad : Int) : Iv :=
  (a.1 - rad, a.2 + rad)

@[inline] public def isqrtNat (n : Nat) : Nat := Nat.sqrt n
@[inline] public def isqrtCeilNat (n : Nat) : Nat :=
  let r := Nat.sqrt n
  if r * r == n then r else r + 1

@[inline] public def ivSqrt (cfg : IvCfg) (a : Iv) : Iv :=
  if a.1 < 0 then (0, 0)
  else
    let nlo := (a.1 <<< cfg.P).toNat
    let nhi := (a.2 <<< cfg.P).toNat
    (isqrtNat nlo, isqrtCeilNat nhi)

@[inline] public def ivCAbs (re im : Iv) : Iv :=
  let ra := ivAbs re
  let ia := ivAbs im
  let sumLo := ra.1 * ra.1 + ia.1 * ia.1
  let sumHi := ra.2 * ra.2 + ia.2 * ia.2
  (isqrtNat sumLo.toNat, isqrtCeilNat sumHi.toNat)

public def atanInvAux (S m2 : Int) (k : Nat) (mpow : Int) (lo hi : Int) : Nat → Iv
  | 0 =>
    let den := mpow * (2 * k + 1 : Nat)
    let rem := cdiv S den
    if k % 2 == 1 then (lo - rem, hi) else (lo, hi + rem)
  | n + 1 =>
    let den := mpow * (2 * k + 1 : Nat)
    let alo := S / den
    let ahi := cdiv S den
    let lo' := if k % 2 == 1 then lo - ahi else lo + alo
    let hi' := if k % 2 == 1 then hi - alo else hi + ahi
    atanInvAux S m2 (k + 1) (mpow * m2) lo' hi' n

public def atanInv (cfg : IvCfg) (m : Int) (nTerms : Nat) : Iv :=
  atanInvAux cfg.S (m * m) 0 m 0 0 nTerms

public def computePi (cfg : IvCfg) (nTerms : Nat) : Iv :=
  ivSub (ivMulInt (atanInv cfg 5 nTerms) 16) (ivMulInt (atanInv cfg 239 nTerms) 4)

public def ivPow2Sqr (cfg : IvCfg) : Nat → Iv → Iv
  | 0, a => a
  | k + 1, a => ivPow2Sqr cfg k (ivSqr cfg a)

public def expSmallAux (S x : Int) (j : Nat) (tlo thi lo hi : Int) : Nat → Iv
  | 0 =>
    let rem := 2 * max (max (-tlo) tlo) (max (-thi) thi) + 2
    (max 0 (lo - rem), hi + rem)
  | n + 1 =>
    let den : Int := (j : Nat) * S
    let nlo := if x ≥ 0 then (tlo * x) / den else (thi * x) / den
    let nhi := if x ≥ 0 then cdiv (thi * x) den else cdiv (tlo * x) den
    expSmallAux S x (j + 1) nlo nhi (lo + nlo) (hi + nhi) n

public def expSmallPt (cfg : IvCfg) (x : Int) (nTerms : Nat) : Iv :=
  expSmallAux cfg.S x 1 cfg.S cfg.S cfg.S cfg.S nTerms

public def expShift (lim ax : Int) (fuel k : Nat) : Nat :=
  match fuel with
  | 0 => k
  | f + 1 =>
    if (ax >>> k) ≤ lim then k else expShift lim ax f (k + 1)

public def expPt (cfg : IvCfg) (x : Int) (nTerms : Nat) : Iv :=
  if x == 0 then (cfg.S, cfg.S)
  else if x ≤ -(cfg.xCut <<< cfg.P) then (0, 1)
  else
    let ax := if x < 0 then -x else x
    let k := expShift (cfg.S >>> 5) ax 64 0
    let ylo := x / ((1 : Int) <<< k)
    let yhi := cdiv x ((1 : Int) <<< k)
    let base := ((expSmallPt cfg ylo nTerms).1, (expSmallPt cfg yhi nTerms).2)
    ivPow2Sqr cfg k base

public def expIv (cfg : IvCfg) (x : Iv) (nTerms : Nat) : Iv :=
  ((expPt cfg x.1 nTerms).1, (expPt cfg x.2 nTerms).2)

public def cosSinRedAux (cfg : IvCfg) (r2 : Iv) (k : Nat) (tc ts : Iv) (clo chi slo shi : Int) : Nat → Iv × Iv
  | 0 =>
    let remC := max (max (-tc.1) tc.1) (max (-tc.2) tc.2) + 2
    let remS := max (max (-ts.1) ts.1) (max (-ts.2) ts.2) + 2
    ((max (-cfg.S) (clo - remC), min cfg.S (chi + remC)),
     (max (-cfg.S) (slo - remS), min cfg.S (shi + remS)))
  | n + 1 =>
    let tc' := ivDivInt (ivMul cfg tc r2) ((2 * k - 1 : Nat) * (2 * k : Nat))
    let ts' := ivDivInt (ivMul cfg ts r2) ((2 * k : Nat) * (2 * k + 1 : Nat))
    if k % 2 == 1 then
      cosSinRedAux cfg r2 (k + 1) tc' ts' (clo - tc'.2) (chi - tc'.1) (slo - ts'.2) (shi - ts'.1) n
    else
      cosSinRedAux cfg r2 (k + 1) tc' ts' (clo + tc'.1) (chi + tc'.2) (slo + ts'.1) (shi + ts'.2) n

public def cosSinRedPt (cfg : IvCfg) (r : Int) (nTerms : Nat) : Iv × Iv :=
  let ri : Iv := (r, r)
  let r2 := ivSqr cfg ri
  cosSinRedAux cfg r2 1 (cfg.S, cfg.S) ri cfg.S cfg.S r r nTerms

public def cosSin (cfg : IvCfg) (halfPi x : Iv) (nTerms : Nat) : Iv × Iv :=
  let mid := (x.1 + x.2) / 2
  let hpm := (halfPi.1 + halfPi.2) / 2
  let q : Int := if mid ≥ 0 then (mid + hpm / 2) / hpm else -((-mid + hpm / 2) / hpm)
  let r := ivSub x (ivMulInt halfPi q)
  if r.1 < -cfg.S || r.2 > cfg.S then
    ((-cfg.S, cfg.S), (-cfg.S, cfg.S))
  else
    let cs0 := cosSinRedPt cfg r.1 nTerms
    let rad := r.2 - r.1
    let cr : Iv := (max (-cfg.S) (cs0.1.1 - rad), min cfg.S (cs0.1.2 + rad))
    let sr : Iv := (max (-cfg.S) (cs0.2.1 - rad), min cfg.S (cs0.2.2 + rad))
    let rem := ((q % 4) + 4) % 4
    if rem == 0 then (cr, sr)
    else if rem == 1 then (ivNeg sr, cr)
    else if rem == 2 then (ivNeg cr, ivNeg sr)
    else (sr, ivNeg cr)

public def coshSinhAux (cfg : IvCfg) (y2 : Iv) (k : Nat) (tc ts ch sh : Iv) : Nat → Iv × Iv
  | 0 =>
    let remC := 2 * max (max (-tc.1) tc.1) (max (-tc.2) tc.2) + 2
    let remS := 2 * max (max (-ts.1) ts.1) (max (-ts.2) ts.2) + 2
    (ivWiden ch remC, ivWiden sh remS)
  | n + 1 =>
    let tc' := ivDivInt (ivMul cfg tc y2) ((2 * k - 1 : Nat) * (2 * k : Nat))
    let ts' := ivDivInt (ivMul cfg ts y2) ((2 * k : Nat) * (2 * k + 1 : Nat))
    coshSinhAux cfg y2 (k + 1) tc' ts' (ivAdd ch tc') (ivAdd sh ts') n

public def coshSinhSmall (cfg : IvCfg) (y : Iv) (nTerms : Nat) : Iv × Iv :=
  let y2 := ivSqr cfg y
  coshSinhAux cfg y2 1 (cfg.S, cfg.S) y (cfg.S, cfg.S) y nTerms

end DavenportHeilbronnDBN
