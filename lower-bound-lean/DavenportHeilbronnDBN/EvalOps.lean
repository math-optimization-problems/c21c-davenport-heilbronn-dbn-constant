module

public import DavenportHeilbronnDBN.IntervalArith

import all DavenportHeilbronnDBN.IntervalArith

namespace DavenportHeilbronnDBN


public def P : Nat := 960
public def xCut : Nat := 687
public def step : Nat := 360
public def nNodes : Nat := 630
public def nTheta : Nat := 32
public def rNegExp : Nat := 92
public def nPi : Nat := 215
public def nExp : Nat := 96
public def nCos : Nat := 76
public def nCosh : Nat := 3

public def t0Num : Int := 230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218141782180005804588917640053949
public def t0Den : Int := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
public def x0Num : Int := 48069023104250722748376132231499706357940584118175260205290005847499648346666802520953032460936957698558766364085600977029332778039081195099201844074121560200668145902131528698276481124
public def x0Den : Int := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
public def y0Num : Int := 193233171451779525309582884657913302
public def y0Den : Int := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
public def rDen : Int := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

public def cfg960 : IvCfg := mkIvCfg P


public def dhPhiLoop (cfg : IvCfg) (kap q2 : Iv) : Nat → Nat → Iv → Iv → Iv → Iv
  | 0, _, _, _, acc => acc
  | m + 1, n, E, D, acc =>
    let E' := ivMul cfg E D
    let D' := ivMul cfg D q2
    let rem := n % 5
    let acc' :=
      if rem == 1 then ivAdd acc (ivMulInt E' (n : Int))
      else if rem == 2 then ivAdd acc (ivMulInt (ivMul cfg kap E') (n : Int))
      else if rem == 3 then ivSub acc (ivMulInt (ivMul cfg kap E') (n : Int))
      else if rem == 4 then ivSub acc (ivMulInt E' (n : Int))
      else acc
    dhPhiLoop cfg kap q2 m (n + 1) E' D' acc'

public def dhNodeIv (cfg : IvCfg) (halfPi pi5 kap tIv xIv yIv : Iv) (k : Nat) :
    Iv × Iv × Iv × Iv :=
  let u := ivFromRat cfg (k : Int) (step : Int)
  let u2 := ivSqr cfg u
  let e4u := expIv cfg (ivMulInt u 4) nExp
  let e3u := expIv cfg (ivMulInt u 3) nExp
  let c := ivMul cfg pi5 e4u
  let q := expIv cfg (ivNeg c) nExp
  let q2 := ivSqr cfg q
  let s := dhPhiLoop cfg kap q2 nTheta 1 (cfg.S, cfg.S) q (0, 0)
  let fac : Int := if k == 0 then 4 else 8
  let w := ivDivInt (ivMulInt (ivMul cfg e3u s) fac) (step : Int)
  let base := ivMul cfg w (expIv cfg (ivMul cfg tIv u2) nExp)
  let cs := cosSin cfg halfPi (ivMul cfg xIv u) nCos
  let chsh := coshSinhSmall cfg (ivMul cfg yIv u) nCosh
  let bu := ivMul cfg base u
  (ivMul cfg base (ivMul cfg cs.1 chsh.1),
   ivNeg (ivMul cfg base (ivMul cfg cs.2 chsh.2)),
   ivNeg (ivMul cfg bu (ivMul cfg cs.2 chsh.1)),
   ivNeg (ivMul cfg bu (ivMul cfg cs.1 chsh.2)))

public def dhSumRange (cfg : IvCfg) (halfPi pi5 kap tIv xIv yIv : Iv)
    (start : Nat) : Nat → Iv × Iv × Iv × Iv → Iv × Iv × Iv × Iv
  | 0, acc => acc
  | len + 1, acc =>
    let v := dhNodeIv cfg halfPi pi5 kap tIv xIv yIv start
    let acc' := (ivAdd acc.1 v.1, ivAdd acc.2.1 v.2.1, ivAdd acc.2.2.1 v.2.2.1, ivAdd acc.2.2.2 v.2.2.2)
    dhSumRange cfg halfPi pi5 kap tIv xIv yIv (start + 1) len acc'

public def computeKappa (cfg : IvCfg) : Iv :=
  let s5 := ivSqrt cfg (ivFromInt cfg 5)
  let num := ivSub (ivSqrt cfg (ivSub (ivFromInt cfg 10) (ivMulInt s5 2))) (ivFromInt cfg 2)
  let den := ivSub s5 (ivFromInt cfg 1)
  ivDiv cfg num den

public def dhQuadErrIv (cfg : IvCfg) (piIv pi5Iv : Iv) : Iv :=
  let aIv := ivFromRat cfg 7 20
  let uIv := ivFromRat cfg 7 4
  let u2 := ivSqr cfg uIv
  let nt1 : Int := ((nTheta + 1 : Nat) : Int)
  let eTheta := ivMul cfg
    (ivMul cfg (ivMulInt u2 (64 * nt1)) (expIv cfg (ivAdd (ivMulInt uIv 3) (ivDivInt u2 4)) nExp))
    (expIv cfg (ivNeg (ivMulInt pi5Iv (nt1 * nt1))) nExp)
  let e4U := expIv cfg (ivMulInt uIv 4) nExp
  let eTail := ivMulInt (expIv cfg (ivSub (ivAdd (ivMulInt uIv 4) (ivDivInt u2 4)) (ivMul cfg pi5Iv e4U)) nExp) 64
  let ePoiss := ivMulInt (expIv cfg (ivMul cfg (ivSub (ivFromInt cfg 481) (ivMulInt piIv (2 * (step : Int)))) aIv) nExp) 6001
  ivAdd (ivAdd eTheta eTail) ePoiss


end DavenportHeilbronnDBN
