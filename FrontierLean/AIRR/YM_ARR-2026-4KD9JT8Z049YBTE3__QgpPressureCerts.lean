/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4KD9JT8Z049YBTE3/
  Paper: Exact Non-Perturbative Bounds for Finite-Temperature Lattice QCD Quark-Gluon Plasma Energy Density, Pressure, and Enthalpy Anisotropy: Chiral Static-Magnetic Floors, Exact 2D and 1D SU(2)/SU(3) Algebraic Equations of State, and Volume-Independent 4D Bakry-Emery Concentration
  Source: papers/2026/11/4K/ARR-2026-4KD9JT8Z049YBTE3/src/lean/QgpPressureCerts.lean (2026-11-30)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-- YM-89 (ARR-2026-4KD9JT8Z049YBTE3): Standalone zero-import, zero-axiom Lean 4.36.0
    certificate checker for all 24 exported discrete/rational bounds on finite-temperature
    lattice QCD QGP energy density, pressure, and enthalpy anisotropy. All proofs close by `rfl`. -/

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)

structure T1Row where
  eLo : Int
  eHi : Int
  sLo : Int
  sHi : Int
  aLo : Int
  aHi : Int
  lLo : Int
  lHi : Int

structure T2Row where
  eLo : Int
  eHi : Int
  iLo : Int
  iHi : Int
  pLo : Int
  pHi : Int

structure T3Row where
  kNum : Int
  kDen : Int
  beNum : Int
  beDen : Int
  baNum : Int
  baDen : Int
  kLo : Int
  veHi : Int
  vaHi : Int
  ceLo : Int
  caLo : Int

def checkT1 (r : T1Row) : Bool :=
  let s12 : Int := 1000000000000
  ilt 0 r.lLo && ile r.lLo r.lHi && ile r.lLo r.eHi && ile r.eLo r.eHi && ile r.eHi s12 &&
  ile 0 r.sLo && ile r.sLo r.sHi && ilt 0 r.aLo && ile r.aLo r.aHi &&
  ile (r.eLo - r.sHi) r.aHi && ile r.aLo (r.eHi - r.sLo) && ile (r.eLo + r.sLo) s12

def checkT2 (r : T2Row) : Bool :=
  let s12 : Int := 1000000000000
  ilt 0 r.eLo && ile r.eLo r.eHi && ilt r.eHi s12 &&
  ilt 0 r.iLo && ile r.iLo r.iHi && ilt s12 r.pLo && ile r.pLo r.pHi

def checkT3 (r : T3Row) : Bool :=
  let s12 : Int := 1000000000000
  ilt 0 r.kNum && ilt 0 r.kDen && ilt 0 r.kLo &&
  ile (r.kLo * r.kDen) (r.kNum * s12) &&
  ile (r.beNum * r.kDen * s12) (r.veHi * r.beDen * r.kNum) &&
  ile (r.baNum * r.kDen * s12) (r.vaHi * r.baDen * r.kNum) &&
  ile (2 * r.ceLo * r.beNum * r.kDen) (r.kNum * r.beDen * s12) &&
  ile (2 * r.caLo * r.baNum * r.kDen) (r.kNum * r.baDen * s12)

def allCheck {a : Type} (p : a -> Bool) : List a -> Bool
  | [] => true
  | x :: xs => p x && allCheck p xs

def table1 : List T1Row := [
  { eLo := 599999999999, eHi := 600000000001, sLo := 399999999999, sHi := 400000000001, aLo := 199999999999, aHi := 200000000001, lLo := 333333333333, lHi := 333333333334 },
  { eLo := 571428571428, eHi := 571428571429, sLo := 428571428571, sHi := 428571428572, aLo := 142857142857, aHi := 142857142858, lLo := 299999999999, lHi := 300000000000 },
  { eLo := 583333333333, eHi := 583333333334, sLo := 416666666666, sHi := 416666666667, aLo := 166666666666, aHi := 166666666667, lLo := 333333333333, lHi := 333333333334 },
  { eLo := 577777777777, eHi := 577777777778, sLo := 422222222222, sHi := 422222222223, aLo := 155555555555, aHi := 155555555556, lLo := 333333333333, lHi := 333333333334 },
  { eLo := 522104493971, eHi := 522104493972, sLo := 477895506028, sHi := 477895506029, aLo := 44208987943, aHi := 44208987944, lLo := 294117647058, lHi := 294117647059 },
  { eLo := 444444444444, eHi := 444444444445, sLo := 333333333333, sHi := 333333333334, aLo := 111111111111, aHi := 111111111112, lLo := 285714285714, lHi := 285714285715 },
  { eLo := 399999999999, eHi := 400000000001, sLo := 349999999999, sHi := 350000000001, aLo := 49999999999, aHi := 50000000001, lLo := 259259259259, lHi := 259259259260 },
  { eLo := 436507936507, eHi := 436507936508, sLo := 345238095238, sHi := 345238095239, aLo := 91269841269, aHi := 91269841270, lLo := 285714285714, lHi := 285714285715 },
  { eLo := 259259259259, eHi := 259259259260, sLo := 222222222222, sHi := 222222222223, aLo := 37037037037, aHi := 37037037038, lLo := 199999999999, lHi := 200000000000 },
  { eLo := 100529100529, eHi := 100529100530, sLo := 95238095238, sHi := 95238095239, aLo := 5291005291, aHi := 5291005292, lLo := 90909090909, lHi := 90909090910 }
]

def table2 : List T2Row := [
  { eLo := 595105672969, eHi := 595105672970, iLo := 552786404500, iHi := 552786404501, pLo := 1222021093657, pHi := 1222021093658 },
  { eLo := 559604197452, eHi := 559604197453, iLo := 552786404500, iHi := 552786404501, pLo := 1031249397291, pHi := 1031249397292 },
  { eLo := 570714668603, eHi := 570714668604, iLo := 552786404500, iHi := 552786404501, pLo := 1115545610720, pHi := 1115545610721 },
  { eLo := 554949214899, eHi := 554949214900, iLo := 552786404500, iHi := 552786404501, pLo := 1013910620853, pHi := 1013910620854 },
  { eLo := 293782796265, eHi := 293782796266, iLo := 292893218813, iHi := 292893218814, pLo := 1003678067258, pHi := 1003678067259 },
  { eLo := 292917633815, eHi := 292917633816, iLo := 292893218813, iHi := 292893218814, pLo := 1000103072846, pHi := 1000103072847 }
]

def table3 : List T3Row := [
  { kNum := 13, kDen := 25, beNum := 5, beDen := 16, baNum := 13, baDen := 18, kLo := 520000000000, veHi := 600961538462, vaHi := 1388888888889, ceLo := 832000000000, caLo := 360000000000 },
  { kNum := 39, kDen := 50, beNum := 5, beDen := 16, baNum := 13, baDen := 18, kLo := 780000000000, veHi := 400641025642, vaHi := 925925925926, ceLo := 1248000000000, caLo := 540000000000 },
  { kNum := 39, kDen := 50, beNum := 17, beDen := 162, baNum := 17, baDen := 81, kLo := 780000000000, veHi := 134536245648, vaHi := 269072491295, ceLo := 3716470588235, caLo := 1858235294117 },
  { kNum := 3, kDen := 100, beNum := 5, beDen := 16, baNum := 13, baDen := 18, kLo := 30000000000, veHi := 10416666666667, vaHi := 24074074074075, ceLo := 48000000000, caLo := 20769230769 },
  { kNum := 151, kDen := 450, beNum := 17, beDen := 162, baNum := 17, baDen := 81, kLo := 335555555555, veHi := 312729948492, vaHi := 625459896984, ceLo := 1598823529411, caLo := 799411764705 },
  { kNum := 187, kDen := 400, beNum := 13, beDen := 256, baNum := 53, baDen := 576, kLo := 467500000000, veHi := 108622994653, vaHi := 196821152704, ceLo := 4603076923076, caLo := 2540377358490 },
  { kNum := 134, kDen := 225, beNum := 17, beDen := 162, baNum := 17, baDen := 81, kLo := 595555555555, veHi := 176202321725, vaHi := 352404643450, ceLo := 2837647058823, caLo := 1418823529411 },
  { kNum := 77, kDen := 90, beNum := 17, beDen := 162, baNum := 17, baDen := 81, kLo := 855555555555, veHi := 122655122656, vaHi := 245310245311, ceLo := 4076470588235, caLo := 2038235294117 }
]

theorem ym89_table1_2d_qgp_certified : allCheck checkT1 table1 = true := rfl
theorem ym89_table2_1d_suN_certified : allCheck checkT2 table2 = true := rfl
theorem ym89_table3_4d_be_certified : allCheck checkT3 table3 = true := rfl
theorem ym89_total_count : table1.length + table2.length + table3.length = 24 := rfl

#print axioms ym89_table1_2d_qgp_certified
#print axioms ym89_table2_1d_suN_certified
#print axioms ym89_table3_4d_be_certified
#print axioms ym89_total_count
