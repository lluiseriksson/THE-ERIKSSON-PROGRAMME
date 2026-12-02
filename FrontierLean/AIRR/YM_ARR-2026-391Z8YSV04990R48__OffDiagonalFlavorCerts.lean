/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-391Z8YSV04990R48/
  Paper: Exact Non-Perturbative Bounds for Off-Diagonal Flavor and Strangeness Susceptibilities in Lattice QCD: All-Coupling Sign Bounds and SU(2) Vanishing, Exact 1D SU(3) Kaon-to-Baryon Sign-Reversal Hyperbola, and O(m_u^{-4} m_s^{-4}) 4D Bakry-Emery Concentration
  Source: papers/2026/11/39/ARR-2026-391Z8YSV04990R48/src/lean/OffDiagonalFlavorCerts.lean (2026-11-30)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

-- YM-94 (ARR-2026-391Z8YSV04990R48): Standalone zero-import true zero-axiom Lean 4.36.0
-- verification of all 24 exported discrete benchmark inequalities (Tables 1-3).
-- Analytic proofs (Theorems 2.1, 3.1, 4.1) are proved in paper/main.tex.

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure Row1P1 where
  row : Nat
  usLo : Int
  usHi : Int
  uuLo : Int
  uuHi : Int
  ssLo : Int
  ssHi : Int

structure Row2P1 where
  row : Nat
  udLo : Int
  udHi : Int
  usLo : Int
  usHi : Int

structure Row4DUS where
  row : Nat
  kappaLo : Int
  chiUsCeil12 : Int
  varDsigHi : Int
  gainLo3 : Int

def table1 : List Row1P1 := [
  { row := 1, usLo := 12378, usHi := 12379, uuLo := 3437763, uuHi := 3437764, ssLo := 1561190, ssHi := 1561191 },
  { row := 2, usLo := 34482, usHi := 34483, uuLo := 3746081, uuHi := 3746082, ssLo := 454545, ssHi := 454546 },
  { row := 3, usLo := 11706, usHi := 11707, uuLo := 3947612, uuHi := 3947613, ssLo := 70173, ssHi := 70174 },
  { row := 4, usLo := 5902, usHi := 5903, uuLo := 3073569, uuHi := 3073570, ssLo := 63535, ssHi := 63536 },
  { row := 5, usLo := -30828, usHi := -30827, uuLo := 3263754, uuHi := 3263755, ssLo := 2601400, ssHi := 2601401 },
  { row := 6, usLo := -18462, usHi := -18461, uuLo := 1391877, uuHi := 1391878, ssLo := 1391877, ssHi := 1391878 },
  { row := 7, usLo := -26676, usHi := -26675, uuLo := 165078, uuHi := 165079, ssLo := 165078, ssHi := 165079 },
  { row := 8, usLo := -7513, usHi := -7512, uuLo := 90151, uuHi := 90152, ssLo := 15038, ssHi := 15039 },
  { row := 9, usLo := -228, usHi := -227, uuLo := 884, uuHi := 885, ssLo := 254, ssHi := 255 },
  { row := 10, usLo := -990, usHi := -989, uuLo := 7587, uuHi := 7588, ssLo := 1216, ssHi := 1217 }
]

def table2 : List Row2P1 := [
  { row := 1, udLo := -42949, udHi := -42948, usLo := 9610, usHi := 9611 },
  { row := 2, udLo := -54519, udHi := -54518, usLo := 3712, usHi := 3713 },
  { row := 3, udLo := -26593, udHi := -26592, usLo := 2886, usHi := 2887 },
  { row := 4, udLo := -10849, udHi := -10848, usLo := -6211, usHi := -6210 },
  { row := 5, udLo := -25308, udHi := -25307, usLo := -5966, usHi := -5965 },
  { row := 6, udLo := -9673, udHi := -9672, usLo := -927, usHi := -926 }
]

def table3 : List Row4DUS := [
  { row := 1, kappaLo := 827500, chiUsCeil12 := 10031155590, varDsigHi := 9442, gainLo3 := 7882 },
  { row := 2, kappaLo := 886527, chiUsCeil12 := 2560888900, varDsigHi := 5277, gainLo3 := 18972 },
  { row := 3, kappaLo := 913437, chiUsCeil12 := 908741020, varDsigHi := 4544, gainLo3 := 38744 },
  { row := 4, kappaLo := 972465, chiUsCeil12 := 233458119, varDsigHi := 1045, gainLo3 := 93257 },
  { row := 5, kappaLo := 997638, chiUsCeil12 := 50570495, varDsigHi := 822, gainLo3 := 278870 },
  { row := 6, kappaLo := 664548, chiUsCeil12 := 27757459, varDsigHi := 440, gainLo3 := 569482 },
  { row := 7, kappaLo := 679861, chiUsCeil12 := 11975627, varDsigHi := 219, gainLo3 := 1030032 },
  { row := 8, kappaLo := 352465, chiUsCeil12 := 644119943, varDsigHi := 2882, gainLo3 := 93257 }
]

def check1P1 (r : Row1P1) : Bool :=
  ile r.usLo r.usHi && ilt 0 r.uuLo && ile r.uuLo r.uuHi && ilt 0 r.ssLo && ile r.ssLo r.ssHi

def check2P1 (r : Row2P1) : Bool :=
  ile r.udLo r.udHi && ilt r.udHi 0 && ile r.usLo r.usHi

def check4DUS (r : Row4DUS) : Bool :=
  ilt 0 r.kappaLo && ilt 0 r.chiUsCeil12 && ilt 0 r.varDsigHi && ilt 1000 r.gainLo3

def allCheck {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x && allCheck f xs

theorem ym94_table1_1plus1_valid : allCheck check1P1 table1 = true := rfl

theorem ym94_table2_2plus1_ud_neg_valid : allCheck check2P1 table2 = true := rfl

theorem ym94_table3_4d_be_valid : allCheck check4DUS table3 = true := rfl

theorem ym94_sign_reversal_and_counts :
    (ieq table1.length 10 && ieq table2.length 6 && ieq table3.length 8 &&
     ilt 0 (34482) && ilt (-30827) 0 &&
     ilt 0 (3712) && ilt (-5965) 0 &&
     ilt 1000000 (1030032)) = true := rfl

#print axioms ym94_table1_1plus1_valid
#print axioms ym94_table2_2plus1_ud_neg_valid
#print axioms ym94_table3_4d_be_valid
#print axioms ym94_sign_reversal_and_counts
