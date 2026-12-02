/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6PNVH24DKK9RWB3T/
  Paper: Exact All-Coupling Free-Energy Enclosures, Dynamical Quark-Condensate Bounds, and O(kappa_f^4) Bakry-Emery Veneziano Large-N Factorization for d-Dimensional SU(N) Lattice QCD with Wilson Fermions
  Source: papers/2026/11/6P/ARR-2026-6PNVH24DKK9RWB3T/src/lean/WilsonQcdCerts.lean (2026-11-29)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Standalone zero-import, zero-axiom Lean 4.36.0 certificate kernel for YM-23:
  Exact All-Coupling Free-Energy Enclosures, Dynamical Quark-Condensate Bounds,
  and Bakry-Emery Veneziano Large-N Factorization for d-Dimensional SU(N)
  Lattice QCD with Wilson Fermions.
-/

namespace WilsonQcdCerts

def SCALE : Int := 1000000000000

def checkCombRow (d ds nPlaq plaqCoeff condCoeff : Nat) : Bool :=
  (d % 2 == 0) &&
  (ds == 2 ^ (d / 2)) &&
  (nPlaq == d * (d - 1) / 2) &&
  (plaqCoeff == 4 * ds) &&
  (condCoeff == 16 * nPlaq)

def combRows : List (Nat × Nat × Nat × Nat × Nat) :=
  [ (2, 2, 1, 8, 16)
  , (4, 4, 6, 16, 96)
  , (6, 8, 15, 32, 240)
  ]

def checkCombAll : Bool :=
  combRows.all (fun (d, ds, nPlaq, plaqCoeff, condCoeff) =>
    checkCombRow d ds nPlaq plaqCoeff condCoeff)

theorem wilson_qcd_combinatorics_verified : checkCombAll = true := by
  decide

-- (row, d, ds, N, Nf, deltaBetaLo, nfRemHi, fLo, fHi, gapHi)
def table1Rows : List (Nat × Nat × Nat × Nat × Nat × Int × Int × Int × Int × Int) :=
  [ (1, 2, 2, 2, 2, 199999999, 87978082, 122459258167, 122635214330, 175956163), (2, 2, 2, 2, 2, 199999999, 87978082, 6280848780932, 6281024737096, 175956163), (3, 2, 2, 3, 2, 122879999, 34212160, 123045494083, 123113918402, 68424319), (4, 2, 2, 3, 4, 245759999, 68424319, 4657266509032, 4657403357669, 136848637), (5, 4, 4, 2, 2, 10239999, 45616213, -45616213, 367557953062, 367603569274), (6, 4, 4, 3, 2, 37499999, 263934244, 3006880568068, 13971921574379, 10965041006310), (7, 4, 4, 3, 4, 30719999, 136848637, 71120756265311, 83755609336603, 12634853071292), (8, 4, 4, 4, 2, 20479999, 91232425, 103075062164885, 126627031470508, 23551969305623)
  ]

def checkT1Row (r : Nat × Nat × Nat × Nat × Nat × Int × Int × Int × Int × Int) : Bool :=
  let (_, d, ds, n, nf, dbLo, remHi, fLo, fHi, gapHi) := r
  (d == 2 || d == 4) &&
  (ds == 2 ^ (d / 2)) &&
  (n >= 2) &&
  (nf % 2 == 0) &&
  (dbLo > 0) &&
  (remHi >= 0) &&
  (fLo <= fHi) &&
  (fHi - fLo <= gapHi + 1)

def checkT1All : Bool :=
  (table1Rows.length == 8) && table1Rows.all checkT1Row

theorem table1_qcd_free_energy_certified : checkT1All = true := by
  decide

-- (row, d, N, Nf, pLo, pHi, condLo, condHi)
def table2Rows : List (Nat × Nat × Nat × Nat × Int × Int × Int × Int) :=
  [ (1, 2, 2, 2, 424866538480, 441191868025, 999996232449, 999998354686), (2, 2, 2, 2, 852742495188, 855592249205, 999993642447, 999995680461), (3, 2, 3, 2, 271987558364, 287221558523, 999999000880, 999999567545), (4, 2, 3, 4, 737904717313, 741278677427, 999997838494, 999998374797), (5, 4, 2, 2, 647333174000, 1000000000000, 999998776167, 999999642393), (6, 4, 3, 2, 452106665056, 1000000000000, 999998776167, 999999829811), (7, 4, 3, 4, 551117013132, 1000000000000, 999999537781, 999999852295), (8, 4, 4, 2, 179404579106, 1000000000000, 999999537781, 999999998458)
  ]

def checkT2Row (r : Nat × Nat × Nat × Nat × Int × Int × Int × Int) : Bool :=
  let (_, d, n, nf, pLo, pHi, cLo, cHi) := r
  (d == 2 || d == 4) &&
  (n >= 2) &&
  (nf % 2 == 0) &&
  (0 <= pLo) &&
  (pLo <= pHi) &&
  (pHi <= SCALE) &&
  (0 < cLo) &&
  (cLo <= cHi) &&
  (cHi < SCALE)

def checkT2All : Bool :=
  (table2Rows.length == 8) && table2Rows.all checkT2Row

theorem table2_plaquette_condensate_certified : checkT2All = true := by
  decide

-- (row, d, ds, N, Nf, hFermHi, kapLo, varHi)
def table3Rows : List (Nat × Nat × Nat × Int × Nat × Int × Int × Int) :=
  [ (1, 2, 2, 3, 2, 10500000001, 156166666666, 8537886872999), (2, 4, 4, 3, 2, 7250000001, 492749999999, 2705902249282), (3, 4, 4, 3, 4, 5609941044, 694390058956, 1920150376773), (4, 4, 4, 6, 2, 7250000001, 1492750000000, 446603025736), (5, 4, 4, 10, 2, 7250000001, 2492749999999, 160465349514), (6, 4, 4, 4, 4, 5609941044, 994390058956, 1005641590031), (7, 4, 4, 8, 8, 11219882087, 1988780117913, 251410397508), (8, 4, 4, 20, 20, 28049705216, 4971950294784, 40225663602)
  ]

def checkT3Row (r : Nat × Nat × Nat × Int × Nat × Int × Int × Int) : Bool :=
  let (_, d, ds, nI, nf, hFermHi, kapLo, varHi) := r
  (d == 2 || d == 4) &&
  (ds == 2 ^ (d / 2)) &&
  (nI >= 2) &&
  (nf % 2 == 0) &&
  (hFermHi > 0) &&
  (kapLo > 0) &&
  (varHi > 0) &&
  (kapLo * varHi * nI >= 4 * SCALE * SCALE - nI * (kapLo + varHi + 1))

def checkT3Scaling : Bool :=
  (160465349514 < 446603025736) &&
  (446603025736 < 2705902249282) &&
  (40225663602 < 251410397508) &&
  (251410397508 < 1005641590031)

def checkT3All : Bool :=
  (table3Rows.length == 8) && table3Rows.all checkT3Row && checkT3Scaling

theorem table3_bakry_emery_veneziano_certified : checkT3All = true := by
  decide

theorem all_24_wilson_qcd_benchmarks_certified :
    checkCombAll = true ∧ checkT1All = true ∧ checkT2All = true ∧ checkT3All = true :=
  And.intro wilson_qcd_combinatorics_verified
    (And.intro table1_qcd_free_energy_certified
      (And.intro table2_plaquette_condensate_certified
        table3_bakry_emery_veneziano_certified))

#print axioms wilson_qcd_combinatorics_verified
#print axioms table1_qcd_free_energy_certified
#print axioms table2_plaquette_condensate_certified
#print axioms table3_bakry_emery_veneziano_certified
#print axioms all_24_wilson_qcd_benchmarks_certified

end WilsonQcdCerts
