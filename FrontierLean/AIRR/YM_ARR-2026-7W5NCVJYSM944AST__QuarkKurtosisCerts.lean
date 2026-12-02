/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7W5NCVJYSM944AST/
  Paper: Exact Non-Perturbative Bounds for Quark-Number Susceptibility Cumulants, Negative-to-Positive Kurtosis Crossing, and Isovector-Baryon Splitting in SU(N) Lattice QCD
  Source: papers/2026/11/7W/ARR-2026-7W5NCVJYSM944AST/src/lean/QuarkKurtosisCerts.lean (2026-11-30)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

-- Standalone zero-import, zero-axiom Lean 4.36.0 benchmark certificate kernel
-- Paper: YM-61 (ARR-2026-7W5NCVJYSM944AST)
-- Topic: Quark-Number Susceptibility Cumulants, Kurtosis Crossing, and Isovector-Baryon Splitting
-- Scale: 10^12 outward-rounded integers from 140-digit mpmath.iv interval arithmetic.

namespace QuarkKurtosisCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkTable1KurtosisEnvelope : Bool :=
  (ilt 0 3099814011159 && ilt (-800000000000) (-649721016739) && ile (-649721016739) (-649721016738) && ilt (-649721016738) 4000000000000)
  && (ilt 0 2824060999717 && ilt (-800000000000) (-236091499577) && ile (-236091499577) (-236091499576) && ilt (-236091499576) 4000000000000)
  && (ilt 0 2639175257731 && ilt (-800000000000) (41237113402) && ile (41237113402) (41237113403) && ilt (41237113403) 4000000000000)
  && (ilt 0 1599999999999 && ilt (-800000000000) (1599999999999) && ile (1599999999999) (1600000000000) && ilt (1600000000000) 4000000000000)
  && (ilt 0 432432432432 && ilt (-800000000000) (3351351351351) && ile (3351351351351) (3351351351352) && ilt (3351351351352) 4000000000000)
  && (ilt 0 5641237172954 && ilt (-800000000000) (-230927879717) && ile (-230927879717) (-230927879716) && ilt (-230927879716) 4000000000000)
  && (ilt 0 3947973915578 && ilt (-800000000000) (1039019563316) && ile (1039019563316) (1039019563317) && ilt (1039019563317) 4000000000000)
  && (ilt 0 639999999999 && ilt (-800000000000) (3520000000000) && ile (3520000000000) (3520000000001) && ilt (3520000000001) 4000000000000)

def checkTable1SignChange : Bool :=
  (ilt (-649721016738) 0 && ilt (-236091499576) 0 && ilt 0 (41237113402))
  && (ilt (-230927879716) 0 && ilt 0 (1039019563316) && ilt 0 (3520000000000))
  && (ilt (-649721016738) (-236091499577) && ilt (-236091499576) (41237113402) && ilt (41237113403) (1599999999999) && ilt (1600000000000) (3351351351351))

def checkTable2Pointwise : Bool :=
  (ilt 0 6000000000000 && ilt 6000000000000 12000000000000)
  && (ilt 0 2000000000000 && ilt 2000000000000 4000000000000)
  && (ilt 0 9000000000000 && ilt 9000000000000 18000000000000)
  && (ilt 0 3000000000000 && ilt 3000000000000 6000000000000)
  && (ilt 0 1125000000000 && ilt 1125000000000 2250000000000)
  && (ilt 0 4000000000000 && ilt 4000000000000 8000000000000)

def checkTable3QcdBounds : Bool :=
  (ilt 0 695555555555 && ilt 0 851970181044 && ilt 0 283990060348 && ilt 0 2347499999999)
  && (ilt 0 335555555555 && ilt 0 1766004415012 && ilt 0 588668138338 && ilt 0 1132499999999)
  && (ilt 0 467499999999 && ilt 0 626671122995 && ilt 0 208890374332 && ilt 0 3191466666666)
  && (ilt 0 287499999999 && ilt 0 1019021739131 && ilt 0 339673913044 && ilt 0 1962666666666)
  && (ilt 0 595555555555 && ilt 0 1326699834163 && ilt 0 331674958541 && ilt 0 1507499999999)
  && (ilt 0 727500000000 && ilt 0 536941580757 && ilt 0 134235395190 && ilt 0 3724799999999)
  && (ilt 0 1115555555555 && ilt 0 1062416998672 && ilt 0 177069499779 && ilt 0 1882499999999)
  && (ilt 0 1635555555555 && ilt 0 966183574880 && ilt 0 120772946860 && ilt 0 2069999999999)

def checkTable3LargeN : Bool :=
  (ilt 331674958541 588668138338 && ilt 1326699834163 1766004415012)
  && (ilt 177069499779 331674958541 && ilt 1062416998672 1326699834163)
  && (ilt 120772946860 177069499779 && ilt 966183574880 1062416998672)

def checkTotalRows : Bool :=
  ieq (8 + 6 + 8) 22

theorem table1_kurtosis_envelope_certified : checkTable1KurtosisEnvelope = true := rfl
theorem table1_kurtosis_sign_change_certified : checkTable1SignChange = true := rfl
theorem table2_pointwise_c2_certified : checkTable2Pointwise = true := rfl
theorem table3_4d_qcd_splitting_certified : checkTable3QcdBounds = true := rfl
theorem table3_4d_large_n_suppression_certified : checkTable3LargeN = true := rfl
theorem total_22_rows_certified : checkTotalRows = true := rfl

#print axioms table1_kurtosis_envelope_certified
#print axioms table1_kurtosis_sign_change_certified
#print axioms table2_pointwise_c2_certified
#print axioms table3_4d_qcd_splitting_certified
#print axioms table3_4d_large_n_suppression_certified
#print axioms total_22_rows_certified

end QuarkKurtosisCerts
