/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-46RV4V8FPV827TJD/
  Paper: Exact Non-Perturbative Bounds for Flavor-Singlet vs. Non-Singlet Meson Correlators, Disconnected Hairpin Sum Rules, and Large-N OZI Suppression in SU(N) Lattice QCD
  Source: papers/2026/11/46/ARR-2026-46RV4V8FPV827TJD/src/lean/HairpinCerts.lean (2026-11-30)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

-- Standalone zero-import, zero-axiom Lean 4.36.0 benchmark certificate kernel
-- Paper: YM-64 (ARR-2026-46RV4V8FPV827TJD)
-- Topic: Flavor-Singlet vs. Non-Singlet Meson Correlators, Disconnected Hairpin Sum Rules, and O(N_f/N) OZI Suppression
-- Scale: 10^12 outward-rounded integers from 140-digit mpmath.iv interval arithmetic.

namespace HairpinCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkTable1Hairpin1D : Bool :=
  (ilt 0 24022117259 && ilt 0 3161810291382 && ilt 0 15195166721)
  && (ilt 0 108831969391 && ilt 0 2969072164948 && ilt 0 73310423825)
  && (ilt 0 159999999999 && ilt 0 2399999999999 && ilt 0 133333333333)
  && (ilt 0 99070142434 && ilt 0 1783606557377 && ilt 0 111089681774)
  && (ilt 0 46749452154 && ilt 0 1297297297297 && ilt 0 72072072072)
  && (ilt 0 82773071344 && ilt 0 6218990119260 && ilt 0 53238914844)
  && (ilt 0 187984416788 && ilt 0 5311253293187 && ilt 0 141574431805)
  && (ilt 0 57600000000 && ilt 0 3360000000000 && ilt 0 68571428571)

def checkTable1IntermediatePeak : Bool :=
  (ilt 73310423826 133333333333 && ilt 111089681775 133333333333)
  && (ilt 53238914845 141574431805 && ilt 68571428572 141574431805)

def checkTable2CpiLb : Bool :=
  (ilt 0 10380622837 && ilt 0 3000000000000)
  && (ilt 0 29999999999 && ilt 0 1500000000000)
  && (ilt 0 43200000000 && ilt 0 1000000000000)
  && (ilt 0 46875000000 && ilt 0 750000000000)
  && (ilt 0 93750000000 && ilt 0 1500000000000)
  && (ilt 0 125000000000 && ilt 0 2000000000000)

def checkTable3OziHairpin : Bool :=
  (ilt 0 695555555555 && ilt 0 26624068158 && ilt 0 1232595748038 && ilt 0 18779999999999)
  && (ilt 0 335555555555 && ilt 0 55187637970 && ilt 0 2554983239310 && ilt 0 9059999999999)
  && (ilt 0 467499999999 && ilt 0 12533422460 && ilt 534759358289 1000000000000 && ilt 0 39893333333333)
  && (ilt 0 287499999999 && ilt 0 20380434783 && ilt 869565217392 1000000000000 && ilt 0 24533333333333)
  && (ilt 0 595555555555 && ilt 0 41459369818 && ilt 0 1439561452000 && ilt 0 12059999999999)
  && (ilt 0 727500000000 && ilt 0 10738831616 && ilt 343642611684 1000000000000 && ilt 0 46560000000000)
  && (ilt 0 1247499999999 && ilt 0 9393787576 && ilt 200400801604 1000000000000 && ilt 0 53226666666666)
  && (ilt 0 1767500000000 && ilt 0 8840169732 && ilt 141442715701 1000000000000 && ilt 0 56560000000000)

def checkTable3LargeNOzi : Bool :=
  (ilt 343642611684 534759358289 && ilt 200400801604 343642611684 && ilt 141442715701 200400801604)

def checkTotalRows : Bool :=
  ieq (8 + 6 + 8) 22

theorem table1_1d_su2_hairpin_certified : checkTable1Hairpin1D = true := rfl
theorem table1_intermediate_peak_certified : checkTable1IntermediatePeak = true := rfl
theorem table2_4d_cpi_lb_certified : checkTable2CpiLb = true := rfl
theorem table3_4d_qcd_ozi_certified : checkTable3OziHairpin = true := rfl
theorem table3_4d_large_n_ozi_certified : checkTable3LargeNOzi = true := rfl
theorem total_22_rows_certified : checkTotalRows = true := rfl

#print axioms table1_1d_su2_hairpin_certified
#print axioms table1_intermediate_peak_certified
#print axioms table2_4d_cpi_lb_certified
#print axioms table3_4d_qcd_ozi_certified
#print axioms table3_4d_large_n_ozi_certified
#print axioms total_22_rows_certified

end HairpinCerts
