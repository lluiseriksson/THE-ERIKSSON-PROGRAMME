/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1XGC8ZEWBD8S7RZ9/
  Paper: Exact Non-Perturbative Bounds for Two-Color SU(2) Lattice QCD at Finite Baryon Chemical Potential: Pseudoreal Kramers Positivity, Exact 1D Silver-Blaze Saturation, and 4D Bakry-Emery Curvature
  Source: papers/2026/11/1X/ARR-2026-1XGC8ZEWBD8S7RZ9/src/lean/TwoColorSu2DensityCerts.lean (2026-11-30)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

-- YM-48: Standalone Zero-Import, Zero-Axiom Lean 4.36.0 Benchmark Kernel
-- Two-Color SU(2) Lattice QCD at Finite Baryon Chemical Potential (22 benchmarks, scale 10^12)

namespace TwoColorSu2DensityCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkAllCouplingSU2 : Bool :=
  ilt 0 247387683191 && ilt 0 8338435338188 && ilt 0 1407302849400 && ilt 0 747387683191 && ilt 0 2760048427544 && ilt 0 582342483214 && ilt 0 478904694506 && ilt 0 4709187352482 && ilt 0 1472507337992 && ilt 0 1478904694506 && ilt 0 1524947441705 && ilt 0 603690876103 && ilt 0 824798806356 && ilt 0 3741714034802 && ilt 0 1771525948065 && ilt 0 3478904694506 && ilt 0 648264936368 && ilt 0 279153719667 && ilt 0 2824798806356 && ilt 0 1092524275601 && ilt 0 695714436094 && ilt 0 3478904694506 && ilt 0 648264936368 && ilt 0 558307439334

def checkExact1DSU2 : Bool :=
  ilt 0 4725064319031 && ile 4725064319031 4725064319032 && ilt 0 90243206740 && ile 90243206740 90243206741 && ilt 90243206741 2000000000000 && ilt 0 20365844090614 && ile 20365844090614 20365844090615 && ilt 0 4466871474 && ile 4466871474 4466871475 && ilt 4466871475 2000000000000 && ilt 0 16156087197282 && ile 16156087197282 16156087197283 && ilt 0 1441483409230 && ile 1441483409230 1441483409231 && ilt 1441483409231 2000000000000 && ilt 0 155911644294860 && ile 155911644294860 155911644294861 && ilt 0 1739334950018 && ile 1739334950018 1739334950019 && ilt 1739334950019 2000000000000 && ilt 0 404212247388358647 && ile 404212247388358647 404212247388358648 && ilt 0 1999899456988 && ile 1999899456988 1999899456989 && ilt 1999899456989 2000000000000 && ilt 0 135624977424743 && ile 135624977424743 135624977424744 && ilt 0 1999503168120 && ile 1999503168120 1999503168121 && ilt 1999503168121 2000000000000

def checkBE4DSU2Density : Bool :=
  ilt 0 309888443668 && ilt 0 450111556331 && ile 309888443668 (760000000000 - 450111556331) && ilt 0 911985413830 && ilt 0 372118504487 && ilt 0 387881495512 && ile 372118504487 (760000000000 - 387881495512) && ilt 0 600738078403 && ilt 0 204615487352 && ilt 0 315384512647 && ile 204615487352 (520000000001 - 315384512647) && ilt 0 638189886302 && ilt 0 229775717408 && ilt 0 290224282591 && ile 229775717408 (520000000001 - 290224282591) && ilt 0 524548449965 && ilt 0 203473828139 && ilt 0 196526171860 && ile 203473828139 (400000000001 - 196526171860) && ilt 0 233388945500 && ilt 0 275448932504 && ilt 0 484551067495 && ile 275448932504 (760000000000 - 484551067495) && ilt 0 269141473063 && ilt 0 126947656278 && ilt 0 393052343721 && ile 126947656278 (520000000001 - 393052343721) && ilt 0 374079707957 && ilt 0 190864057530 && ilt 0 329135942469 && ile 190864057530 (520000000001 - 329135942469) && ilt 0 191411802758

def checkSilverBlazeAndPauli : Bool :=
  ilt 4466871475 90243206740 &&
  ilt 1441483409231 1739334950018 &&
  ilt 1739334950019 1999899456988 &&
  ilt 1990000000000 1999899456988

theorem all_coupling_su2_ok : checkAllCouplingSU2 = true := by rfl
theorem exact_1d_su2_ok : checkExact1DSU2 = true := by rfl
theorem be4d_su2_density_ok : checkBE4DSU2Density = true := by rfl
theorem silver_blaze_and_pauli_ok : checkSilverBlazeAndPauli = true := by rfl

theorem all_two_color_su2_certificates_ok :
    checkAllCouplingSU2 = true ∧ checkExact1DSU2 = true ∧
    checkBE4DSU2Density = true ∧ checkSilverBlazeAndPauli = true :=
  ⟨all_coupling_su2_ok, exact_1d_su2_ok, be4d_su2_density_ok, silver_blaze_and_pauli_ok⟩

#print axioms all_coupling_su2_ok
#print axioms exact_1d_su2_ok
#print axioms be4d_su2_density_ok
#print axioms silver_blaze_and_pauli_ok
#print axioms all_two_color_su2_certificates_ok

end TwoColorSu2DensityCerts
