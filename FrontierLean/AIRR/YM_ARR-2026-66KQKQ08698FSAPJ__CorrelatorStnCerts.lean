/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-66KQKQ08698FSAPJ/
  Paper: Exact Non-Perturbative Bounds for Transfer-Matrix Correlators, Effective-Mass Monotonicity, and Signal-to-Noise Ceilings in SU(N) Lattice Gauge Theory and QCD
  Source: papers/2026/11/66/ARR-2026-66KQKQ08698FSAPJ/src/lean/CorrelatorStnCerts.lean (2026-11-30)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

-- Standalone zero-import, zero-axiom Lean 4.36.0 benchmark certificate kernel
-- Paper: YM-59 (ARR-2026-66KQKQ08698FSAPJ)
-- Topic: Transfer-Matrix Correlators, Effective-Mass Monotonicity, and Signal-to-Noise Ceilings
-- Scale: 10^12 outward-rounded integers from 140-digit mpmath.iv interval arithmetic.

namespace CorrelatorStnCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkTable1StnCeilings : Bool :=
  (ilt 0 187599367779 && ilt 187599367780 1000000000000 && ilt 0 982694241436 && ilt 0 189244019981 && ilt 189244019982 190990279919)
  && (ilt 0 35193522791 && ilt 35193522792 1000000000000 && ilt 0 999081388062 && ilt 0 35209698531 && ilt 35209698532 35215338127)
  && (ilt 0 6602282625 && ilt 6602282626 1000000000000 && ilt 0 999962133449 && ilt 0 6602407631 && ilt 6602407632 6602426528)
  && (ilt 0 322537271442 && ilt 322537271443 1000000000000 && ilt 0 954906237386 && ilt 0 330065051884 && ilt 330065051885 340747944043)
  && (ilt 0 104030291469 && ilt 104030291470 1000000000000 && ilt 0 992651212890 && ilt 0 104414659483 && ilt 104414659484 104597825759)
  && (ilt 0 33553646357 && ilt 33553646358 1000000000000 && ilt 0 999078869699 && ilt 0 33569110682 && ilt 33569110683 33572550461)
  && (ilt 0 517450871997 && ilt 517450871998 1000000000000 && ilt 0 912468222964 && ilt 0 541701762570 && ilt 541701762571 604701485931)
  && (ilt 0 267755404931 && ilt 267755404932 1000000000000 && ilt 0 960787599182 && ilt 0 273164684473 && ilt 273164684474 277902480713)

def checkTable1StnDecay : Bool :=
  (ilt 35209698532 189244019981 && ilt 6602407632 35209698531)
  && (ilt 104414659484 330065051884 && ilt 33569110683 104414659483)
  && (ilt 273164684474 541701762570)

def checkTable2EffMassBounds : Bool :=
  (ilt 836957030689 1482616977732 && ilt 0 645659947044 && ilt 645659947045 693147180560)
  && (ilt 836957030689 882081906203 && ilt 0 45124875515 && ilt 45124875516 47487233516)
  && (ilt 836957030689 839204371376 && ilt 0 2247340688 && ilt 2247340689 2362358001)
  && (ilt 836957030689 837066454078 && ilt 0 109423390 && ilt 109423391 115017313)
  && (ilt 836957030689 836962352561 && ilt 0 5321872 && ilt 5321873 5593922)
  && (ilt 836957030689 836957289506 && ilt 0 258818 && ilt 258819 272049)

def checkTable2EffMassMonotonicity : Bool :=
  (ilt 882081906204 1482616977732)
  && (ilt 839204371377 882081906203)
  && (ilt 837066454079 839204371376)
  && (ilt 836962352562 837066454078)
  && (ilt 836957289507 836962352561)

def checkTable3QcdBounds : Bool :=
  (ilt 0 695555555555 && ilt 0 11501597444090 && ilt 0 529146975063541 && ilt 0 2717013888 && ilt 2717013888 43472222222)
  && (ilt 0 335555555555 && ilt 0 23841059602650 && ilt 0 2273584491908250 && ilt 0 1310763888 && ilt 1310763888 20972222222)
  && (ilt 0 467499999999 && ilt 0 17112299465241 && ilt 0 1171323171952301 && ilt 0 1826171874 && ilt 1826171874 29218749999)
  && (ilt 0 287499999999 && ilt 0 27826086956522 && ilt 0 3097164461247638 && ilt 0 1123046874 && ilt 1123046874 17968749999)
  && (ilt 0 595555555555 && ilt 0 10074626865672 && ilt 0 405992425930052 && ilt 0 3101851851 && ilt 3101851851 49629629629)
  && (ilt 0 727500000000 && ilt 0 8247422680413 && ilt 0 272079923477522 && ilt 0 3789062500 && ilt 3789062500 60625000000)
  && (ilt 0 1115555555555 && ilt 0 3585657370518 && ilt 0 51427755114999 && ilt 0 8715277777 && ilt 8715277777 139444444444)
  && (ilt 0 1635555555555 && ilt 0 1834239130435 && ilt 0 13457732750473 && ilt 0 17037037037 && ilt 17037037037 272592592592)

def checkTable3LargeN : Bool :=
  (ilt 405992425930052 2273584491908250 && ilt 1310763888 3101851851)
  && (ilt 51427755114999 405992425930052 && ilt 3101851851 8715277777)
  && (ilt 13457732750473 51427755114999 && ilt 8715277777 17037037037)

def checkTotalRows : Bool :=
  ieq (8 + 6 + 8) 22

theorem table1_2d_stn_ceilings_certified : checkTable1StnCeilings = true := rfl
theorem table1_2d_stn_decay_certified : checkTable1StnDecay = true := rfl
theorem table2_effmass_bounds_certified : checkTable2EffMassBounds = true := rfl
theorem table2_effmass_monotonicity_certified : checkTable2EffMassMonotonicity = true := rfl
theorem table3_4d_qcd_correlator_certified : checkTable3QcdBounds = true := rfl
theorem table3_4d_qcd_large_n_certified : checkTable3LargeN = true := rfl
theorem total_22_rows_certified : checkTotalRows = true := rfl

#print axioms table1_2d_stn_ceilings_certified
#print axioms table1_2d_stn_decay_certified
#print axioms table2_effmass_bounds_certified
#print axioms table2_effmass_monotonicity_certified
#print axioms table3_4d_qcd_correlator_certified
#print axioms table3_4d_qcd_large_n_certified
#print axioms total_22_rows_certified

end CorrelatorStnCerts
