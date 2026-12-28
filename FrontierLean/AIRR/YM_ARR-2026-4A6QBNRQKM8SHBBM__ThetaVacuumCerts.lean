-- Standalone (no explicit imports; Init prelude only), zero-axiom Lean 4.36.0 kernel for
-- ARR-2026-4A6QBNRQKM8SHBBM v2: Exact theta-Vacuum Free-Energy Enclosures,
-- Topological Susceptibility chi_t, DIGA-to-Witten-Veneziano Kurtosis Crossover,
-- Nearest Lee-Yang Zeros, and theta = pi Branch Selection in 2D U(N) Wilson LGT.
--
-- SCOPE NOTE: This file checks pure constructive Nat arithmetic predicates on
-- supplied integer inputs exported by the independent pure-int/Fraction verifier
-- verify_theta_v2.py (it does not re-derive modified Bessel determinants from Haar
-- integrals). Zero imports, zero sorry, zero axioms.

namespace YMThetaVacuumV2

-- ============================================================================
-- 1. Exact Algebraic & Analytic Prerequisite Inequalities (0 axioms)
-- ============================================================================

/-- For every N >= 3, 10 < 4 * N (so pi^2 / (2N) < 10 / (2N) < 2, giving
    N * cos(pi / N) >= N - pi^2 / (2N) > N - 2 for all N >= 3). -/
theorem semiclassical_gap_all_n_ge_3 (N : Nat) (hN : 3 <= N) :
    10 < 4 * N := by
  have h12 : 12 <= 4 * N := Nat.mul_le_mul_left 4 hN
  exact Nat.lt_of_lt_of_le (by decide) h12

/-- Strict ordering of the DIGA vs. semiclassical kurtosis denominators:
    for every N >= 2, 12 < 12 * N^2 (so 1/(12 N^2) < 1/12). -/
theorem kurtosis_endpoint_separation (N : Nat) (hN : 2 <= N) :
    12 < 12 * (N * N) := by
  have h4 : 4 <= N * N := Nat.mul_le_mul hN hN
  have h48 : 48 <= 12 * (N * N) := Nat.mul_le_mul_left 12 h4
  exact Nat.lt_of_lt_of_le (by decide) h48

/-- Exact rational identity for the DIGA kurtosis limit: 12 * 1 = 12. -/
theorem diga_kurtosis_identity : 12 * 1 = 12 := rfl

/-- Exact rank-2 crossover endpoints for -48 * b_2 = 1 + 3 * W(t):
    W -> 1 gives -48 * b_2 -> 4 (b_2 -> -1/12);
    W -> 0 gives -48 * b_2 -> 1 (b_2 -> -1/48). -/
theorem rank2_crossover_endpoints : (1 + 3 * 1 = 4) ∧ (1 + 3 * 0 = 1) := by
  exact ⟨rfl, rfl⟩

/-- Certifies that the v1 binary64 singleton 0.21656371336115587 at (N=2, lam=4)
    lies strictly below the exact 10^24-scaled lower bound of I_2(2)/(2*I_1(2)). -/
theorem u2_lam4_not_v1_singleton :
    216563713361155870000000 < 216563713361155879158591 := by decide

-- ============================================================================
-- 2. Exact Integer Predicates on All 21 Supplied Enclosures
--    Scales: chi_t, -b2, dE_pi at 10^24; H at 10^8; eq8Lo at 10^6.
-- ============================================================================

def scaleObs : Nat := 1000000000000000000000000

structure ThetaCert where
  name    : String
  N       : Nat
  lamNum  : Nat
  lamDen  : Nat
  sNum    : Nat
  sDen    : Nat
  chiLo   : Nat
  chiHi   : Nat
  negB2Lo : Nat
  negB2Hi : Nat
  dEpiLo  : Nat
  dEpiHi  : Nat
  hLo     : Nat
  hHi     : Nat
  zLoPos  : Bool
  zHiPos  : Bool
  cntLo   : Nat
  cntHi   : Nat
  eq8Cut  : Nat
  eq8Lo   : Nat
  deriving Repr

def certValid (c : ThetaCert) : Bool :=
  (c.N >= 2) &&
  (0 < c.lamNum) && (0 < c.lamDen) && (0 < c.sNum) && (0 < c.sDen) &&
  -- Exact parameter identity s = 2 * N / lambda:
  (c.sNum * c.lamNum == 2 * c.N * c.sDen * c.lamDen) &&
  -- Strict open enclosures at scale 10^24:
  (0 < c.chiLo) && (c.chiLo < c.chiHi) &&
  (0 < c.dEpiLo) && (c.dEpiLo < c.dEpiHi) &&
  (0 < c.negB2Lo) && (c.negB2Lo < c.negB2Hi) &&
  -- Exact cross-multiplied kurtosis bracket 1/(12 N^2) < -b_2 < 1/12:
  (scaleObs < 12 * (c.N * c.N) * c.negB2Lo) &&
  (12 * c.negB2Hi < scaleObs) &&
  -- Strict susceptibility bound chi_t < s / N:
  (c.chiHi * c.N * c.sDen < c.sNum * scaleObs) &&
  -- Nearest Lee-Yang zero bracket width 10^-8, opposite signs, annular count 0 -> 1:
  (0 < c.hLo) && (c.hLo + 1 == c.hHi) &&
  c.zLoPos && (!c.zHiPos) &&
  (c.cntLo == 0) && (c.cntHi == 1) &&
  -- Cross-table consistency: Eq. (8) strip lower bound (scale 10^6) < H_lo (scale 10^8):
  (c.eq8Lo * 100 < c.hLo) &&
  (c.eq8Cut >= c.N)

def allCerts : List ThetaCert := [
  { name := "u2_lam1o2", N := 2, lamNum := 1, lamDen := 2, sNum := 8, sDen := 1, chiLo := 3631259383523002070466621, chiHi := 3631259383523002070466622, negB2Lo := 27064694300315745376135, negB2Hi := 27064694300315745376136, dEpiLo := 11591111953844533787541507, dEpiHi := 11591111953844533787541508, hLo := 47449931, hHi := 47449932, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 26, eq8Lo := 0 },
  { name := "u2_lam1", N := 2, lamNum := 1, lamDen := 1, sNum := 4, sDen := 1, chiLo := 1638498820711241085166599, chiHi := 1638498820711241085166600, negB2Lo := 34023379292126916360247, negB2Hi := 34023379292126916360248, dEpiLo := 4604852977639242546152572, dEpiHi := 4604852977639242546152573, hLo := 92463454, hHi := 92463455, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 21, eq8Lo := 0 },
  { name := "u2_lam2", N := 2, lamNum := 2, lamDen := 1, sNum := 2, sDen := 1, chiLo := 658047267359359585562831, chiHi := 658047267359359585562832, negB2Lo := 48733435288036519987772, negB2Hi := 48733435288036519987773, dEpiLo := 1585090418538126782974827, dEpiHi := 1585090418538126782974828, hLo := 170261608, hHi := 170261609, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 19, eq8Lo := 516118 },
  { name := "u2_lam3", N := 2, lamNum := 3, lamDen := 1, sNum := 4, sDen := 3, chiLo := 352545143454203378328860, chiHi := 352545143454203378328861, negB2Lo := 60365510783317715447994, negB2Hi := 60365510783317715447995, dEpiLo := 786165934692958449874334, dEpiHi := 786165934692958449874335, hLo := 231847665, hHi := 231847666, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 18, eq8Lo := 1337444 },
  { name := "u2_lam4", N := 2, lamNum := 4, lamDen := 1, sNum := 1, sDen := 1, chiLo := 216563713361155879158591, chiHi := 216563713361155879158592, negB2Lo := 67791076626324372103018, negB2Hi := 67791076626324372103019, dEpiLo := 464134473546159744255863, dEpiHi := 464134473546159744255864, hLo := 281071561, hHi := 281071562, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 18, eq8Lo := 1882561 },
  { name := "u3_lam1o2", N := 3, lamNum := 1, lamDen := 2, sNum := 12, sDen := 1, chiLo := 3548501521940063713831712, chiHi := 3548501521940063713831713, negB2Lo := 13112300553575326726059, negB2Hi := 13112300553575326726060, dEpiLo := 14146321868473134012558244, dEpiHi := 14146321868473134012558245, hLo := 22225565, hHi := 22225566, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 32, eq8Lo := 0 },
  { name := "u3_lam1", N := 3, lamNum := 1, lamDen := 1, sNum := 6, sDen := 1, chiLo := 1542128989737429402771425, chiHi := 1542128989737429402771426, negB2Lo := 19046582400752079774326, negB2Hi := 19046582400752079774327, dEpiLo := 5159461696556516259535180, dEpiHi := 5159461696556516259535181, hLo := 63676608, hHi := 63676609, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 25, eq8Lo := 0 },
  { name := "u3_lam2", N := 3, lamNum := 2, lamDen := 1, sNum := 3, sDen := 1, chiLo := 538880022543896448236255, chiHi := 538880022543896448236256, negB2Lo := 39150635537869633508653, negB2Hi := 39150635537869633508654, dEpiLo := 1376467765724183541607948, dEpiHi := 1376467765724183541607949, hLo := 160238679, hHi := 160238680, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 21, eq8Lo := 768974 },
  { name := "u3_lam3", N := 3, lamNum := 3, lamDen := 1, sNum := 2, sDen := 1, chiLo := 233973868053498193113736, chiHi := 233973868053498193113737, negB2Lo := 59018645092554982062034, negB2Hi := 59018645092554982062035, dEpiLo := 523606156293463518415562, dEpiHi := 523606156293463518415563, hLo := 247998919, hHi := 247998920, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 20, eq8Lo := 1809943 },
  { name := "u3_lam4", N := 3, lamNum := 4, lamDen := 1, sNum := 3, sDen := 2, chiLo := 115619708118561608768725, chiHi := 115619708118561608768726, negB2Lo := 70208095875712281456575, negB2Hi := 70208095875712281456576, dEpiLo := 244650821015913987927229, dEpiHi := 244650821015913987927230, hLo := 321007705, hHi := 321007706, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 19, eq8Lo := 2582777 },
  { name := "u4_lam1o2", N := 4, lamNum := 1, lamDen := 2, sNum := 16, sDen := 1, chiLo := 3517630656340119292542351, chiHi := 3517630656340119292542352, negB2Lo := 7656095156826794956385, negB2Hi := 7656095156826794956386, dEpiLo := 15243916095782244426799007, dEpiHi := 15243916095782244426799008, hLo := 17256898, hHi := 17256899, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 38, eq8Lo := 0 },
  { name := "u4_lam1", N := 4, lamNum := 1, lamDen := 1, sNum := 8, sDen := 1, chiLo := 1502368332290641530775866, chiHi := 1502368332290641530775867, negB2Lo := 12150488416257908167165, negB2Hi := 12150488416257908167166, dEpiLo := 5577556731949967685801419, dEpiHi := 5577556731949967685801420, hLo := 50607430, hHi := 50607431, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 28, eq8Lo := 0 },
  { name := "u4_lam2", N := 4, lamNum := 2, lamDen := 1, sNum := 4, sDen := 1, chiLo := 474966169264500373796193, chiHi := 474966169264500373796194, negB2Lo := 34995181365619875035759, negB2Hi := 34995181365619875035760, dEpiLo := 1243408497521551932596927, dEpiHi := 1243408497521551932596928, hLo := 158956322, hHi := 158956323, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 23, eq8Lo := 924566 },
  { name := "u4_lam3", N := 4, lamNum := 3, lamDen := 1, sNum := 8, sDen := 3, chiLo := 166951825330930201602267, chiHi := 166951825330930201602268, negB2Lo := 61637792283624230414378, negB2Hi := 61637792283624230414379, dEpiLo := 368033352187806711178024, dEpiHi := 368033352187806711178025, hLo := 271778475, hHi := 271778476, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 22, eq8Lo := 2200295 },
  { name := "u4_lam4", N := 4, lamNum := 4, lamDen := 1, sNum := 2, sDen := 1, chiLo := 65503899349258622671267, chiHi := 65503899349258622671268, negB2Lo := 74152162125035985728791, negB2Hi := 74152162125035985728792, dEpiLo := 136135012545767671283688, dEpiHi := 136135012545767671283689, hLo := 368547952, hHi := 368547953, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 21, eq8Lo := 3204980 },
  { name := "u6_lam1", N := 6, lamNum := 1, lamDen := 1, sNum := 12, sDen := 1, chiLo := 1470767480561955946935857, chiHi := 1470767480561955946935858, negB2Lo := 6098045718032272249765, negB2Hi := 6098045718032272249766, dEpiLo := 6036797004175151430335700, dEpiHi := 6036797004175151430335701, hLo := 40475821, hHi := 40475822, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 35, eq8Lo := 0 },
  { name := "u6_lam2", N := 6, lamNum := 2, lamDen := 1, sNum := 6, sDen := 1, chiLo := 404427243764480429242190, chiHi := 404427243764480429242191, negB2Lo := 31683303208230391078912, negB2Hi := 31683303208230391078913, dEpiLo := 1076298341021662409350749, dEpiHi := 1076298341021662409350750, hLo := 161870903, hHi := 161870904, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 28, eq8Lo := 1125642 },
  { name := "u6_lam3", N := 6, lamNum := 3, lamDen := 1, sNum := 4, sDen := 1, chiLo := 92318536394671431301191, chiHi := 92318536394671431301192, negB2Lo := 68349511250316109992563, negB2Hi := 68349511250316109992564, dEpiLo := 196881297424728030454869, dEpiHi := 196881297424728030454870, hLo := 323143863, hHi := 323143864, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 25, eq8Lo := 2870051 },
  { name := "u6_lam4", N := 6, lamNum := 4, lamDen := 1, sNum := 3, sDen := 1, chiLo := 22437703069576086215970, chiHi := 22437703069576086215971, negB2Lo := 79490590956246608735936, negB2Hi := 79490590956246608735937, dEpiLo := 45582136091102994642809, dEpiHi := 45582136091102994642810, hLo := 467381195, hHi := 467381196, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 24, eq8Lo := 4342276 },
  { name := "u8_lam3", N := 8, lamNum := 3, lamDen := 1, sNum := 16, sDen := 3, chiLo := 53448657724396543926926, chiHi := 53448657724396543926927, negB2Lo := 73647623905062453045435, negB2Hi := 73647623905062453045436, dEpiLo := 111300975857071859060464, dEpiHi := 111300975857071859060465, hLo := 374659491, hHi := 374659492, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 29, eq8Lo := 3466551 },
  { name := "u8_lam4", N := 8, lamNum := 4, lamDen := 1, sNum := 4, sDen := 1, chiLo := 8008673787105640283084, chiHi := 8008673787105640283085, negB2Lo := 81823442464448769570722, negB2Hi := 81823442464448769570723, dEpiLo := 16114972428714906808598, dEpiHi := 16114972428714906808599, hLo := 566235207, hHi := 566235208, zLoPos := true, zHiPos := false, cntLo := 0, cntHi := 1, eq8Cut := 27, eq8Lo := 5407619 }
]

theorem all_21_certs_count : allCerts.length = 21 := rfl

theorem all_21_certs_valid : allCerts.all certValid = true := by decide

-- Derive lambda = 4 strip lower bounds and zero heights DIRECTLY from allCerts rows
-- (fixing the v1 decoupled literal-list defect):
def lam4Certs : List ThetaCert :=
  allCerts.filter (fun c => c.lamNum == 4 && c.lamDen == 1)

def lam4Strips : List Nat := lam4Certs.map (fun c => c.eq8Lo)
def lam4HeightsLo : List Nat := lam4Certs.map (fun c => c.hLo)

def isStrictlyIncreasing : List Nat -> Bool
  | []           => true
  | [_]          => true
  | x :: y :: zs => (x < y) && isStrictlyIncreasing (y :: zs)

theorem lam4_count : lam4Certs.length = 5 := rfl

theorem lam4_leeyang_strip_strictly_increasing :
    isStrictlyIncreasing lam4Strips = true := by decide

theorem lam4_zero_height_strictly_increasing :
    isStrictlyIncreasing lam4HeightsLo = true := by decide

theorem lam4_strips_all_positive :
    lam4Strips.all (fun x => 0 < x) = true := by decide

end YMThetaVacuumV2

#print axioms YMThetaVacuumV2.semiclassical_gap_all_n_ge_3
#print axioms YMThetaVacuumV2.kurtosis_endpoint_separation
#print axioms YMThetaVacuumV2.diga_kurtosis_identity
#print axioms YMThetaVacuumV2.rank2_crossover_endpoints
#print axioms YMThetaVacuumV2.u2_lam4_not_v1_singleton
#print axioms YMThetaVacuumV2.all_21_certs_count
#print axioms YMThetaVacuumV2.all_21_certs_valid
#print axioms YMThetaVacuumV2.lam4_count
#print axioms YMThetaVacuumV2.lam4_leeyang_strip_strictly_increasing
#print axioms YMThetaVacuumV2.lam4_zero_height_strictly_increasing
#print axioms YMThetaVacuumV2.lam4_strips_all_positive
