/-
  SpatialStringTensionCerts.lean (v2)
  Standalone zero-import, zero-axiom Lean 4.36.0 finite-arithmetic and
  structural verification kernel for ARR-2026-16A2T750539E8SKH v2.

  HONEST SCOPE (narrowed explicitly in v2):
  This file verifies ONLY the finite combinatorial predicates, exact rational
  constants, integer-floor certificate tables, and elementary natural-number
  lemmas listed below. It does NOT formalize the analytic theorems in the
  manuscript (column-center reduction, Riccati ODE, Ginibre/GKS-II inequalities,
  NBW Fourier contour shift, Kotecky-Preiss convergence, reflection positivity,
  or Qiu/Aizenman duality).

  Compiles cleanly under `lean -DwarningAsError=true` with 0 imports, 0 sorry,
  and 0 axioms (not even propext, Quot.sound, or Classical.choice).
-/

namespace SpatialStringTensionCerts

/-- Exact BFS child-slot count D(d_s) = 3 * (2 * d_s - 3) for d_s = d - 1 >= 3. -/
def bfsSlots (ds : Nat) : Nat := 3 * (2 * ds - 3)

/-- Exact non-backtracking branching number b(d) = 2 * d - 5 in Z^{d-2} for d >= 4. -/
def nbwBranching (d : Nat) : Nat := 2 * d - 5

/-- Exact closed-surface minimum plaquette count in Z^{d_s} (d_s >= 3): 6 (the 3-cube). -/
def minClosedSurface : Nat := 6

/-- Theorem 1: For all spatial dimensions d_s >= 3, D(d_s) >= 9. -/
theorem bfs_slots_ge_9 (ds : Nat) (hds : 3 ≤ ds) : 9 ≤ bfsSlots ds := by
  have h6 : 6 ≤ 2 * ds := Nat.mul_le_mul_left 2 hds
  have h3 : 3 ≤ 2 * ds - 3 := Nat.sub_le_sub_right h6 3
  exact Nat.mul_le_mul_left 3 h3

/-- Theorem 2: For all d >= 4, the NBW branching number satisfies b(d) >= 3. -/
theorem nbw_branching_ge_3 (d : Nat) (hd : 4 ≤ d) : 3 ≤ nbwBranching d := by
  have h8 : 8 ≤ 2 * d := Nat.mul_le_mul_left 2 hd
  exact Nat.sub_le_sub_right h8 5

/-- Theorem 3: Exact Fuss-Catalan rational constants for 3+1D (d_s = 3, D = 9)
    and 4+1D (d_s = 4, D = 15): B_3 < 231/10, 2*A_3 < 143/100,
    B_4 < 3941/100, and 2*A_4 < 122/100. -/
theorem fuss_catalan_3d_4d_bounds :
    (9 ^ 9) * 10 < 231 * (8 ^ 8) ∧
    (8 * (9 ^ 3)) * 100 < 143 * (8 ^ 4) ∧
    (15 ^ 15) * 100 < 3941 * (14 ^ 14) ∧
    (12 * (15 ^ 5)) * 100 < 122 * (14 ^ 6) := by
  decide

/-- Theorem 4: Exact Qiu (2611.31872, Thm 7.14) rational endpoint identity:
    3775/2386 - 4075/10^14 = 7549999999805541/4772000000000000, verified in Z
    by cross-multiplication with zero floats, plus threshold ordering
    1/3 < 1/Q (showing 4D Qiu/Aizenman exceeds the NBW threshold). -/
theorem qiu_rational_identity_and_order :
    (3775 * (10 ^ 14) - 4075 * 2386) * 4772000000000000 =
      7549999999805541 * (2386 * (10 ^ 14)) ∧
    7549999999805541 < 3 * 4772000000000000 := by
  decide

/-- Theorem 5: Elementary arithmetic backbone of the Z_N homological weight floor. -/
theorem zn_weight_floor_additive (kN R S extra : Nat) :
    kN * (R * S) ≤ kN * (R * S) + extra :=
  Nat.le_add_right (kN * (R * S)) extra

private theorem one_le_pow_pure (M r : Nat) (hM : 1 ≤ M) : 1 ≤ M ^ r := by
  induction r with
  | zero => exact Nat.le_refl 1
  | succ r ih => exact Nat.mul_le_mul ih hM

private theorem one_mul_pure (n : Nat) : n = 1 * n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

/-- Theorem 6: M >= 1 implies M <= M^(r + 1) for all r. -/
theorem multiplier_ge_one_pow (M r : Nat) (hM : 1 ≤ M) :
    M ≤ M ^ (r + 1) := by
  have h1 : 1 * M ≤ M ^ r * M := Nat.mul_le_mul (one_le_pow_pure M r hM) (Nat.le_refl M)
  exact Eq.subst (motive := fun x => x ≤ M ^ r * M) (one_mul_pure M).symm h1

/-- A single 120-digit outward-certified spatial string tension integer-floor record (scaled by 10^6). -/
structure SpatialCert where
  d : Nat
  N : Nat
  k : Nat
  Nt : Nat
  sigmaLoE6 : Nat
  sigmaLoE4 : Nat
  sigmaLoE3 : Nat
  deriving Repr

def certValid (c : SpatialCert) : Bool :=
  (3 <= c.d) && (2 <= c.N) && (1 <= c.k) && (2 * c.k <= c.N) && (1 <= c.Nt) &&
  (0 < c.sigmaLoE3) && (c.sigmaLoE6 / 100 == c.sigmaLoE4) && (c.sigmaLoE4 / 10 == c.sigmaLoE3)

/-- All 24 re-verified v1 baseline integer-floor certificates (e6/e4/e3). -/
def v1Certs : List SpatialCert := [
  { d := 3, N := 2, k := 1, Nt := 1, sigmaLoE6 :=  771936, sigmaLoE4 :=  7719, sigmaLoE3 :=  771 },
  { d := 3, N := 2, k := 1, Nt := 2, sigmaLoE6 :=  272341, sigmaLoE4 :=  2723, sigmaLoE3 :=  272 },
  { d := 3, N := 2, k := 1, Nt := 2, sigmaLoE6 :=   36635, sigmaLoE4 :=   366, sigmaLoE3 :=   36 },
  { d := 3, N := 2, k := 1, Nt := 4, sigmaLoE6 :=    4957, sigmaLoE4 :=    49, sigmaLoE3 :=    4 },
  { d := 3, N := 3, k := 1, Nt := 2, sigmaLoE6 := 1294527, sigmaLoE4 := 12945, sigmaLoE3 := 1294 },
  { d := 3, N := 3, k := 1, Nt := 2, sigmaLoE6 :=   51262, sigmaLoE4 :=   512, sigmaLoE3 :=   51 },
  { d := 3, N := 4, k := 1, Nt := 2, sigmaLoE6 := 1406209, sigmaLoE4 := 14062, sigmaLoE3 := 1406 },
  { d := 3, N := 4, k := 2, Nt := 2, sigmaLoE6 := 2813038, sigmaLoE4 := 28130, sigmaLoE3 := 2813 },
  { d := 3, N := 6, k := 1, Nt := 4, sigmaLoE6 := 1416722, sigmaLoE4 := 14167, sigmaLoE3 := 1416 },
  { d := 3, N := 6, k := 2, Nt := 4, sigmaLoE6 := 3501353, sigmaLoE4 := 35013, sigmaLoE3 := 3501 },
  { d := 3, N := 6, k := 3, Nt := 4, sigmaLoE6 := 5303443, sigmaLoE4 := 53034, sigmaLoE3 := 5303 },
  { d := 3, N := 6, k := 1, Nt := 4, sigmaLoE6 :=  352155, sigmaLoE4 :=  3521, sigmaLoE3 :=  352 },
  { d := 4, N := 2, k := 1, Nt := 1, sigmaLoE6 := 1465714, sigmaLoE4 := 14657, sigmaLoE3 := 1465 },
  { d := 4, N := 2, k := 1, Nt := 2, sigmaLoE6 :=  772667, sigmaLoE4 :=  7726, sigmaLoE3 :=  772 },
  { d := 4, N := 2, k := 1, Nt := 4, sigmaLoE6 :=   79920, sigmaLoE4 :=   799, sigmaLoE3 :=   79 },
  { d := 4, N := 3, k := 1, Nt := 1, sigmaLoE6 := 1413196, sigmaLoE4 := 14131, sigmaLoE3 := 1413 },
  { d := 4, N := 3, k := 1, Nt := 2, sigmaLoE6 :=  717596, sigmaLoE4 :=  7175, sigmaLoE3 :=  717 },
  { d := 4, N := 4, k := 1, Nt := 2, sigmaLoE6 := 1010224, sigmaLoE4 := 10102, sigmaLoE3 := 1010 },
  { d := 4, N := 4, k := 2, Nt := 2, sigmaLoE6 := 2020449, sigmaLoE4 := 20204, sigmaLoE3 := 2020 },
  { d := 4, N := 6, k := 1, Nt := 4, sigmaLoE6 := 1192540, sigmaLoE4 := 11925, sigmaLoE3 := 1192 },
  { d := 4, N := 6, k := 3, Nt := 4, sigmaLoE6 := 3577622, sigmaLoE4 := 35776, sigmaLoE3 := 3577 },
  { d := 5, N := 2, k := 1, Nt := 1, sigmaLoE6 :=  931253, sigmaLoE4 :=  9312, sigmaLoE3 :=  931 },
  { d := 5, N := 2, k := 1, Nt := 2, sigmaLoE6 :=  238205, sigmaLoE4 :=  2382, sigmaLoE3 :=  238 },
  { d := 5, N := 3, k := 1, Nt := 2, sigmaLoE6 :=  878735, sigmaLoE4 :=  8787, sigmaLoE3 :=  878 }
]

/-- All 10 new unconditional v2 upgraded integer-floor certificates (exact clock + NBW arcosh). -/
def v2UpgradeCerts : List SpatialCert := [
  { d := 3, N := 3, k := 1, Nt := 2, sigmaLoE6 := 1304478, sigmaLoE4 := 13044, sigmaLoE3 := 1304 },
  { d := 3, N := 3, k := 1, Nt := 2, sigmaLoE6 :=  145992, sigmaLoE4 :=  1459, sigmaLoE3 :=  145 },
  { d := 3, N := 4, k := 1, Nt := 2, sigmaLoE6 := 1406829, sigmaLoE4 := 14068, sigmaLoE3 := 1406 },
  { d := 3, N := 4, k := 2, Nt := 2, sigmaLoE6 := 2813658, sigmaLoE4 := 28136, sigmaLoE3 := 2813 },
  { d := 4, N := 2, k := 1, Nt := 1, sigmaLoE6 := 4585203, sigmaLoE4 := 45852, sigmaLoE3 := 4585 },
  { d := 4, N := 2, k := 1, Nt := 2, sigmaLoE6 := 3872155, sigmaLoE4 := 38721, sigmaLoE3 := 3872 },
  { d := 4, N := 2, k := 1, Nt := 4, sigmaLoE6 := 3139397, sigmaLoE4 := 31393, sigmaLoE3 := 3139 },
  { d := 4, N := 6, k := 3, Nt := 4, sigmaLoE6 := 5288325, sigmaLoE4 := 52883, sigmaLoE3 := 5288 },
  { d := 5, N := 2, k := 1, Nt := 1, sigmaLoE6 := 4564795, sigmaLoE4 := 45647, sigmaLoE3 := 4564 },
  { d := 5, N := 2, k := 1, Nt := 2, sigmaLoE6 := 3830486, sigmaLoE4 := 38304, sigmaLoE3 := 3830 }
]

/-- Theorem 7: All 24 v1 baseline and 10 v2 upgraded integer-floor records pass
    structural validity, positivity, and exact floor truncation consistency (72+30=102 floors). -/
theorem all_34_spatial_certs_valid :
    v1Certs.length = 24 ∧ v1Certs.all certValid = true ∧
    v2UpgradeCerts.length = 10 ∧ v2UpgradeCerts.all certValid = true := by
  decide

/-- Theorem 8: Strict v2 dominance checks and certified N-ality monotonicity. -/
theorem v2_upgrades_and_nality_certified :
    (145992 > 2 * 51262) ∧
    (3139397 > 39 * 79920) ∧
    (5288325 > 3577622) ∧
    (1416722 < 3501353) ∧ (3501353 < 5303443) ∧
    (2 * 1010224 ≤ 2020449) ∧ (3 * 1192540 ≤ 3577622) := by
  decide

end SpatialStringTensionCerts

#print axioms SpatialStringTensionCerts.bfs_slots_ge_9
#print axioms SpatialStringTensionCerts.nbw_branching_ge_3
#print axioms SpatialStringTensionCerts.fuss_catalan_3d_4d_bounds
#print axioms SpatialStringTensionCerts.qiu_rational_identity_and_order
#print axioms SpatialStringTensionCerts.zn_weight_floor_additive
#print axioms SpatialStringTensionCerts.multiplier_ge_one_pow
#print axioms SpatialStringTensionCerts.all_34_spatial_certs_valid
#print axioms SpatialStringTensionCerts.v2_upgrades_and_nality_certified
