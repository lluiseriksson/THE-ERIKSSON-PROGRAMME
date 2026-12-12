/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2JA945AMT78HD800/
  Paper: An Exponent-Sharp Nonlinear Spectral Obstruction for Periodic SU(2) Connection Laplacians on (Z/L)^2: Exact Deficit Identity, Constant C_D = 32, and Checkerboard Lower Bound 1/8
  Source: papers/2026/12/2J/ARR-2026-2JA945AMT78HD800/src/lean/SU2TorusSpectralObstruction.lean (2026-12-12)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# SU2TorusSpectralObstruction

Standalone pure-`Init` Lean 4.36.0 formalization (0 Mathlib, 0 `sorryAx`,
0 `Classical.choice`, 0 `Lean.ofReduceBool`) for:

*An Exponent-Sharp Nonlinear Spectral Obstruction for Periodic `SU(2)` Connection
Laplacians on `(Z/L)^2`: Exact Deficit Identity, Constant `C_D = 32`, and
Checkerboard Lower Bound `1/8`*.

Scope: this file formally certifies (1) the exact `Z^2` rooted closed-walk counts
at lengths 4 and 6 via kernel `decide`, (2) the integer-quaternion rectangle,
adjoint-invariance, and bond-deficit polynomial identities (which transfer to `R`
as universal ring identities), (3) the polynomial inequalities underlying 2D
`l1`-ball vertex and internal-bond counting, (4) the Step 3 off-diagonal axis
identity, and (5) all exact integer/rational constant reductions for `C_D = 32`.
-/

namespace SU2TorusSpectralObstruction

/-! ## Section 1: Exact Z^2 Rooted Closed-Walk Enumeration (d_4 = 8S, d_6 = 144S + 12R) -/

/-- The four unit lattice steps on `Z^2`: East, West, North, South. -/
inductive Dir : Type where
  | E | W | N | S
  deriving DecidableEq, Repr

def Dir.inv : Dir → Dir
  | .E => .W
  | .W => .E
  | .N => .S
  | .S => .N

def Dir.dx : Dir → Int
  | .E => 1 | .W => -1 | .N => 0 | .S => 0

def Dir.dy : Dir → Int
  | .E => 0 | .W => 0 | .N => 1 | .S => -1

/-- Linear backtracking reduction of a lattice word. -/
def linReduceAux : List Dir → List Dir → List Dir
  | [], st => st.reverse
  | d :: ds, [] => linReduceAux ds [d]
  | d :: ds, top :: rest =>
    if d.inv = top then linReduceAux ds rest
    else linReduceAux ds (d :: top :: rest)

/-- Cyclic reduction pass (stripping matching opposite endpoints). -/
def cycStep : Nat → List Dir → List Dir
  | 0, w => w
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | k + 1, a :: rest =>
    match rest.reverse with
    | [] => [a]
    | z :: midRev =>
      if a.inv = z then cycStep k midRev.reverse
      else a :: rest

def cycReduce (w : List Dir) : List Dir :=
  let r := linReduceAux w []
  cycStep r.length r

/-- Four-tuple `(total, red0, red4, red6)` tallying rooted closed walks on `Z^2`
    by cyclically reduced loop length (pure structural recursion, zero list blowup). -/
structure WalkCounts where
  total : Nat
  red0  : Nat
  red4  : Nat
  red6  : Nat
  deriving DecidableEq, Repr

def WalkCounts.add (a b : WalkCounts) : WalkCounts :=
  { total := a.total + b.total
    red0  := a.red0 + b.red0
    red4  := a.red4 + b.red4
    red6  := a.red6 + b.red6 }

def tallyWalks : Nat → Int → Int → List Dir → WalkCounts
  | 0, x, y, acc =>
    if x = 0 ∧ y = 0 then
      let len := (cycReduce acc.reverse).length
      { total := 1
        red0  := if len = 0 then 1 else 0
        red4  := if len = 4 then 1 else 0
        red6  := if len = 6 then 1 else 0 }
    else { total := 0, red0 := 0, red4 := 0, red6 := 0 }
  | rem + 1, x, y, acc =>
    if x.natAbs + y.natAbs > rem + 1 then
      { total := 0, red0 := 0, red4 := 0, red6 := 0 }
    else
      let cE := tallyWalks rem (x + 1) y (.E :: acc)
      let cW := tallyWalks rem (x - 1) y (.W :: acc)
      let cN := tallyWalks rem x (y + 1) (.N :: acc)
      let cS := tallyWalks rem x (y - 1) (.S :: acc)
      (cE.add cW).add (cN.add cS)

/-- Exact total count of length-4 closed walks on `Z^2`: `36 = 28 (trivial) + 8 (plaquette)`. -/
theorem walks_len4_exact :
    tallyWalks 4 0 0 [] = { total := 36, red0 := 28, red4 := 8, red6 := 0 } := by
  decide

/-- Exact total count of length-6 closed walks on `Z^2`:
    `400 = 232 (trivial) + 144 (plaquette) + 24 (two-square rectangles = 12 per shape)`. -/
theorem walks_len6_exact :
    tallyWalks 6 0 0 [] = { total := 400, red0 := 232, red4 := 144, red6 := 24 } := by
  decide

/-- Exact spectral-moment coefficients: `d_4 = 8*S`, `d_6 = 144*S + 12*R`, so `d_6 - 18*d_4 = 12*R`. -/
theorem spectral_moment_elimination (S R : Int) :
    (144 * S + 12 * R) - 18 * (8 * S) = 12 * R := by
  omega

/-! ## Section 2: Exact Unit-Quaternion Algebra & Bond-Deficit Identity (Step 1) -/

/-- Exact integer-coordinate quaternion representing `SU(2)` elements scaled by a common denominator `S`. -/
structure QInt where
  w : Int
  x : Int
  y : Int
  z : Int

def qmul (a b : QInt) : QInt :=
  { w := a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z
    x := a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y
    y := a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x
    z := a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w }

def qconj (a : QInt) : QInt :=
  { w := a.w, x := -a.x, y := -a.y, z := -a.z }

def qnormSq (a : QInt) : Int :=
  a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z

def qdotVec (a b : QInt) : Int :=
  a.x * b.x + a.y * b.y + a.z * b.z

def qdistVecSq (a b : QInt) : Int :=
  (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y) + (a.z - b.z) * (a.z - b.z)

/-- Exact scalar part of the two-square rectangle `P_i * (U_e P_j U_e^{-1})` equals `c_i c_j - v_i · (O_e v_j)`. -/
theorem rect_scalar_part_exact (pi pjTilde : QInt) :
    (qmul pi pjTilde).w = pi.w * pjTilde.w - qdotVec pi pjTilde := by
  simp only [qmul, qdotVec]
  omega

/-- Exact bond-deficit polynomial identity (Step 1, scaled by denominator `S`):
    for any two quaternions `pi = (c_i, v_i)` and `pj = (c_j, O_e v_j)` with
    `c_i^2 + |v_i|^2 = S2` and `c_j^2 + |O_e v_j|^2 = S2`, and any mean `m`:
    `(c_i + c_j - 2*m)^2 + |v_i - O_e v_j|^2
     = 2*(S2 + (c_i*c_j - v_i · O_e v_j)) + 4*m^2 - 4*m*(c_i + c_j)`.
    Summing over all `2*N` edges `e` on `(Z/L)^2` (with `sum_i c_i = N*m`) yields
    `E = sum_e delta_e^2 = 2*D >= 0` and `R <= 4*N*(1 - m^2)`. -/
theorem bond_deficit_exact_identity (pi pj : QInt) (m S2 : Int)
    (hi : qnormSq pi = S2) (hj : qnormSq pj = S2) :
    (pi.w + pj.w - 2 * m) * (pi.w + pj.w - 2 * m) + qdistVecSq pi pj
    = 2 * (S2 + (qmul pi pj).w) + 4 * m * m - 4 * m * (pi.w + pj.w) := by
  simp only [qnormSq, qdistVecSq, qmul] at hi hj ⊢
  have hc : (pi.w + pj.w - 2 * m) * (pi.w + pj.w - 2 * m)
          = pi.w * pi.w + 2 * (pi.w * pj.w) + pj.w * pj.w
            - 4 * m * (pi.w + pj.w) + 4 * m * m := by
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    have e1 : pj.w * pi.w = pi.w * pj.w := by ac_rfl
    have e2 : pi.w * (2 * m) = 2 * (m * pi.w) := by ac_rfl
    have e3 : pj.w * (2 * m) = 2 * (m * pj.w) := by ac_rfl
    have e4 : 2 * m * pi.w = 2 * (m * pi.w) := by ac_rfl
    have e5 : 2 * m * pj.w = 2 * (m * pj.w) := by ac_rfl
    have e6 : 2 * m * (2 * m) = 4 * (m * m) := by
      have : 2 * m * (2 * m) = (2 * 2) * (m * m) := by ac_rfl
      rw [this]; omega
    have e7 : 4 * m * pi.w = 4 * (m * pi.w) := by ac_rfl
    have e8 : 4 * m * pj.w = 4 * (m * pj.w) := by ac_rfl
    have e9 : 4 * m * m = 4 * (m * m) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    omega
  have hx : (pi.x - pj.x) * (pi.x - pj.x) = pi.x * pi.x - 2 * (pi.x * pj.x) + pj.x * pj.x := by
    simp only [Int.sub_mul, Int.mul_sub]
    have : pj.x * pi.x = pi.x * pj.x := by ac_rfl
    rw [this]; omega
  have hy : (pi.y - pj.y) * (pi.y - pj.y) = pi.y * pi.y - 2 * (pi.y * pj.y) + pj.y * pj.y := by
    simp only [Int.sub_mul, Int.mul_sub]
    have : pj.y * pi.y = pi.y * pj.y := by ac_rfl
    rw [this]; omega
  have hz : (pi.z - pj.z) * (pi.z - pj.z) = pi.z * pi.z - 2 * (pi.z * pj.z) + pj.z * pj.z := by
    simp only [Int.sub_mul, Int.mul_sub]
    have : pj.z * pi.z = pi.z * pj.z := by ac_rfl
    rw [this]; omega
  rw [hc, hx, hy, hz]
  omega

/-- Exact scalar invariance of quaternion adjoint conjugation `u * p * u^{-1}`:
    `(qmul (qmul u p) (qconj u)).w = qnormSq u * p.w`. -/
theorem qadj_preserves_scalar (u p : QInt) :
    (qmul (qmul u p) (qconj u)).w = qnormSq u * p.w := by
  simp only [qmul, qconj, qnormSq, Int.add_mul, Int.sub_mul, Int.mul_neg]
  have t1 : u.w * p.w * u.w = u.w * u.w * p.w := by ac_rfl
  have t2 : u.x * p.x * u.w = u.w * u.x * p.x := by ac_rfl
  have t3 : u.y * p.y * u.w = u.w * u.y * p.y := by ac_rfl
  have t4 : u.z * p.z * u.w = u.w * u.z * p.z := by ac_rfl
  have t5 : u.w * p.x * u.x = u.w * u.x * p.x := by ac_rfl
  have t6 : u.x * p.w * u.x = u.x * u.x * p.w := by ac_rfl
  have t7 : u.y * p.z * u.x = u.x * u.y * p.z := by ac_rfl
  have t8 : u.z * p.y * u.x = u.x * u.z * p.y := by ac_rfl
  have t9 : u.w * p.y * u.y = u.w * u.y * p.y := by ac_rfl
  have t10 : u.x * p.z * u.y = u.x * u.y * p.z := by ac_rfl
  have t11 : u.y * p.w * u.y = u.y * u.y * p.w := by ac_rfl
  have t12 : u.z * p.x * u.y = u.y * u.z * p.x := by ac_rfl
  have t13 : u.w * p.z * u.z = u.w * u.z * p.z := by ac_rfl
  have t14 : u.x * p.y * u.z = u.x * u.z * p.y := by ac_rfl
  have t15 : u.y * p.x * u.z = u.y * u.z * p.x := by ac_rfl
  have t16 : u.z * p.w * u.z = u.z * u.z * p.w := by ac_rfl
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16]
  omega

/-- Exact Step 1 algebraic identity for `2*m*(c_i - c_j)`:
    `2*m*(c_i - c_j) = (c_i^2 - c_j^2) - (c_i + c_j - 2*m)*(c_i - c_j)`. -/
theorem step1_diff_identity (ci cj m : Int) :
    2 * m * (ci - cj) = (ci * ci - cj * cj) - (ci + cj - 2 * m) * (ci - cj) := by
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub]
  have hc : cj * ci = ci * cj := by ac_rfl
  rw [hc]
  omega

/-- Exact Step 1 half-sum identity: `2*(c_i - m) = (c_i + c_j - 2*m) + (c_i - c_j)`. -/
theorem step1_centered_half_sum (ci cj m : Int) :
    2 * (ci - m) = (ci + cj - 2 * m) + (ci - cj) := by
  omega

/-! ## Section 3: Exact 2D l1-Ball Polynomial Bounds & Non-Abelian Projection Identity (Steps 2 & 3) -/

/-- Exact 2D `l1`-ball vertex-count polynomial lower bound: for every radius `r >= 1`,
    `1 + 2*r*(r + 1) >= (5/4)*(r + 1)^2` (cleared by 4). -/
theorem ball_2d_vertex_count_bound (r : Nat) (hr : r ≥ 1) :
    5 * (r + 1) * (r + 1) ≤ 4 * (1 + 2 * r * (r + 1)) := by
  have h1 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h2 : r * (r + 1) = r * r + r := by
    rw [Nat.mul_add]; omega
  have hsq : r ≤ r * r := by
    have := Nat.mul_le_mul_left r hr
    omega
  have e1 : 5 * (r + 1) * (r + 1) = 5 * ((r + 1) * (r + 1)) := by rw [Nat.mul_assoc]
  have e2 : 2 * r * (r + 1) = 2 * (r * (r + 1)) := by rw [Nat.mul_assoc]
  rw [e1, h1, e2, h2]
  omega

/-- Exact 2D `l1`-ball internal-bond polynomial lower bound: for every radius `r >= 1`,
    `4*r^2 >= (r + 1)^2`. -/
theorem ball_2d_internal_bond_bound (r : Nat) (hr : r ≥ 1) :
    (r + 1) * (r + 1) ≤ 4 * (r * r) := by
  have h1 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hsq : r ≤ r * r := by
    have := Nat.mul_le_mul_left r hr
    omega
  have hsq1 : 1 ≤ r * r := Nat.mul_le_mul hr hr
  rw [h1]
  omega

/-- Exact Step 3 non-Abelian off-diagonal decomposition identity:
    with `|alpha|^2 + |beta|^2 = 1`, `b_i^2 + b_j^2 - 2*b_i*b_j*(1 - 2*beta2)
    = (b_i - b_j)^2 + 4*b_i*b_j*beta2`. -/
theorem step3_offdiag_axis_identity (bi bj beta2 : Int) :
    bi * bi + bj * bj - 2 * bi * bj * (1 - 2 * beta2)
    = (bi - bj) * (bi - bj) + 4 * bi * bj * beta2 := by
  simp only [Int.mul_sub, Int.sub_mul]
  have h0 : 2 * bi * bj * 1 = 2 * (bi * bj) := by
    have : 2 * bi * bj * 1 = 2 * bi * bj := Int.mul_one _
    rw [this]; ac_rfl
  have h1 : bj * bi = bi * bj := by ac_rfl
  have h2 : 2 * bi * bj * (2 * beta2) = 4 * (bi * bj * beta2) := by
    have : 2 * bi * bj * (2 * beta2) = (2 * 2) * (bi * bj * beta2) := by ac_rfl
    rw [this]; omega
  have h3 : 4 * bi * bj * beta2 = 4 * (bi * bj * beta2) := by ac_rfl
  rw [h0, h1, h2, h3]
  omega

/-! ## Section 4: Unified `(1/2, 4/5)` Constant Reductions for `C_D = 32 = 2^5` -/

/-- Exact Pythagorean `(3, 4, 5)` triple underlying `gamma_2 = rho_2 = 4/5` (`sqrt(1 - (4/5)^2) = 3/5`),
    unified split `mu_0 = 8/25`, drift window `4/5 - 1/2 = 3/10`, and Step 3 coefficient `11/4`. -/
theorem unified_params_and_step3_coeff :
    (3 * 3 + 4 * 4 = 5 * 5)
    ∧ (4 * 2 - 5 * 1 = 3)
    ∧ (3 * 5 - 8 = 7)
    ∧ (4 + 6 + 1 = 11) := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Shared Subcase A2 / Subcase B2 torus drift inequality (`L >= 7`):
    `2 * (2/7) / 8 = 1/14 < 9/100 = (3/10)^2` (`100 < 9 * 14`). -/
theorem torus_drift_bound_exact :
    100 < 9 * 14 := by
  omega

/-- Exact Case A Subcase A1 drift inequality for `C_E = 16` (`E < mu*s^3 / 8`):
    `(mu*sqrt(s))^4 <= 4/27 < (72/100)^4 = (18/25)^4` (`4*25^4 < 27*18^4`),
    giving `sqrt(mu*sqrt(s)/8) < 3/10`. -/
theorem caseA_ball_drift_exact :
    4 * 25 ^ 4 < 27 * 18 ^ 4 := by
  omega

/-- Exact Case A opposite-sign and same-sign internal-bond contradictions (`mu_0 = 8/25`, `gamma_2 = 4/5`):
    - Opposite-sign gap: `2*(8/25) - (1 - 3/5) = 6/25`, `(6/25)^2 = 36/625`,
      and `((3*sqrt(3)/16)/8)^2 = 27/16384 < (36/625)^2` (`27*625^2 < 36^2*16384`).
    - Same-sign internal bonds: `(1 - (4/5)^2)^2 = 81/625 > 1/8` (`81*8 = 648 > 625`). -/
theorem caseA_bond_contradictions_exact :
    (2 * 8 - 10 = 6)
    ∧ (27 * 625 * 625 < 36 * 36 * 16384)
    ∧ (81 * 8 > 625) := by
  refine ⟨by omega, by omega, by omega⟩

/-- Exact Case A total Step 3 + Step 4 constant (`mu_0 = 8/25`, `gamma = 1/2`):
    `c_{3A} = 11/(16*(1/2)^2) = 11/4`, `c_{4A} = (58/25)^2 / (16*(1/8)*(8/25)) = 841/100`,
    total `11/4 + 841/100 = 279/25 = 11.16 < 16`. -/
theorem caseA_step34_total_lt_16 :
    (58 * 58 = 4 * 841)
    ∧ (11 * 25 + 841 = 4 * 279)
    ∧ (279 < 16 * 25) := by
  refine ⟨by omega, by omega, by omega⟩

/-- Exact Case B Subcase B1 drift and site-variance contradictions (`mu_0 = 8/25`, `rho = 1/2`, `rho_2 = 4/5`):
    - Subcase B1 (`ball`): `(sqrt(8/25)/8)^2 = 1/200 < (9/100)^2 = 81/10000` (`50 < 81`).
    - Subcase B1 (`site`): `(5/4)*(7/25)^2 > (1/64)*(58/25)^2` (`80*49 = 3920 > 3364 = 58^2`). -/
theorem caseB_ball_and_site_exact :
    (50 < 81)
    ∧ (80 * 49 > 58 * 58) := by
  refine ⟨by omega, by omega⟩

/-- Exact Case B Subcase B2 (`L <= 2*r_B`, `L >= 7 => mu <= 4/49`) parity contradictions:
    - `c_lo_smallL = 3/5 - 4/49 = 127/245 > 1/2` (`2*127 = 254 > 245`).
    - Any same-sign bond has `delta_e^2 > (254/245)^2 > 1 > 1/98 = (4/49)/8 > E`.
    - Even-`L` alternating checkerboard (`N = L^2 == 0 mod 4`):
      `arcsin(4/49)/(4/49) <= 1/sqrt(1 - 16/2401) < 101/100` (`2385*10201 > 2401*10000`),
      and `(1/4) > (102/49)^2 * (101/100) / 128` (`128*49^2*100 > 4*102^2*101`). -/
theorem caseB_smallL_parity_exact :
    (3 * 49 - 4 * 5 = 127)
    ∧ (2 * 127 > 245)
    ∧ (2385 * 10201 > 2401 * 10000)
    ∧ (128 * 49 * 49 * 100 > 4 * 102 * 102 * 101) := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Exact Case B Step 3 + Step 4 derivative constants and total `< 16` (`mu_0 = 8/25`, `rho = 1/2`):
    - `M_3 = (1 + 2*(3/4))/(1/2)^5 = (5/2)*32 = 80`.
    - `c_{3B} = 11*(8/25)/(8*(1/4)) = 44/25 = 1.76`.
    - `c_{4B} = (80*(1 + sqrt(3)/2) + (4*sqrt(3))*(8/25))/16 = 5 + 129*sqrt(3)/50`.
    - Using `sqrt(3) < 174/100` (`3*100^2 = 30000 < 30276 = 174^2`),
      `c_{3B} + c_{4B} < 44/25 + 5 + 129*174/5000 = 56246/5000 < 12 < 16`. -/
theorem caseB_step34_total_lt_16 :
    (5 * 16 = 80)
    ∧ (3 * 100 * 100 < 174 * 174)
    ∧ (44 * 200 + 5 * 5000 + 129 * 174 = 56246)
    ∧ (56246 < 12 * 5000)
    ∧ (56246 < 16 * 5000) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Exact universal constant `C_E = 16 => C_D = 32 = 2^5`, squared polynomial constant `32^2 = 1024 = 2^10`,
    and exact ratio `32 / (1/8) = 256 = 2^8` relative to the checkerboard lower bound `1/8`. -/
theorem universal_constant_32_gap_256 :
    (2 * 16 = 32)
    ∧ (32 * 32 = 1024)
    ∧ (2 ^ 5 = 32)
    ∧ (2 ^ 10 = 1024)
    ∧ (32 * 8 = 256)
    ∧ (2 ^ 8 = 256) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end SU2TorusSpectralObstruction
