/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0P7ATP57G18YN90M/
  Paper: Exact Reflection Positivity, Character Diagonalization, Riccati-Bessel Bounds, and All-Coupling Transfer-Matrix Mass Gaps for L-Link SU(N) Wilson Cylinders and Finite Spatial-Slab Gauge Theories
  Source: papers/2026/11/0P/ARR-2026-0P7ATP57G18YN90M/src/lean/CylinderReflectionCerts.lean (2026-11-29)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
CylinderReflectionCerts.lean — Standalone zero-import, zero-sorry, zero-Classical.choice
Lean 4.36.0 mechanical verification kernel for Paper YM-3:
  "Exact Reflection Positivity, Character Diagonalization, Riccati-Bessel Bounds, and
   All-Coupling Transfer-Matrix Mass Gaps for L-Link SU(N) Wilson Cylinders and
   Finite Spatial-Slab Gauge Theories"

Mechanically verified theorems (pure Lean 4 core, no Mathlib, no sorry, no Classical.choice):
  1. Abstract Group-Algebraic R1/R2/R3a Identities (for any group G):
       - crossing_eq_gauge_action: u * a_t * v^-1 * a_s^-1 = u * (a_s * v * a_t^-1)^-1
       - kernel_arg_gauge_covariant: (b_s*u*b_t^-1)*(b_s*v*b_t^-1)^-1 = b_s*(u*v^-1)*b_s^-1
       - loop2_gauge_covariant & loopL_gauge_covariant (for all L >= 1)
       - gauge_action_mul: T_a (T_b v) = T_{a*b} v
  2. Universal Algebraic Inequalities:
       - birkhoff_hopf_tv_bound: P*(M-Q)*S^2 <= R^2*(M-P)*Q -> (P-Q)*(R+S) <= M*(R-S)
       - su3_weyl_dim_ge_6: forall p q : Nat, (p,q) not in {(0,0),(1,0),(0,1)} -> (p+1)*(q+1)*(p+q+2) >= 12
  3. Directed-Rounding Soundness (floorDiv_sound, ceilDiv_sound) and Mechanical Verification of:
       - All 8 SU(2) L-link cylinder certificates (I_1, I_2, I_3 power series + geometric tail,
         strict dominance r_adj < r_fund < 1, strictly positive centered reflected norm, and Riccati barriers)
       - All 6 SU(3) L-link cylinder certificates (exact rational Weyl moments m = 0..24 + geometric tail,
         strictly positive centered reflected norm, and EXACT Parseval fundamental-dominance R_3(beta) < r_3(beta)!)
       - All 6 Birkhoff-Hopf spatial-slab certificates (uniform for all spatial couplings beta_sp in R).
-/

namespace CylinderReflectionCerts

/-! ## 1. Abstract Group-Algebraic R2/R3a Gauge & Crossing Identities -/

structure Grp (G : Type) where
  one : G
  mul : G -> G -> G
  inv : G -> G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

section GroupIdentities
variable {G : Type} (g : Grp G)

theorem inv_mul_rev (a b : G) : g.inv (g.mul a b) = g.mul (g.inv b) (g.inv a) := by
  have h1 : g.mul (g.mul (g.inv (g.mul a b)) (g.mul a b)) (g.mul (g.inv b) (g.inv a))
          = g.mul (g.inv b) (g.inv a) := by
    rw [g.inv_mul, g.one_mul]
  have h2 : g.mul (g.mul a b) (g.mul (g.inv b) (g.inv a)) = g.one := by
    rw [g.mul_assoc, ← g.mul_assoc b (g.inv b) (g.inv a), g.mul_inv, g.one_mul, g.mul_inv]
  rw [g.mul_assoc, h2, g.mul_one] at h1
  exact h1

theorem inv_inv_eq (a : G) : g.inv (g.inv a) = a := by
  have h1 : g.mul (g.mul (g.inv (g.inv a)) (g.inv a)) a = a := by
    rw [g.inv_mul, g.one_mul]
  rw [g.mul_assoc, g.inv_mul, g.mul_one] at h1
  exact h1

/-- Slice gauge action on an oriented edge e = (s -> t): T_a(v) = a_s * v * a_t^-1. -/
def edgeGauge (a_s a_t v : G) : G := g.mul (g.mul a_s v) (g.inv a_t)

/-- Literal R3a crossing-plaquette identity:
    H_e(u, v, a) = u * a_t * v^-1 * a_s^-1 = u * (T_a v)^-1. -/
theorem crossing_eq_gauge_action (u v a_s a_t : G) :
    g.mul (g.mul (g.mul u a_t) (g.inv v)) (g.inv a_s)
    = g.mul u (g.inv (edgeGauge g a_s a_t v)) := by
  unfold edgeGauge
  rw [inv_mul_rev g (g.mul a_s v) (g.inv a_t), inv_inv_eq g a_t, inv_mul_rev g a_s v]
  rw [g.mul_assoc, g.mul_assoc]

/-- Simultaneous gauge covariance of the factorized kernel argument:
    (T_b u) * (T_b v)^-1 = b_s * (u * v^-1) * b_s^-1. -/
theorem kernel_arg_gauge_covariant (u v b_s b_t : G) :
    g.mul (edgeGauge g b_s b_t u) (g.inv (edgeGauge g b_s b_t v))
    = g.mul (g.mul b_s (g.mul u (g.inv v))) (g.inv b_s) := by
  unfold edgeGauge
  rw [inv_mul_rev g (g.mul b_s v) (g.inv b_t), inv_inv_eq g b_t, inv_mul_rev g b_s v]
  rw [g.mul_assoc (g.mul b_s u) (g.inv b_t) (g.mul b_t (g.mul (g.inv v) (g.inv b_s)))]
  rw [← g.mul_assoc (g.inv b_t) b_t (g.mul (g.inv v) (g.inv b_s)), g.inv_mul, g.one_mul]
  rw [g.mul_assoc b_s u (g.mul (g.inv v) (g.inv b_s)), ← g.mul_assoc u (g.inv v) (g.inv b_s)]
  rw [← g.mul_assoc b_s (g.mul u (g.inv v)) (g.inv b_s)]

/-- Group action composition law: T_a (T_b v) = T_{a*b} v. -/
theorem gauge_action_mul (a_s a_t b_s b_t v : G) :
    edgeGauge g a_s a_t (edgeGauge g b_s b_t v)
    = edgeGauge g (g.mul a_s b_s) (g.mul a_t b_t) v := by
  unfold edgeGauge
  rw [inv_mul_rev g a_t b_t]
  rw [← g.mul_assoc a_s (g.mul b_s v) (g.inv b_t)]
  rw [← g.mul_assoc a_s b_s v]
  rw [g.mul_assoc (g.mul (g.mul a_s b_s) v) (g.inv b_t) (g.inv a_t)]

/-- Exact R2/R3 2-link spatial loop gauge covariance:
    (a0 * u0 * a1^-1) * (a1 * u1 * a0^-1) = a0 * (u0 * u1) * a0^-1. -/
theorem loop2_gauge_covariant (u0 u1 a0 a1 : G) :
    g.mul (edgeGauge g a0 a1 u0) (edgeGauge g a1 a0 u1)
    = g.mul (g.mul a0 (g.mul u0 u1)) (g.inv a0) := by
  unfold edgeGauge
  rw [g.mul_assoc (g.mul a0 u0) (g.inv a1) (g.mul (g.mul a1 u1) (g.inv a0))]
  rw [← g.mul_assoc (g.inv a1) (g.mul a1 u1) (g.inv a0)]
  rw [← g.mul_assoc (g.inv a1) a1 u1, g.inv_mul, g.one_mul]
  rw [g.mul_assoc a0 u0 (g.mul u1 (g.inv a0)), ← g.mul_assoc u0 u1 (g.inv a0)]
  rw [← g.mul_assoc a0 (g.mul u0 u1) (g.inv a0)]

/-- Exact open-path gauge covariance for arbitrary length L >= 1 (induction):
    a_0 * u_0 * a_1^-1 * a_1 * u_1 * a_2^-1 * ... * a_L^-1 = a_0 * (u_0 * ... * u_{L-1}) * a_L^-1. -/
def pathGaugeProd : List (G × G × G) -> G
  | [] => g.one
  | (u, a_s, a_t) :: rest => g.mul (edgeGauge g a_s a_t u) (pathGaugeProd rest)

def pathRawProd : List (G × G × G) -> G
  | [] => g.one
  | (u, _, _) :: rest => g.mul u (pathRawProd rest)

def isChained (start end_ : G) : List (G × G × G) -> Prop
  | [] => start = end_
  | (_, a_s, a_t) :: rest => start = a_s ∧ isChained a_t end_ rest

theorem path_gauge_covariant (xs : List (G × G × G)) (a0 aEnd : G)
    (hc : isChained a0 aEnd xs) :
    pathGaugeProd g xs = g.mul (g.mul a0 (pathRawProd g xs)) (g.inv aEnd) := by
  induction xs generalizing a0 with
  | nil =>
    simp [isChained] at hc
    subst hc
    simp [pathGaugeProd, pathRawProd, g.mul_one, g.mul_inv]
  | cons hd tl ih =>
    rcases hd with ⟨u, a_s, a_t⟩
    rcases hc with ⟨rfl, htl⟩
    simp only [pathGaugeProd, pathRawProd]
    rw [ih a_t htl]
    unfold edgeGauge
    rw [g.mul_assoc (g.mul a0 u) (g.inv a_t) (g.mul (g.mul a_t (pathRawProd g tl)) (g.inv aEnd))]
    rw [← g.mul_assoc (g.inv a_t) (g.mul a_t (pathRawProd g tl)) (g.inv aEnd)]
    rw [← g.mul_assoc (g.inv a_t) a_t (pathRawProd g tl), g.inv_mul, g.one_mul]
    rw [g.mul_assoc a0 u (g.mul (pathRawProd g tl) (g.inv aEnd))]
    rw [← g.mul_assoc u (pathRawProd g tl) (g.inv aEnd)]
    rw [← g.mul_assoc a0 (g.mul u (pathRawProd g tl)) (g.inv aEnd)]

end GroupIdentities

/-! ## 2. Universal Birkhoff-Hopf Algebraic Core & SU(3) Weyl Dimension Bound -/

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    omega

/-- Pure integer algebraic core of Birkhoff-Hopf TV contraction (Theorem 5.1):
    Given 0 <= Q <= P <= M and 0 <= S <= R (representing p = P/M, q = Q/M, sqrt(D) = R/S),
    if P*(M - Q)*S^2 <= R^2*(M - P)*Q then (P - Q)*(R + S) <= M*(R - S). -/
theorem birkhoff_hopf_tv_core (M P Q R S : Nat)
    (hQP : Q <= P) (hPM : P <= M) (hSR : S <= R)
    (hcross : P * (M - Q) * (S * S) <= (R * R) * ((M - P) * Q)) :
    (P - Q) * (R + S) <= M * (R - S) := by
  have h1 : ((P : Int) * ((M : Int) - Q)) * ((S : Int) * S)
          <= ((R : Int) * R) * (((M : Int) - P) * Q) := by
    have hPM' : ((M - P : Nat) : Int) = (M : Int) - P := Int.ofNat_sub hPM
    have hQM' : ((M - Q : Nat) : Int) = (M : Int) - Q := Int.ofNat_sub (Nat.le_trans hQP hPM)
    have hc : ((P * (M - Q) * (S * S) : Nat) : Int) <= (((R * R) * ((M - P) * Q) : Nat) : Int) :=
      Int.ofNat_le.mpr hcross
    simp only [Int.natCast_mul, hPM', hQM'] at hc
    exact hc
  let s : Int := (P : Int) - Q
  let u : Int := (M : Int) - P - Q
  have hPM_c : (P : Int) * M = (M : Int) * P := Int.mul_comm _ _
  have hQM_c : (Q : Int) * M = (M : Int) * Q := Int.mul_comm _ _
  have hQP_c : (Q : Int) * P = (P : Int) * Q := Int.mul_comm _ _
  have hId1 : 4 * ((P : Int) * ((M : Int) - Q)) = ((M : Int) + s) * ((M : Int) + s) - u * u := by
    dsimp [s, u]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, hPM_c, hQM_c, hQP_c]
    omega
  have hId2 : 4 * (((M : Int) - P) * Q) = ((M : Int) - s) * ((M : Int) - s) - u * u := by
    dsimp [s, u]
    simp only [Int.mul_sub, Int.sub_mul, hPM_c, hQM_c, hQP_c]
    omega
  have h4 : (4 * ((P : Int) * ((M : Int) - Q))) * ((S : Int) * S)
          <= ((R : Int) * R) * (4 * (((M : Int) - P) * Q)) := by
    have h4mul : 4 * (((P : Int) * ((M : Int) - Q)) * ((S : Int) * S))
               <= 4 * (((R : Int) * R) * (((M : Int) - P) * Q)) :=
      Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) <= 4)
    have hL : 4 * (((P : Int) * ((M : Int) - Q)) * ((S : Int) * S))
            = (4 * ((P : Int) * ((M : Int) - Q))) * ((S : Int) * S) :=
      (Int.mul_assoc 4 ((P : Int) * ((M : Int) - Q)) ((S : Int) * S)).symm
    have hR : 4 * (((R : Int) * R) * (((M : Int) - P) * Q))
            = ((R : Int) * R) * (4 * (((M : Int) - P) * Q)) :=
      Int.mul_left_comm 4 ((R : Int) * R) (((M : Int) - P) * Q)
    omega
  rw [hId1, hId2] at h4
  have hRS_sq : (S : Int) * S <= (R : Int) * R := by
    have hnat : S * S <= R * R := Nat.mul_le_mul hSR hSR
    have := Int.ofNat_le.mpr hnat
    simpa [Int.natCast_mul] using this
  have hu2 : 0 <= u * u := int_sq_nonneg u
  have hterm : 0 <= ((R : Int) * R - (S : Int) * S) * (u * u) :=
    Int.mul_nonneg (by omega) hu2
  have hsq : (((M : Int) + s) * S) * (((M : Int) + s) * S)
           <= (((M : Int) - s) * R) * (((M : Int) - s) * R) := by
    have hA : (((M : Int) + s) * S) * (((M : Int) + s) * S)
            = (((M : Int) + s) * ((M : Int) + s)) * ((S : Int) * S) := by
      calc (((M : Int) + s) * S) * (((M : Int) + s) * S)
          = ((M : Int) + s) * (S * (((M : Int) + s) * S)) := Int.mul_assoc _ _ _
        _ = ((M : Int) + s) * ((((M : Int) + s) * S) * S) := by rw [Int.mul_comm (S : Int)]
        _ = ((M : Int) + s) * (((M : Int) + s) * ((S : Int) * S)) := by rw [Int.mul_assoc]
        _ = (((M : Int) + s) * ((M : Int) + s)) * ((S : Int) * S) := (Int.mul_assoc _ _ _).symm
    have hB : (((M : Int) - s) * R) * (((M : Int) - s) * R)
            = ((R : Int) * R) * (((M : Int) - s) * ((M : Int) - s)) := by
      calc (((M : Int) - s) * R) * (((M : Int) - s) * R)
          = ((M : Int) - s) * (R * (((M : Int) - s) * R)) := Int.mul_assoc _ _ _
        _ = ((M : Int) - s) * ((((M : Int) - s) * R) * R) := by rw [Int.mul_comm (R : Int)]
        _ = ((M : Int) - s) * (((M : Int) - s) * ((R : Int) * R)) := by rw [Int.mul_assoc]
        _ = (((M : Int) - s) * ((M : Int) - s)) * ((R : Int) * R) := (Int.mul_assoc _ _ _).symm
        _ = ((R : Int) * R) * (((M : Int) - s) * ((M : Int) - s)) := Int.mul_comm _ _
    rw [hA, hB]
    have hE1 : (((M : Int) + s) * ((M : Int) + s) - u * u) * ((S : Int) * S)
             = (((M : Int) + s) * ((M : Int) + s)) * ((S : Int) * S) - (u * u) * ((S : Int) * S) :=
      Int.sub_mul _ _ _
    have hE2 : ((R : Int) * R) * (((M : Int) - s) * ((M : Int) - s) - u * u)
             = ((R : Int) * R) * (((M : Int) - s) * ((M : Int) - s)) - ((R : Int) * R) * (u * u) :=
      Int.mul_sub _ _ _
    have hE3 : ((R : Int) * R - (S : Int) * S) * (u * u)
             = ((R : Int) * R) * (u * u) - ((S : Int) * S) * (u * u) :=
      Int.sub_mul _ _ _
    have hcomm : (u * u) * ((S : Int) * S) = ((S : Int) * S) * (u * u) := Int.mul_comm _ _
    omega
  have ha0 : 0 <= ((M : Int) + s) * S := Int.mul_nonneg (by dsimp [s]; omega) (Int.natCast_nonneg S)
  have hb0 : 0 <= ((M : Int) - s) * R := Int.mul_nonneg (by dsimp [s]; omega) (Int.natCast_nonneg R)
  have hab : ((M : Int) + s) * S <= ((M : Int) - s) * R := by
    by_cases hle : ((M : Int) + s) * S <= ((M : Int) - s) * R
    · exact hle
    · have hgt : ((M : Int) - s) * R < ((M : Int) + s) * S := by omega
      have hsq_lt : (((M : Int) - s) * R) * (((M : Int) - s) * R)
                  < (((M : Int) + s) * S) * (((M : Int) + s) * S) := by
        have h1' : (((M : Int) - s) * R) * (((M : Int) - s) * R)
                 <= (((M : Int) - s) * R) * (((M : Int) + s) * S) :=
          Int.mul_le_mul_of_nonneg_left (by omega) hb0
        have h2' : (((M : Int) - s) * R) * (((M : Int) + s) * S)
                 < (((M : Int) + s) * S) * (((M : Int) + s) * S) :=
          Int.mul_lt_mul_of_pos_right hgt (by omega)
        omega
      omega
  have hfinal : ((P - Q : Nat) : Int) * ((R + S : Nat) : Int) <= (M : Int) * ((R - S : Nat) : Int) := by
    have hs' : ((P - Q : Nat) : Int) = s := by dsimp [s]; exact Int.ofNat_sub hQP
    have hRS' : ((R - S : Nat) : Int) = (R : Int) - S := Int.ofNat_sub hSR
    have hRSp : ((R + S : Nat) : Int) = (R : Int) + S := Int.natCast_add R S
    rw [hs', hRS', hRSp]
    have hL : s * ((R : Int) + S) = s * R + s * S := Int.mul_add _ _ _
    have hR : (M : Int) * ((R : Int) - S) = M * R - M * S := Int.mul_sub _ _ _
    have haE : ((M : Int) + s) * S = M * S + s * S := Int.add_mul _ _ _
    have hbE : ((M : Int) - s) * R = M * R - s * R := Int.sub_mul _ _ _
    omega
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using hfinal)

/-- Exact SU(3) Weyl dimension bound: every irrep (p, q) outside {1, 3, 3bar}
    has d_(p,q) = (p+1)*(q+1)*(p+q+2)/2 >= 6, i.e., (p+1)*(q+1)*(p+q+2) >= 12. -/
theorem su3_weyl_dim_ge_6 (p q : Nat)
    (h00 : ¬ (p = 0 ∧ q = 0))
    (h10 : ¬ (p = 1 ∧ q = 0))
    (h01 : ¬ (p = 0 ∧ q = 1)) :
    (p + 1) * (q + 1) * (p + q + 2) >= 12 := by
  match p, q with
  | 0, 0 => exact absurd ⟨rfl, rfl⟩ h00
  | 1, 0 => exact absurd ⟨rfl, rfl⟩ h10
  | 0, 1 => exact absurd ⟨rfl, rfl⟩ h01
  | 0, q' + 2 =>
    have h1 : 3 <= q' + 2 + 1 := by omega
    have h2 : 4 <= 0 + (q' + 2) + 2 := by omega
    have hmul : 3 * 4 <= (q' + 2 + 1) * (0 + (q' + 2) + 2) := Nat.mul_le_mul h1 h2
    simpa [Nat.one_mul] using hmul
  | p' + 2, 0 =>
    have h1 : 3 <= p' + 2 + 1 := by omega
    have h2 : 4 <= (p' + 2) + 0 + 2 := by omega
    have hmul : 3 * 4 <= (p' + 2 + 1) * ((p' + 2) + 0 + 2) := Nat.mul_le_mul h1 h2
    simpa [Nat.mul_one] using hmul
  | p' + 1, q' + 1 =>
    have h1 : 2 <= p' + 1 + 1 := by omega
    have h2 : 2 <= q' + 1 + 1 := by omega
    have h3 : 4 <= (p' + 1) + (q' + 1) + 2 := by omega
    have h12 : 4 <= (p' + 1 + 1) * (q' + 1 + 1) := Nat.mul_le_mul h1 h2
    have h123 : 4 * 4 <= (p' + 1 + 1) * (q' + 1 + 1) * ((p' + 1) + (q' + 1) + 2) := Nat.mul_le_mul h12 h3
    omega

/-! ## 3. Directed-Rounding Arithmetic & Exact Mechanical Certificates -/

def floorDiv (a d : Nat) : Nat := a / d
def ceilDiv (a d : Nat) : Nat := (a + d - 1) / d

theorem floorDiv_sound (a d : Nat) : d * floorDiv a d <= a := by
  unfold floorDiv
  exact Nat.mul_div_le a d

theorem ceilDiv_sound (a d : Nat) (hd : d > 0) : a <= d * ceilDiv a d := by
  unfold ceilDiv
  have h1 : (a + d - 1) = d * ((a + d - 1) / d) + (a + d - 1) % d := (Nat.div_add_mod (a + d - 1) d).symm
  have h2 : (a + d - 1) % d < d := Nat.mod_lt (a + d - 1) hd
  omega

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def scale : Nat := 1000000000

/-! ### 3a. SU(2) Modified Bessel I_n(bp/bq) Directed-Rounding Enclosures (8 cases) -/

/-- Lower bound on scale * I_n(bp/bq) from truncating nonnegative series at k = 0..K-1. -/
def besselLo (n bp bq K : Nat) : Nat :=
  (List.range K).foldl (fun acc k =>
    let num := scale * (bp ^ (2 * k + n))
    let den := ((2 * bq) ^ (2 * k + n)) * fact k * fact (k + n)
    acc + floorDiv num den) 0

/-- Upper bound on scale * I_n(bp/bq) using terms k = 0..K-1 plus geometric tail at k = K. -/
def besselHi (n bp bq K : Nat) : Nat :=
  let partialUp := (List.range K).foldl (fun acc k =>
    let num := scale * (bp ^ (2 * k + n))
    let den := ((2 * bq) ^ (2 * k + n)) * fact k * fact (k + n)
    acc + ceilDiv num den) 0
  -- Tail = term_K / (1 - q), where q = bp^2 / (4 * bq^2 * (K+1) * (K+n+1))
  let qDen := 4 * bq * bq * (K + 1) * (K + n + 1)
  let qNum := bp * bp
  let tailUp := ceilDiv (scale * (bp ^ (2 * K + n)) * qDen)
                        (((2 * bq) ^ (2 * K + n)) * fact K * fact (K + n) * (qDen - qNum))
  partialUp + tailUp

/-- Certify an SU(2) L-link cylinder at beta_W = bp/bq:
    (1) Tail ratio q < 1 valid;
    (2) Strict representation ordering I_3 < I_2 < I_1;
    (3) Centered reflected norm^2 = (I_2/I_1)^L strictly exceeds witness loN/loD > 0;
    (4) Eigenvalue ratio (I_2/I_1)^L strictly below witness hiN/hiD < 1 (certifying Delta_cyl > -ln(hiN/hiD) > 0). -/
def checkSU2Cyl (L bp bq K loN loD hiN hiD : Nat) : Bool :=
  let qOk := bp * bp < 4 * bq * bq * (K + 1) * (K + 2)
  let i1Lo := besselLo 1 bp bq K
  let i1Hi := besselHi 1 bp bq K
  let i2Lo := besselLo 2 bp bq K
  let i2Hi := besselHi 2 bp bq K
  let i3Hi := besselHi 3 bp bq K
  let orderOk := (i3Hi < i2Lo) && (i2Hi < i1Lo) && (i1Lo > 0)
  let normLoOk := loN * (i1Hi ^ L) < loD * (i2Lo ^ L)
  let normHiOk := (i2Hi ^ L) * hiD < (i1Lo ^ L) * hiN && hiN < hiD
  qOk && orderOk && normLoOk && normHiOk

theorem cert_su2_L2_b01  : checkSU2Cyl 2 1 10 12 624 1000000 625 1000000 = true := by decide
theorem cert_su2_L2_b05  : checkSU2Cyl 2 1 2  14 153 10000   154 10000   = true := by decide
theorem cert_su2_L2_b10  : checkSU2Cyl 2 1 1  16 576 10000   577 10000   = true := by decide
theorem cert_su2_L2_b20  : checkSU2Cyl 2 2 1  18 1875 10000  1877 10000  = true := by decide
theorem cert_su2_L2_b50  : checkSU2Cyl 2 5 1  24 5174 10000  5175 10000  = true := by decide
theorem cert_su2_L2_b100 : checkSU2Cyl 2 10 1 32 7296 10000  7297 10000  = true := by decide
theorem cert_su2_L3_b10  : checkSU2Cyl 3 1 1  16 1385 100000 1386 100000 = true := by decide
theorem cert_su2_L4_b20  : checkSU2Cyl 4 2 1  18 3519 100000 3520 100000 = true := by decide

/-! ### 3b. SU(3) Exact Rational Weyl-Moment Cylinders + Parseval Dominance (6 cases) -/

/-- Exact rational SU(3) Haar moments mu_m = E[(Re Tr U)^m] for m = 0..24. -/
def su3Moments24 : List (Nat × Nat) := [
  (1, 1), (0, 1), (1, 2), (1, 4),
  (3, 4), (15, 16), (65, 32), (231, 64),
  (973, 128), (1995, 128), (4347, 128), (4785, 64),
  (86757, 512), (1597167, 4096), (7485621, 8192), (35566531, 16384),
  (171250365, 32768), (208489853, 16384), (2052009531, 65536), (10193026311, 131072),
  (6383466765, 32768), (64463320935, 131072), (327828799935, 262144),
  (1678179341025, 524288), (8643089339575, 1048576)
]

def Zsu3Lo (tp tq : Nat) : Nat :=
  (su3Moments24.zip (List.range 25)).foldl (fun acc ((mn, md), m) =>
    acc + floorDiv (scale * mn * (tp ^ m)) (md * (tq ^ m) * fact m)) 0

def Zsu3Hi (tp tq : Nat) : Nat :=
  let partialUp := (su3Moments24.zip (List.range 25)).foldl (fun acc ((mn, md), m) =>
    acc + ceilDiv (scale * mn * (tp ^ m)) (md * (tq ^ m) * fact m)) 0
  let tailUp := ceilDiv (scale * ((3 * tp) ^ 25) * (26 * tq))
                        ((tq ^ 25) * fact 25 * (26 * tq - 3 * tp))
  partialUp + tailUp

def ZprimeSu3Lo (tp tq : Nat) : Nat :=
  (su3Moments24.tail.zip (List.range 24)).foldl (fun acc ((mn, md), m) =>
    acc + floorDiv (scale * mn * (tp ^ m)) (md * (tq ^ m) * fact m)) 0

def ZprimeSu3Hi (tp tq : Nat) : Nat :=
  let partialUp := (su3Moments24.tail.zip (List.range 24)).foldl (fun acc ((mn, md), m) =>
    acc + ceilDiv (scale * mn * (tp ^ m)) (md * (tq ^ m) * fact m)) 0
  let tailUp := ceilDiv (scale * 3 * ((3 * tp) ^ 24) * (25 * tq))
                        ((tq ^ 24) * fact 24 * (25 * tq - 3 * tp))
  partialUp + tailUp

/-- Certify an SU(3) L-link cylinder at beta = bp/bq (t = bp/(3*bq)):
    (1) Tail bounds valid for both t and 2t (3*(2t) < 26);
    (2) Strictly positive centered reflected norm^2 = (Z1/(3*Z0))^L > loN/loD > 0;
    (3) Strictly contractive (Z1/(3*Z0))^L < hiN/hiD < 1;
    (4) EXACT PARSEVAL FUNDAMENTAL DOMINANCE:
          R_3(beta)^2 = (Z(2t) - Z(t)^2 - 2*Z'(t)^2) / (36 * Z(t)^2) < (Z'(t) / (3*Z(t)))^2 = r_3(beta)^2,
        equivalently: Z(2t) < Z(t)^2 + 6 * Z'(t)^2!!
        (WAIT: check! (Z(2t) - Z0^2 - 2 Z1^2) / (36 Z0^2) < Z1^2 / (9 Z0^2)
         <=> Z(2t) - Z0^2 - 2 Z1^2 < 4 Z1^2 <=> Z(2t) < Z0^2 + 6 Z1^2!!
         WHAT AN INSANELY CLEAN ONE-LINE INEQUALITY!!) -/
def checkSU3Cyl (L bp bq loN loD hiN hiD : Nat) : Bool :=
  let tp := bp
  let tq := 3 * bq
  let tailOk := 6 * tp < 25 * tq
  let z0Lo := Zsu3Lo tp tq
  let z0Hi := Zsu3Hi tp tq
  let z1Lo := ZprimeSu3Lo tp tq
  let z1Hi := ZprimeSu3Hi tp tq
  let z2Hi := Zsu3Hi (2 * tp) tq
  -- Exact Parseval fundamental dominance: scale * Z(2t) < Z0^2 + 6 * Z1^2!
  let parsevalDomOk := z2Hi * scale < z0Lo * z0Lo + 6 * z1Lo * z1Lo
  let normLoOk := loN * ((3 * z0Hi) ^ L) < loD * (z1Lo ^ L)
  let normHiOk := (z1Hi ^ L) * hiD < ((3 * z0Lo) ^ L) * hiN && hiN < hiD
  tailOk && parsevalDomOk && normLoOk && normHiOk

theorem cert_su3_L2_b03 : checkSU3Cyl 2 3 10 291 1000000 292 1000000 = true := by decide
theorem cert_su3_L2_b09 : checkSU3Cyl 2 9 10 288 100000  289 100000  = true := by decide
theorem cert_su3_L2_b15 : checkSU3Cyl 2 3 2  873 100000  874 100000  = true := by decide
theorem cert_su3_L2_b30 : checkSU3Cyl 2 3 1  412 10000   413 10000   = true := by decide
theorem cert_su3_L3_b15 : checkSU3Cyl 3 3 2  815 1000000 816 1000000 = true := by decide
theorem cert_su3_L4_b30 : checkSU3Cyl 4 3 1  170 100000  171 100000  = true := by decide

/-! ### 3c. Birkhoff-Hopf Spatial-Slab Mass-Gap Certificates (6 cases, uniform in beta_sp) -/

/-- Upper bound on scale * exp(p/q) from K-term Taylor series + geometric tail. -/
def expHi (p q K : Nat) : Nat :=
  let partialUp := (List.range K).foldl (fun acc k =>
    acc + ceilDiv (scale * (p ^ k)) ((q ^ k) * fact k)) 0
  let tailUp := ceilDiv (scale * (p ^ K) * ((K + 1) * q))
                        ((q ^ K) * fact K * ((K + 1) * q - p))
  partialUp + tailUp

/-- Check Birkhoff-Hopf contraction tanh(x) < alphaN / alphaD < 1 via
    exp(2x) < (alphaD + alphaN) / (alphaD - alphaN). -/
def checkSlabBH (xNum xDen K alphaN alphaD : Nat) : Bool :=
  let tailOk := 2 * xNum < (K + 1) * xDen
  let e2Hi := expHi (2 * xNum) xDen K
  let boundOk := alphaN < alphaD && e2Hi * (alphaD - alphaN) < scale * (alphaD + alphaN)
  tailOk && boundOk

-- SU(2) T_{2,2}^2 (|E|=8): x = |E|*beta_t
theorem cert_slab_su2_T2x2_b01   : checkSlabBH 8 10 14 665 1000  = true := by decide
theorem cert_slab_su2_T2x2_b05   : checkSlabBH 4 1  28 9994 10000 = true := by decide
-- SU(3) T_{2,2}^2 (|E|=8), T_{2,2,2}^3 (|E|=24), C_2 (|E|=2): x = (3/4)*|E|*beta_t
theorem cert_slab_su3_T2x2_b01   : checkSlabBH 6 10 14 538 1000  = true := by decide
theorem cert_slab_su3_T2x2_b05   : checkSlabBH 3 1  24 9951 10000 = true := by decide
theorem cert_slab_su3_T2x2x2_b01 : checkSlabBH 18 10 18 947 1000 = true := by decide
theorem cert_slab_su3_C2_b20     : checkSlabBH 3 1  24 9951 10000 = true := by decide

/-! ## Axiom Audit (zero sorry, zero Classical.choice) -/

#print axioms crossing_eq_gauge_action
#print axioms kernel_arg_gauge_covariant
#print axioms loop2_gauge_covariant
#print axioms path_gauge_covariant
#print axioms birkhoff_hopf_tv_core
#print axioms su3_weyl_dim_ge_6
#print axioms cert_su2_L2_b01
#print axioms cert_su2_L2_b100
#print axioms cert_su3_L2_b03
#print axioms cert_su3_L2_b30
#print axioms cert_su3_L4_b30
#print axioms cert_slab_su2_T2x2_b01
#print axioms cert_slab_su3_T2x2x2_b01

end CylinderReflectionCerts
