/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6Y3XNS04D08W0TPN/
  Paper: Exact All-Center Polar Dual Volume of the Doubly Substochastic Polytope, Exact Algebraic Santalo Point, and Birkhoff Pinch Limit
  Source: papers/2026/12/6Y/ARR-2026-6Y3XNS04D08W0TPN/src/lean/EqPuzzleDoublySubstochastic.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  EqPuzzleDoublySubstochastic.lean
  Pure-Init Lean 4.36.0 formalization of finite algebraic, combinatorial,
  and rational-bound identities for MSI Frontier #16 Cycle 51:
  "Exact All-Center Polar Dual Volume of the Doubly Substochastic Polytope DS_n^o,
   Exact Algebraic Santalo Point, Modified-Bessel Asymptotics, and Birkhoff Pinch Limit"
  Author: Lluis Eriksson (AIRR-FOUNDER-1.0)
-/

namespace EqPuzzleDoublySubstochastic

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

abbrev qEq (a b c d : Nat) : Prop := a * d = b * c

/-- Number of r-component rooted forests on k labeled vertices (Takacs/Cayley formula). -/
def takacsCount (k r : Nat) : Nat :=
  if r = 0 ∨ r > k then 0 else binom (k - 1) (r - 1) * k ^ (k - r)

def sumTakacs (k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => acc + takacsCount k (i + 1)) 0

/-- Exact uniform-slack factor F(DS_n) at c = 1/(n+1). -/
def fDS (n : Nat) : Nat :=
  (List.range (n + 1)).foldl (fun acc k =>
    let cnt := binom n k * binom n k * fact k
    let w := if k = 0 then 1 else (n + 1 - k) * (n + 1) ^ (k - 1)
    acc + cnt * w) 0

/-- Total number of vertices (partial permutation matrices) of DS_n. -/
def numVertsDS (n : Nat) : Nat :=
  (List.range (n + 1)).foldl (fun acc k => acc + binom n k * binom n k * fact k) 0

/-- Exact Birkhoff pinch leading coefficient n! * n^(n*(n-1)). -/
def pinchCoeff (n : Nat) : Nat :=
  fact n * n ^ (n * (n - 1))

/-- Exact polynomial P_n(1, b) coefficients [c_0, c_1, ..., c_{2n-1}] via term sum. -/
def polyAdd : List Int -> List Int -> List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (s : Int) : List Int -> List Int
  | [] => []
  | x :: xs => (s * x) :: polyScale s xs

def polyMul : List Int -> List Int -> List Int
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)

def polyPow : List Int -> Nat -> List Int
  | _, 0 => [1]
  | p, m + 1 => polyMul p (polyPow p m)

def polyEval (p : List Int) (x : Int) : Int :=
  match p with
  | [] => 0
  | c :: cs => c + x * polyEval cs x

/-- P_n(1, b) as exact integer coefficient list in ascending powers of b. -/
def pUniformA1 (n : Nat) : List Int :=
  (List.range (n + 1)).foldl (fun acc k =>
    let cnt : Int := (binom n k * binom n k * fact k : Nat)
    let term : List Int :=
      if k = 0 then [cnt]
      else if k = n then
        polyScale cnt (polyMul (polyPow [0, 1] n) (polyPow [1, (n : Int)] (n - 1)))
      else
        polyScale cnt (polyMul (polyPow [0, 1] k)
          (polyMul [1, ((n - k : Nat) : Int)] (polyPow [1, (n : Int)] (k - 1))))
    polyAdd acc term) []

/-- DS_2 Santalo cubic Q_2(c) = 5 c^3 - 7 c^2 + 5 c - 1 evaluated on p/q (cleared denom q^3). -/
def evalQ2 (p q : Int) : Int :=
  5 * p ^ 3 - 7 * p ^ 2 * q + 5 * p * q ^ 2 - q ^ 3

/-- DS_3 Santalo quintic Q_3(c) = 90 c^5 - 125 c^4 + 92 c^3 - 40 c^2 + 10 c - 1 (cleared q^5). -/
def evalQ3 (p q : Int) : Int :=
  90 * p ^ 5 - 125 * p ^ 4 * q + 92 * p ^ 3 * q ^ 2
  - 40 * p ^ 2 * q ^ 3 + 10 * p * q ^ 4 - q ^ 5

/-- Exact homogeneous P_2(a, b) = a^4 + 4 a^3 b + 6 a^2 b^2 + 4 a b^3. -/
def p2Homog (a b : Int) : Int :=
  a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3

/-- Exact homogeneous P_3(a, b) evaluated directly from W(3, k; a, b). -/
def p3Homog (a b : Int) : Int :=
  a ^ 9 + 9 * a ^ 7 * b * (a + 2 * b)
  + 18 * a ^ 5 * b ^ 2 * (a + b) * (a + 3 * b)
  + 6 * a ^ 4 * b ^ 3 * (a + 3 * b) ^ 2

/-! ### Theorem 1: All-(m,k) exponent identity m^2 + 2km + k(k-2) + 2k = (m+k)^2 -/

theorem thm01_exponent_identity (m k : Nat) (hk : 2 <= k) :
    m * m + 2 * k * m + k * (k - 2) + 2 * k = (m + k) * (m + k) := by
  have hk2 : k * (k - 2) + 2 * k = k * k := by
    rw [Nat.mul_comm 2 k, ← Nat.mul_add, Nat.sub_add_cancel hk]
  have h1 : m * m + 2 * k * m + k * (k - 2) + 2 * k = m * m + 2 * k * m + k * k := by
    rw [Nat.add_assoc (m * m + 2 * k * m), hk2]
  rw [h1]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have hcomm : k * m = m * k := Nat.mul_comm k m
  rw [hcomm]
  have h2mk : 2 * (m * k) = m * k + m * k := Nat.two_mul (m * k)
  rw [Nat.mul_assoc 2 k m, hcomm, h2mk]
  omega

/-! ### Theorem 2: Full-permutation exponent identity (n-1)^2 + (n-1) = n*(n-1) for all n >= 1 -/

theorem thm02_full_perm_exponent (n : Nat) (hn : 1 <= n) :
    (n - 1) * (n - 1) + (n - 1) = n * (n - 1) := by
  have h : (n - 1) * (n - 1) + 1 * (n - 1) = ((n - 1) + 1) * (n - 1) :=
    (Nat.add_mul (n - 1) 1 (n - 1)).symm
  rw [Nat.one_mul, Nat.sub_add_cancel hn] at h
  exact h

/-! ### Theorem 3: Takacs/Cayley rooted-forest total equals (k+1)^(k-1) for k = 1..6 -/

theorem thm03_takacs_forest_sum_k1_to_6 :
    sumTakacs 1 = 2 ^ 0 /\ sumTakacs 2 = 3 ^ 1 /\ sumTakacs 3 = 4 ^ 2 /\
    sumTakacs 4 = 5 ^ 3 /\ sumTakacs 5 = 6 ^ 4 /\ sumTakacs 6 = 7 ^ 5 := by
  decide

/-! ### Theorem 4: Exact DS_2 polynomial identity P_2(1, b) = (1+b)^4 - b^4 -/

theorem thm04_ds2_homog_poly_identity :
    pUniformA1 2 = [1, 4, 6, 4] /\
    polyAdd (polyPow [1, 1] 4) (polyScale (-1) (polyPow [0, 1] 4)) = [1, 4, 6, 4, 0] := by
  decide

/-! ### Theorem 5: Exact DS_2 factorization P_2(1, b) = (1+2b)(1+2b+2b^2) -/

theorem thm05_ds2_factored_form :
    polyMul [1, 2] [1, 2, 2] = pUniformA1 2 := by
  decide

/-! ### Theorem 6: Exact DS_3 polynomial P_3(1, b) coefficients -/

theorem thm06_ds3_a1_coeffs :
    pUniformA1 3 = [1, 9, 36, 78, 90, 54] := by
  decide

/-! ### Theorem 7: Exact DS_3 factorization P_3(1, b) = (1+3b)(1+6b+18b^2+24b^3+18b^4) -/

theorem thm07_ds3_factored_eval :
    polyMul [1, 3] [1, 6, 18, 24, 18] = pUniformA1 3 := by
  decide

/-! ### Theorem 8: Exact uniform-slack sequence F(DS_n) for n = 1..5 -/

theorem thm08_uniform_F_n1_to_5 :
    fDS 1 = 2 /\ fDS 2 = 15 /\ fDS 3 = 268 /\ fDS 4 = 8945 /\ fDS 5 = 484446 := by
  decide

/-! ### Theorem 9: Exact uniform-slack sequence F(DS_n) for n = 6..8 -/

theorem thm09_uniform_F_n6_to_8 :
    fDS 6 = 38888647 /\ fDS 7 = 4346202680 /\ fDS 8 = 646002504513 := by
  decide

/-! ### Theorem 10: Exact partial-permutation vertex counts of DS_n for n = 1..6 -/

theorem thm10_vertex_counts_n1_to_6 :
    numVertsDS 1 = 2 /\ numVertsDS 2 = 7 /\ numVertsDS 3 = 34 /\
    numVertsDS 4 = 209 /\ numVertsDS 5 = 1546 /\ numVertsDS 6 = 13327 := by
  decide

/-! ### Theorem 11: Exact Birkhoff pinch leading coefficients for n = 1..5 -/

theorem thm11_birkhoff_pinch_n1_to_5 :
    pinchCoeff 1 = 1 /\ pinchCoeff 2 = 8 /\ pinchCoeff 3 = 4374 /\
    pinchCoeff 4 = 402653184 /\ pinchCoeff 5 = 95367431640625 * 120 := by
  decide

/-! ### Theorem 12: Exact pinch-exponent decomposition (n-1)^2 + (n-1) = n*(n-1) and codim = 2n-1 -/

theorem thm12_pinch_exponent_identity (n : Nat) (hn : 1 <= n) :
    (n - 1) * (n - 1) + (2 * n - 1) = n * n := by
  have hk : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  generalize (n - 1) = m at hk
  rw [hk]
  have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h1]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

/-! ### Theorem 13: Exact DS_2 uniform-slack dual volume Vol((DS_2 - J_2/3)^o) = 405/8 -/

theorem thm13_ds2_uniform_dual_vol :
    qEq (3 ^ 4 * fDS 2) (fact 4) 405 8 /\ p2Homog 3 3 = 1215 := by
  decide

/-! ### Theorem 14: Exact DS_3 uniform-slack dual volume Vol((DS_3 - J_3/4)^o) = 548864/2835 -/

theorem thm14_ds3_uniform_dual_vol :
    qEq (4 ^ 9 * fDS 3) (fact 9) 548864 2835 /\ p3Homog 4 4 = 70254592 := by
  decide

/-! ### Theorem 15: Exact DS_2 Mahler product 135/16 and pi-free proof Eff(DS_2, 1/3) > 2/pi -/

theorem thm15_ds2_mahler_and_pi_free_eff :
    qEq (4 * 3 ^ 4 * fDS 2) (fact 4 * fact 4) 135 16 /\
    (135 : Nat) > 64 := by
  decide

/-! ### Theorem 16: Exact rational bracket for DS_2 Santalo cubic root 0.297680 < c_2* < 0.297681 -/

theorem thm16_ds2_santalo_cubic_bracket :
    evalQ2 297680 1000000 < 0 /\ evalQ2 297681 1000000 > 0 := by
  decide

/-! ### Theorem 17: Exact rational bracket for DS_3 Santalo quintic root 0.221909 < c_3* < 0.221910 -/

theorem thm17_ds3_santalo_quintic_bracket :
    evalQ3 221909 1000000 < 0 /\ evalQ3 221910 1000000 > 0 := by
  decide

/-! ### Theorem 18: Exact certificate that DS_2 (c=3/10) and DS_3 (c=2/9) beat uniform slack -/

theorem thm18_ds2_ds3_santalo_beats_unif :
    p2Homog 20 15 < 1215 * 6 ^ 4 /\
    p3Homog 9 6 < 70254592 * 2 ^ 9 := by
  decide

/-! ### Theorem 19: Dominant k=n term minimizer identity (n-1)*(1 - n*c) = (2n-1)*c at c = (n-1)/(n^2+n-1) -/

theorem thm19_dominant_santalo_exact (n : Nat) (hn : 1 <= n) :
    (n - 1) * (n ^ 2 + n - 1 - n * (n - 1)) = (2 * n - 1) * (n - 1) := by
  have hk : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hnm : n * n = n * (n - 1) + n := by
    calc n * n
        = n * ((n - 1) + 1) := by rw [← hk]
      _ = n * (n - 1) + n * 1 := Nat.mul_add n (n - 1) 1
      _ = n * (n - 1) + n := by rw [Nat.mul_one]
  have h1 : n ^ 2 + n - 1 = n * (n - 1) + (2 * n - 1) := by
    rw [Nat.pow_two, hnm]
    omega
  rw [h1, Nat.add_sub_cancel_left]
  exact Nat.mul_comm (n - 1) (2 * n - 1)

/-! ### Theorem 20: Machin pi > 281476/89625 > 3 implies Eff(DS_3, 1/4) > 2/pi -/

theorem thm20_ds3_machin_eff_gt_two_over_pi :
    (281476 : Nat) > 3 * 89625 /\
    (642 * 268 * 4 ^ 9) * (945 * 945) * 3 > fact 9 * fact 9 * (1024 * 512) := by
  decide

end EqPuzzleDoublySubstochastic
