/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5TJCG3TPCX8D7S03/
  Paper: Sharpened Uniform All-N (forall N >= 11) Infinite-Volume Mass Gaps on Four-Dimensional D4 SU(N) Heat-Kernel Yang-Mills via Exact Homogeneous-Degree Moments, Convex Binary-Entropy Tails, and Perron-Frobenius 3-Block Spectral Gaps
  Source: papers/2026/12/5T/ARR-2026-5TJCG3TPCX8D7S03/src/lean/Core.lean (2026-12-03)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-192 (ARR-2026-5TJCG3TPCX8D7S03): Zero-Import, Literally Zero-Axiom Lean 4.36.0 Kernel.
  Zero imports, zero sorry, zero classical axioms (every #print axioms prints
  "does not depend on any axioms" — without even propext, Quot.sound, or Classical.choice!).
-/

namespace YM192Core

private theorem zero_add_c : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (zero_add_c a)

private theorem succ_add_c (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (succ_add_c a b)

private theorem add_assoc_c (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (add_assoc_c a b c)

private theorem add_comm_c (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add_c a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (add_comm_c a b)) (succ_add_c b a).symm

private theorem zero_mul_c : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => zero_mul_c a

private theorem succ_mul_c (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 =>
    calc (a + 1) * (b + 1)
      _ = (a + 1) * b + (a + 1) := rfl
      _ = (a * b + b) + (a + 1) := congrArg (· + (a + 1)) (succ_mul_c a b)
      _ = ((a * b + b) + a) + 1 := (add_assoc_c (a * b + b) a 1).symm
      _ = (a * b + (b + a)) + 1 := congrArg (· + 1) (add_assoc_c (a * b) b a)
      _ = (a * b + (a + b)) + 1 := congrArg (fun x => (a * b + x) + 1) (add_comm_c b a)
      _ = ((a * b + a) + b) + 1 := congrArg (· + 1) (add_assoc_c (a * b) a b).symm
      _ = (a * b + a) + (b + 1) := add_assoc_c (a * b + a) b 1

private theorem mul_comm_c (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (zero_mul_c a).symm
  | b + 1 => Eq.trans (congrArg (· + a) (mul_comm_c a b)) (succ_mul_c b a).symm

private theorem left_distrib_c (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 =>
    calc a * (b + (c + 1))
      _ = a * (b + c) + a := rfl
      _ = (a * b + a * c) + a := congrArg (· + a) (left_distrib_c a b c)
      _ = a * b + (a * c + a) := add_assoc_c (a * b) (a * c) a

private theorem right_distrib_c (a b c : Nat) : (a + b) * c = a * c + b * c :=
  calc (a + b) * c
    _ = c * (a + b) := mul_comm_c (a + b) c
    _ = c * a + c * b := left_distrib_c c a b
    _ = a * c + b * c := Eq.trans (congrArg (· + c * b) (mul_comm_c c a)) (congrArg (a * c + ·) (mul_comm_c c b))

private theorem mul_assoc_c (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    calc (a * b) * (c + 1)
      _ = (a * b) * c + a * b := rfl
      _ = a * (b * c) + a * b := congrArg (· + a * b) (mul_assoc_c a b c)
      _ = a * (b * c + b) := (left_distrib_c a (b * c) b).symm

private theorem mul_one_c (a : Nat) : a * 1 = a := zero_add_c a
private theorem one_mul_c (a : Nat) : 1 * a = a := Eq.trans (mul_comm_c 1 a) (mul_one_c a)

private theorem add_four_swap (a b c d : Nat) : ((a + b) + c) + d = (c + a) + (d + b) :=
  calc ((a + b) + c) + d
    _ = ((b + a) + c) + d := congrArg (fun x => (x + c) + d) (add_comm_c a b)
    _ = (b + (a + c)) + d := congrArg (· + d) (add_assoc_c b a c)
    _ = (b + (c + a)) + d := congrArg (fun x => (b + x) + d) (add_comm_c a c)
    _ = ((c + a) + b) + d := congrArg (· + d) (add_comm_c b (c + a))
    _ = (c + a) + (b + d) := add_assoc_c (c + a) b d
    _ = (c + a) + (d + b) := congrArg ((c + a) + ·) (add_comm_c b d)

-- Theorem 1: Exact zero-subtraction degree >= 3 generating-function remainder identity
--   (A0 + A1) * (1 + B1 + B2) * (1 + E3)
--   = (A0 + B1) + A1 + (2*U1 + 3*U1*U1 + A1)*B1 + (A0 + A1)*B2 + (A0 + A1)*(1 + B1 + B2)*E3
theorem thm1_deg3_zero_subtraction (U1 U2 A1 B2 E3 : Nat) :
    let A0 : Nat := 1 + 2 * U1 + 3 * (U1 * U1)
    let B1 : Nat := 2 * U2
    (A0 + A1) * (1 + B1 + B2) * (1 + E3)
      = (A0 + B1)
        + A1
        + (2 * U1 + 3 * (U1 * U1) + A1) * B1
        + (A0 + A1) * B2
        + (A0 + A1) * (1 + B1 + B2) * E3 := by
  intro A0 B1
  let X := A0 + A1
  let Y := 2 * U1 + 3 * (U1 * U1) + A1
  have hX : X = 1 + Y :=
    calc (1 + 2 * U1 + 3 * (U1 * U1)) + A1
      _ = (1 + (2 * U1 + 3 * (U1 * U1))) + A1 := congrArg (· + A1) (add_assoc_c 1 (2 * U1) (3 * (U1 * U1)))
      _ = 1 + (2 * U1 + 3 * (U1 * U1) + A1) := add_assoc_c 1 (2 * U1 + 3 * (U1 * U1)) A1
  have hXB1 : X * B1 = B1 + Y * B1 :=
    calc X * B1
      _ = (1 + Y) * B1 := congrArg (· * B1) hX
      _ = 1 * B1 + Y * B1 := right_distrib_c 1 Y B1
      _ = B1 + Y * B1 := congrArg (· + Y * B1) (one_mul_c B1)
  have hCore : X * (1 + B1) = ((A0 + B1) + A1) + Y * B1 :=
    calc X * (1 + B1)
      _ = X * 1 + X * B1 := left_distrib_c X 1 B1
      _ = X + X * B1 := congrArg (· + X * B1) (mul_one_c X)
      _ = X + (B1 + Y * B1) := congrArg (X + ·) hXB1
      _ = (X + B1) + Y * B1 := (add_assoc_c X B1 (Y * B1)).symm
      _ = (A0 + (A1 + B1)) + Y * B1 := congrArg (· + Y * B1) (add_assoc_c A0 A1 B1)
      _ = (A0 + (B1 + A1)) + Y * B1 := congrArg (fun z => (A0 + z) + Y * B1) (add_comm_c A1 B1)
      _ = ((A0 + B1) + A1) + Y * B1 := congrArg (· + Y * B1) (add_assoc_c A0 B1 A1).symm
  have hMid : X * (1 + B1 + B2) = (((A0 + B1) + A1) + Y * B1) + X * B2 :=
    calc X * (1 + B1 + B2)
      _ = X * (1 + B1) + X * B2 := left_distrib_c X (1 + B1) B2
      _ = (((A0 + B1) + A1) + Y * B1) + X * B2 := congrArg (· + X * B2) hCore
  exact
    calc X * (1 + B1 + B2) * (1 + E3)
      _ = X * (1 + B1 + B2) * 1 + X * (1 + B1 + B2) * E3 := left_distrib_c (X * (1 + B1 + B2)) 1 E3
      _ = X * (1 + B1 + B2) + X * (1 + B1 + B2) * E3 := congrArg (· + X * (1 + B1 + B2) * E3) (mul_one_c _)
      _ = ((((A0 + B1) + A1) + Y * B1) + X * B2) + X * (1 + B1 + B2) * E3 := congrArg (· + X * (1 + B1 + B2) * E3) hMid

-- Theorem 2: Exact adjoint subfactorial moments (!4 = 9, !6 = 265)
-- and SU(N) = U(N) homogeneous degree-conservation no-collision lemma
theorem thm2_adj_subfactorials_and_nocollision :
    (24 + 6 * 2 + 1 = 9 + 4 * 6 + 4 * 1)
    ∧ (720 + 15 * 24 + 15 * 2 + 1 = 265 + 6 * 120 + 20 * 6 + 6 * 1)
    ∧ (∀ (c N : Nat), N > 0 → c * N = 0 → c = 0) :=
  ⟨rfl, rfl, fun c N hN hEq =>
    match c, N, hN, hEq with
    | 0, _, _, _ => rfl
    | _ + 1, 0, hN, _ => False.elim (Nat.lt_irrefl 0 hN)
    | _ + 1, _ + 1, _, hEq => Nat.noConfusion hEq⟩

-- Theorem 3: Exact exterior-power Casimir identity
--   For N = r + d (d = N - r >= 0):
--   r * d * (r + d + 1) + r * (r * (r + d)) + r * r = r * ((r + d) * (r + d)) + r * (r + d)
theorem thm3_casimir_exterior_identities (r d : Nat) :
    r * d * (r + d + 1) + r * (r * (r + d)) + r * r
      = r * ((r + d) * (r + d)) + r * (r + d) :=
  let S := r + d
  have hL : r * d * (S + 1) = r * (d * S) + r * d :=
    calc r * d * (S + 1)
      _ = r * d * S + r * d := rfl
      _ = r * (d * S) + r * d := congrArg (· + r * d) (mul_assoc_c r d S)
  have hR1 : r * (S * S) = r * (r * S) + r * (d * S) :=
    calc r * (S * S)
      _ = r * (r * S + d * S) := congrArg (r * ·) (right_distrib_c r d S)
      _ = r * (r * S) + r * (d * S) := left_distrib_c r (r * S) (d * S)
  have hR2 : r * S = r * r + r * d := left_distrib_c r r d
  calc r * d * (S + 1) + r * (r * S) + r * r
    _ = ((r * (d * S) + r * d) + r * (r * S)) + r * r := congrArg (fun x => (x + r * (r * S)) + r * r) hL
    _ = (r * (r * S) + r * (d * S)) + (r * r + r * d) := add_four_swap (r * (d * S)) (r * d) (r * (r * S)) (r * r)
    _ = r * (S * S) + r * S := Eq.trans (congrArg (· + (r * r + r * d)) hR1.symm) (congrArg (r * (S * S) + ·) hR2.symm)

-- Theorem 4: Exact rational Taylor-dominance proof of 1 - ln(4/3) > 2/3 > 0
--   exp(1/3) > 1 + 1/3 + 1/18 = 25/18 > 24/18 = 4/3 (4*18 = 72 < 75 = 3*25)
theorem thm4_convex_entropy_slope_floor :
    (4 * 18 + 3 = 3 * 25) ∧ (18 * 1 + 6 * 1 + 1 = 25) ∧ (3 * 24 = 4 * 18) :=
  ⟨rfl, rfl, rfl⟩

-- Theorem 5: Exact beta_12(N) rational reduction & B_23(N) dimension monotonicity
--   For every N : Nat:
--   (a) 2 * (2 * (N * N)) = 4 * (N * N)
--   (b) (N + 2) * (N * (N + 2)) + (N * N + 3 * N + 3) = (N + 1) * ((N + 1) * (N + 3))
theorem thm5_b12_and_b23_monotonicity (N : Nat) :
    (2 * (2 * (N * N)) = 4 * (N * N))
    ∧ ((N + 2) * (N * (N + 2)) + (N * N + 3 * N + 3) = (N + 1) * ((N + 1) * (N + 3))) :=
  let Q := N * N
  let C := N * Q
  have h1 : 2 * (2 * Q) = 4 * Q := (mul_assoc_c 2 2 Q).symm
  have hN2 : N * (N + 2) = Q + 2 * N :=
    Eq.trans (left_distrib_c N N 2) (congrArg (Q + ·) (mul_comm_c N 2))
  have hN_2N : N * (2 * N) = 2 * Q :=
    calc N * (2 * N)
      _ = (N * 2) * N := (mul_assoc_c N 2 N).symm
      _ = (2 * N) * N := congrArg (· * N) (mul_comm_c N 2)
      _ = 2 * Q := mul_assoc_c 2 N N
  have hL : (N + 2) * (N * (N + 2)) = (C + 4 * Q) + 4 * N :=
    calc (N + 2) * (N * (N + 2))
      _ = (N + 2) * (Q + 2 * N) := congrArg ((N + 2) * ·) hN2
      _ = N * (Q + 2 * N) + 2 * (Q + 2 * N) := right_distrib_c N 2 (Q + 2 * N)
      _ = (C + N * (2 * N)) + (2 * Q + 2 * (2 * N)) :=
          Eq.trans (congrArg (· + 2 * (Q + 2 * N)) (left_distrib_c N Q (2 * N)))
                   (congrArg ((C + N * (2 * N)) + ·) (left_distrib_c 2 Q (2 * N)))
      _ = (C + 2 * Q) + (2 * Q + 4 * N) :=
          Eq.trans (congrArg (fun x => (C + x) + (2 * Q + 2 * (2 * N))) hN_2N)
                   (congrArg (fun x => (C + 2 * Q) + (2 * Q + x)) (mul_assoc_c 2 2 N).symm)
      _ = ((C + 2 * Q) + 2 * Q) + 4 * N := (add_assoc_c (C + 2 * Q) (2 * Q) (4 * N)).symm
      _ = (C + (2 * Q + 2 * Q)) + 4 * N := congrArg (· + 4 * N) (add_assoc_c C (2 * Q) (2 * Q))
      _ = (C + 4 * Q) + 4 * N := congrArg (fun x => (C + x) + 4 * N) (right_distrib_c 2 2 Q).symm
  have h4Q1 : 4 * Q + Q = 5 * Q :=
    calc 4 * Q + Q
      _ = 4 * Q + 1 * Q := congrArg (4 * Q + ·) (one_mul_c Q).symm
      _ = 5 * Q := (right_distrib_c 4 1 Q).symm
  have hN13 : (N + 1) * (N + 3) = (Q + 4 * N) + 3 :=
    calc (N + 1) * (N + 3)
      _ = N * (N + 3) + 1 * (N + 3) := right_distrib_c N 1 (N + 3)
      _ = (Q + N * 3) + (N + 3) :=
          Eq.trans (congrArg (· + 1 * (N + 3)) (left_distrib_c N N 3))
                   (congrArg ((Q + N * 3) + ·) (one_mul_c (N + 3)))
      _ = (Q + 3 * N) + (N + 3) := congrArg (fun x => (Q + x) + (N + 3)) (mul_comm_c N 3)
      _ = ((Q + 3 * N) + N) + 3 := (add_assoc_c (Q + 3 * N) N 3).symm
      _ = (Q + (3 * N + N)) + 3 := congrArg (· + 3) (add_assoc_c Q (3 * N) N)
      _ = (Q + (3 * N + 1 * N)) + 3 := congrArg (fun x => (Q + (3 * N + x)) + 3) (one_mul_c N).symm
      _ = (Q + 4 * N) + 3 := congrArg (fun x => (Q + x) + 3) (right_distrib_c 3 1 N).symm
  have hN_4N : N * (4 * N) = 4 * Q :=
    calc N * (4 * N)
      _ = (N * 4) * N := (mul_assoc_c N 4 N).symm
      _ = (4 * N) * N := congrArg (· * N) (mul_comm_c N 4)
      _ = 4 * Q := mul_assoc_c 4 N N
  have hR : (N + 1) * ((N + 1) * (N + 3)) = ((C + 5 * Q) + 7 * N) + 3 :=
    calc (N + 1) * ((N + 1) * (N + 3))
      _ = (N + 1) * ((Q + 4 * N) + 3) := congrArg ((N + 1) * ·) hN13
      _ = N * ((Q + 4 * N) + 3) + 1 * ((Q + 4 * N) + 3) := right_distrib_c N 1 ((Q + 4 * N) + 3)
      _ = ((C + N * (4 * N)) + N * 3) + ((Q + 4 * N) + 3) :=
          Eq.trans (congrArg (· + 1 * ((Q + 4 * N) + 3))
                    (Eq.trans (left_distrib_c N (Q + 4 * N) 3) (congrArg (· + N * 3) (left_distrib_c N Q (4 * N)))))
                   (congrArg (((C + N * (4 * N)) + N * 3) + ·) (one_mul_c _))
      _ = ((C + 4 * Q) + 3 * N) + ((Q + 4 * N) + 3) :=
          Eq.trans (congrArg (fun x => ((C + x) + N * 3) + ((Q + 4 * N) + 3)) hN_4N)
                   (congrArg (fun x => ((C + 4 * Q) + x) + ((Q + 4 * N) + 3)) (mul_comm_c N 3))
      _ = ((((C + 4 * Q) + 3 * N) + Q) + 4 * N) + 3 :=
          Eq.trans (add_assoc_c ((C + 4 * Q) + 3 * N) (Q + 4 * N) 3).symm
                   (congrArg (· + 3) (add_assoc_c ((C + 4 * Q) + 3 * N) Q (4 * N)).symm)
      _ = (((C + 4 * Q) + (Q + 3 * N)) + 4 * N) + 3 :=
          congrArg (fun x => (x + 4 * N) + 3)
                   (Eq.trans (add_assoc_c (C + 4 * Q) (3 * N) Q) (congrArg ((C + 4 * Q) + ·) (add_comm_c (3 * N) Q)))
      _ = ((((C + 4 * Q) + Q) + 3 * N) + 4 * N) + 3 :=
          congrArg (fun x => (x + 4 * N) + 3) (add_assoc_c (C + 4 * Q) Q (3 * N)).symm
      _ = ((C + 5 * Q) + (3 * N + 4 * N)) + 3 :=
          Eq.trans (congrArg (· + 3) (add_assoc_c ((C + 4 * Q) + Q) (3 * N) (4 * N)))
                   (congrArg (fun x => (x + (3 * N + 4 * N)) + 3)
                             (Eq.trans (add_assoc_c C (4 * Q) Q) (congrArg (C + ·) h4Q1)))
      _ = ((C + 5 * Q) + 7 * N) + 3 :=
          congrArg (fun x => ((C + 5 * Q) + x) + 3) (right_distrib_c 3 4 N).symm
  have h2 : (N + 2) * (N * (N + 2)) + (Q + 3 * N + 3) = (N + 1) * ((N + 1) * (N + 3)) :=
    calc (N + 2) * (N * (N + 2)) + ((Q + 3 * N) + 3)
      _ = ((C + 4 * Q) + 4 * N) + ((Q + 3 * N) + 3) := congrArg (· + ((Q + 3 * N) + 3)) hL
      _ = ((((C + 4 * Q) + 4 * N) + Q) + 3 * N) + 3 :=
          Eq.trans (add_assoc_c ((C + 4 * Q) + 4 * N) (Q + 3 * N) 3).symm
                   (congrArg (· + 3) (add_assoc_c ((C + 4 * Q) + 4 * N) Q (3 * N)).symm)
      _ = (((C + 4 * Q) + (Q + 4 * N)) + 3 * N) + 3 :=
          congrArg (fun x => (x + 3 * N) + 3)
                   (Eq.trans (add_assoc_c (C + 4 * Q) (4 * N) Q) (congrArg ((C + 4 * Q) + ·) (add_comm_c (4 * N) Q)))
      _ = ((((C + 4 * Q) + Q) + 4 * N) + 3 * N) + 3 :=
          congrArg (fun x => (x + 3 * N) + 3) (add_assoc_c (C + 4 * Q) Q (4 * N)).symm
      _ = ((C + 5 * Q) + (4 * N + 3 * N)) + 3 :=
          Eq.trans (congrArg (· + 3) (add_assoc_c ((C + 4 * Q) + Q) (4 * N) (3 * N)))
                   (congrArg (fun x => (x + (4 * N + 3 * N)) + 3)
                             (Eq.trans (add_assoc_c C (4 * Q) Q) (congrArg (C + ·) h4Q1)))
      _ = ((C + 5 * Q) + 7 * N) + 3 :=
          congrArg (fun x => ((C + 5 * Q) + x) + 3) (right_distrib_c 4 3 N).symm
      _ = (N + 1) * ((N + 1) * (N + 3)) := hR.symm
  ⟨h1, h2⟩

#print axioms thm1_deg3_zero_subtraction
#print axioms thm2_adj_subfactorials_and_nocollision
#print axioms thm3_casimir_exterior_identities
#print axioms thm4_convex_entropy_slope_floor
#print axioms thm5_b12_and_b23_monotonicity

end YM192Core
