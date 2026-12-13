/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-47A3TQMJYR9G58D9/
  Paper: A Beta transference principle for Cesaro operators of real order: proof of the Ben Said and Monsalve Lopez conjecture, a phase transition at n = 1/p', and the Laplace endpoint
  Source: papers/2026/12/47/ARR-2026-47A3TQMJYR9G58D9/src/lean/YM283.lean (2026-12-13)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-283 Lean layer (Lean 4.36.0, Init only, no Mathlib).

  Norms of inclusions between Cesaro spaces Ces_m^p (norm ||C_m |f| ||_p) and Copson spaces:
  proof of the conjecture of Ben Said and Monsalve-Lopez (arXiv:2609.22964, Section 5),
      ||C_n f||_p^p  <= C(n,k,p)  ||C_{n+k} f||_p^p,
      ||C*_n f||_p^p <= C*(n,k,p) ||C*_{n+k} f||_p^p,
  C(n,k,p)  = (n/(n+k))^p B((n-1)p+1, p-1) / B((n+k-1)p+1, p-1),
  C*(n,k,p) = (n/(n+k))^p (p(n+k-1)+1) / (p(n-1)+1).

  Contents.
  (1) General theorems on the constants, for all natural parameters: the semigroup
      (telescoping) law, the Beta ratio symmetry used in Section 4, the identity
      B(a,1) = 1/a which identifies C* with the b = 1 member of the weighted family and
      gives agreement with Theorems 2.2 and 2.3 of arXiv:2609.22964 at p = 2.
  (2) An independent exact rational engine (normalised Int/Nat fractions, polynomials,
      exact piecewise integration of x^(-mp) P(x)^p), written from scratch here.
  (3) Kernel evaluated certificates (`decide +kernel`): Lemma 2.1 (Beta transference) on a
      grid, closed forms for single atoms (equality in Theorems 1.4 and 1.5), strict
      inequality in Theorems 1.4 and 1.5 for several atomic measures, the misprint of the
      printed third formula (Remark 1.6), Theorem 2.4/2.5 consistency.
  No placeholder proofs and no compiled evaluation shortcuts are used.
-/

namespace YM283

set_option maxRecDepth 100000

/-! ## 1. Factorials, Beta numbers and general identities -/

/-- factorial, defined here (Init has no `Nat.factorial`) -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => rw [fact_succ]; exact Nat.mul_pos (Nat.succ_pos n) ih

/-- B(x+1, y+1) = Bn x y / Bd x y -/
def Bn (x y : Nat) : Nat := fact x * fact y
def Bd (x y : Nat) : Nat := fact (x + y + 1)

/-- B(a, 1) = 1/a: with a = x + 1, Bn x 0 * (x+1) = Bd x 0. -/
theorem beta_one (x : Nat) : Bn x 0 * (x + 1) = Bd x 0 := by
  show fact x * fact 0 * (x + 1) = fact (x + 0 + 1)
  rw [Nat.add_zero, fact_succ, show fact 0 = 1 from rfl, Nat.mul_one, Nat.mul_comm]

/-- Beta ratio symmetry (Section 4): B(a,c)/B(a+b,c) = B(a,b)/B(a+c,b), cross multiplied,
    with a = x+1, b = y+1, c = z+1. -/
theorem beta_ratio_symm (x y z : Nat) :
    Bn x z * Bd (x + y + 1) z * Bd x y * Bn (x + z + 1) y
      = Bn x y * Bd (x + z + 1) y * Bd x z * Bn (x + y + 1) z := by
  have h : x + y + 1 + z + 1 = x + z + 1 + y + 1 := by omega
  simp only [Bn, Bd, h, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- g(m) = m^p B((m-1)p+1, p-1) for m >= 1, p >= 2, written with m = j+1, p = q+2:
    gN / gD with gN = (j+1)^(q+2) fact (j(q+2)) fact q, gD = fact (j(q+2) + q + 1). -/
def gN (j q : Nat) : Nat := (j + 1) ^ (q + 2) * Bn (j * (q + 2)) q
def gD (j q : Nat) : Nat := Bd (j * (q + 2)) q

/-- C(n,k,p) = g(n)/g(n+k) = CN/CD (n = j+1, p = q+2). -/
def CN (j k q : Nat) : Nat := gN j q * gD (j + k) q
def CD (j k q : Nat) : Nat := gD j q * gN (j + k) q

/-- Semigroup law C(n,k1,p) C(n+k1,k2,p) = C(n,k1+k2,p) for all n >= 1, k1, k2, p >= 2. -/
theorem semigroup (j k1 k2 q : Nat) :
    CN j k1 q * CN (j + k1) k2 q * CD j (k1 + k2) q
      = CN j (k1 + k2) q * CD j k1 q * CD (j + k1) k2 q := by
  simp only [CN, CD, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The same law for C*(n,k,p) = (n/(n+k))^p (p(n+k-1)+1)/(p(n-1)+1) = h(n)/h(n+k),
    h(m) = m^p / (p(m-1)+1). -/
def hN (j q : Nat) : Nat := (j + 1) ^ (q + 2)
def hD (j q : Nat) : Nat := (q + 2) * j + 1

theorem semigroup_star (j k1 k2 q : Nat) :
    (hN j q * hD (j + k1) q) * (hN (j + k1) q * hD (j + k1 + k2) q) * (hD j q * hN (j + (k1 + k2)) q)
      = (hN j q * hD (j + (k1 + k2)) q) * (hD j q * hN (j + k1) q)
          * (hD (j + k1) q * hN (j + k1 + k2) q) := by
  simp only [Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Theorems 2.2/2.3 of arXiv:2609.22964 (p = 2): B(2n-1,1)/B(2n+2k-1,1) = (2n+2k-1)/(2n-1),
    i.e. with alpha = x+1, beta = x+w+1: Bn x 0 / Bd x 0 * Bd (x+w) 0 / Bn (x+w) 0
    = (x+w+1)/(x+1). This is also the identity C* = C(b = 1) for every p. -/
theorem copson_is_b_one (x w : Nat) :
    Bn x 0 * Bd (x + w) 0 * (x + 1) = Bd x 0 * Bn (x + w) 0 * (x + w + 1) := by
  have h1 := beta_one x
  have h2 := beta_one (x + w)
  rw [← h1, ← h2]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-! ## 2. Exact rational engine -/

/-- fractions num/den with den > 0, kept normalised -/
abbrev Q := Int × Nat

def qnorm (a : Q) : Q :=
  let g := Nat.gcd a.1.natAbs a.2
  if g = 0 then (0, 1) else (a.1 / (g : Int), a.2 / g)

def qof (n : Int) : Q := (n, 1)
def qadd (a b : Q) : Q := qnorm (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def qneg (a : Q) : Q := (-a.1, a.2)
def qsub (a b : Q) : Q := qadd a (qneg b)
def qmul (a b : Q) : Q := qnorm (a.1 * b.1, a.2 * b.2)
/-- division by a positive rational -/
def qdivp (a b : Q) : Q := qnorm (a.1 * b.2, a.2 * b.1.natAbs)
def qpow (a : Q) : Nat → Q
  | 0 => (1, 1)
  | e + 1 => qmul a (qpow a e)
def qeqb (a b : Q) : Bool := decide (a.1 * b.2 = b.1 * a.2)
def qltb (a b : Q) : Bool := decide (a.1 * b.2 < b.1 * a.2)

/-- polynomials: ascending coefficient lists -/
def padd : List Q → List Q → List Q
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => qadd a b :: padd p q

def pscale (c : Q) (p : List Q) : List Q := p.map (qmul c)

def pmul : List Q → List Q → List Q
  | [], _ => []
  | a :: p, q => padd (pscale a q) ((0, 1) :: pmul p q)

def ppow (p : List Q) : Nat → List Q
  | 0 => [(1, 1)]
  | e + 1 => pmul p (ppow p e)

/-- int_a^b x^t dx summed against coefficients, starting at degree t -/
def pintAux : List Q → Nat → Q → Q → Q
  | [], _, _, _ => (0, 1)
  | c :: p, t, a, b =>
      qadd (qmul c (qdivp (qsub (qpow b (t + 1)) (qpow a (t + 1))) (qof (t + 1)))) (pintAux p (t + 1) a b)

/-- int_a^b P(x) dx -/
def pint (p : List Q) (a b : Q) : Q := pintAux p 0 a b

/-- int_a^b x^(-E) x^t dx for t <= E - 2 (no logarithms), b = none means b = infinity:
    = (a^(-r) - b^(-r))/r with r = E - t - 1 >= 1, a, b > 0. -/
def negPowInt (E t : Nat) (a : Q) (b : Option Q) : Q :=
  let r := E - t - 1
  let ar : Q := qdivp (1, 1) (qpow a r)
  let br : Q := match b with
    | none => (0, 1)
    | some b => qdivp (1, 1) (qpow b r)
  qdivp (qsub ar br) (qof r)

def negIntAux : List Q → Nat → Nat → Q → Option Q → Q
  | [], _, _, _, _ => (0, 1)
  | c :: p, E, t, a, b => qadd (qmul c (negPowInt E t a b)) (negIntAux p E (t + 1) a b)

/-- int_a^b x^(-E) P(x) dx -/
def negInt (p : List Q) (E : Nat) (a : Q) (b : Option Q) : Q := negIntAux p E 0 a b

/-- (x - s)^e -/
def shiftPow (s : Q) (e : Nat) : List Q := ppow [qneg s, (1, 1)] e

/-- ||C_m f||_p^p for f = sum g_i delta_{s_i}, atoms sorted increasingly, s_i > 0:
    on [s_j, s_{j+1}], C_m f(x) = m x^(-m) P_j(x), P_j = sum_{i <= j} g_i (x - s_i)^(m-1). -/
def cesAux (m p : Nat) : List Q → List (Q × Q) → Q
  | _, [] => (0, 1)
  | acc, [(s, g)] =>
      let P := padd acc (pscale g (shiftPow s (m - 1)))
      qmul (qof ((m : Int) ^ p)) (negInt (ppow P p) (m * p) s none)
  | acc, (s, g) :: (s2, g2) :: rest =>
      let P := padd acc (pscale g (shiftPow s (m - 1)))
      qadd (qmul (qof ((m : Int) ^ p)) (negInt (ppow P p) (m * p) s (some s2)))
        (cesAux m p P ((s2, g2) :: rest))

def cesNorm (m p : Nat) (atoms : List (Q × Q)) : Q := cesAux m p [] atoms

/-- ||C*_m f||_p^p, atoms sorted decreasingly: on (t_{j+1}, t_j),
    C*_m f(x) = m sum_{t_i > x} g_i t_i^(-m) (t_i - x)^(m-1). -/
def copAux (m p : Nat) : List Q → List (Q × Q) → Q
  | _, [] => (0, 1)
  | acc, [(t, g)] =>
      let P := padd acc (pscale (qdivp g (qpow t m)) (ppow [t, (-1, 1)] (m - 1)))
      qmul (qof ((m : Int) ^ p)) (pint (ppow P p) (0, 1) t)
  | acc, (t, g) :: (t2, g2) :: rest =>
      let P := padd acc (pscale (qdivp g (qpow t m)) (ppow [t, (-1, 1)] (m - 1)))
      qadd (qmul (qof ((m : Int) ^ p)) (pint (ppow P p) t2 t)) (copAux m p P ((t2, g2) :: rest))

def copNorm (m p : Nat) (atomsDesc : List (Q × Q)) : Q := copAux m p [] atomsDesc

/-- B(a,b) for integers a, b >= 1 -/
def Bq (a b : Nat) : Q := qnorm ((fact (a - 1) * fact (b - 1) : Nat), fact (a + b - 1))

def Cc (n k p : Nat) : Q :=
  qmul (qpow (n, n + k) p) (qdivp (Bq ((n - 1) * p + 1) (p - 1)) (Bq ((n + k - 1) * p + 1) (p - 1)))

def Cs (n k p : Nat) : Q :=
  qmul (qpow (n, n + k) p) (qdivp (qof (p * (n + k - 1) + 1)) (qof (p * (n - 1) + 1)))

/-- the third formula exactly as printed: (n/(n+k))^p B(p(n-1)+1,1)/B(p(n+k-1)+1,1) -/
def Cprinted (n k p : Nat) : Q :=
  qmul (qpow (n, n + k) p) (qdivp (Bq (p * (n - 1) + 1) 1) (Bq (p * (n + k - 1) + 1) 1))

/-! ## 3. Kernel evaluated certificates -/

/-- Lemma 2.1 for integers: int_u^1 (v-u)^(al-1) (1-v)^(ka-1) dv = B(al,ka) (1-u)^(al+ka-1)
    (note (1-u/v)^(al-1) v^(al-1) = (v-u)^(al-1)). -/
def betaTransfer (al ka : Nat) (u : Q) : Bool :=
  qeqb (pint (pmul (shiftPow u (al - 1)) (ppow [(1, 1), (-1, 1)] (ka - 1))) u (1, 1))
       (qmul (Bq al ka) (qpow (qsub (1, 1) u) (al + ka - 1)))

def uGrid : List Q := [(0, 1), (1, 7), (1, 3), (1, 2), (5, 7), (99, 100), (1, 1)]

def allBetaTransfer : Bool :=
  (List.range 6).all fun a => (List.range 6).all fun b => uGrid.all fun u => betaTransfer (a + 1) (b + 1) u

theorem lemma_2_1_grid : allBetaTransfer = true := by decide +kernel

/-- single atom at s: ||C_m delta_s||_p^p = m^p B((m-1)p+1, p-1) s^(1-p) -/
def singleCes (m p : Nat) (s : Q) : Bool :=
  qeqb (cesNorm m p [(s, (1, 1))])
       (qmul (qof ((m : Int) ^ p)) (qdivp (Bq ((m - 1) * p + 1) (p - 1)) (qpow s (p - 1))))

/-- single atom at t: ||C*_m delta_t||_p^p = m^p t^(1-p) / ((m-1)p+1) -/
def singleCop (m p : Nat) (t : Q) : Bool :=
  qeqb (copNorm m p [(t, (1, 1))])
       (qdivp (qof ((m : Int) ^ p)) (qmul (qof ((m - 1) * p + 1)) (qpow t (p - 1))))

theorem single_atoms :
    ((List.range 4).all fun i => (List.range 3).all fun j =>
      singleCes (i + 1) (j + 2) (3, 2) && singleCop (i + 1) (j + 2) (5, 3)) = true := by
  decide +kernel

/-- equality in Theorems 1.4 / 1.5 for a single atom -/
def eqSingle (n k p : Nat) : Bool :=
  qeqb (cesNorm n p [((2, 1), (1, 1))]) (qmul (Cc n k p) (cesNorm (n + k) p [((2, 1), (1, 1))])) &&
  qeqb (copNorm n p [((2, 1), (1, 1))]) (qmul (Cs n k p) (copNorm (n + k) p [((2, 1), (1, 1))]))

theorem equality_single_atom :
    ((List.range 3).all fun i => (List.range 2).all fun k => (List.range 2).all fun j =>
      eqSingle (i + 1) (k + 1) (j + 2)) = true := by
  decide +kernel

/-- strict inequality in Theorems 1.4 / 1.5 for an atomic measure (atoms increasing) -/
def strictIneq (n k p : Nat) (atoms : List (Q × Q)) : Bool :=
  qltb (cesNorm n p atoms) (qmul (Cc n k p) (cesNorm (n + k) p atoms)) &&
  qltb (copNorm n p atoms.reverse) (qmul (Cs n k p) (copNorm (n + k) p atoms.reverse))

def atomsA : List (Q × Q) := [((1, 1), (1, 1)), ((5, 2), (3, 4)), ((4, 1), (2, 1))]
def atomsB : List (Q × Q) := [((1, 1), (1, 1)), ((11, 10), (1, 1))]
def atomsC : List (Q × Q) := [((1, 2), (5, 1)), ((3, 1), (1, 3))]

theorem thm_1_4_1_5_atomsA :
    (strictIneq 1 1 2 atomsA && strictIneq 1 1 3 atomsA && strictIneq 2 1 3 atomsA &&
     strictIneq 1 2 3 atomsA && strictIneq 2 2 2 atomsA && strictIneq 3 1 3 atomsA) = true := by
  decide +kernel

theorem thm_1_4_1_5_atomsB :
    (strictIneq 1 1 3 atomsB && strictIneq 2 1 3 atomsB && strictIneq 1 3 2 atomsB) = true := by
  decide +kernel

theorem thm_1_4_1_5_atomsC :
    (strictIneq 1 1 4 atomsC && strictIneq 2 1 2 atomsC && strictIneq 3 2 3 atomsC) = true := by
  decide +kernel

/-- Remark 1.6: the printed third formula equals C* (not C); it agrees with C at p = 2 and
    is strictly smaller for p >= 3, so it is violated by a single atom. -/
theorem printed_formula :
    ((List.range 4).all fun i => (List.range 4).all fun k =>
      qeqb (Cprinted (i + 1) (k + 1) 2) (Cc (i + 1) (k + 1) 2) &&
      (List.range 6).all fun j =>
        qeqb (Cprinted (i + 1) (k + 1) (j + 2)) (Cs (i + 1) (k + 1) (j + 2)) &&
        (decide (j = 0) || qltb (Cprinted (i + 1) (k + 1) (j + 2)) (Cc (i + 1) (k + 1) (j + 2)))) = true := by
  decide +kernel

theorem printed_formula_fails_at_113 :
    decide (Cprinted 1 1 3 = ((1 : Int), 2)) && decide (Cc 1 1 3 = ((5 : Int), 4)) &&
    qltb (qmul (Cprinted 1 1 3) (cesNorm 2 3 [((1, 1), (1, 1))])) (cesNorm 1 3 [((1, 1), (1, 1))]) = true := by
  decide +kernel

/-- consistency with Theorems 2.4 and 2.5 of arXiv:2609.22964 ((n,k) = (1,1)):
    C(1,1,p) = 2^(-p) B(1,p-1)/B(p+1,p-1) and C*(1,1,p) = (p+1)/2^p -/
theorem thm_2_4_2_5 :
    ((List.range 9).all fun j =>
      qeqb (Cc 1 1 (j + 2)) (qmul (1, 2 ^ (j + 2)) (qdivp (Bq 1 (j + 1)) (Bq (j + 3) (j + 1)))) &&
      qeqb (Cs 1 1 (j + 2)) (qof (j + 3) |> fun a => qdivp a (qof (2 ^ (j + 2))))) = true := by
  decide +kernel

end YM283
