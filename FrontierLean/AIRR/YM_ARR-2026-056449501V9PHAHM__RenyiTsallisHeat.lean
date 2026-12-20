/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-056449501V9PHAHM/
  Paper: Exact Phase Diagrams for Tsallis Entropy, Renyi Entropy, and Costa Renyi Entropy Power Concavity along the Heat Flow
  Source: papers/2026/12/05/ARR-2026-056449501V9PHAHM/src/lean/RenyiTsallisHeat.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# Exact Phase Diagrams for Tsallis Entropy, Rényi Entropy, and Costa Rényi Entropy Power Concavity

Constructive Lean 4.36.0 (`Init`-only, zero `Mathlib`, complete proofs with no
placeholders or compiler trust, axioms strictly subset of `{propext, Quot.sound}`) formalization
of all core algebraic Sum-of-Squares identities, Sylvester minor factorizations,
all-positive-coefficient polynomial certificates, Student-t and Barenblatt witness identities,
two-scale dilution inequality, and Shannon rigidity sign theorems.
-/

namespace PolyNorm

inductive Expr where
  | lit (c : Int)
  | var (i : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  | pow (a : Expr) (k : Nat)

def Expr.eval (env : Nat → Int) : Expr → Int
  | .lit c => c
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => -(a.eval env)
  | .mul a b => a.eval env * b.eval env
  | .pow a k => (a.eval env) ^ k

abbrev Mono := List Nat
abbrev Poly := List (Mono × Int)

def evalMono (env : Nat → Int) : Mono → Int
  | [] => 1
  | i :: ms => env i * evalMono env ms

def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (m, c) :: ps => c * evalMono env m + evalPoly env ps

def insertVar (i : Nat) : Mono → Mono
  | [] => [i]
  | j :: ms => if i ≤ j then i :: j :: ms else j :: insertVar i ms

def mulMono : Mono → Mono → Mono
  | [], m2 => m2
  | i :: m1, m2 => insertVar i (mulMono m1 m2)

def cmpMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | i :: m1, j :: m2 =>
    if i < j then .lt
    else if j < i then .gt
    else cmpMono m1 m2

def addTerm (m : Mono) (c : Int) : Poly → Poly
  | [] => if c = 0 then [] else [(m, c)]
  | (m', c') :: ps =>
    match cmpMono m m' with
    | .lt => if c = 0 then (m', c') :: ps else (m, c) :: (m', c') :: ps
    | .eq => if c + c' = 0 then ps else (m', c + c') :: ps
    | .gt => (m', c') :: addTerm m c ps

def addPoly : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: ps, q => addTerm m c (addPoly ps q)

def negPoly : Poly → Poly
  | [] => []
  | (m, c) :: ps => (m, -c) :: negPoly ps

def mulTermPoly (m : Mono) (c : Int) : Poly → Poly
  | [] => []
  | (m', c') :: ps => addTerm (mulMono m m') (c * c') (mulTermPoly m c ps)

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: ps, q => addPoly (mulTermPoly m c q) (mulPoly ps q)

def powPoly (p : Poly) : Nat → Poly
  | 0 => [([], 1)]
  | k + 1 => mulPoly (powPoly p k) p

def norm : Expr → Poly
  | .lit c => if c = 0 then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (norm a) (norm b)
  | .sub a b => addPoly (norm a) (negPoly (norm b))
  | .neg a => negPoly (norm a)
  | .mul a b => mulPoly (norm a) (norm b)
  | .pow a k => powPoly (norm a) k

theorem evalMono_insertVar (env : Nat → Int) (i : Nat) (m : Mono) :
    evalMono env (insertVar i m) = env i * evalMono env m := by
  induction m with
  | nil => simp [insertVar, evalMono]
  | cons j ms ih =>
    simp only [insertVar]
    split
    · simp [evalMono]
    · simp only [evalMono, ih]
      rw [← Int.mul_assoc, Int.mul_comm (env j) (env i), Int.mul_assoc]

theorem evalMono_mulMono (env : Nat → Int) (m1 m2 : Mono) :
    evalMono env (mulMono m1 m2) = evalMono env m1 * evalMono env m2 := by
  induction m1 with
  | nil => simp [mulMono, evalMono]
  | cons i ms ih =>
    simp only [mulMono, evalMono_insertVar, ih, evalMono, Int.mul_assoc]

theorem cmpMono_eq (m1 m2 : Mono) (h : cmpMono m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => simp [cmpMono] at h
  | cons i ms1 ih =>
    cases m2 with
    | nil => simp [cmpMono] at h
    | cons j ms2 =>
      simp only [cmpMono] at h
      split at h
      · cases h
      · split at h
        · cases h
        · have hij : i = j := Nat.le_antisymm (Nat.not_lt.mp ‹¬ j < i›) (Nat.not_lt.mp ‹¬ i < j›)
          subst hij
          rw [ih ms2 h]

theorem evalPoly_addTerm (env : Nat → Int) (m : Mono) (c : Int) (p : Poly) :
    evalPoly env (addTerm m c p) = c * evalMono env m + evalPoly env p := by
  induction p with
  | nil =>
    simp only [addTerm]
    split
    · rename_i hc; subst hc; simp [evalPoly]
    · simp [evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [addTerm]
    cases hcmp : cmpMono m m'
    · dsimp only
      split
      · rename_i hc; subst hc; simp [evalPoly]
      · simp [evalPoly]
    · have hm : m = m' := cmpMono_eq m m' hcmp
      subst hm
      dsimp only
      split
      · rename_i hcc
        simp only [evalPoly]
        rw [← Int.add_assoc, ← Int.add_mul, hcc, Int.zero_mul, Int.zero_add]
      · simp only [evalPoly]
        rw [Int.add_mul, Int.add_assoc]
    · dsimp only
      simp only [evalPoly, ih]
      rw [Int.add_left_comm]

theorem evalPoly_addPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [addPoly, evalPoly_addTerm, ih, evalPoly, Int.add_assoc]

theorem evalPoly_negPoly (env : Nat → Int) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [negPoly, evalPoly, ih, Int.neg_mul, Int.neg_add]

theorem evalPoly_mulTermPoly (env : Nat → Int) (m : Mono) (c : Int) (p : Poly) :
    evalPoly env (mulTermPoly m c p) = c * evalMono env m * evalPoly env p := by
  induction p with
  | nil => simp [mulTermPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [mulTermPoly, evalPoly_addTerm, evalMono_mulMono, ih, evalPoly]
    rw [Int.mul_add]
    have h1 : c * c' * (evalMono env m * evalMono env m') = c * evalMono env m * (c' * evalMono env m') := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm c' (evalMono env m)]
    rw [h1]

theorem evalPoly_mulPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_mulTermPoly, ih, evalPoly, Int.add_mul]

theorem evalPoly_powPoly (env : Nat → Int) (p : Poly) (k : Nat) :
    evalPoly env (powPoly p k) = (evalPoly env p) ^ k := by
  induction k with
  | zero => simp [powPoly, evalPoly, evalMono]
  | succ k ih =>
    simp only [powPoly, evalPoly_mulPoly, ih, Int.pow_succ]

theorem eval_norm (env : Nat → Int) (e : Expr) :
    evalPoly env (norm e) = e.eval env := by
  induction e with
  | lit c =>
    simp only [norm, Expr.eval]
    split
    · rename_i hc; subst hc; simp [evalPoly]
    · simp [evalPoly, evalMono]
  | var i => simp [norm, Expr.eval, evalPoly, evalMono]
  | add a b iha ihb => simp [norm, Expr.eval, evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb => simp [norm, Expr.eval, evalPoly_addPoly, evalPoly_negPoly, iha, ihb, Int.sub_eq_add_neg]
  | neg a iha => simp [norm, Expr.eval, evalPoly_negPoly, iha]
  | mul a b iha ihb => simp [norm, Expr.eval, evalPoly_mulPoly, iha, ihb]
  | pow a k iha => simp [norm, Expr.eval, evalPoly_powPoly, iha]

theorem eq_of_norm_eq (env : Nat → Int) (e1 e2 : Expr) (h : norm e1 = norm e2) :
    e1.eval env = e2.eval env := by
  rw [← eval_norm env e1, ← eval_norm env e2, h]

def isNonnegInt : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def isPosInt : Int → Bool
  | Int.ofNat (Nat.succ _) => true
  | _ => false

private theorem nonneg_of_isNonnegInt : ∀ c : Int, isNonnegInt c = true → 0 ≤ c
  | Int.ofNat k, _ => Int.natCast_nonneg k
  | Int.negSucc _, h => Bool.noConfusion h

private theorem pos_of_isPosInt : ∀ c : Int, isPosInt c = true → 0 < c
  | Int.ofNat (Nat.succ k), _ => Int.ofNat_lt.mpr (Nat.succ_pos k)
  | Int.ofNat 0, h => Bool.noConfusion h
  | Int.negSucc _, h => Bool.noConfusion h

def allNonneg : Poly → Bool
  | [] => true
  | (_, c) :: ps => isNonnegInt c && allNonneg ps

def hasPosConst : Poly → Bool
  | [] => false
  | (m, c) :: ps => (m.isEmpty && isPosInt c) || hasPosConst ps

theorem evalMono_nonneg (env : Nat → Int) (henv : ∀ i, 0 ≤ env i) : ∀ m : Mono, 0 ≤ evalMono env m
  | [] => by simp [evalMono]
  | i :: ms => by
      simp only [evalMono]
      exact Int.mul_nonneg (henv i) (evalMono_nonneg env henv ms)

theorem evalPoly_nonneg_of_allNonneg (env : Nat → Int) (henv : ∀ i, 0 ≤ env i) :
    ∀ p : Poly, allNonneg p = true → 0 ≤ evalPoly env p
  | [], _ => Int.le_refl 0
  | (m, c) :: ps, h => by
      simp only [allNonneg, Bool.and_eq_true] at h
      simp only [evalPoly]
      exact Int.add_nonneg (Int.mul_nonneg (nonneg_of_isNonnegInt c h.1) (evalMono_nonneg env henv m))
        (evalPoly_nonneg_of_allNonneg env henv ps h.2)

private theorem int_add_pos_of_pos_of_nonneg {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : a + 0 ≤ a + b := Int.add_le_add_left hb a
  rw [Int.add_zero] at h1
  exact Int.lt_of_lt_of_le ha h1

private theorem int_add_pos_of_nonneg_of_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [Int.add_comm]
  exact int_add_pos_of_pos_of_nonneg hb ha

theorem evalPoly_pos_of_allNonneg_posConst (env : Nat → Int) (henv : ∀ i, 0 ≤ env i) :
    ∀ p : Poly, allNonneg p = true → hasPosConst p = true → 0 < evalPoly env p
  | [], _, hc => by simp [hasPosConst] at hc
  | (m, c) :: ps, hnn, hc => by
      simp only [allNonneg, Bool.and_eq_true] at hnn
      simp only [hasPosConst, Bool.or_eq_true, Bool.and_eq_true] at hc
      simp only [evalPoly]
      cases hc with
      | inl hhead =>
        cases m with
        | nil =>
          have htail := evalPoly_nonneg_of_allNonneg env henv ps hnn.2
          simp only [evalMono, Int.mul_one]
          exact int_add_pos_of_pos_of_nonneg (pos_of_isPosInt c hhead.2) htail
        | cons _ _ => simp at hhead
      | inr htail =>
        have h1 := Int.mul_nonneg (nonneg_of_isNonnegInt c hnn.1) (evalMono_nonneg env henv m)
        have h2 := evalPoly_pos_of_allNonneg_posConst env henv ps hnn.2 htail
        exact int_add_pos_of_nonneg_of_pos h1 h2

theorem eval_pos_of_norm (env : Nat → Int) (henv : ∀ i, 0 ≤ env i) (e : Expr)
    (h1 : allNonneg (norm e) = true) (h2 : hasPosConst (norm e) = true) :
    0 < e.eval env := by
  rw [← eval_norm env e]
  exact evalPoly_pos_of_allNonneg_posConst env henv (norm e) h1 h2

end PolyNorm

namespace RenyiTsallisHeat

open PolyNorm

local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => Expr.sub
local infixl:70 " *ₑ " => Expr.mul
local infixr:80 " ^ₑ " => Expr.pow
local prefix:75 "-ₑ" => Expr.neg
local notation "K(" c ")" => Expr.lit c
local notation "V(" i ")" => Expr.var i

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h3]
    exact Int.mul_nonneg h2 h2

private theorem mul_sq_nonneg {c : Int} (hc : 0 ≤ c) (x : Int) : 0 ≤ c * (x * x) :=
  Int.mul_nonneg hc (sq_nonneg x)

/-! ## 1. Weighted Riemannian Manifold Tangential-Drift Cauchy-Schwarz Inequality -/

theorem tangential_drift_cs_identity (p q a b : Int) :
    (p + q) * (q * (a * a) + p * (b * b)) - p * q * ((a + b) * (a + b)) =
      (q * a - p * b) * (q * a - p * b) := by
  let env : Nat → Int := fun | 0 => p | 1 => q | 2 => a | _ => b
  exact eq_of_norm_eq env
    ((V(0) +ₑ V(1)) *ₑ (V(1) *ₑ (V(2) *ₑ V(2)) +ₑ V(0) *ₑ (V(3) *ₑ V(3)))
      -ₑ V(0) *ₑ V(1) *ₑ ((V(2) +ₑ V(3)) *ₑ (V(2) +ₑ V(3))))
    ((V(1) *ₑ V(2) -ₑ V(0) *ₑ V(3)) *ₑ (V(1) *ₑ V(2) -ₑ V(0) *ₑ V(3)))
    (by decide)

theorem tangential_drift_cs_ineq (p q a b : Int) :
    p * q * ((a + b) * (a + b)) ≤ (p + q) * (q * (a * a) + p * (b * b)) := by
  have h := sq_nonneg (q * a - p * b)
  rw [← tangential_drift_cs_identity p q a b] at h
  omega

/-! ## 2. Exact Rank-2 Bochner-Tangential SOS Identity on `[alpha_T^-(n), 2]` (Theorem 1) -/

def qBdryLHS (n p q s X Y : Int) : Int :=
  (4 * q * q * n * n * (n + 2) * (n + 2)) * (s * s)
  + (4 * q * q * (n + 2) * (n + 2)) * (X * X)
  + (2 * p * (n - 1) * (n - 1) * (n + 2) * (p * n - q * n + 2 * q)) * (Y * Y)
  + 2 * (-4 * q * q * n * (n + 2) * (n + 2)) * (s * X)
  + 2 * (2 * q * n * (n - 1) * (n + 2) * (2 * p * n + p - 2 * q * n + 2 * q)) * (s * Y)
  + 2 * (-2 * q * (n - 1) * (n + 2) * (2 * p * n + p - 2 * q * n + 2 * q)) * (X * Y)

def qBdryRHS (n p q s X Y : Int) : Int :=
  (2 * q * (n + 2) * (n * s - X) + (n - 1) * (2 * p * n + p - 2 * q * n + 2 * q) * Y)
    * (2 * q * (n + 2) * (n * s - X) + (n - 1) * (2 * p * n + p - 2 * q * n + 2 * q) * Y)
  + ((n - 1) * (n - 1) * (2 * q - p) * ((2 * n * n + 1) * p - 2 * (n - 1) * (n - 1) * q)) * (Y * Y)

private theorem tsallis_rank2_core_coeff (n p q : Int) :
    2 * p * (n + 2) * (p * n - q * n + 2 * q)
      - (2 * p * n + p - 2 * q * n + 2 * q) * (2 * p * n + p - 2 * q * n + 2 * q) =
      (2 * q - p) * ((2 * n * n + 1) * p - 2 * (n - 1) * (n - 1) * q) := by
  let env : Nat → Int := fun | 0 => n | 1 => p | _ => q
  let en := V(0); let ep := V(1); let eq := V(2)
  exact eq_of_norm_eq env
    (K(2) *ₑ ep *ₑ (en +ₑ K(2)) *ₑ (ep *ₑ en -ₑ eq *ₑ en +ₑ K(2) *ₑ eq)
     -ₑ (K(2) *ₑ ep *ₑ en +ₑ ep -ₑ K(2) *ₑ eq *ₑ en +ₑ K(2) *ₑ eq)
        *ₑ (K(2) *ₑ ep *ₑ en +ₑ ep -ₑ K(2) *ₑ eq *ₑ en +ₑ K(2) *ₑ eq))
    ((K(2) *ₑ eq -ₑ ep) *ₑ ((K(2) *ₑ en *ₑ en +ₑ K(1)) *ₑ ep -ₑ K(2) *ₑ (en -ₑ K(1)) *ₑ (en -ₑ K(1)) *ₑ eq))
    (by decide)

theorem tsallis_rank2_sos_identity (n p q s X Y : Int) :
    qBdryLHS n p q s X Y = qBdryRHS n p q s X Y := by
  unfold qBdryLHS qBdryRHS
  have hcore := tsallis_rank2_core_coeff n p q
  let A := 2 * q * (n + 2)
  let B := (n - 1) * (2 * p * n + p - 2 * q * n + 2 * q)
  let C1 := 2 * p * (n - 1) * (n - 1) * (n + 2) * (p * n - q * n + 2 * q)
  let C2 := (n - 1) * (n - 1) * (2 * q - p) * ((2 * n * n + 1) * p - 2 * (n - 1) * (n - 1) * q)
  have hC : C1 - B * B = C2 := by
    dsimp only [B, C1, C2]
    have hmul : (n - 1) * (n - 1) * (2 * p * (n + 2) * (p * n - q * n + 2 * q)
        - (2 * p * n + p - 2 * q * n + 2 * q) * (2 * p * n + p - 2 * q * n + 2 * q))
      = (n - 1) * (n - 1) * ((2 * q - p) * ((2 * n * n + 1) * p - 2 * (n - 1) * (n - 1) * q)) := by
      rw [hcore]
    have hL : 2 * p * (n - 1) * (n - 1) * (n + 2) * (p * n - q * n + 2 * q)
        - ((n - 1) * (2 * p * n + p - 2 * q * n + 2 * q)) * ((n - 1) * (2 * p * n + p - 2 * q * n + 2 * q))
      = (n - 1) * (n - 1) * (2 * p * (n + 2) * (p * n - q * n + 2 * q)
        - (2 * p * n + p - 2 * q * n + 2 * q) * (2 * p * n + p - 2 * q * n + 2 * q)) := by
      let e0 : Nat → Int := fun | 0 => n - 1 | 1 => 2 * p | 2 => n + 2 | 3 => p * n - q * n + 2 * q | _ => 2 * p * n + p - 2 * q * n + 2 * q
      exact eq_of_norm_eq e0
        (V(1) *ₑ V(0) *ₑ V(0) *ₑ V(2) *ₑ V(3) -ₑ (V(0) *ₑ V(4)) *ₑ (V(0) *ₑ V(4)))
        (V(0) *ₑ V(0) *ₑ (V(1) *ₑ V(2) *ₑ V(3) -ₑ V(4) *ₑ V(4))) (by decide)
    have hR : (n - 1) * (n - 1) * ((2 * q - p) * ((2 * n * n + 1) * p - 2 * (n - 1) * (n - 1) * q))
      = (n - 1) * (n - 1) * (2 * q - p) * ((2 * n * n + 1) * p - 2 * (n - 1) * (n - 1) * q) := by
      rw [← Int.mul_assoc]
    rw [hL, hmul, hR]
  have hsplit :
      (4 * q * q * n * n * (n + 2) * (n + 2)) * (s * s)
      + (4 * q * q * (n + 2) * (n + 2)) * (X * X)
      + C1 * (Y * Y)
      + 2 * (-4 * q * q * n * (n + 2) * (n + 2)) * (s * X)
      + 2 * (2 * q * n * (n - 1) * (n + 2) * (2 * p * n + p - 2 * q * n + 2 * q)) * (s * Y)
      + 2 * (-2 * q * (n - 1) * (n + 2) * (2 * p * n + p - 2 * q * n + 2 * q)) * (X * Y)
    = (A * (n * s - X) + B * Y) * (A * (n * s - X) + B * Y) + (C1 - B * B) * (Y * Y) := by
    dsimp only [A, B]
    let e2 : Nat → Int := fun | 0 => q | 1 => n + 2 | 2 => n | 3 => s | 4 => X | 5 => (n - 1) * (2 * p * n + p - 2 * q * n + 2 * q) | 6 => Y | _ => C1
    have ht1 : 4 * q * q * n * n * (n + 2) * (n + 2) = (2 * q * (n + 2)) * (2 * q * (n + 2)) * n * n :=
      eq_of_norm_eq e2 (K(4) *ₑ V(0) *ₑ V(0) *ₑ V(2) *ₑ V(2) *ₑ V(1) *ₑ V(1)) ((K(2) *ₑ V(0) *ₑ V(1)) *ₑ (K(2) *ₑ V(0) *ₑ V(1)) *ₑ V(2) *ₑ V(2)) (by decide)
    have ht2 : 4 * q * q * (n + 2) * (n + 2) = (2 * q * (n + 2)) * (2 * q * (n + 2)) :=
      eq_of_norm_eq e2 (K(4) *ₑ V(0) *ₑ V(0) *ₑ V(1) *ₑ V(1)) ((K(2) *ₑ V(0) *ₑ V(1)) *ₑ (K(2) *ₑ V(0) *ₑ V(1))) (by decide)
    have ht3 : 2 * (-4 * q * q * n * (n + 2) * (n + 2)) = -(2 * ((2 * q * (n + 2)) * (2 * q * (n + 2)) * n)) :=
      eq_of_norm_eq e2 (K(2) *ₑ (K(-4) *ₑ V(0) *ₑ V(0) *ₑ V(2) *ₑ V(1) *ₑ V(1))) (-ₑ(K(2) *ₑ ((K(2) *ₑ V(0) *ₑ V(1)) *ₑ (K(2) *ₑ V(0) *ₑ V(1)) *ₑ V(2)))) (by decide)
    have ht4 : 2 * q * n * (n - 1) * (n + 2) * (2 * p * n + p - 2 * q * n + 2 * q) = (2 * q * (n + 2)) * n * ((n - 1) * (2 * p * n + p - 2 * q * n + 2 * q)) := by
      let e3 : Nat → Int := fun | 0 => q | 1 => n | 2 => n - 1 | 3 => n + 2 | _ => 2 * p * n + p - 2 * q * n + 2 * q
      exact eq_of_norm_eq e3 (K(2) *ₑ V(0) *ₑ V(1) *ₑ V(2) *ₑ V(3) *ₑ V(4)) ((K(2) *ₑ V(0) *ₑ V(3)) *ₑ V(1) *ₑ (V(2) *ₑ V(4))) (by decide)
    have ht5 : -2 * q * (n - 1) * (n + 2) * (2 * p * n + p - 2 * q * n + 2 * q) = -((2 * q * (n + 2)) * ((n - 1) * (2 * p * n + p - 2 * q * n + 2 * q))) := by
      let e3 : Nat → Int := fun | 0 => q | 1 => n - 1 | 2 => n + 2 | _ => 2 * p * n + p - 2 * q * n + 2 * q
      exact eq_of_norm_eq e3 (K(-2) *ₑ V(0) *ₑ V(1) *ₑ V(2) *ₑ V(3)) (-ₑ((K(2) *ₑ V(0) *ₑ V(2)) *ₑ (V(1) *ₑ V(3)))) (by decide)
    rw [ht1, ht2, ht3, ht4, ht5]
    let e1 : Nat → Int := fun | 0 => 2 * q * (n + 2) | 1 => n | 2 => s | 3 => X
                              | 4 => (n - 1) * (2 * p * n + p - 2 * q * n + 2 * q) | 5 => Y | _ => C1
    exact eq_of_norm_eq e1
      (V(0) *ₑ V(0) *ₑ V(1) *ₑ V(1) *ₑ (V(2) *ₑ V(2))
       +ₑ V(0) *ₑ V(0) *ₑ (V(3) *ₑ V(3))
       +ₑ V(6) *ₑ (V(5) *ₑ V(5))
       +ₑ (-ₑ(K(2) *ₑ (V(0) *ₑ V(0) *ₑ V(1)))) *ₑ (V(2) *ₑ V(3))
       +ₑ K(2) *ₑ (V(0) *ₑ V(1) *ₑ V(4)) *ₑ (V(2) *ₑ V(5))
       +ₑ K(2) *ₑ (-ₑ(V(0) *ₑ V(4))) *ₑ (V(3) *ₑ V(5)))
      ((V(0) *ₑ (V(1) *ₑ V(2) -ₑ V(3)) +ₑ V(4) *ₑ V(5))
        *ₑ (V(0) *ₑ (V(1) *ₑ V(2) -ₑ V(3)) +ₑ V(4) *ₑ V(5))
       +ₑ (V(6) -ₑ V(4) *ₑ V(4)) *ₑ (V(5) *ₑ V(5))) (by decide)
  rw [hsplit, hC]

theorem tsallis_rank2_sos_nonneg (n p q s X Y : Int)
    (h_hi : p ≤ 2 * q)
    (h_lo : 2 * (n - 1) * (n - 1) * q ≤ (2 * n * n + 1) * p) :
    0 ≤ qBdryLHS n p q s X Y := by
  rw [tsallis_rank2_sos_identity]
  unfold qBdryRHS
  have h1 : 0 ≤ 2 * q - p := by omega
  have h2 : 0 ≤ (2 * n * n + 1) * p - 2 * (n - 1) * (n - 1) * q := by omega
  have hc : 0 ≤ (n - 1) * (n - 1) * (2 * q - p) * ((2 * n * n + 1) * p - 2 * (n - 1) * (n - 1) * q) :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg (n - 1)) h1) h2
  exact Int.add_nonneg (sq_nonneg _) (mul_sq_nonneg hc Y)

/-! ## 3. Exact `alpha = 3` Bochner-Tangential SOS Identity & `n <= 4` Rényi Threshold (Theorem 2) -/

def qAlpha3LHS (n s X Y : Int) : Int :=
  2 * n * n * (s * s)
    + 2 * n * (2 * n - 1) * (X * X)
    + 6 * n * (n - 1) * (Y * Y)
    - 4 * n * (s * X)
    + 4 * n * (n - 1) * (s * Y)
    + 8 * n * (n - 1) * (X * Y)

def qAlpha3RHS (n s X Y : Int) : Int :=
  2 * ((n * s - X + (n - 1) * Y) * (n * s - X + (n - 1) * Y))
    + 2 * (n - 1) * (2 * n + 1) * ((X + Y) * (X + Y))

theorem alpha3_sos_identity (n s X Y : Int) :
    qAlpha3LHS n s X Y = qAlpha3RHS n s X Y := by
  unfold qAlpha3LHS qAlpha3RHS
  let env : Nat → Int := fun | 0 => n | 1 => s | 2 => X | _ => Y
  let en := V(0); let es := V(1); let eX := V(2); let eY := V(3)
  exact eq_of_norm_eq env
    (K(2) *ₑ en *ₑ en *ₑ (es *ₑ es) +ₑ K(2) *ₑ en *ₑ (K(2) *ₑ en -ₑ K(1)) *ₑ (eX *ₑ eX)
     +ₑ K(6) *ₑ en *ₑ (en -ₑ K(1)) *ₑ (eY *ₑ eY) -ₑ K(4) *ₑ en *ₑ (es *ₑ eX)
     +ₑ K(4) *ₑ en *ₑ (en -ₑ K(1)) *ₑ (es *ₑ eY) +ₑ K(8) *ₑ en *ₑ (en -ₑ K(1)) *ₑ (eX *ₑ eY))
    (K(2) *ₑ ((en *ₑ es -ₑ eX +ₑ (en -ₑ K(1)) *ₑ eY) *ₑ (en *ₑ es -ₑ eX +ₑ (en -ₑ K(1)) *ₑ eY))
     +ₑ K(2) *ₑ (en -ₑ K(1)) *ₑ (K(2) *ₑ en +ₑ K(1)) *ₑ ((eX +ₑ eY) *ₑ (eX +ₑ eY))) (by decide)

theorem alpha3_sos_nonneg (n s X Y : Int) (hn : 2 ≤ n) :
    0 ≤ qAlpha3LHS n s X Y := by
  rw [alpha3_sos_identity]
  unfold qAlpha3RHS
  have h1 : 0 ≤ 2 * (n - 1) * (2 * n + 1) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  exact Int.add_nonneg (mul_sq_nonneg (by omega) _) (mul_sq_nonneg h1 _)

theorem alpha3_renyi_surplus (n : Int) :
    8 * (2 * n + 1) - 18 * n = 2 * (4 - n) := by
  omega

theorem alpha3_renyi_beta_nonneg_iff (n : Int) :
    0 ≤ 8 * (2 * n + 1) - 18 * n ↔ n ≤ 4 :=
  ⟨fun h => by omega, fun h => by omega⟩

/-! ## 4. Unified `[1, 3]` SOS Matrix Minors & Dimensions `n = 2, 3, 4` Rényi Concavity (Theorems 1 & 2) -/

theorem unified_det3_num_nonneg (n p q : Int) (hn : 2 ≤ n) (hq : 0 < q)
    (h1 : q ≤ p) (h3 : p ≤ 3 * q) :
    0 ≤ (3 * q - p) * ((p - q) * n + q) * ((p - q) * (n - 1) + 2 * q) := by
  have ha : 0 ≤ 3 * q - p := by omega
  have hpq : 0 ≤ p - q := by omega
  have hb : 0 ≤ (p - q) * n + q := by
    have := Int.mul_nonneg hpq (show 0 ≤ n by omega); omega
  have hc : 0 ≤ (p - q) * (n - 1) + 2 * q := by
    have := Int.mul_nonneg hpq (show 0 ≤ n - 1 by omega); omega
  exact Int.mul_nonneg (Int.mul_nonneg ha hb) hc

theorem unified_denom_pos (n p q : Int) (hn : 2 ≤ n) (hq : 0 < q)
    (h1 : q ≤ p) (h3 : p ≤ 3 * q) :
    0 < (4 * p - 3 * q) * n + 4 * (3 * q - p) := by
  have h4p : q ≤ 4 * p - 3 * q := by omega
  have hstep1 : q * 2 ≤ q * n := Int.mul_le_mul_of_nonneg_left hn (by omega)
  have hstep2 : q * n ≤ (4 * p - 3 * q) * n := Int.mul_le_mul_of_nonneg_right h4p (by omega)
  omega

theorem dim2_beta_mid_pos (p q : Int) (hq : 0 < q) (h1 : q ≤ p) (h3 : p ≤ 3 * q) :
    0 < 9 * q * q + 6 * p * q - p * p := by
  have id_eq : 9 * q * q + 6 * p * q - p * p = 18 * q * q - (3 * q - p) * (3 * q - p) := by
    let env : Nat → Int := fun | 0 => p | _ => q
    exact eq_of_norm_eq env
      (K(9) *ₑ V(1) *ₑ V(1) +ₑ K(6) *ₑ V(0) *ₑ V(1) -ₑ V(0) *ₑ V(0))
      (K(18) *ₑ V(1) *ₑ V(1) -ₑ (K(3) *ₑ V(1) -ₑ V(0)) *ₑ (K(3) *ₑ V(1) -ₑ V(0))) (by decide)
  rw [id_eq]
  have ht0 : 0 ≤ 3 * q - p := by omega
  have ht2 : 3 * q - p ≤ 2 * q := by omega
  have hsq : (3 * q - p) * (3 * q - p) ≤ (2 * q) * (2 * q) := Int.mul_le_mul ht2 ht2 ht0 (by omega)
  have hqq : 0 < q * q := Int.mul_pos hq hq
  have h4 : (2 * q) * (2 * q) = 4 * (q * q) := by
    let env : Nat → Int := fun _ => q
    exact eq_of_norm_eq env ((K(2) *ₑ V(0)) *ₑ (K(2) *ₑ V(0))) (K(4) *ₑ (V(0) *ₑ V(0))) (by decide)
  have h18 : 18 * q * q = 18 * (q * q) := Int.mul_assoc 18 q q
  omega

theorem dim3_beta_mid_pos (p q : Int) (hq : 0 < q) (h1 : q ≤ p) (h3 : p ≤ 3 * q) :
    0 < 9 * q * q + 48 * p * q - 11 * p * p := by
  let t := 3 * q - p
  have id_eq : 9 * q * q + 48 * p * q - 11 * p * p = 54 * q * q + 18 * q * t - 11 * (t * t) := by
    dsimp only [t]
    let env : Nat → Int := fun | 0 => p | _ => q
    exact eq_of_norm_eq env
      (K(9) *ₑ V(1) *ₑ V(1) +ₑ K(48) *ₑ V(0) *ₑ V(1) -ₑ K(11) *ₑ V(0) *ₑ V(0))
      (K(54) *ₑ V(1) *ₑ V(1) +ₑ K(18) *ₑ V(1) *ₑ (K(3) *ₑ V(1) -ₑ V(0))
       -ₑ K(11) *ₑ ((K(3) *ₑ V(1) -ₑ V(0)) *ₑ (K(3) *ₑ V(1) -ₑ V(0)))) (by decide)
  rw [id_eq]
  have ht0 : 0 ≤ t := by omega
  have ht2 : t ≤ 2 * q := by omega
  have hsq : t * t ≤ (2 * q) * (2 * q) := Int.mul_le_mul ht2 ht2 ht0 (by omega)
  have hqq : 0 < q * q := Int.mul_pos hq hq
  have hqt : 0 ≤ q * t := Int.mul_nonneg (by omega) ht0
  have h4 : (2 * q) * (2 * q) = 4 * (q * q) := by
    let env : Nat → Int := fun _ => q
    exact eq_of_norm_eq env ((K(2) *ₑ V(0)) *ₑ (K(2) *ₑ V(0))) (K(4) *ₑ (V(0) *ₑ V(0))) (by decide)
  have h54 : 54 * q * q = 54 * (q * q) := Int.mul_assoc 54 q q
  have h18 : 18 * q * t = 18 * (q * t) := Int.mul_assoc 18 q t
  omega

theorem dim4_beta_mid_nonneg (p q : Int) (_hq : 0 < q) (h1 : q ≤ p) (h3 : p ≤ 3 * q) :
    0 ≤ (3 * q - p) * (17 * p - 3 * q) :=
  Int.mul_nonneg (by omega) (by omega)

/-! ## 5. Dimension `n = 1` Exact Quadratic SOS & Standard Bochner Discriminants (Theorem 5) -/

theorem dim1_sos_discriminant_identity (p q : Int) :
    (2 * p - 12 * q) * (2 * p - 12 * q) - 36 * ((p - 2 * q) * (p - 2 * q)) =
      32 * p * (3 * q - p) := by
  let env : Nat → Int := fun | 0 => p | _ => q
  exact eq_of_norm_eq env
    ((K(2) *ₑ V(0) -ₑ K(12) *ₑ V(1)) *ₑ (K(2) *ₑ V(0) -ₑ K(12) *ₑ V(1))
     -ₑ K(36) *ₑ ((V(0) -ₑ K(2) *ₑ V(1)) *ₑ (V(0) -ₑ K(2) *ₑ V(1))))
    (K(32) *ₑ V(0) *ₑ (K(3) *ₑ V(1) -ₑ V(0))) (by decide)

theorem dim1_wyg_root_identity (p q : Int) :
    (3 * q - 2 * p) * (3 * q - 2 * p) - 32 * p * (3 * q - p) =
      9 * (4 * p * p - 12 * p * q + q * q) := by
  let env : Nat → Int := fun | 0 => p | _ => q
  exact eq_of_norm_eq env
    ((K(3) *ₑ V(1) -ₑ K(2) *ₑ V(0)) *ₑ (K(3) *ₑ V(1) -ₑ K(2) *ₑ V(0))
     -ₑ K(32) *ₑ V(0) *ₑ (K(3) *ₑ V(1) -ₑ V(0)))
    (K(9) *ₑ (K(4) *ₑ V(0) *ₑ V(0) -ₑ K(12) *ₑ V(0) *ₑ V(1) +ₑ V(1) *ₑ V(1))) (by decide)

theorem std_bochner_discriminant_identity (n p q : Int) :
    ((p - 2 * q) * n - 4 * q) * ((p - 2 * q) * n - 4 * q)
      - (n + 8) * n * ((p - 2 * q) * (p - 2 * q)) =
      16 * q * q - 8 * n * (p - 2 * q) * (p - q) := by
  let env : Nat → Int := fun | 0 => n | 1 => p | _ => q
  exact eq_of_norm_eq env
    (((V(1) -ₑ K(2) *ₑ V(2)) *ₑ V(0) -ₑ K(4) *ₑ V(2)) *ₑ ((V(1) -ₑ K(2) *ₑ V(2)) *ₑ V(0) -ₑ K(4) *ₑ V(2))
     -ₑ (V(0) +ₑ K(8)) *ₑ V(0) *ₑ ((V(1) -ₑ K(2) *ₑ V(2)) *ₑ (V(1) -ₑ K(2) *ₑ V(2))))
    (K(16) *ₑ V(2) *ₑ V(2) -ₑ K(8) *ₑ V(0) *ₑ (V(1) -ₑ K(2) *ₑ V(2)) *ₑ (V(1) -ₑ V(2))) (by decide)

/-! ## 6. Non-Asymptotic All-Positive-Coefficient SOS Certificate for `n >= 4` (Theorem 5) -/

def sosDet3Cleared (t v : Int) : Int :=
  let s := 2 + t
  let D := (s + 3) * (1 + v)
  let c0 := 128 * s ^ 3 - 256 * s + 128
  let c1 := 32 * s ^ 4 + 80 * s ^ 2 - 320 * s + 192
  let c2 := 24 * s ^ 4 - 8 * s ^ 3 + 56 * s ^ 2 - 64 * s
  let c3 := 5 * s ^ 4 + 4 * s ^ 2
  c0 * D ^ 3 - 4 * c1 * D ^ 2 - 16 * c2 * D - 64 * c3

theorem sos_det3_cleared_pos (t v : Int) (ht : 0 ≤ t) (hv : 0 ≤ v) :
    0 < sosDet3Cleared t v := by
  unfold sosDet3Cleared
  let env : Nat → Int := fun | 0 => t | _ => v
  have henv : ∀ i, 0 ≤ env i := fun i => by cases i with | zero => exact ht | succ _ => exact hv
  let es := K(2) +ₑ V(0)
  let eD := (es +ₑ K(3)) *ₑ (K(1) +ₑ V(1))
  let ec0 := K(128) *ₑ (es ^ₑ 3) -ₑ K(256) *ₑ es +ₑ K(128)
  let ec1 := K(32) *ₑ (es ^ₑ 4) +ₑ K(80) *ₑ (es ^ₑ 2) -ₑ K(320) *ₑ es +ₑ K(192)
  let ec2 := K(24) *ₑ (es ^ₑ 4) -ₑ K(8) *ₑ (es ^ₑ 3) +ₑ K(56) *ₑ (es ^ₑ 2) -ₑ K(64) *ₑ es
  let ec3 := K(5) *ₑ (es ^ₑ 4) +ₑ K(4) *ₑ (es ^ₑ 2)
  let e := ec0 *ₑ (eD ^ₑ 3) -ₑ K(4) *ₑ ec1 *ₑ (eD ^ₑ 2) -ₑ K(16) *ₑ ec2 *ₑ eD -ₑ K(64) *ₑ ec3
  exact eval_pos_of_norm env henv e (by decide) (by decide)

theorem sos_beta_factors_pos (t v : Int) (ht : 0 ≤ t) (hv : 0 ≤ v) :
    0 < (4 * (2 + t) - 4) * ((5 + t) * (1 + v)) - 4 * ((2 + t) ^ 2 - 3 * (2 + t)) ∧
    0 < 4 * ((2 + t) ^ 2 + 3 * (2 + t)) + (12 * (2 + t) - 4) * ((5 + t) * (1 + v)) := by
  let env : Nat → Int := fun | 0 => t | _ => v
  have henv : ∀ i, 0 ≤ env i := fun i => by cases i with | zero => exact ht | succ _ => exact hv
  let e1 := (K(4) *ₑ (K(2) +ₑ V(0)) -ₑ K(4)) *ₑ ((K(5) +ₑ V(0)) *ₑ (K(1) +ₑ V(1)))
            -ₑ K(4) *ₑ ((K(2) +ₑ V(0)) ^ₑ 2 -ₑ K(3) *ₑ (K(2) +ₑ V(0)))
  let e2 := K(4) *ₑ ((K(2) +ₑ V(0)) ^ₑ 2 +ₑ K(3) *ₑ (K(2) +ₑ V(0)))
            +ₑ (K(12) *ₑ (K(2) +ₑ V(0)) -ₑ K(4)) *ₑ ((K(5) +ₑ V(0)) *ₑ (K(1) +ₑ V(1)))
  exact ⟨eval_pos_of_norm env henv e1 (by decide) (by decide), eval_pos_of_norm env henv e2 (by decide) (by decide)⟩

/-! ## 7. Student-t Vertex Vanishing, Integrability Margin, and Two-Scale Dilution (Theorems 1 & 2) -/

theorem student_t_vertex_vanishing (n : Int) :
    let p := 2 * (n - 1) * (n - 1)
    let q := 2 * n * n + 1
    let m_num := 2 * n * n + 1
    let m_den := n - 1
    (p * p * n - p * q * n + 2 * p * q) * (m_num * m_num)
      + (4 * p * q * n + 2 * p * q - 4 * q * q * n + 4 * q * q) * (m_num * m_den)
      + (2 * n + 4) * (q * q) * (m_den * m_den) = 0 := by
  let env : Nat → Int := fun _ => n
  let en := V(0)
  let ep := K(2) *ₑ (en -ₑ K(1)) *ₑ (en -ₑ K(1))
  let eq := K(2) *ₑ en *ₑ en +ₑ K(1)
  let emn := K(2) *ₑ en *ₑ en +ₑ K(1)
  let emd := en -ₑ K(1)
  let lhs :=
    (ep *ₑ ep *ₑ en -ₑ ep *ₑ eq *ₑ en +ₑ K(2) *ₑ ep *ₑ eq) *ₑ (emn *ₑ emn)
    +ₑ (K(4) *ₑ ep *ₑ eq *ₑ en +ₑ K(2) *ₑ ep *ₑ eq -ₑ K(4) *ₑ eq *ₑ eq *ₑ en +ₑ K(4) *ₑ eq *ₑ eq) *ₑ (emn *ₑ emd)
    +ₑ (K(2) *ₑ en +ₑ K(4)) *ₑ (eq *ₑ eq) *ₑ (emd *ₑ emd)
  exact eq_of_norm_eq env lhs K(0) (by decide)

theorem student_t_integrability_margin (n : Int) (hn : 2 ≤ n) :
    0 < 4 * (n - 1) * (2 * n * n + 1) - n * (2 * n * n + 1) := by
  have id_eq : 4 * (n - 1) * (2 * n * n + 1) - n * (2 * n * n + 1) =
      (3 * n - 4) * (2 * n * n + 1) := by
    let env : Nat → Int := fun _ => n
    exact eq_of_norm_eq env
      (K(4) *ₑ (V(0) -ₑ K(1)) *ₑ (K(2) *ₑ V(0) *ₑ V(0) +ₑ K(1)) -ₑ V(0) *ₑ (K(2) *ₑ V(0) *ₑ V(0) +ₑ K(1)))
      ((K(3) *ₑ V(0) -ₑ K(4)) *ₑ (K(2) *ₑ V(0) *ₑ V(0) +ₑ K(1))) (by decide)
  rw [id_eq]
  have ha : 0 < 3 * n - 4 := by omega
  have hb : 0 < 2 * n * n + 1 := by
    have hsq := sq_nonneg n
    have h2 : 2 * n * n = 2 * (n * n) := Int.mul_assoc 2 n n
    omega
  exact Int.mul_pos ha hb

theorem two_scale_dilution_lemma (T C lam_num lam_den : Int)
    (h_lam_pos : 0 < lam_num)
    (h_small : lam_num * C < lam_den * (-T)) :
    lam_num * (lam_den * T + lam_num * C) < 0 := by
  have hneg : lam_den * T + lam_num * C < 0 := by
    have : lam_den * (-T) = -(lam_den * T) := Int.mul_neg lam_den T
    omega
  have hpos : 0 < lam_num * (-(lam_den * T + lam_num * C)) :=
    Int.mul_pos h_lam_pos (by omega)
  rw [Int.mul_neg] at hpos
  omega

/-! ## 8. Barenblatt Counterexamples: `alpha = 3, n = 32` vs `n = 31`, High-Dim Limit & Upper Bound (Theorems 4 & 5) -/

def barenblattRenyiNum (a n m : Int) : Int :=
  2 * a ^ 3 * m ^ 4
  - a ^ 3 * m ^ 3 * n
  - 2 * a ^ 3 * m ^ 3
  + 2 * a ^ 2 * m ^ 3 * n
  - 8 * a ^ 2 * m ^ 3
  + 4 * a ^ 2 * m ^ 2 * n
  + 8 * a ^ 2 * m ^ 2
  - 6 * a * m ^ 2 * n
  + 10 * a * m ^ 2
  - 5 * a * m * n
  - 10 * a * m
  + m * n ^ 2
  + 6 * m * n
  - 4 * m
  - n ^ 2
  + 4

theorem barenblatt_alpha3_dim32_witness :
    barenblattRenyiNum 3 32 4 = -36 := by
  decide

theorem barenblatt_alpha3_dim31_pos (x : Int) (hx : 0 ≤ x) :
    0 < 15625 * (54 * x ^ 3 - 189 * x ^ 2 - 231 * x + 969) := by
  have id_eq : 15625 * (54 * x ^ 3 - 189 * x ^ 2 - 231 * x + 969) =
      (1350 * x + 2943) * ((25 * x - 71) * (25 * x - 71)) + 32925 * x + 304962 := by
    let env : Nat → Int := fun _ => x
    exact eq_of_norm_eq env
      (K(15625) *ₑ (K(54) *ₑ (V(0) ^ₑ 3) -ₑ K(189) *ₑ (V(0) ^ₑ 2) -ₑ K(231) *ₑ V(0) +ₑ K(969)))
      ((K(1350) *ₑ V(0) +ₑ K(2943)) *ₑ ((K(25) *ₑ V(0) -ₑ K(71)) *ₑ (K(25) *ₑ V(0) -ₑ K(71)))
       +ₑ K(32925) *ₑ V(0) +ₑ K(304962)) (by decide)
  rw [id_eq]
  have h1 : 0 ≤ (1350 * x + 2943) * ((25 * x - 71) * (25 * x - 71)) :=
    mul_sq_nonneg (by omega) (25 * x - 71)
  omega

theorem barenblatt_high_dim_leading_identity (a c n : Int) :
    2 * c ^ 4 * n ^ 4 - a * c ^ 3 * n ^ 4 + 2 * c ^ 3 * n ^ 4 =
      c ^ 3 * n ^ 4 * (2 * c + 2 - a) := by
  let env : Nat → Int := fun | 0 => a | 1 => c | _ => n
  exact eq_of_norm_eq env
    (K(2) *ₑ (V(1) ^ₑ 4) *ₑ (V(2) ^ₑ 4) -ₑ V(0) *ₑ (V(1) ^ₑ 3) *ₑ (V(2) ^ₑ 4) +ₑ K(2) *ₑ (V(1) ^ₑ 3) *ₑ (V(2) ^ₑ 4))
    ((V(1) ^ₑ 3) *ₑ (V(2) ^ₑ 4) *ₑ (K(2) *ₑ V(1) +ₑ K(2) -ₑ V(0))) (by decide)

def negBarenblattCleared (t w : Int) : Int :=
  let r := 3 + t;
  let A := 2 * r ^ 2 + 3 * r + 3 + w * r ^ 2;
  -(A ^ 3 * r ^ 2 - A ^ 3 * r ^ 3 - 2 * A ^ 3
    + 2 * A ^ 2 * r ^ 5 - 8 * A ^ 2 * r ^ 2 + 8 * A ^ 2 * r ^ 3 + 16 * A ^ 2
    - 12 * A * r ^ 5 + 20 * A * r ^ 2 - 20 * A * r ^ 3 - 40 * A
    + 4 * r ^ 8 + 24 * r ^ 5 - 16 * r ^ 2 - 8 * r ^ 6 + 32)

set_option maxRecDepth 4096 in
theorem barenblatt_upper_cleared_pos (t w : Int) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    0 < negBarenblattCleared t w := by
  unfold negBarenblattCleared
  let env : Nat → Int := fun | 0 => t | _ => w
  have henv : ∀ i, 0 ≤ env i := fun i => by cases i with | zero => exact ht | succ _ => exact hw
  let er := K(3) +ₑ V(0)
  let eA := K(2) *ₑ (er ^ₑ 2) +ₑ K(3) *ₑ er +ₑ K(3) +ₑ V(1) *ₑ (er ^ₑ 2)
  let e :=
    -ₑ((eA ^ₑ 3) *ₑ (er ^ₑ 2) -ₑ (eA ^ₑ 3) *ₑ (er ^ₑ 3) -ₑ K(2) *ₑ (eA ^ₑ 3)
      +ₑ K(2) *ₑ (eA ^ₑ 2) *ₑ (er ^ₑ 5) -ₑ K(8) *ₑ (eA ^ₑ 2) *ₑ (er ^ₑ 2) +ₑ K(8) *ₑ (eA ^ₑ 2) *ₑ (er ^ₑ 3) +ₑ K(16) *ₑ (eA ^ₑ 2)
      -ₑ K(12) *ₑ eA *ₑ (er ^ₑ 5) +ₑ K(20) *ₑ eA *ₑ (er ^ₑ 2) -ₑ K(20) *ₑ eA *ₑ (er ^ₑ 3) -ₑ K(40) *ₑ eA
      +ₑ K(4) *ₑ (er ^ₑ 8) +ₑ K(24) *ₑ (er ^ₑ 5) -ₑ K(16) *ₑ (er ^ₑ 2) -ₑ K(8) *ₑ (er ^ₑ 6) +ₑ K(32))
  exact eval_pos_of_norm env henv e (by decide) (by decide)

/-! ## 9. Unique Shannon Rigidity Leading Sign Theorems (Theorem 3) -/

theorem shannon_rigidity_platykurtic_pos (p q : Int) (h : q < p) :
    0 < -(1 * 1 - 3) * (p - q) := by
  omega

theorem shannon_rigidity_leptokurtic_pos (p q : Int) (h : p < q) :
    0 < -(2 * 2 - 3) * (p - q) := by
  omega

theorem shannon_rigidity_unique_zero (p q : Int) :
    (-(1 * 1 - 3) * (p - q) ≤ 0 ∧ -(2 * 2 - 3) * (p - q) ≤ 0) ↔ p = q :=
  ⟨fun ⟨h1, h2⟩ => by omega, fun h => ⟨by omega, by omega⟩⟩

theorem beta_star_cliff_exact (n : Int) :
    n * ((2 * n ^ 2 + 1) - 2 * (n - 1) ^ 2) = n * (4 * n - 1) := by
  let env : Nat → Int := fun _ => n
  let en := V(0)
  let lhs := en *ₑ ((K(2) *ₑ (en ^ₑ 2) +ₑ K(1)) -ₑ K(2) *ₑ ((en -ₑ K(1)) ^ₑ 2))
  let rhs := en *ₑ (K(4) *ₑ en -ₑ K(1))
  exact eq_of_norm_eq env lhs rhs (by decide)

end RenyiTsallisHeat

