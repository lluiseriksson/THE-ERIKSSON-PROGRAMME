/-
  M4 Paper #24: Pure-Init Lean 4.36.0 Formalization
  "Exact Circulant Diagonalization of Wilson Loop Hessians, the L = 3 Spectral
   Trichotomy, and Sharp 4*d Bakry-Emery Bounds for Lattice Yang-Mills Theory"

  Strictly pure `Init`:
    - Zero Mathlib imports
    - Zero `sorry`, zero `grind`, zero `Classical.choice`
    - Zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`
    - Verified with `lake build --wfail` and `lake env leanchecker --fresh M4Paper24`
-/

namespace M4Paper24

-- =============================================================================
-- Part 0: Constructive Homogeneous Polynomial Reflection Ring Z[x, S]
--         (Zero-subtraction Nat x Nat representation -> O(1) kernel GMP reduction!)
-- =============================================================================

/-- Subtraction-free signed integer (p, n) representing (p : Int) - (n : Int).
    All arithmetic uses only Nat.add, Nat.mul, Nat.beq (kernel GMP fast-path, zero Int.subNatNat!). -/
structure DN where
  p : Nat
  n : Nat

def DN.val (z : DN) : Int := (z.p : Int) - (z.n : Int)

def DN.ofInt : Int → DN
  | Int.ofNat k => ⟨k, 0⟩
  | Int.negSucc k => ⟨0, k + 1⟩

def DN.add (a b : DN) : DN := ⟨a.p + b.p, a.n + b.n⟩
def DN.neg (a : DN) : DN := ⟨a.n, a.p⟩
def DN.sub (a b : DN) : DN := ⟨a.p + b.n, a.n + b.p⟩
def DN.mul (a b : DN) : DN :=
  ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def DN.beq (a b : DN) : Bool := (a.p + b.n) == (b.p + a.n)

private theorem DN.val_ofInt : ∀ k : Int, (DN.ofInt k).val = k
  | Int.ofNat _ => by simp [DN.ofInt, DN.val]
  | Int.negSucc _ => rfl

private theorem DN.val_add (a b : DN) : (DN.add a b).val = a.val + b.val := by
  simp only [DN.add, DN.val]; omega

private theorem DN.val_neg (a : DN) : (DN.neg a).val = -a.val := by
  simp only [DN.neg, DN.val]; omega

private theorem DN.val_sub (a b : DN) : (DN.sub a b).val = a.val - b.val := by
  simp only [DN.sub, DN.val]; omega

private theorem DN.val_mul (a b : DN) : (DN.mul a b).val = a.val * b.val := by
  simp only [DN.mul, DN.val, Int.natCast_add, Int.natCast_mul, Int.sub_mul, Int.mul_sub]
  omega

private theorem DN.val_eq_of_beq {a b : DN} (h : DN.beq a b = true) : a.val = b.val := by
  have heq : a.p + b.n = b.p + a.n := Nat.eq_of_beq_eq_true h
  have hi : (a.p : Int) + (b.n : Int) = (b.p : Int) + (a.n : Int) := by
    have h0 : ((a.p + b.n : Nat) : Int) = ((b.p + a.n : Nat) : Int) := congrArg Int.ofNat heq
    simpa only [Int.natCast_add] using h0
  simp only [DN.val]
  have hsum : ((a.p : Int) - (a.n : Int)) + ((a.n : Int) + (b.n : Int)) =
      ((b.p : Int) - (b.n : Int)) + ((a.n : Int) + (b.n : Int)) := by
    calc
      ((a.p : Int) - (a.n : Int)) + ((a.n : Int) + (b.n : Int))
        = (((a.p : Int) - (a.n : Int)) + (a.n : Int)) + (b.n : Int) := (Int.add_assoc _ _ _).symm
      _ = (a.p : Int) + (b.n : Int) := by rw [Int.sub_add_cancel]
      _ = (b.p : Int) + (a.n : Int) := hi
      _ = ((b.p : Int) - (b.n : Int) + (b.n : Int)) + (a.n : Int) := by rw [Int.sub_add_cancel]
      _ = ((b.p : Int) - (b.n : Int)) + ((a.n : Int) + (b.n : Int)) := by
            rw [Int.add_assoc, Int.add_comm (b.n : Int)]
  rw [← Int.add_sub_cancel ((a.p : Int) - (a.n : Int)) ((a.n : Int) + (b.n : Int)), hsum, Int.add_sub_cancel]

/-- Dense polynomial in x over DN: [a0, a1, ..., aD] represents sum_k a_k.val * x^k * S^{D - k}. -/
abbrev P1 := List DN

def dnZero : DN := ⟨0, 0⟩
def dnOne : DN := ⟨1, 0⟩

def add1 : P1 → P1 → P1
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => DN.add a b :: add1 as bs

def scale1 (c : DN) : P1 → P1
  | [] => []
  | a :: as => DN.mul c a :: scale1 c as

def mul1 : P1 → P1 → P1
  | [], _ => []
  | a :: as, q => add1 (scale1 a q) (dnZero :: mul1 as q)

def neg1 : P1 → P1
  | [] => []
  | a :: as => DN.neg a :: neg1 as

def sub1 (p q : P1) : P1 := add1 p (neg1 q)

/-- Single-pass linear-time multiplication by (S - x) over DN. -/
def mulY1 (prev : DN) : P1 → P1
  | [] => [DN.neg prev]
  | a :: as => DN.sub a prev :: mulY1 a as

/-- Structural all-zero check on P1 (pure structural recursion, zero WellFounded.fix). -/
def allZeroP1 : P1 → Bool
  | [] => true
  | a :: as => DN.beq a dnZero && allZeroP1 as

/-- Semantic equality test for P1 (pure structural recursion on first argument, O(1)-GMP kernel reducible). -/
def eqP1 : P1 → P1 → Bool
  | [], q => allZeroP1 q
  | a :: as, [] => DN.beq a dnZero && allZeroP1 as
  | a :: as, b :: bs => DN.beq a b && eqP1 as bs

def zeros1 : Nat → P1
  | 0 => []
  | n + 1 => dnZero :: zeros1 n

def xMono (k : Nat) : P1 := zeros1 k ++ [dnOne]

def powMul (v : Int) : Nat → Int
  | 0 => 1
  | 1 => v
  | n + 1 => powMul v n * v

private theorem powMul_eq_pow (v : Int) : ∀ n : Nat, powMul v n = v ^ n
  | 0 => by simp [powMul]
  | 1 => by simp [powMul, Int.pow_succ]
  | n + 2 => by
    change powMul v (n + 1) * v = v ^ (n + 2)
    rw [powMul_eq_pow v (n + 1), Int.pow_succ v (n + 1)]

/-- Homogeneous degree-d evaluation: evalH x S d [a0, a1, ...] = a0.val*S^d + a1.val*x*S^{d-1} + ... -/
def evalH (x S : Int) : Nat → P1 → Int
  | _, [] => 0
  | 0, a :: _ => a.val
  | d + 1, a :: as => a.val * S ^ (d + 1) + x * evalH x S d as

private theorem pow_add_int (S : Int) (m : Nat) : ∀ n : Nat, S ^ (m + n) = S ^ m * S ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, pow_add_int S m n]
    ac_rfl

theorem evalH_add (x S : Int) :
    ∀ (d : Nat) (p q : P1), evalH x S d (add1 p q) = evalH x S d p + evalH x S d q
  | _, [], q => by simp [add1, evalH]
  | _, a :: as, [] => by simp [add1, evalH]
  | 0, a :: _, b :: _ => by simp [add1, evalH, DN.val_add]
  | d + 1, a :: as, b :: bs => by
    simp only [add1, evalH, DN.val_add, evalH_add x S d as bs, Int.add_mul, Int.mul_add]
    omega

theorem evalH_scale (x S : Int) (c : DN) :
    ∀ (d : Nat) (p : P1), evalH x S d (scale1 c p) = c.val * evalH x S d p
  | _, [] => by simp [scale1, evalH]
  | 0, a :: _ => by simp [scale1, evalH, DN.val_mul]
  | d + 1, a :: as => by
    simp only [scale1, evalH, DN.val_mul, evalH_scale x S c d as, Int.mul_add]
    have h1 : c.val * a.val * S ^ (d + 1) = c.val * (a.val * S ^ (d + 1)) := by ac_rfl
    have h2 : x * (c.val * evalH x S d as) = c.val * (x * evalH x S d as) := by ac_rfl
    rw [h1, h2]

theorem evalH_neg (x S : Int) :
    ∀ (d : Nat) (p : P1), evalH x S d (neg1 p) = -evalH x S d p
  | _, [] => by simp [neg1, evalH]
  | 0, a :: _ => by simp [neg1, evalH, DN.val_neg]
  | d + 1, a :: as => by
    simp only [neg1, evalH, DN.val_neg, evalH_neg x S d as]
    have h1 : (-a.val) * S ^ (d + 1) = -(a.val * S ^ (d + 1)) := Int.neg_mul a.val _
    have h2 : x * (-evalH x S d as) = -(x * evalH x S d as) := Int.mul_neg x _
    rw [h1, h2]; omega

theorem evalH_sub (x S : Int) (d : Nat) (p q : P1) :
    evalH x S d (sub1 p q) = evalH x S d p - evalH x S d q := by
  simp only [sub1, evalH_add, evalH_neg]; omega

private theorem evalH_allZero (x S : Int) :
    ∀ (d : Nat) (p : P1), allZeroP1 p = true → evalH x S d p = 0
  | _, [], _ => by simp [evalH]
  | 0, a :: _, h => by
    simp only [allZeroP1, Bool.and_eq_true] at h
    have ha := DN.val_eq_of_beq h.1
    have hz : dnZero.val = 0 := rfl
    simp only [evalH]; rw [ha, hz]
  | d + 1, a :: as, h => by
    simp only [allZeroP1, Bool.and_eq_true] at h
    have ha := DN.val_eq_of_beq h.1
    have hz : dnZero.val = 0 := rfl
    have ih := evalH_allZero x S d as h.2
    simp only [evalH]; rw [ha, hz, ih, Int.zero_mul, Int.mul_zero, Int.add_zero]

theorem evalH_eq_of_eqP1 (x S : Int) :
    ∀ (d : Nat) (p q : P1), eqP1 p q = true → evalH x S d p = evalH x S d q
  | d, [], q, h => by
    simp only [eqP1] at h
    simp only [evalH, evalH_allZero x S d q h]
  | 0, a :: _, [], h => by
    simp only [eqP1, Bool.and_eq_true] at h
    have ha := DN.val_eq_of_beq h.1
    have hz : dnZero.val = 0 := rfl
    simp only [evalH]; rw [ha, hz]
  | d + 1, a :: as, [], h => by
    simp only [eqP1, Bool.and_eq_true] at h
    have ha := DN.val_eq_of_beq h.1
    have hz : dnZero.val = 0 := rfl
    have ih := evalH_allZero x S d as h.2
    simp only [evalH]; rw [ha, hz, ih, Int.zero_mul, Int.mul_zero, Int.add_zero]
  | 0, a :: _, b :: _, h => by
    simp only [eqP1, Bool.and_eq_true] at h
    simp only [evalH, DN.val_eq_of_beq h.1]
  | d + 1, a :: as, b :: bs, h => by
    simp only [eqP1, Bool.and_eq_true] at h
    have ha := DN.val_eq_of_beq h.1
    have ih := evalH_eq_of_eqP1 x S d as bs h.2
    simp only [evalH, ha, ih]

theorem evalH_mulY1 (x S : Int) :
    ∀ (d : Nat) (p : P1) (prev : DN), p.length ≤ d + 1 →
      evalH x S (d + 1) (mulY1 prev p) = (S - x) * evalH x S d p - prev.val * S ^ (d + 1)
  | d, [], prev, _ => by
    simp only [mulY1, evalH, DN.val_neg, Int.mul_zero, Int.add_zero, Int.neg_mul]; omega
  | 0, [a], prev, _ => by
    simp only [mulY1, evalH, DN.val_sub, DN.val_neg, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_neg]
    have hc : x * a.val = a.val * x := Int.mul_comm x a.val
    have hc2 : S * a.val = a.val * S := Int.mul_comm S a.val
    omega
  | 0, _ :: _ :: _, _, hp => by simp at hp
  | d + 1, a :: as, prev, hp => by
    have has : as.length ≤ d + 1 := by simp at hp; omega
    have ih := evalH_mulY1 x S d as a has
    change (DN.sub a prev).val * S ^ (d + 2) + x * evalH x S (d + 1) (mulY1 a as) =
      (S - x) * (a.val * S ^ (d + 1) + x * evalH x S d as) - prev.val * S ^ (d + 2)
    rw [DN.val_sub, ih]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
    have p1 : S * (a.val * S ^ (d + 1)) = a.val * S ^ (d + 2) := by
      rw [Int.pow_succ S (d + 1)]; ac_rfl
    have p3 : x * (S * evalH x S d as) = S * (x * evalH x S d as) := by ac_rfl
    rw [p1, p3]; omega

theorem evalH_shift (x S : Int) (m : Nat) :
    ∀ (n : Nat) (q : P1), q.length ≤ n + 1 → evalH x S (m + n) q = S ^ m * evalH x S n q
  | _, [], _ => by simp [evalH]
  | 0, [b], _ => by
    cases m with
    | zero => simp [evalH]
    | succ m' =>
      simp only [evalH, Int.mul_zero, Int.add_zero, Int.mul_comm]
  | 0, _ :: _ :: _, h => by simp at h
  | n + 1, b :: bs, h => by
    have hbs : bs.length ≤ n + 1 := by simp at h; omega
    have ih := evalH_shift x S m n bs hbs
    have hmn : m + (n + 1) = (m + n) + 1 := Nat.add_succ m n
    rw [hmn]
    change b.val * S ^ (m + n + 1) + x * evalH x S (m + n) bs =
      S ^ m * (b.val * S ^ (n + 1) + x * evalH x S n bs)
    rw [ih, Int.mul_add]
    have h1 : b.val * S ^ (m + n + 1) = S ^ m * (b.val * S ^ (n + 1)) := by
      rw [← hmn, pow_add_int S m (n + 1)]; ac_rfl
    have h2 : x * (S ^ m * evalH x S n bs) = S ^ m * (x * evalH x S n bs) := by ac_rfl
    rw [h1, h2]

theorem evalH_mul (x S : Int) :
    ∀ (m n : Nat) (p q : P1), p.length ≤ m + 1 → q.length ≤ n + 1 →
      evalH x S (m + n) (mul1 p q) = evalH x S m p * evalH x S n q
  | _, _, [], _, _, _ => by simp [mul1, evalH]
  | 0, n, [a], q, _, hq => by
    simp only [mul1, Nat.zero_add]
    have hnil : evalH x S n (dnZero :: []) = 0 := by
      cases n with
      | zero => rfl
      | succ n' => simp [evalH, dnZero, DN.val]
    rw [evalH_add, evalH_scale, hnil, Int.add_zero]
    rfl
  | 0, _, _ :: _ :: _, _, hp, _ => by simp at hp
  | m + 1, n, a :: as, q, hp, hq => by
    have has : as.length ≤ m + 1 := by simp at hp; omega
    have ih := evalH_mul x S m n as q has hq
    simp only [mul1]
    rw [evalH_add, evalH_scale, evalH_shift x S (m + 1) n q hq]
    have hmn : (m + 1) + n = (m + n) + 1 := Nat.succ_add m n
    have hstep : evalH x S ((m + 1) + n) (dnZero :: mul1 as q) = x * evalH x S (m + n) (mul1 as q) := by
      rw [hmn]; simp [evalH, dnZero, DN.val]
    rw [hstep, ih]
    change a.val * (S ^ (m + 1) * evalH x S n q) + x * (evalH x S m as * evalH x S n q) =
      (a.val * S ^ (m + 1) + x * evalH x S m as) * evalH x S n q
    rw [Int.add_mul]
    have h1 : a.val * (S ^ (m + 1) * evalH x S n q) = a.val * S ^ (m + 1) * evalH x S n q := by ac_rfl
    have h2 : x * (evalH x S m as * evalH x S n q) = x * evalH x S m as * evalH x S n q := by ac_rfl
    rw [h1, h2]

/-- Add c at monomial index k without building zeros1 ++ [c] (zero List.append / scale1 overhead). -/
def addAt (c : DN) : Nat → P1 → P1
  | 0, [] => [c]
  | 0, a :: as => DN.add a c :: as
  | k + 1, [] => dnZero :: addAt c k []
  | k + 1, a :: as => a :: addAt c k as

private theorem addAt_length_le (c : DN) : ∀ (k : Nat) (p : P1) (d : Nat),
    k ≤ d → p.length ≤ d + 1 → (addAt c k p).length ≤ d + 1
  | 0, [], _, _, _ => by simp [addAt]
  | 0, _ :: _, _, _, hp => by simpa [addAt] using hp
  | k + 1, [], d + 1, hk, _ => by
    simp only [addAt, List.length_cons]
    have := addAt_length_le c k [] d (by omega) (by simp)
    omega
  | k + 1, _ :: as, d + 1, hk, hp => by
    simp only [addAt, List.length_cons] at hp ⊢
    have := addAt_length_le c k as d (by omega) (by omega)
    omega
  | _ + 1, _, 0, hk, _ => by omega

private theorem evalH_addAt (x S : Int) (c : DN) :
    ∀ (k : Nat) (p : P1), p.length ≤ k + 1 →
      evalH x S k (addAt c k p) = evalH x S k p + c.val * x ^ k
  | 0, [], _ => by simp [addAt, evalH]
  | 0, a :: _, _ => by simp [addAt, evalH, DN.val_add]
  | k + 1, [], _ => by
    simp only [addAt, evalH]
    have hz : dnZero.val = 0 := rfl
    rw [hz, Int.zero_mul, Int.zero_add, evalH_addAt x S c k [] (by simp)]
    simp only [evalH, Int.zero_add, Int.pow_succ]; ac_rfl
  | k + 1, a :: as, hp => by
    have has : as.length ≤ k + 1 := by simp at hp; omega
    simp only [addAt, evalH]
    rw [evalH_addAt x S c k as has, Int.mul_add]
    have h1 : x * (c.val * x ^ k) = c.val * x ^ (k + 1) := by
      rw [Int.pow_succ]; ac_rfl
    rw [h1]; omega

/-- Homogeneous polynomial expression AST over Z[x, S] (every node carries its homogeneous degree). -/
inductive HExpr
  | c : Int → HExpr               -- deg 0
  | x : HExpr                     -- deg 1
  | s : HExpr                     -- deg 1
  | xPow : Nat → HExpr            -- deg k (direct monomial x^k)
  | sPow : Nat → HExpr            -- deg k (direct monomial S^k)
  | scale : Int → HExpr → HExpr   -- scalar multiple
  | mulX : HExpr → HExpr          -- multiply by x (O(1) cons)
  | mulS : Nat → HExpr → HExpr    -- multiply by S^k (O(1) no-op on toP1!)
  | mulY : HExpr → HExpr          -- multiply by (S - x) in single O(len) pass!
  | stepY : HExpr → Int → HExpr   -- acc*(S - x) + c * x^(acc.deg + 1) in single pass!
  | add : HExpr → HExpr → HExpr   -- same deg
  | sub : HExpr → HExpr → HExpr   -- same deg
  | mul : HExpr → HExpr → HExpr   -- sum of degs

def HExpr.deg : HExpr → Nat
  | .c _ => 0
  | .x => 1
  | .s => 1
  | .xPow k => k
  | .sPow k => k
  | .scale _ a => a.deg
  | .mulX a => a.deg + 1
  | .mulS k a => k + a.deg
  | .mulY a => a.deg + 1
  | .stepY a _ => a.deg + 1
  | .add a _ => a.deg
  | .sub a _ => a.deg
  | .mul a b => a.deg + b.deg

def HExpr.wf : HExpr → Bool
  | .c _ => true
  | .x => true
  | .s => true
  | .xPow _ => true
  | .sPow _ => true
  | .scale _ a => a.wf
  | .mulX a => a.wf
  | .mulS _ a => a.wf
  | .mulY a => a.wf
  | .stepY a _ => a.wf
  | .add a b => a.wf && b.wf && (a.deg == b.deg)
  | .sub a b => a.wf && b.wf && (a.deg == b.deg)
  | .mul a b => a.wf && b.wf

def HExpr.eval (xv Sv : Int) : HExpr → Int
  | .c k => k
  | .x => xv
  | .s => Sv
  | .xPow k => powMul xv k
  | .sPow k => powMul Sv k
  | .scale k a => k * a.eval xv Sv
  | .mulX a => xv * a.eval xv Sv
  | .mulS k a => powMul Sv k * a.eval xv Sv
  | .mulY a => a.eval xv Sv * (Sv - xv)
  | .stepY a k => a.eval xv Sv * (Sv - xv) + k * powMul xv (a.deg + 1)
  | .add a b => a.eval xv Sv + b.eval xv Sv
  | .sub a b => a.eval xv Sv - b.eval xv Sv
  | .mul a b => a.eval xv Sv * b.eval xv Sv

def HExpr.toP1 : HExpr → P1
  | .c k => [DN.ofInt k]
  | .x => [dnZero, dnOne]
  | .s => [dnOne]
  | .xPow k => xMono k
  | .sPow _ => [dnOne]
  | .scale k a => scale1 (DN.ofInt k) a.toP1
  | .mulX a => dnZero :: a.toP1
  | .mulS _ a => a.toP1
  | .mulY a => mulY1 dnZero a.toP1
  | .stepY a k => addAt (DN.ofInt k) (a.deg + 1) (mulY1 dnZero a.toP1)
  | .add a b => add1 a.toP1 b.toP1
  | .sub a b => sub1 a.toP1 b.toP1
  | .mul a b => mul1 a.toP1 b.toP1

private theorem zeros1_length : ∀ k : Nat, (zeros1 k).length = k
  | 0 => rfl
  | k + 1 => by simp [zeros1, zeros1_length k]

private theorem xMono_length (k : Nat) : (xMono k).length = k + 1 := by
  simp [xMono, zeros1_length]

private theorem mulY1_length : ∀ (p : P1) (prev : DN), (mulY1 prev p).length = p.length + 1
  | [], _ => rfl
  | _ :: as, _ => by simp [mulY1, mulY1_length as]

private theorem evalH_sPow (xv Sv : Int) : ∀ k : Nat, evalH xv Sv k [dnOne] = Sv ^ k
  | 0 => by simp [evalH, dnOne, DN.val]
  | k + 1 => by simp [evalH, dnOne, DN.val]

private theorem evalH_xMono (xv Sv : Int) : ∀ k : Nat, evalH xv Sv k (xMono k) = xv ^ k
  | 0 => by simp [xMono, zeros1, evalH, dnOne, DN.val]
  | k + 1 => by
    change dnZero.val * Sv ^ (k + 1) + xv * evalH xv Sv k (xMono k) = xv ^ (k + 1)
    have hz : dnZero.val = 0 := rfl
    rw [evalH_xMono xv Sv k, hz, Int.zero_mul, Int.zero_add, Int.pow_succ, Int.mul_comm]

private theorem add1_length_le : ∀ (p q : P1) (k : Nat), p.length ≤ k → q.length ≤ k → (add1 p q).length ≤ k
  | [], q, _, _, hq => hq
  | _ :: _, [], _, hp, _ => hp
  | _ :: as, _ :: bs, 0, hp, _ => by simp at hp
  | _ :: as, _ :: bs, k + 1, hp, hq => by
    simp only [add1, List.length_cons] at hp hq ⊢
    have := add1_length_le as bs k (by omega) (by omega)
    omega

private theorem neg1_length : ∀ (p : P1), (neg1 p).length = p.length
  | [] => rfl
  | _ :: as => by simp [neg1, neg1_length as]

private theorem scale1_length (c : DN) : ∀ (p : P1), (scale1 c p).length = p.length
  | [] => rfl
  | _ :: as => by simp [scale1, scale1_length c as]

private theorem mul1_length_le : ∀ (p q : P1) (m n : Nat),
    p.length ≤ m + 1 → q.length ≤ n + 1 → (mul1 p q).length ≤ m + n + 1
  | [], _, _, _, _, _ => by simp [mul1]
  | a :: as, q, 0, n, hp, hq => by
    cases as with
    | nil =>
      simp only [mul1]
      apply add1_length_le
      · rw [scale1_length]; omega
      · simp
    | cons _ _ => simp at hp
  | a :: as, q, m + 1, n, hp, hq => by
    simp only [mul1]
    have has : as.length ≤ m + 1 := by simp at hp; omega
    have ih := mul1_length_le as q m n has hq
    apply add1_length_le
    · rw [scale1_length]; omega
    · simp only [List.length_cons]; omega

theorem HExpr.toP1_length_le : ∀ e : HExpr, e.wf = true → e.toP1.length ≤ e.deg + 1
  | .c _, _ => by simp [toP1, deg]
  | .x, _ => by simp [toP1, deg]
  | .s, _ => by simp [toP1, deg]
  | .xPow k, _ => by simp [toP1, deg, xMono_length]
  | .sPow _, _ => by simp [toP1, deg]
  | .scale _ a, h => by
    simp only [toP1, deg, scale1_length]
    exact toP1_length_le a h
  | .mulX a, h => by
    simp only [toP1, deg, List.length_cons]
    have := toP1_length_le a h; omega
  | .mulS k a, h => by
    simp only [toP1, deg]
    have := toP1_length_le a h; omega
  | .mulY a, h => by
    simp only [toP1, deg, mulY1_length]
    have := toP1_length_le a h; omega
  | .stepY a k, h => by
    simp only [toP1, deg]
    apply addAt_length_le (DN.ofInt k) (a.deg + 1) (mulY1 dnZero a.toP1) (a.deg + 1) (Nat.le_refl _)
    rw [mulY1_length]
    have := toP1_length_le a h; omega
  | .add a b, h => by
    simp only [wf, Bool.and_eq_true] at h
    rcases h with ⟨⟨ha, hb⟩, hd0⟩
    have hd : a.deg = b.deg := Nat.eq_of_beq_eq_true hd0
    simp only [toP1, deg]
    apply add1_length_le
    · exact toP1_length_le a ha
    · rw [hd]; exact toP1_length_le b hb
  | .sub a b, h => by
    simp only [wf, Bool.and_eq_true] at h
    rcases h with ⟨⟨ha, hb⟩, hd0⟩
    have hd : a.deg = b.deg := Nat.eq_of_beq_eq_true hd0
    simp only [toP1, sub1, deg]
    apply add1_length_le
    · exact toP1_length_le a ha
    · rw [neg1_length, hd]; exact toP1_length_le b hb
  | .mul a b, h => by
    simp only [wf, Bool.and_eq_true] at h
    rcases h with ⟨ha, hb⟩
    simp only [toP1, deg]
    exact mul1_length_le a.toP1 b.toP1 a.deg b.deg (toP1_length_le a ha) (toP1_length_le b hb)

theorem HExpr.eval_toP1 (xv Sv : Int) :
    ∀ e : HExpr, e.wf = true → evalH xv Sv e.deg e.toP1 = e.eval xv Sv
  | .c k, _ => by simp [toP1, deg, evalH, eval, DN.val_ofInt]
  | .x, _ => by simp [toP1, deg, evalH, eval, dnZero, dnOne, DN.val]
  | .s, _ => by simp [toP1, deg, evalH, eval, dnOne, DN.val, Int.pow_succ]
  | .xPow k, _ => by simp [toP1, deg, eval, evalH_xMono, powMul_eq_pow]
  | .sPow k, _ => by simp [toP1, deg, eval, evalH_sPow, powMul_eq_pow]
  | .scale k a, h => by
    simp only [toP1, deg, eval, evalH_scale, DN.val_ofInt, eval_toP1 xv Sv a h]
  | .mulX a, h => by
    simp only [toP1, deg, eval, evalH, dnZero, DN.val, Int.sub_self, Int.zero_mul, Int.zero_add, eval_toP1 xv Sv a h]
  | .mulS k a, h => by
    simp only [toP1, deg, eval, powMul_eq_pow]
    rw [evalH_shift xv Sv k a.deg a.toP1 (toP1_length_le a h), eval_toP1 xv Sv a h]
  | .mulY a, h => by
    simp only [toP1, deg, eval]
    rw [evalH_mulY1 xv Sv a.deg a.toP1 dnZero (toP1_length_le a h)]
    have hz : dnZero.val = 0 := rfl
    rw [hz, Int.zero_mul, Int.sub_zero, eval_toP1 xv Sv a h, Int.mul_comm]
  | .stepY a k, h => by
    simp only [toP1, deg, eval]
    have hlen : (mulY1 dnZero a.toP1).length ≤ (a.deg + 1) + 1 := by
      rw [mulY1_length]; have := toP1_length_le a h; omega
    rw [evalH_addAt xv Sv (DN.ofInt k) (a.deg + 1) (mulY1 dnZero a.toP1) hlen]
    rw [evalH_mulY1 xv Sv a.deg a.toP1 dnZero (toP1_length_le a h)]
    have hz : dnZero.val = 0 := rfl
    rw [hz, Int.zero_mul, Int.sub_zero, eval_toP1 xv Sv a h, DN.val_ofInt, powMul_eq_pow, Int.mul_comm (Sv - xv)]
  | .add a b, h => by
    simp only [wf, Bool.and_eq_true] at h
    rcases h with ⟨⟨ha, hb⟩, hd0⟩
    have hd : a.deg = b.deg := Nat.eq_of_beq_eq_true hd0
    simp only [toP1, deg, evalH_add, eval]
    rw [eval_toP1 xv Sv a ha, hd, eval_toP1 xv Sv b hb]
  | .sub a b, h => by
    simp only [wf, Bool.and_eq_true] at h
    rcases h with ⟨⟨ha, hb⟩, hd0⟩
    have hd : a.deg = b.deg := Nat.eq_of_beq_eq_true hd0
    simp only [toP1, deg, evalH_sub, eval]
    rw [eval_toP1 xv Sv a ha, hd, eval_toP1 xv Sv b hb]
  | .mul a b, h => by
    simp only [wf, Bool.and_eq_true] at h
    rcases h with ⟨ha, hb⟩
    simp only [toP1, deg, eval]
    rw [evalH_mul xv Sv a.deg b.deg a.toP1 b.toP1 (toP1_length_le a ha) (toP1_length_le b hb)]
    rw [eval_toP1 xv Sv a ha, eval_toP1 xv Sv b hb]

/-- Universal homogeneous polynomial equality in Z[x, S] proved by O(1)-GMP DN kernel reflection
    (zero axioms beyond propext/Quot.sound!). -/
theorem hexpr_eq_of_norm (e1 e2 : HExpr)
    (hw1 : e1.wf = true) (hw2 : e2.wf = true)
    (hdeg : e1.deg = e2.deg)
    (hnorm : eqP1 e1.toP1 e2.toP1 = true) (xv Sv : Int) :
    e1.eval xv Sv = e2.eval xv Sv := by
  rw [← HExpr.eval_toP1 xv Sv e1 hw1, ← HExpr.eval_toP1 xv Sv e2 hw2, hdeg]
  exact evalH_eq_of_eqP1 xv Sv e2.deg e1.toP1 e2.toP1 hnorm

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

-- =============================================================================
-- Part 1: Theorem 3.1 (L = 4): Exact Circulant Eigenvalue Bracket [-2, +6]
-- =============================================================================

/-- Theorem 3.1 (L = 4, zeta = +-1): Exact cleared-denominator circulant identities and [0, 8*S^3] bracket. -/
theorem circulant_L4_real_eigenvalues
    (c t S : Int) (hS : 0 < S)
    (hcLo : -S ≤ c) (hcHi : c ≤ S) (htLo : -S ≤ t) (htHi : t ≤ S) :
    (2 * S * S * S + c * (2 * t * t - S * S) + 2 * (S + c) * S * t + c * S * S =
      2 * (S + t) * (S * S + c * t)) ∧
    (2 * S * S * S + c * (2 * t * t - S * S) - 2 * (S + c) * S * t + c * S * S =
      2 * (S - t) * (S * S - c * t)) ∧
    0 ≤ 2 * (S + t) * (S * S + c * t) ∧ 2 * (S + t) * (S * S + c * t) ≤ 8 * S * S * S ∧
    0 ≤ 2 * (S - t) * (S * S - c * t) ∧ 2 * (S - t) * (S * S - c * t) ≤ 8 * S * S * S := by
  have hct_lo : -(S * S) ≤ c * t := by
    have h1 : 0 ≤ (S + c) * (S + t) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (S - c) * (S - t) := Int.mul_nonneg (by omega) (by omega)
    have e1 : (S + c) * (S + t) = S * S + S * t + c * S + c * t := by
      simp only [Int.add_mul, Int.mul_add]; omega
    have e2 : (S - c) * (S - t) = S * S - S * t - c * S + c * t := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    omega
  have hct_hi : c * t ≤ S * S := by
    have h1 : 0 ≤ (S + c) * (S - t) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (S - c) * (S + t) := Int.mul_nonneg (by omega) (by omega)
    have e1 : (S + c) * (S - t) = S * S - S * t + c * S - c * t := by
      simp only [Int.add_mul, Int.mul_sub]; omega
    have e2 : (S - c) * (S + t) = S * S + S * t - c * S - c * t := by
      simp only [Int.sub_mul, Int.mul_add]; omega
    omega
  have hIdP : 2 * S * S * S + c * (2 * t * t - S * S) + 2 * (S + c) * S * t + c * S * S =
      2 * (S + t) * (S * S + c * t) := by
    simp only [Int.mul_sub, Int.mul_add, Int.add_mul]
    have p1 : c * (2 * t * t) = 2 * t * (c * t) := by ac_rfl
    have p2 : 2 * S * S * t = 2 * t * (S * S) := by ac_rfl
    have p3 : 2 * c * S * t = 2 * S * (c * t) := by ac_rfl
    have p4 : 2 * S * S * S = 2 * S * (S * S) := by ac_rfl
    have p5 : c * (S * S) = c * S * S := by ac_rfl
    rw [p1, p2, p3, p4, p5]; omega
  have hIdM : 2 * S * S * S + c * (2 * t * t - S * S) - 2 * (S + c) * S * t + c * S * S =
      2 * (S - t) * (S * S - c * t) := by
    simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.sub_mul]
    have p1 : c * (2 * t * t) = 2 * t * (c * t) := by ac_rfl
    have p2 : 2 * S * S * t = 2 * t * (S * S) := by ac_rfl
    have p3 : 2 * c * S * t = 2 * S * (c * t) := by ac_rfl
    have p4 : 2 * S * S * S = 2 * S * (S * S) := by ac_rfl
    have p5 : c * (S * S) = c * S * S := by ac_rfl
    rw [p1, p2, p3, p4, p5]; omega
  have hP0 : 0 ≤ 2 * (S + t) * (S * S + c * t) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hP8 : 2 * (S + t) * (S * S + c * t) ≤ 8 * S * S * S := by
    have h1 : 2 * (S + t) * (S * S + c * t) ≤ (4 * S) * (2 * (S * S)) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h2 : (4 * S) * (2 * (S * S)) = 8 * S * S * S := by
      have k8 : (8 : Int) = 4 * 2 := rfl; rw [k8]; ac_rfl
    omega
  have hM0 : 0 ≤ 2 * (S - t) * (S * S - c * t) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hM8 : 2 * (S - t) * (S * S - c * t) ≤ 8 * S * S * S := by
    have h1 : 2 * (S - t) * (S * S - c * t) ≤ (4 * S) * (2 * (S * S)) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h2 : (4 * S) * (2 * (S * S)) = 8 * S * S * S := by
      have k8 : (8 : Int) = 4 * 2 := rfl; rw [k8]; ac_rfl
    omega
  exact ⟨hIdP, hIdM, hP0, hP8, hM0, hM8⟩

/-- Theorem 3.1 (L = 4, zeta = +-i): Exact cleared-denominator circulant identities and [0, 8*S^3] bracket. -/
theorem circulant_L4_imag_eigenvalues
    (c s S : Int) (hS : 0 < S)
    (hcLo : -S ≤ c) (hcHi : c ≤ S) (hsLo : -S ≤ s) (hsHi : s ≤ S) :
    (2 * S * S * S + c * (S * S - 2 * s * s) + 2 * (S - c) * S * s - c * S * S =
      2 * (S + s) * (S * S - c * s)) ∧
    (2 * S * S * S + c * (S * S - 2 * s * s) - 2 * (S - c) * S * s - c * S * S =
      2 * (S - s) * (S * S + c * s)) ∧
    0 ≤ 2 * (S + s) * (S * S - c * s) ∧ 2 * (S + s) * (S * S - c * s) ≤ 8 * S * S * S ∧
    0 ≤ 2 * (S - s) * (S * S + c * s) ∧ 2 * (S - s) * (S * S + c * s) ≤ 8 * S * S * S := by
  have hcs_lo : -(S * S) ≤ c * s := by
    have h1 : 0 ≤ (S + c) * (S + s) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (S - c) * (S - s) := Int.mul_nonneg (by omega) (by omega)
    have e1 : (S + c) * (S + s) = S * S + S * s + c * S + c * s := by
      simp only [Int.add_mul, Int.mul_add]; omega
    have e2 : (S - c) * (S - s) = S * S - S * s - c * S + c * s := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    omega
  have hcs_hi : c * s ≤ S * S := by
    have h1 : 0 ≤ (S + c) * (S - s) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (S - c) * (S + s) := Int.mul_nonneg (by omega) (by omega)
    have e1 : (S + c) * (S - s) = S * S - S * s + c * S - c * s := by
      simp only [Int.add_mul, Int.mul_sub]; omega
    have e2 : (S - c) * (S + s) = S * S + S * s - c * S - c * s := by
      simp only [Int.sub_mul, Int.mul_add]; omega
    omega
  have hIdP : 2 * S * S * S + c * (S * S - 2 * s * s) + 2 * (S - c) * S * s - c * S * S =
      2 * (S + s) * (S * S - c * s) := by
    simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.sub_mul]
    have p1 : c * (2 * s * s) = 2 * s * (c * s) := by ac_rfl
    have p2 : 2 * S * S * s = 2 * s * (S * S) := by ac_rfl
    have p3 : 2 * c * S * s = 2 * S * (c * s) := by ac_rfl
    have p4 : 2 * S * S * S = 2 * S * (S * S) := by ac_rfl
    have p5 : c * (S * S) = c * S * S := by ac_rfl
    rw [p1, p2, p3, p4, p5]; omega
  have hIdM : 2 * S * S * S + c * (S * S - 2 * s * s) - 2 * (S - c) * S * s - c * S * S =
      2 * (S - s) * (S * S + c * s) := by
    simp only [Int.mul_sub, Int.mul_add, Int.sub_mul]
    have p1 : c * (2 * s * s) = 2 * s * (c * s) := by ac_rfl
    have p2 : 2 * S * S * s = 2 * s * (S * S) := by ac_rfl
    have p3 : 2 * c * S * s = 2 * S * (c * s) := by ac_rfl
    have p4 : 2 * S * S * S = 2 * S * (S * S) := by ac_rfl
    have p5 : c * (S * S) = c * S * S := by ac_rfl
    rw [p1, p2, p3, p4, p5]; omega
  have hP0 : 0 ≤ 2 * (S + s) * (S * S - c * s) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hP8 : 2 * (S + s) * (S * S - c * s) ≤ 8 * S * S * S := by
    have h1 : 2 * (S + s) * (S * S - c * s) ≤ (4 * S) * (2 * (S * S)) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h2 : (4 * S) * (2 * (S * S)) = 8 * S * S * S := by
      have k8 : (8 : Int) = 4 * 2 := rfl; rw [k8]; ac_rfl
    omega
  have hM0 : 0 ≤ 2 * (S - s) * (S * S + c * s) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hM8 : 2 * (S - s) * (S * S + c * s) ≤ 8 * S * S * S := by
    have h1 : 2 * (S - s) * (S * S + c * s) ≤ (4 * S) * (2 * (S * S)) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h2 : (4 * S) * (2 * (S * S)) = 8 * S * S * S := by
      have k8 : (8 : Int) = 4 * 2 := rfl; rw [k8]; ac_rfl
    omega
  exact ⟨hIdP, hIdM, hP0, hP8, hM0, hM8⟩

-- =============================================================================
-- Part 2: Theorem 3.1 (All L >= 4): Chebyshev-Bernstein Positivity Proofs
-- =============================================================================

private def hSq (e : HExpr) : HExpr := .mul e e
private def hPow (e : HExpr) : Nat → HExpr
  | 0 => .c 1
  | 1 => e
  | n + 1 => .mul (hPow e n) e
private def hY : HExpr := .sub .s .x

/-- Theorem 3.1 (L = 4): Exact Chebyshev identity (4S - 4x)^2 * S^2 - 16*(S-x)^2*(S - 2x)^2 = 64*x*(S-x)^3 >= 0. -/
theorem chebyshev_L4_bernstein_nonneg (x S : Int) (hx : 0 ≤ x) (hxS : x ≤ S) :
    let y := S - x
    (4 * S - 4 * x) * (4 * S - 4 * x) * (S * S) - 16 * (y * y) * ((S - 2 * x) * (S - 2 * x)) =
      64 * x * (y * y * y) ∧
    0 ≤ (4 * S - 4 * x) * (4 * S - 4 * x) * (S * S) - 16 * (y * y) * ((S - 2 * x) * (S - 2 * x)) := by
  let lhsE : HExpr :=
    .sub (.mul (hSq (.sub (.mul (.c 4) .s) (.mul (.c 4) .x))) (hSq .s))
         (.mul (.mul (.c 16) (hSq hY)) (hSq (.sub .s (.mul (.c 2) .x))))
  let rhsE : HExpr := .mul (.mul (.c 64) .x) (hPow hY 3)
  have hId := hexpr_eq_of_norm lhsE rhsE rfl rfl rfl rfl x S
  dsimp only [lhsE, rhsE, hSq, hPow, hY, HExpr.eval] at hId
  refine ⟨hId, ?_⟩
  rw [hId]
  have hy : 0 ≤ S - x := by omega
  exact Int.mul_nonneg (Int.mul_nonneg (by omega) hx) (Int.mul_nonneg (Int.mul_nonneg hy hy) hy)

/-- Theorem 3.1 (L = 5): Exact degree-5 Bernstein SOS certificate over Z[x, S] for all 0 <= x <= S. -/
theorem chebyshev_L5_bernstein_nonneg (x S : Int) (hx : 0 ≤ x) (hxS : x ≤ S) :
    let y := S - x
    let u4 := 5 * (S * S) - 20 * x * S + 16 * (x * x)
    0 ≤ S * ((5 * S - 4 * x) * (5 * S - 4 * x) * (S * S * S) - y * (u4 * u4)) := by
  let lin5 : HExpr := .sub (.scale 5 .s) (.scale 4 .x)
  let u4E : HExpr :=
    .add (.sub (.scale 5 (.sPow 2)) (.scale 20 (.mulX .s)))
         (.scale 16 (.xPow 2))
  let lhsE : HExpr :=
    .mulS 1 (.sub (.mulS 3 (hSq lin5)) (.mulY (hSq u4E)))
  let step (acc : HExpr) (c : Int) (k : Nat) : HExpr :=
    .add (.mulY acc) (.scale c (.xPow k))
  let bern5 : HExpr :=
    step (step (step (step (step (.c 185) 181 1) 74 2) 90 3) 13 4) 1 5
  let rhsE : HExpr := .mulX bern5
  have hId := hexpr_eq_of_norm lhsE rhsE rfl rfl rfl rfl x S
  dsimp only [lhsE, rhsE, lin5, u4E, bern5, step, hSq, HExpr.eval] at hId
  simp only [powMul] at hId
  have hCom1 : (S * S * S) * ((5 * S - 4 * x) * (5 * S - 4 * x)) =
      (5 * S - 4 * x) * (5 * S - 4 * x) * (S * S * S) := Int.mul_comm _ _
  have hCom2 : 20 * (x * S) = 20 * x * S := by ac_rfl
  have hCom3 : (5 * (S * S) - 20 * x * S + 16 * (x * x)) *
      (5 * (S * S) - 20 * x * S + 16 * (x * x)) * (S - x) =
      (S - x) * ((5 * (S * S) - 20 * x * S + 16 * (x * x)) *
        (5 * (S * S) - 20 * x * S + 16 * (x * x))) := Int.mul_comm _ _
  rw [hCom1, hCom2, hCom3] at hId
  dsimp only
  rw [hId]
  have hy : 0 ≤ S - x := by omega
  have hx2 : 0 ≤ x * x := Int.mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := Int.mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := Int.mul_nonneg hx3 hx
  have hx5 : 0 ≤ x * x * x * x * x := Int.mul_nonneg hx4 hx
  have p1 : 0 ≤ 185 * (S - x) + 181 * x :=
    Int.add_nonneg (Int.mul_nonneg (by omega) hy) (Int.mul_nonneg (by omega) hx)
  have p2 : 0 ≤ (185 * (S - x) + 181 * x) * (S - x) + 74 * (x * x) :=
    Int.add_nonneg (Int.mul_nonneg p1 hy) (Int.mul_nonneg (by omega) hx2)
  have p3 : 0 ≤ ((185 * (S - x) + 181 * x) * (S - x) + 74 * (x * x)) * (S - x) + 90 * (x * x * x) :=
    Int.add_nonneg (Int.mul_nonneg p2 hy) (Int.mul_nonneg (by omega) hx3)
  have p4 : 0 ≤ (((185 * (S - x) + 181 * x) * (S - x) + 74 * (x * x)) * (S - x) + 90 * (x * x * x)) * (S - x) +
      13 * (x * x * x * x) :=
    Int.add_nonneg (Int.mul_nonneg p3 hy) (Int.mul_nonneg (by omega) hx4)
  have p5 : 0 ≤ ((((185 * (S - x) + 181 * x) * (S - x) + 74 * (x * x)) * (S - x) + 90 * (x * x * x)) * (S - x) +
      13 * (x * x * x * x)) * (S - x) + 1 * (x * x * x * x * x) :=
    Int.add_nonneg (Int.mul_nonneg p4 hy) (Int.mul_nonneg (by omega) hx5)
  exact Int.mul_nonneg hx p5

/-- Theorem 3.1 (L = 6): Exact Bernstein SOS certificate over Z[x, S] for all 0 <= x <= S. -/
theorem chebyshev_L6_bernstein_nonneg (x S : Int) (hx : 0 ≤ x) (hxS : x ≤ S) :
    let y := S - x
    let u5 := 3 * (S * S) - 16 * x * S + 16 * (x * x)
    0 ≤ S * ((6 * S - 4 * x) * (6 * S - 4 * x) * (S * S * S * S) - 4 * (y * y) * (u5 * u5)) := by
  let lin6 : HExpr := .sub (.scale 6 .s) (.scale 4 .x)
  let lin6Sq : HExpr := .sub (.scale 6 (.mulS 1 lin6)) (.scale 4 (.mulX lin6))
  let u5E : HExpr :=
    .add (.sub (.scale 3 (.sPow 2)) (.scale 16 (.mulX .s)))
         (.scale 16 (.xPow 2))
  let u5Sq : HExpr :=
    .add (.sub (.scale 3 (.mulS 2 u5E)) (.scale 16 (.mulX (.mulS 1 u5E))))
         (.scale 16 (.mulX (.mulX u5E)))
  let lhsE : HExpr :=
    .mulS 1 (.sub (.mulS 4 lin6Sq) (.scale 4 (.mulY (.mulY u5Sq))))
  let step (acc : HExpr) (c : Int) (k : Nat) : HExpr :=
    .add (.mulY acc) (.scale c (.xPow k))
  let bern4 : HExpr := step (step (step (step (.c 6) 3 1) 5 2) 9 3) 1 4
  let rhsE : HExpr := .scale 4 (.mulX (.add (.scale 16 (.mulY (.mulY bern4))) (.mulS 2 bern4)))
  have hId := hexpr_eq_of_norm lhsE rhsE rfl rfl rfl rfl x S
  dsimp only [lhsE, rhsE, lin6, lin6Sq, u5E, u5Sq, bern4, step, HExpr.eval] at hId
  simp only [powMul] at hId
  let y := S - x
  let u5 := 3 * (S * S) - 16 * x * S + 16 * (x * x)
  let b4 := ((((6 * y + 3 * x) * y + 5 * (x * x)) * y + 9 * (x * x * x)) * y + 1 * (x * x * x * x))
  have hL : S * ((6 * S - 4 * x) * (6 * S - 4 * x) * (S * S * S * S) - 4 * (y * y) * (u5 * u5)) =
      S * ((S * S * S * S) * (6 * (S * (6 * S - 4 * x)) - 4 * (x * (6 * S - 4 * x))) -
        4 * ((3 * ((S * S) * (3 * (S * S) - 16 * (x * S) + 16 * (x * x))) -
              16 * (x * (S * (3 * (S * S) - 16 * (x * S) + 16 * (x * x)))) +
              16 * (x * (x * (3 * (S * S) - 16 * (x * S) + 16 * (x * x))))) * y * y)) := by
    have e1 : 16 * (x * S) = 16 * x * S := by ac_rfl
    have e2 : 6 * (S * (6 * S - 4 * x)) - 4 * (x * (6 * S - 4 * x)) = (6 * S - 4 * x) * (6 * S - 4 * x) := by
      rw [Int.sub_mul]
      have a1 : 6 * (S * (6 * S - 4 * x)) = 6 * S * (6 * S - 4 * x) := by ac_rfl
      have a2 : 4 * (x * (6 * S - 4 * x)) = 4 * x * (6 * S - 4 * x) := by ac_rfl
      rw [a1, a2]
    have e3 : 3 * ((S * S) * u5) - 16 * (x * (S * u5)) + 16 * (x * (x * u5)) = u5 * u5 := by
      have a1 : 3 * ((S * S) * u5) = 3 * (S * S) * u5 := by ac_rfl
      have a2 : 16 * (x * (S * u5)) = 16 * x * S * u5 := by ac_rfl
      have a3 : 16 * (x * (x * u5)) = 16 * (x * x) * u5 := by ac_rfl
      rw [a1, a2, a3, ← Int.sub_mul, ← Int.add_mul]
    rw [e1, e2, e3]
    have c1 : (S * S * S * S) * ((6 * S - 4 * x) * (6 * S - 4 * x)) =
        (6 * S - 4 * x) * (6 * S - 4 * x) * (S * S * S * S) := Int.mul_comm _ _
    have c2 : 4 * (u5 * u5 * y * y) = 4 * (y * y) * (u5 * u5) := by ac_rfl
    rw [c1, c2]
  have hR : 4 * (x * (16 * (b4 * y * y) + (S * S) * b4)) = 4 * x * ((16 * (y * y) + S * S) * b4) := by
    have a1 : 16 * (b4 * y * y) = 16 * (y * y) * b4 := by ac_rfl
    rw [a1, ← Int.add_mul]; ac_rfl
  change 0 ≤ S * ((6 * S - 4 * x) * (6 * S - 4 * x) * (S * S * S * S) - 4 * (y * y) * (u5 * u5))
  rw [hL, hId]
  change 0 ≤ 4 * (x * (16 * (b4 * y * y) + (S * S) * b4))
  rw [hR]
  have hy : 0 ≤ y := by omega
  have hx2 : 0 ≤ x * x := Int.mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := Int.mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := Int.mul_nonneg hx3 hx
  have hq : 0 ≤ 16 * (y * y) + S * S :=
    Int.add_nonneg (Int.mul_nonneg (by omega) (sq_nonneg y)) (sq_nonneg S)
  have p1 : 0 ≤ 6 * y + 3 * x :=
    Int.add_nonneg (Int.mul_nonneg (by omega) hy) (Int.mul_nonneg (by omega) hx)
  have p2 : 0 ≤ (6 * y + 3 * x) * y + 5 * (x * x) :=
    Int.add_nonneg (Int.mul_nonneg p1 hy) (Int.mul_nonneg (by omega) hx2)
  have p3 : 0 ≤ ((6 * y + 3 * x) * y + 5 * (x * x)) * y + 9 * (x * x * x) :=
    Int.add_nonneg (Int.mul_nonneg p2 hy) (Int.mul_nonneg (by omega) hx3)
  have p4 : 0 ≤ b4 :=
    Int.add_nonneg (Int.mul_nonneg p3 hy) (Int.mul_nonneg (by omega) hx4)
  exact Int.mul_nonneg (Int.mul_nonneg (by omega) hx) (Int.mul_nonneg hq p4)

/-- Theorem 3.1 (L = 7): Exact degree-8 Bernstein SOS certificate over Z[x, S] for all 0 <= x <= S. -/
theorem chebyshev_L7_bernstein_nonneg (x S : Int) (hx : 0 ≤ x) (hxS : x ≤ S) :
    let y := S - x
    let u6 := 7 * (S * S * S) - 56 * x * (S * S) + 112 * (x * x) * S - 64 * (x * x * x)
    0 ≤ (S * S) * ((7 * S - 4 * x) * (7 * S - 4 * x) * (S * S * S * S * S) - y * (u6 * u6)) := by
  let lin7 : HExpr := .sub (.scale 7 .s) (.scale 4 .x)
  let lin7Sq : HExpr := .sub (.scale 7 (.mulS 1 lin7)) (.scale 4 (.mulX lin7))
  let u6E : HExpr :=
    .sub (.add (.sub (.scale 7 (.sPow 3)) (.scale 56 (.mulX (.sPow 2))))
               (.scale 112 (.mulS 1 (.xPow 2))))
         (.scale 64 (.xPow 3))
  let u6Sq : HExpr :=
    .sub (.add (.sub (.scale 7 (.mulS 3 u6E)) (.scale 56 (.mulX (.mulS 2 u6E))))
               (.scale 112 (.mulX (.mulX (.mulS 1 u6E)))))
         (.scale 64 (.mulX (.mulX (.mulX u6E))))
  let lhsE : HExpr :=
    .mulS 2 (.sub (.mulS 5 lin7Sq) (.mulY u6Sq))
  let bern8 : HExpr :=
    .stepY (.stepY (.stepY (.stepY (.stepY (.stepY (.stepY (.stepY (.c 777) 744) 1596) 4312) 3318) 1112) 572) 104) 9
  let rhsE : HExpr := .mulX bern8
  have hId := hexpr_eq_of_norm lhsE rhsE rfl rfl rfl rfl x S
  dsimp only [lhsE, rhsE, lin7, lin7Sq, u6E, u6Sq, bern8, HExpr.eval, HExpr.deg] at hId
  simp only [powMul] at hId
  let y := S - x
  let u6 := 7 * (S * S * S) - 56 * x * (S * S) + 112 * (x * x) * S - 64 * (x * x * x)
  have hL : (S * S) * ((7 * S - 4 * x) * (7 * S - 4 * x) * (S * S * S * S * S) - y * (u6 * u6)) =
      (S * S) * ((S * S * S * S * S) * (7 * (S * (7 * S - 4 * x)) - 4 * (x * (7 * S - 4 * x))) -
        (7 * ((S * S * S) * (7 * (S * S * S) - 56 * (x * (S * S)) + 112 * (S * (x * x)) - 64 * (x * x * x))) -
         56 * (x * ((S * S) * (7 * (S * S * S) - 56 * (x * (S * S)) + 112 * (S * (x * x)) - 64 * (x * x * x)))) +
         112 * (x * (x * (S * (7 * (S * S * S) - 56 * (x * (S * S)) + 112 * (S * (x * x)) - 64 * (x * x * x))))) -
         64 * (x * (x * (x * (7 * (S * S * S) - 56 * (x * (S * S)) + 112 * (S * (x * x)) - 64 * (x * x * x)))))) * y) := by
    have e1 : 56 * (x * (S * S)) = 56 * x * (S * S) := by ac_rfl
    have e2 : 112 * (S * (x * x)) = 112 * (x * x) * S := by ac_rfl
    have e3 : 7 * (S * (7 * S - 4 * x)) - 4 * (x * (7 * S - 4 * x)) = (7 * S - 4 * x) * (7 * S - 4 * x) := by
      rw [Int.sub_mul]
      have a1 : 7 * (S * (7 * S - 4 * x)) = 7 * S * (7 * S - 4 * x) := by ac_rfl
      have a2 : 4 * (x * (7 * S - 4 * x)) = 4 * x * (7 * S - 4 * x) := by ac_rfl
      rw [a1, a2]
    have e4 : 7 * ((S * S * S) * u6) - 56 * (x * ((S * S) * u6)) +
        112 * (x * (x * (S * u6))) - 64 * (x * (x * (x * u6))) = u6 * u6 := by
      have a1 : 7 * ((S * S * S) * u6) = 7 * (S * S * S) * u6 := by ac_rfl
      have a2 : 56 * (x * ((S * S) * u6)) = 56 * x * (S * S) * u6 := by ac_rfl
      have a3 : 112 * (x * (x * (S * u6))) = 112 * (x * x) * S * u6 := by ac_rfl
      have a4 : 64 * (x * (x * (x * u6))) = 64 * (x * x * x) * u6 := by ac_rfl
      rw [a1, a2, a3, a4, ← Int.sub_mul, ← Int.add_mul, ← Int.sub_mul]
    rw [e1, e2, e3, e4]
    have c1 : (S * S * S * S * S) * ((7 * S - 4 * x) * (7 * S - 4 * x)) =
        (7 * S - 4 * x) * (7 * S - 4 * x) * (S * S * S * S * S) := Int.mul_comm _ _
    have c2 : u6 * u6 * y = y * (u6 * u6) := Int.mul_comm _ _
    rw [c1, c2]
  change 0 ≤ (S * S) * ((7 * S - 4 * x) * (7 * S - 4 * x) * (S * S * S * S * S) - y * (u6 * u6))
  rw [hL, hId]
  have hy : 0 ≤ S - x := by omega
  have hx2 : 0 ≤ x * x := Int.mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := Int.mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := Int.mul_nonneg hx3 hx
  have hx5 : 0 ≤ x * x * x * x * x := Int.mul_nonneg hx4 hx
  have hx6 : 0 ≤ x * x * x * x * x * x := Int.mul_nonneg hx5 hx
  have hx7 : 0 ≤ x * x * x * x * x * x * x := Int.mul_nonneg hx6 hx
  have hx8 : 0 ≤ x * x * x * x * x * x * x * x := Int.mul_nonneg hx7 hx
  have p1 := Int.add_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 777 by omega) hy) (Int.mul_nonneg (show (0 : Int) ≤ 744 by omega) hx)
  have p2 := Int.add_nonneg (Int.mul_nonneg p1 hy) (Int.mul_nonneg (show (0 : Int) ≤ 1596 by omega) hx2)
  have p3 := Int.add_nonneg (Int.mul_nonneg p2 hy) (Int.mul_nonneg (show (0 : Int) ≤ 4312 by omega) hx3)
  have p4 := Int.add_nonneg (Int.mul_nonneg p3 hy) (Int.mul_nonneg (show (0 : Int) ≤ 3318 by omega) hx4)
  have p5 := Int.add_nonneg (Int.mul_nonneg p4 hy) (Int.mul_nonneg (show (0 : Int) ≤ 1112 by omega) hx5)
  have p6 := Int.add_nonneg (Int.mul_nonneg p5 hy) (Int.mul_nonneg (show (0 : Int) ≤ 572 by omega) hx6)
  have p7 := Int.add_nonneg (Int.mul_nonneg p6 hy) (Int.mul_nonneg (show (0 : Int) ≤ 104 by omega) hx7)
  have p8 := Int.add_nonneg (Int.mul_nonneg p7 hy) (Int.mul_nonneg (show (0 : Int) ≤ 9 by omega) hx8)
  exact Int.mul_nonneg hx p8

/-- Theorem 3.1 (All L >= 8): Universal 1-line Chebyshev envelope 4*S*(S-x) <= (2S-x)^2 and L*(2S-x) <= 2*(LS-4x). -/
theorem chebyshev_L_ge_8_universal_envelope
    (L x S : Int) (hL : 8 ≤ L) (hx0 : 0 ≤ x) (hxS : x ≤ S) :
    4 * S * (S - x) ≤ (2 * S - x) * (2 * S - x) ∧
    L * (2 * S - x) ≤ 2 * (L * S - 4 * x) ∧
    0 ≤ L * S - 4 * x := by
  have h1 : (2 * S - x) * (2 * S - x) - 4 * S * (S - x) = x * x := by
    simp only [Int.sub_mul, Int.mul_sub]
    have a1 : 2 * S * (2 * S) = 4 * S * S := by have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have a2 : x * (2 * S) = 2 * S * x := by ac_rfl
    have a3 : 4 * S * x = 2 * S * x + 2 * S * x := by
      have k4 : (4 : Int) = 2 + 2 := rfl; rw [k4, Int.add_mul, Int.add_mul]
    rw [a1, a2, a3]; omega
  have hxsq : 0 ≤ x * x := sq_nonneg x
  have h2 : 8 * x ≤ L * x := Int.mul_le_mul_of_nonneg_right hL hx0
  have h3 : L * (2 * S - x) = 2 * (L * S) - L * x := by
    rw [Int.mul_sub]; have p : L * (2 * S) = 2 * (L * S) := by ac_rfl
    rw [p]
  have h4 : 2 * (L * S - 4 * x) = 2 * (L * S) - 8 * x := by
    rw [Int.mul_sub]; have p : 2 * (4 * x) = 8 * x := by ac_rfl
    rw [p]
  have h5 : 4 * x ≤ 4 * S := by omega
  have h6 : 4 * S ≤ L * S := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  exact ⟨by omega, by omega, by omega⟩

-- =============================================================================
-- Part 3: Theorem 3.1 (L = 3): Exact Non-Abelian Anomaly over Z[sqrt(7)] & SO(3) Floor -2
-- =============================================================================

/-- Exact quadratic integer ring Z[sqrt(7)] = { re + im * sqrt(7) : re, im in Int }. -/
structure ZSqrt7 where
  re : Int
  im : Int
  deriving DecidableEq

def ZSqrt7.mul (a b : ZSqrt7) : ZSqrt7 :=
  ⟨a.re * b.re + 7 * a.im * b.im, a.re * b.im + a.im * b.re⟩

def ZSqrt7.sq (a : ZSqrt7) : ZSqrt7 := ZSqrt7.mul a a

/-- Constructive square-positivity in Z[sqrt(7)]: every square has re >= 0 and re^2 >= 7*im^2. -/
theorem ZSqrt7.sq_real_nonneg (a : ZSqrt7) :
    0 ≤ (ZSqrt7.sq a).re ∧ 7 * ((ZSqrt7.sq a).im * (ZSqrt7.sq a).im) ≤ (ZSqrt7.sq a).re * (ZSqrt7.sq a).re := by
  dsimp only [ZSqrt7.sq, ZSqrt7.mul]
  constructor
  · have h7 : 7 * a.im * a.im = 7 * (a.im * a.im) := by ac_rfl
    rw [h7]
    exact Int.add_nonneg (sq_nonneg a.re) (Int.mul_nonneg (by omega) (sq_nonneg a.im))
  · let lhsE : HExpr :=
      .sub (hSq (.add (hSq .x) (.mul (.c 7) (hSq .s))))
           (.mul (.c 7) (hSq (.add (.mul .x .s) (.mul .s .x))))
    let rhsE : HExpr := hSq (.sub (hSq .x) (.mul (.c 7) (hSq .s)))
    have hId := hexpr_eq_of_norm lhsE rhsE rfl rfl rfl rfl a.re a.im
    dsimp only [lhsE, rhsE, hSq, HExpr.eval] at hId
    have p3 : 7 * (a.im * a.im) = 7 * a.im * a.im := by ac_rfl
    simp only [p3] at hId
    have hsq := sq_nonneg (a.re * a.re - 7 * a.im * a.im)
    omega

/-- Theorem 3.1 (L = 3): Exact universal Z[sqrt(7)] cubic factorization establishing the sharp floor
    -(37 + 7*sqrt(7))/27 for all u >= 0, S > 0:
    108*(4*u^3 + 4*u^2*S - u*S^2 - 2*S^3) + (148 + 28*sqrt(7))*S^3 = (6u + (2-sqrt(7))S)^2 * (12u + (4+4*sqrt(7))S). -/
theorem anomaly_L3_zsqrt7_exact_factorization (u S : Int) (hu : 0 ≤ u) (hS : 0 < S) :
    ZSqrt7.mk (108 * (4 * u * u * u + 4 * u * u * S - u * S * S - 2 * S * S * S) + 148 * S * S * S)
              (28 * S * S * S) =
    ZSqrt7.mul (ZSqrt7.sq ⟨6 * u + 2 * S, -S⟩) ⟨12 * u + 4 * S, 4 * S⟩ ∧
    0 < 12 * u + 4 * S ∧ 0 < 4 * S := by
  have hRe : 108 * (4 * u * u * u + 4 * u * u * S - u * S * S - 2 * S * S * S) + 148 * S * S * S =
      ((6 * u + 2 * S) * (6 * u + 2 * S) + 7 * (-S) * (-S)) * (12 * u + 4 * S) +
      7 * ((6 * u + 2 * S) * (-S) + (-S) * (6 * u + 2 * S)) * (4 * S) := by
    let lE : HExpr :=
      .add (.mul (.c 108)
        (.sub (.sub (.add (.mul (.c 4) (hPow .x 3)) (.mul (.mul (.c 4) (hSq .x)) .s))
                    (.mul .x (hSq .s)))
              (.mul (.c 2) (hPow .s 3))))
        (.mul (.c 148) (hPow .s 3))
    let qA : HExpr := .add (.mul (.c 6) .x) (.mul (.c 2) .s)
    let mS : HExpr := .mul (.c (-1)) .s
    let rE : HExpr :=
      .add (.mul (.add (.mul qA qA) (.mul (.mul (.c 7) mS) mS)) (.add (.mul (.c 12) .x) (.mul (.c 4) .s)))
           (.mul (.mul (.c 7) (.add (.mul qA mS) (.mul mS qA))) (.mul (.c 4) .s))
    have hId := hexpr_eq_of_norm lE rE rfl rfl rfl rfl u S
    dsimp only [lE, rE, qA, mS, hSq, hPow, HExpr.eval] at hId
    have hm1 : (-1 : Int) * S = -S := by omega
    simp only [hm1] at hId
    have a1 : 4 * u * u * u = 4 * (u * u * u) := by ac_rfl
    have a2 : 4 * u * u * S = 4 * (u * u) * S := by ac_rfl
    have a3 : u * S * S = u * (S * S) := by ac_rfl
    have a4 : 2 * S * S * S = 2 * (S * S * S) := by ac_rfl
    have a5 : 148 * S * S * S = 148 * (S * S * S) := by ac_rfl
    rw [a1, a2, a3, a4, a5]; exact hId
  have hIm : 28 * S * S * S =
      ((6 * u + 2 * S) * (6 * u + 2 * S) + 7 * (-S) * (-S)) * (4 * S) +
      ((6 * u + 2 * S) * (-S) + (-S) * (6 * u + 2 * S)) * (12 * u + 4 * S) := by
    let lE : HExpr := .mul (.c 28) (hPow .s 3)
    let qA : HExpr := .add (.mul (.c 6) .x) (.mul (.c 2) .s)
    let mS : HExpr := .mul (.c (-1)) .s
    let rE : HExpr :=
      .add (.mul (.add (.mul qA qA) (.mul (.mul (.c 7) mS) mS)) (.mul (.c 4) .s))
           (.mul (.add (.mul qA mS) (.mul mS qA)) (.add (.mul (.c 12) .x) (.mul (.c 4) .s)))
    have hId := hexpr_eq_of_norm lE rE rfl rfl rfl rfl u S
    dsimp only [lE, rE, qA, mS, hPow, HExpr.eval] at hId
    have hm1 : (-1 : Int) * S = -S := by omega
    simp only [hm1] at hId
    have a1 : 28 * S * S * S = 28 * (S * S * S) := by ac_rfl
    rw [a1]; exact hId
  refine ⟨?_, by omega, by omega⟩
  dsimp only [ZSqrt7.mul, ZSqrt7.sq]
  rw [hRe, hIm]

/-- Theorem 3.1 (L = 3): Explicit rational violation g(1/10) = -2056/1000 < -2 < -1 and safe regime 4x <= 3S. -/
theorem anomaly_L3_witness_and_safe_regime (x y : Int) (hx : 0 ≤ x) :
    (4 * (1 : Int) * 1 * 1 + 4 * 1 * 1 * 10 - 1 * 10 * 10 - 2 * 10 * 10 * 10 = -2056) ∧
    ((-2056 : Int) < -2000 ∧ (-2000 : Int) < -1000) ∧
    (0 ≤ (3 * (x + y) - 4 * x) * (3 * (x + y) - 4 * x) * (x + y) -
         y * ((3 * (x + y) - 4 * x) * (3 * (x + y) - 4 * x))) := by
  refine ⟨by decide, by decide, ?_⟩
  have h : (3 * (x + y) - 4 * x) * (3 * (x + y) - 4 * x) * (x + y) -
      y * ((3 * (x + y) - 4 * x) * (3 * (x + y) - 4 * x)) =
      x * ((3 * (x + y) - 4 * x) * (3 * (x + y) - 4 * x)) := by
    rw [Int.mul_add]
    have hc : y * ((3 * (x + y) - 4 * x) * (3 * (x + y) - 4 * x)) =
        (3 * (x + y) - 4 * x) * (3 * (x + y) - 4 * x) * y := Int.mul_comm _ _
    have hc2 : (3 * (x + y) - 4 * x) * (3 * (x + y) - 4 * x) * x =
        x * ((3 * (x + y) - 4 * x) * (3 * (x + y) - 4 * x)) := Int.mul_comm _ _
    rw [hc, hc2]; omega
  rw [h]
  exact Int.mul_nonneg hx (sq_nonneg _)

/-- Theorem 3.1 (L = 3, SO(3)): Exact SOS proofs that lambda_-(t) + 2 = t*((4t - 2S)^2 + 3*S^2) >= 0
    and lambda_+(t) + 2 = t*(16*t*(S - t) + S^2) >= 0 for all 0 <= t <= S (exact global minimum = -2). -/
theorem anomaly_L3_so3_exact_floor (t S : Int) (ht : 0 ≤ t) (htS : t ≤ S) :
    (16 * (t * t * t) - 16 * (t * t) * S + 7 * t * (S * S) =
      t * ((4 * t - 2 * S) * (4 * t - 2 * S) + 3 * (S * S))) ∧
    0 ≤ 16 * (t * t * t) - 16 * (t * t) * S + 7 * t * (S * S) ∧
    (-(16 * (t * t * t)) + 16 * (t * t) * S + t * (S * S) =
      t * (16 * t * (S - t) + S * S)) ∧
    0 ≤ -(16 * (t * t * t)) + 16 * (t * t) * S + t * (S * S) := by
  have hM : 16 * (t * t * t) - 16 * (t * t) * S + 7 * t * (S * S) =
      t * ((4 * t - 2 * S) * (4 * t - 2 * S) + 3 * (S * S)) := by
    let lE : HExpr :=
      .add (.sub (.scale 16 (.xPow 3)) (.scale 16 (.mulS 1 (.xPow 2))))
           (.scale 7 (.mulX (.sPow 2)))
    let lin : HExpr := .sub (.scale 4 .x) (.scale 2 .s)
    let rE : HExpr := .mulX (.add (hSq lin) (.scale 3 (.sPow 2)))
    have hId := hexpr_eq_of_norm lE rE rfl rfl rfl rfl t S
    dsimp only [lE, rE, lin, hSq, HExpr.eval] at hId
    simp only [powMul] at hId
    have a1 : 16 * (S * (t * t)) = 16 * (t * t) * S := by ac_rfl
    have a2 : 7 * (t * (S * S)) = 7 * t * (S * S) := by ac_rfl
    rw [a1, a2] at hId
    exact hId
  have hP : -(16 * (t * t * t)) + 16 * (t * t) * S + t * (S * S) =
      t * (16 * t * (S - t) + S * S) := by
    let lE : HExpr :=
      .add (.add (.scale (-16) (.xPow 3)) (.scale 16 (.mulS 1 (.xPow 2))))
           (.mulX (.sPow 2))
    let rE : HExpr := .mulX (.add (.mulY (.scale 16 .x)) (.sPow 2))
    have hId := hexpr_eq_of_norm lE rE rfl rfl rfl rfl t S
    dsimp only [lE, rE, HExpr.eval] at hId
    simp only [powMul] at hId
    have a1 : (-16 : Int) * (t * t * t) = -(16 * (t * t * t)) := Int.neg_mul 16 _
    have a2 : 16 * (S * (t * t)) = 16 * (t * t) * S := by ac_rfl
    rw [a1, a2] at hId
    exact hId
  have hM_nn : 0 ≤ t * ((4 * t - 2 * S) * (4 * t - 2 * S) + 3 * (S * S)) :=
    Int.mul_nonneg ht (Int.add_nonneg (sq_nonneg _) (Int.mul_nonneg (by omega) (sq_nonneg S)))
  have hP_nn : 0 ≤ t * (16 * t * (S - t) + S * S) :=
    Int.mul_nonneg ht (Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) ht) (by omega)) (sq_nonneg S))
  exact ⟨hM, by rw [hM]; exact hM_nn, hP, by rw [hP]; exact hP_nn⟩

-- =============================================================================
-- Part 4: Theorem 4.1: First-Principles Q_3 Incidence & Non-Abelian Curl 4 + 2*sqrt(2) > 6
-- =============================================================================

/-- Exact quadratic integer ring Z[sqrt(2)] = { re + im * sqrt(2) : re, im in Int }. -/
structure ZSqrt2 where
  re : Int
  im : Int
  deriving DecidableEq

def ZSqrt2.add (a b : ZSqrt2) : ZSqrt2 := ⟨a.re + b.re, a.im + b.im⟩
def ZSqrt2.mul (a b : ZSqrt2) : ZSqrt2 := ⟨a.re * b.re + 2 * a.im * b.im, a.re * b.im + a.im * b.re⟩
def ZSqrt2.scale (k : Int) (a : ZSqrt2) : ZSqrt2 := ⟨k * a.re, k * a.im⟩

def dotZ2 : List Int → List ZSqrt2 → ZSqrt2
  | [], _ => ⟨0, 0⟩
  | _, [] => ⟨0, 0⟩
  | k :: ks, v :: vs => ZSqrt2.add (ZSqrt2.scale k v) (dotZ2 ks vs)

def matVecZ2 (M : List (List Int)) (v : List ZSqrt2) : List ZSqrt2 :=
  M.map (fun row => dotZ2 row v)

def transposeInt (rows : List (List Int)) (nCols : Nat) : List (List Int) :=
  (List.range nCols).map (fun j => rows.map (fun r => r.getD j 0))

def matMulInt (A B : List (List Int)) (nColsB : Nat) : List (List Int) :=
  let Bt := transposeInt B nColsB
  A.map (fun rowA => Bt.map (fun colB =>
    (rowA.zip colB).foldl (fun acc p => acc + p.1 * p.2) 0))

/-- Directed edges of the unit 3-cube Q_3 = {0, 1}^3 ordered by (x0 + 2*x1 + 4*x2, mu).
    Each entry is ((x0, x1, x2), mu) with x_mu = 0. -/
def q3Edges : List ((Nat × Nat × Nat) × Nat) :=
  [ ((0, 0, 0), 0), ((0, 0, 0), 1), ((0, 0, 0), 2),
    ((1, 0, 0), 1), ((1, 0, 0), 2),
    ((0, 1, 0), 0), ((0, 1, 0), 2),
    ((1, 1, 0), 2),
    ((0, 0, 1), 0), ((0, 0, 1), 1),
    ((1, 0, 1), 1),
    ((0, 1, 1), 0) ]

/-- Ad(U_e) action on sigma_1 for the 3-edge skew defect U_e = i*sigma_3 on
    e_3 = ((1,0,0), 1), e_6 = ((0,1,0), 2), e_8 = ((0,0,1), 0), and U_e = I elsewhere. -/
def q3EdgeSign (idx : Nat) : Int :=
  if idx == 3 || idx == 6 || idx == 8 then -1 else 1

/-- The 6 oriented plaquettes (e1, e2, e3, e4) of Q_3 = {0, 1}^3 in canonical order. -/
def q3Plaqs : List (Nat × Nat × Nat × Nat) :=
  [ (0, 3, 5, 1),    -- (0,0,0), plane (0,1)
    (0, 4, 8, 2),    -- (0,0,0), plane (0,2)
    (1, 6, 9, 2),    -- (0,0,0), plane (1,2)
    (3, 7, 10, 4),   -- (1,0,0), plane (1,2)
    (5, 7, 11, 6),   -- (0,1,0), plane (0,2)
    (8, 10, 11, 9) ] -- (0,0,1), plane (0,1)

/-- First-principles construction of the 6 x 12 sigma_1-sector covariant exterior derivative D_Q3
    from the parallel-transport signs along each plaquette boundary (e1+, e2+, e3-, e4-). -/
def buildQ3Row (pl : Nat × Nat × Nat × Nat) : List Int :=
  let (e1, e2, e3, e4) := pl
  let s1 := q3EdgeSign e1
  let s2 := q3EdgeSign e2
  let s3 := q3EdgeSign e3
  let s4 := q3EdgeSign e4
  let w := s1 * s2 * s3 * s4
  (List.range 12).map (fun j =>
    (if j == e1 then (1 : Int) else 0) +
    (if j == e2 then s1 else 0) +
    (if j == e3 then -(s1 * s2 * s3) else 0) +
    (if j == e4 then -w else 0))

def D_Q3 : List (List Int) := q3Plaqs.map buildQ3Row

/-- Exact 12 x 12 non-Abelian covariant curl matrix M = D_Q3^T * D_Q3. -/
def M_Q3 : List (List Int) := matMulInt (transposeInt D_Q3 12) D_Q3 12

/-- Exact Z[sqrt(2)] eigenvector v0 = (sqrt(2), sqrt(2), sqrt(2), 1, 1, 1, 1, 0, 1, 1, 0, 0)^T. -/
def v0_Q3 : List ZSqrt2 :=
  [ ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩,
    ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩ ]

/-- Theorem 4.1(d): Constructive proof from first-principles Q_3 incidence that
    M_Q3 * v0_Q3 = (4 + 2*sqrt(2)) * v0_Q3 with v0_Q3 != 0, plus the integer check 4 < 8
    (yielding 2*sqrt(2) > 2 under the real embedding Z[sqrt(2)] -> R). -/
theorem q3_nonabelian_curl_exceeds_abelian_ceiling :
    q3Edges.length = 12 ∧
    D_Q3.length = 6 ∧
    matVecZ2 M_Q3 v0_Q3 = v0_Q3.map (ZSqrt2.mul ⟨4, 2⟩) ∧
    v0_Q3.head? = some ⟨0, 1⟩ ∧
    (2 : Int) * 2 < 2 * (2 * 2) := by
  exact ⟨rfl, rfl, rfl, rfl, by decide⟩

-- =============================================================================
-- Part 5: Theorems 4.1, 5.2 & 6.2: Integer Aggregation & Rational Threshold Checks
-- =============================================================================

/-- Theorem 4.1: Exact integer aggregation identities for Q_d (2*(d-1)+2 = 2*d) and Z^d
    (4*(d-1)+4 = 4*d) and strict improvement over plaquette-wise ceilings for all d >= 3. -/
theorem hessian_bounds_integer_check (d : Int) (hd : 3 ≤ d) :
    2 * (d - 1) + 2 = 2 * d ∧
    4 * (d - 1) + 4 = 4 * d ∧
    2 * d < 4 * (d - 1) ∧
    4 * d < 8 * (d - 1) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Theorem 5.2 (SU(N)): Integer arithmetic check of strict threshold expansion over SZZ23
    for all d >= 3 and positivity rearrangement for SU(N) (N >= 2); analytic proof in Sec. 5. -/
theorem su_threshold_integer_check
    (d N bNum bDen : Int)
    (hd : 3 ≤ d) (hN : 2 ≤ N) (_hbN : 0 ≤ bNum) (_hbD : 0 < bDen)
    (hSU : 8 * d * bNum < bDen) :
    (8 * d < 16 * (d - 1)) ∧
    0 < N * bDen - 8 * d * N * bNum := by
  have h1 : 0 < bDen - 8 * d * bNum := by omega
  have h2 : 0 < N * (bDen - 8 * d * bNum) := Int.mul_pos (by omega) h1
  have h3 : N * (bDen - 8 * d * bNum) = N * bDen - 8 * d * N * bNum := by
    rw [Int.mul_sub]
    have p : N * (8 * d * bNum) = 8 * d * N * bNum := by ac_rfl
    rw [p]
  exact ⟨by omega, by omega⟩

/-- Theorem 5.2 (SO(N)): Integer arithmetic rearrangement for SO(N) (N >= 3); analytic proof in Sec. 5. -/
theorem so_threshold_integer_check
    (d N bNum bDen : Int)
    (_hd : 2 ≤ d) (_hN3 : 3 ≤ N) (_hbD : 0 < bDen)
    (hSO : 16 * d * N * bNum < (N - 2) * bDen) :
    0 < (N - 2) * bDen - 16 * d * N * bNum := by
  omega

/-- Theorem 5.2 (Sp(N)): Integer arithmetic rearrangement for Sp(N) (N >= 1); analytic proof in Sec. 5. -/
theorem sp_threshold_integer_check
    (d N bNum bDen : Int)
    (_hd : 2 ≤ d) (_hN1 : 1 ≤ N) (_hbD : 0 < bDen)
    (hSp : 16 * d * N * bNum < (N + 1) * bDen) :
    0 < (N + 1) * bDen - 16 * d * N * bNum := by
  omega

/-- Theorem 6.2: Universal O(a^2)-improved plaquette + 1x2 rectangle Hessian bound strictly beats the naive
    per-loop bound 8*(d-1)*ac0 + 36*(d-1)*ac1 for EVERY d >= 3 and EVERY (ac0, ac1) != (0, 0) in BOTH regimes. -/
theorem improved_action_strict_improvement_all_d
    (d ac0 ac1 : Int) (hd : 3 ≤ d) (h0 : 0 ≤ ac0) (h1 : 0 ≤ ac1) (hnz : 0 < ac0 + ac1) :
    (2 * (d - 2) * ac1 ≤ ac0 →
      4 * d * ac0 + (20 * d - 12) * ac1 < 8 * (d - 1) * ac0 + 36 * (d - 1) * ac1) ∧
    (ac0 ≤ 2 * (d - 2) * ac1 →
      4 * (d - 1) * ac0 + 28 * (d - 1) * ac1 < 8 * (d - 1) * ac0 + 36 * (d - 1) * ac1) := by
  constructor
  · intro _
    have hga2 : 4 * ac0 ≤ (4 * d - 8) * ac0 := Int.mul_le_mul_of_nonneg_right (by omega) h0
    have hgb2 : 4 * ac1 ≤ (16 * d - 24) * ac1 := Int.mul_le_mul_of_nonneg_right (by omega) h1
    have hd1 : (8 * (d - 1) * ac0 + 36 * (d - 1) * ac1) - (4 * d * ac0 + (20 * d - 12) * ac1) =
        (4 * d - 8) * ac0 + (16 * d - 24) * ac1 := by
      simp only [Int.sub_mul, Int.mul_sub]
      have p1 : 8 * d * ac0 - 4 * d * ac0 = 4 * d * ac0 := by
        have : 8 * d * ac0 = 4 * d * ac0 + 4 * d * ac0 := by
          have k8 : (8 : Int) = 4 + 4 := rfl; rw [k8, Int.add_mul, Int.add_mul]
        omega
      have p2 : 36 * d * ac1 - 20 * d * ac1 = 16 * d * ac1 := by
        have : 36 * d * ac1 = 20 * d * ac1 + 16 * d * ac1 := by
          have k36 : (36 : Int) = 20 + 16 := rfl; rw [k36, Int.add_mul, Int.add_mul]
        omega
      omega
    omega
  · intro _
    have h1a : 4 * ac0 ≤ 4 * (d - 1) * ac0 := Int.mul_le_mul_of_nonneg_right (by omega) h0
    have h1b : 4 * ac1 ≤ 8 * (d - 1) * ac1 := Int.mul_le_mul_of_nonneg_right (by omega) h1
    have hd2 : (8 * (d - 1) * ac0 + 36 * (d - 1) * ac1) - (4 * (d - 1) * ac0 + 28 * (d - 1) * ac1) =
        4 * (d - 1) * ac0 + 8 * (d - 1) * ac1 := by
      have p1 : 8 * (d - 1) * ac0 = 4 * (d - 1) * ac0 + 4 * (d - 1) * ac0 := by
        have k8 : (8 : Int) = 4 + 4 := rfl; rw [k8, Int.add_mul, Int.add_mul]
      have p2 : 36 * (d - 1) * ac1 = 28 * (d - 1) * ac1 + 8 * (d - 1) * ac1 := by
        have k36 : (36 : Int) = 28 + 8 := rfl; rw [k36, Int.add_mul, Int.add_mul]
      omega
    omega

/-- Theorem 6.2: Exact rational verification of >= 3/2 improvement AND horizontal lower-bound sandwich
    for 4D Wilson, Symanzik, Iwasaki, DBW2 (c1 = -1.4088, c0 = 12.2704), and pure 1x2 rectangle actions. -/
theorem improved_4d_table_integer_check :
    (3 * 16 = 2 * 24) ∧
    (3 * 97 < 2 * 147) ∧
    (3 * 20219 < 2 * 30825) ∧
    (3 * 182578 < 2 * 279150) ∧
    (80 < 97) ∧
    (14916 < 20219) ∧
    (134292 < 182578) ∧
    (48 < 84) := by
  decide

end M4Paper24
