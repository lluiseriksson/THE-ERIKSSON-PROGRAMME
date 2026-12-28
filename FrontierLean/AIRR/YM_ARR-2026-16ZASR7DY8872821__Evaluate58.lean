-- Constructive Lean 4.36.0 port (TEP-BUILDER v2) of ARR-2026-16ZASR7DY8872821 (src/lean/Evaluate58.lean).
-- Tactic-only changes replace Classical.choice-emitting tactics (grind/simp/omega-on-iff/eq_of_beq)
-- with constructive Int/Nat steps; all theorem statements and types are preserved verbatim.

/-
  Second implementation of the evaluation of Section 7, over `Nat`, in units of 10^(-12)
  with upward rounding.  It is written from the statements of the paper.  The kernel
  runs it for the rows listed at the end at reduced size.  `Replay.lean` runs the
  compiled code for all rows at full size.
  Proved here: the three rounding operations round upward, and the output of the
  kernel runs satisfies 10c + 12c^2 < 1.  NOT proved here: that the inequalities
  being evaluated hold for the single-link law (that is Sections 2 to 5 of the paper).
-/
namespace Evaluate58

def S : Nat := 1000000000000

/-! ## Forced evaluation, so that kernel reduction shares values -/

def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

def seq {α : Type} : List Nat → (List Nat → α) → α
  | [], f => f []
  | x :: xs, f => force x fun y => seq xs fun ys => f (y :: ys)

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by
  cases x <;> rfl

/-! ## Rounded arithmetic -/

/-- Ceiling of `a / b`. -/
def cdiv (a b : Nat) : Nat := (a + (b - 1)) / b

def mul (a b : Nat) : Nat := cdiv (a * b) S

def newton : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | f + 1, n, r => force ((r + n / r) / 2) fun t => cond (Nat.ble r t) r (newton f n t)

/-- Upper bound for the square root; the candidate is checked, so soundness is immediate. -/
def root (x : Nat) : Nat :=
  force (x * S) fun n => force (newton 200 n (2 ^ ((n.log2 + 2) / 2))) fun r =>
    if n ≤ r * r then r else if n ≤ (r + 1) * (r + 1) then r + 1 else n

def mn (x y : Nat) : Nat := force x fun a => force y fun b => cond (Nat.ble a b) a b

theorem cdiv_sound (a b : Nat) (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h := Nat.div_add_mod (a + (b - 1)) b
  have h2 := Nat.mod_lt (a + (b - 1)) hb
  rw [Nat.mul_comm] at h
  omega

/-- `x <= a/S` and `y <= b/S` give `x*y <= mul a b / S`; here for the numerators. -/
theorem mul_sound (a b : Nat) : a * b ≤ mul a b * S :=
  cdiv_sound _ _ (by decide)

theorem root_sound (x : Nat) : x * S ≤ root x * root x := by
  unfold root
  simp only [force_eq]
  split
  · assumption
  · split
    · assumption
    · exact Nat.le_mul_self _

theorem mn_eq (x y : Nat) : mn x y = min x y := by
  unfold mn
  simp only [force_eq]
  cases h : Nat.ble x y
  · have : ¬ x ≤ y := by intro h'; rw [Nat.ble_eq_true_of_le h'] at h; cases h
    simp only [Bool.cond_false]; omega
  · have := Nat.le_of_ble_eq_true h
    simp only [Bool.cond_true]; omega

/-! ## The inequalities -/

/-- Group constants (Table 2) and sizes.  `K0 = kn/kd`, `gamma = gn/gd`, coupling `uu * 10^(-6)`. -/
structure Cfg where
  su : Bool
  N : Nat
  kn : Nat
  kd : Nat
  gn : Nat
  gd : Nat
  uu : Nat
  MM : Nat
  KL : Nat

/-- Derived constants, all rounded up. -/
structure Par where
  su : Bool
  N : Nat
  top : Nat
  KL : Nat
  r : Nat
  h : Nat
  b : Nat
  p : Nat
  al : Nat
  rho : Nat
  iK : Nat
  sK : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  gn : Nat
  gd : Nat
  inv : List Nat
  igam : Nat

structure St where
  M : List Nat
  I : List Nat
  Z : List (List Nat)
  y2 : Nat

def at' (l : List Nat) (i : Nat) : Nat := l.getD i S

def sumTo (n : Nat) (f : Nat → Nat) : Nat := (List.range n).foldl (fun s i => force (s + f i) id) 0

def par (c : Cfg) : Par :=
  let ten6 := 1000000
  let kd := c.kd * ten6
  let kn := c.kn * ten6 - 6 * c.uu * c.kd
  let top := if c.su then min c.MM (c.N * c.N - 1) else c.MM
  let q (a b : Nat) : Nat := cdiv (a * S) b
  let iK := q kd kn
  { su := c.su, N := c.N, top := top, KL := c.KL
    r := force (q (6 * c.uu) ten6) id, h := force (q (3 * c.uu) ten6) id
    b := force (if c.su then q (3 * c.uu) ten6 else q (6 * c.uu * c.gd) (ten6 * c.gn)) id
    p := force (if c.su then 2 * S else q (2 * c.gd) c.gn) id
    al := if c.su then 2 else 1
    rho := force (if c.su then S else if 2 * c.gd ≤ 2 * c.gn then S else q (2 * c.gd - c.gn) c.gn) id
    iK := force iK id, sK := force (root iK) id
    n1 := force (q 1 c.N) id, n2 := force (q 1 (c.N * c.N)) id
    n3 := force (root (q 1 (c.N * c.N * c.N))) id
    gn := c.gn, gd := c.gd
    inv := seq ((List.range (top + 1)).map fun k =>
      if c.su then q (c.N * c.N) (c.N * c.N - k) else S) id
    igam := force (q (2 * c.gd) c.gn) id }

section
variable (P : Par)

def z (s : St) (m d : Nat) : Nat := at' (s.Z.getD m []) (mn d (m - d))

def V (s : St) (a : Nat) : Nat := if a == 1 then mn (P.al * s.y2) P.iK else a * a * P.iK

def cv (s : St) (a c : Nat) : Nat := root (mul (V P s a) (V P s c))

def tail (s : St) (k nq : Nat) : Nat :=
  if P.su then mul (mul (mul P.r (root s.y2)) (if k == 1 then root s.y2 else k * P.sK)) nq
  else cdiv ((k - 1) * P.gd * S) (P.N * P.gn)

def eps (s : St) : Nat :=
  let e := mul P.b (at' s.M 2)
  if P.su then e + mul P.n2 (at' s.M 1) + mul P.r (mul (at' s.M 1) (at' s.I 1) + mul s.y2 P.n2) else e

def M0 (s : St) (a : Nat) : Nat := if a == 1 then mn (at' s.M 1) (P.b + eps P s) else at' s.M a

def stepM (s : St) (k : Nat) : Nat :=
  let t := sumTo (k - 1) fun i => (i + 1) *
    (mul (at' s.M (i + 1)) (M0 P s (k - 1 - i)) + mul (cv P s (i + 1) (k - 1 - i)) P.n3)
  mul (at' P.inv k) (mul P.b (if k == 1 then S else at' s.M (k - 1)) + mul P.b (at' s.M (k + 1))
    + cdiv (mul P.p t) k + tail P s k P.n3)

def stepI (s : St) (k : Nat) : Nat :=
  let t := sumTo (k - 1) fun i => (k - 1 - i) *
    (mul (M0 P s (i + 1)) (at' s.I (k - 1 - i)) + mul (at' s.I (i + 1)) (M0 P s (k - 1 - i))
      + mul (cv P s (i + 1) (k - 1 - i)) P.n2)
  mul (at' P.inv k) (mul P.b (at' s.I (k - 1) + at' s.I (k + 1)) + cdiv (mul P.p t) k
    + mul (mul P.r (at' s.M k)) (at' s.I 1) + tail P s k P.n2)

/-- Contribution of the pair `i < j` to the sum over pairs for a word with marks `0` and `d`:
the marked arcs are found by counting marks. -/
def pairTerm (s : St) (m d i j : Nat) : Nat :=
  let a := j - i
  let zero := i == 0
  let dIn := Nat.ble i d && Nat.blt d j
  let far := Nat.blt 1 a && Nat.blt a (m - 1)
  if zero && dIn then
    mul (cv P s a (m - a)) P.n3 + (if far then mul (z s a d) (at' s.M (m - a)) else 0)
  else if !zero && !dIn then
    let dist := if Nat.ble j d then d - a else d
    mul (cv P s a (m - a)) P.n3 + (if far then mul (z s (m - a) dist) (at' s.M a) else 0)
  else
    mul (cv P s a (m - a)) P.n2 + (if far then mul (at' s.M a) (at' s.M (m - a)) else 0)

def stepZ (s : St) (m d : Nat) : Nat :=
  force (eps P s) fun e => force (M0 P s 1) fun m1 =>
  let pairs := sumTo m fun j => sumTo j fun i => pairTerm P s m d i j
  let fwd := mul P.b (d * z s (m + 1) (d + 1) + (m - d) * z s (m + 1) d)
  if m == 2 then
    let t := pairs + mn (mul m1 m1) (mul P.b e + mul e e)
    mul (at' P.inv 2) (cdiv (2 * mul P.b (at' s.M 1) + fwd + mul P.p t) 2 + tail P s 2 P.n3)
  else
    let back := sumTo m fun i =>
      let marked := i == 0 || i == d
      let g := if Nat.ble 1 i && Nat.ble i d then d - 1 else d
      force (if g == 0 || g == m - 1 then at' s.M (m - 1) else z s (m - 1) g) fun low =>
      if marked then
        mn (mul P.b low + mul (mul P.p m1) (at' s.M (m - 1)))
          (mul (mul P.b P.rho) low + mul (mul P.p e) (at' s.M (m - 1)))
      else mul P.b low + mul (mul P.p m1) low
    mul (at' P.inv m) (cdiv (back + fwd + mul P.p pairs) m + tail P s m P.n3)

def gfac (s : St) (k : Nat) : Nat := root (cdiv (S + z s (2 * k) k) 2)

/-- One row of the covariance system: constant term and coefficients of `L_0, L_1, ...`. -/
def covRow (s : St) (om ph k : Nat) : Nat × List Nat :=
  force (eps P s) fun e => force (M0 P s 1) fun m1 =>
  let fl := sumTo (k - 1) fun i =>
    let a := i + 1
    a * root (2 * a * a * V P s (k - a) + 2 * (k - a) * (k - a) * V P s a)
  let extra :=
    if P.su then
      mul (mul P.r ph) (root (2 * k * k * s.y2 + 2 * (if k == 1 then s.y2 else k * k * P.iK)))
    else if Nat.ble 4 k then cdiv ((k - 1) * (k - 2) * ph) 2 else 0
  let const := mul om (gfac s k) + cdiv (P.al * mul ph fl) k + extra
  let x := P.h + P.al * m1
  let adj := cdiv (mn x (mul P.rho P.h + P.al * e) + (k - 1) * x) k
  let coef := (List.range (P.KL + 2)).map fun j =>
    (if j == k + 1 then P.h else 0)
    + (if P.su then (if j == 1 then mul P.r (M0 P s k) else 0)
        + (if j == k then mul P.r (at' s.I 1) else 0)
       else if k == 3 && j == 1 then P.n1 else 0)
    + (if Nat.ble 2 k && j + 1 == k then adj else 0)
    + (if Nat.ble 3 k && j == 1 then P.al * at' s.M (k - 1) else 0)
    + (if Nat.ble 2 j && Nat.ble (j + 2) k then
        cdiv (P.al * (k - j) * at' s.M (k - j)) k + cdiv (P.al * j * at' s.M (k - j)) k else 0)
  force const fun t => seq coef fun c => (t, c)

def dot : List Nat → List Nat → Nat
  | a :: as, b :: bs => mul a b + dot as bs
  | _, _ => 0

def covStep (rows : List (Nat × Nat × List Nat)) (L : List Nat) : List Nat :=
  rows.foldl (fun L q =>
    force (mn (at' L q.1) (mul (if P.su then at' P.inv q.1 else P.igam) (q.2.1 + dot q.2.2 L)))
      fun v => L.set q.1 v) L

def close (t : Nat) : List Nat → List Nat → Bool
  | a :: as, b :: bs => Nat.ble a (b + t) && close t as bs
  | _, _ => true

def covLoop (rows : List (Nat × Nat × List Nat)) : Nat → List Nat → List Nat
  | 0, L => L
  | f + 1, L => seq (covStep P rows L) fun L' => cond (close 100 L L') L' (covLoop rows f L')

def cov (s : St) (om eta : Nat) : List Nat :=
  force (mul (mul eta P.sK) P.n1) fun ph =>
  let ks := (List.range (min P.KL P.top)).map (· + 1)
  let start := (List.range (P.KL + 2)).map fun k =>
    if k == 0 then 0 else k * mul (mul (gfac s k) eta) P.sK
  seq start fun L => covLoop P (ks.map fun k => (k, covRow P s om ph k)) 3000 L

def sweepMI (s : St) : St :=
  (List.range P.top).foldl (fun s i =>
    let k := i + 1
    force (mn (at' s.M k) (stepM P s k)) fun v =>
      let s' := { s with M := s.M.set k v }
      if P.su then force (mn (mn (at' s.I k) v) (stepI P s' k)) fun w => { s' with I := s.I.set k w }
      else s') s

def sweepZ (s : St) : St :=
  (List.range (P.top + 1)).foldl (fun s m => if m < 2 then s else
    (List.range (m / 2)).foldl (fun s i =>
      force (mn (z s m (i + 1)) (stepZ P s m (i + 1))) fun v =>
        { s with Z := s.Z.set m ((s.Z.getD m []).set (i + 1) v) }) s) s

def sweep (s : St) : St :=
  let s := sweepZ P (sweepMI P s)
  force (cdiv (S + z s 2 1) 2) fun w =>
  force (mn (mn s.y2 (mul w P.iK)) (at' (cov P s (root w) (root s.y2)) 1)) fun v => { s with y2 := v }

def same (s t : St) : Bool :=
  close 1000 s.M t.M && close 1000 s.I t.I && Nat.ble s.y2 (t.y2 + 1000)
    && (s.Z.zip t.Z).all fun q => close 1000 q.1 q.2

def loop : Nat → St → St
  | 0, s => s
  | f + 1, s => let t := sweep P s; cond (same s t) t (loop f t)

end

def init (c : Cfg) (P : Par) : St :=
  { M := List.replicate (c.MM + 2) S
    I := 0 :: List.replicate (c.MM + 1) (if c.su then S else 0)
    Z := (List.range (c.MM + 1)).map fun m => List.replicate (m / 2 + 1) S
    y2 := P.iK }

/-- Upper bound for `u * L_1`, in units of 10^(-12), after at most `n` sweeps. -/
def evaluate (c : Cfg) (n : Nat) : Nat :=
  let P := par c
  let s := loop P n (init c P)
  cdiv (c.uu * at' (cov P s S P.sK) 1) 1000000

def starOK (c : Nat) : Bool := Nat.blt (10 * c * S + 12 * c * c) (S * S)

def suCfg (N uu MM KL : Nat) : Cfg := ⟨true, N, 1, 2, 1, 1, uu, MM, KL⟩
def soCfg (N uu MM KL : Nat) : Cfg := ⟨false, N, N - 2, 4 * N, N - 1, N, uu, MM, KL⟩
def spCfg (n uu MM KL : Nat) : Cfg := ⟨false, 2 * n, n + 1, 4 * n, 2 * n + 1, 2 * n, uu, MM, KL⟩
def spUniCfg (n uu MM KL : Nat) : Cfg := ⟨false, 2 * n, 1, 4, 1, 1, uu, MM, KL⟩

/-- The run with at most `n` sweeps returns `c`, and `10 c + 12 c^2 < 1` in units of `10^(-12)`. -/
def certifies (cfg : Cfg) (n c : Nat) : Bool := evaluate cfg n == c && starOK c

theorem certifies_star (cfg : Cfg) (n c : Nat) (h : certifies cfg n c = true) :
    evaluate cfg n = c ∧ 10 * c * S + 12 * c * c < S * S := by
  unfold certifies starOK at h
  rw [Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

end Evaluate58
