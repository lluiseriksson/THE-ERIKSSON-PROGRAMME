import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7YF9V766RJ8C0TMJ/
  Paper: Sharp asymptotics for optimized port based teleportation
  Source: papers/2026/12/7Y/ARR-2026-7YF9V766RJ8C0TMJ/src/lean/Port.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
Finite algebra in the port fidelity problem. Rows and finite sums use exact
integers. A common denominator can be cleared before applying the lemmas.
No continuum, Hilbert space, or transcendental facts are assumed as axioms.
-/
namespace Port
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

local macro "collectZ" : tactic => `(tactic|(
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.zero_mul, Int.mul_zero]
  <;> (try simp only [← Int.mul_assoc])
  <;> omega))

variable {α β : Type}

def tot (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

theorem swapSums (xs : List α) (ys : List β) (w : α → β → Int) :
    tot xs (fun x => tot ys (w x)) = tot ys (fun y => tot xs (fun x => w x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [tot, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at *; omega
  | cons x xs ih =>
    simp only [tot, List.map_cons, List.sum_cons] at *
    rw [ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys h => simp only [List.map_cons, List.sum_cons] at *; omega

theorem permTotal {xs ys : List α} (p : xs.Perm ys) (w : α → Int) :
    tot xs w = tot ys w := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [tot, List.map_cons, List.sum_cons] at *; omega
  | swap => simp only [tot, List.map_cons, List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- At a repeated coordinate, transposition permutes the incoming terms
and reverses their signs, including the zero terms. -/
theorem cancellation (xs : List α) (p : α → α) (w : α → Int)
    (hp : (xs.map p).Perm xs) (hw : ∀ i, w (p i) = -w i) : tot xs w = 0 := by
  have hn : tot (xs.map p) w = -tot xs w := by
    clear hp
    induction xs with
    | nil => simp [tot]
    | cons x xs ih =>
      simp only [tot, List.map_cons, List.sum_cons, hw] at *
      omega
  have he := permTotal hp w
  omega

def squares (xs : List Int) : Int := tot xs (fun x => x*x)
def spread : List Int → Int
  | [] => 0
  | x :: xs => tot xs (fun y => (x-y)*(x-y)) + spread xs

theorem distanceSum (x : Int) (xs : List Int) :
    tot xs (fun y => (x-y)*(x-y)) =
      (xs.length : Int)*x*x - 2*x*xs.sum + squares xs := by
  induction xs with
  | nil => simp [tot, squares]
  | cons y ys ih =>
    simp only [squares, tot, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one] at *
    rw [ih]
    collectZ

/-- Complete graph energy at a single output site, also the tangent frame identity. -/
theorem frame (xs : List Int) :
    spread xs + xs.sum*xs.sum = (xs.length : Int)*squares xs := by
  induction xs with
  | nil => simp [spread, squares, tot]
  | cons x xs ih =>
    rw [spread, distanceSum, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    have hs : squares (x::xs) = x*x + squares xs := rfl
    rw [hs]
    collectZ

def row (dirs : List β) (f : β → α → Int) (x : α) := dirs.map (fun j => f j x)

theorem rowIdentity (sites : List α) (dirs : List β) (f : β → α → Int) :
    tot sites (fun x => spread (row dirs f x)) +
    tot sites (fun x => (row dirs f x).sum ^ 2) =
    (dirs.length : Int) * tot sites (fun x => squares (row dirs f x)) := by
  induction sites with
  | nil => simp [tot]
  | cons x xs ih =>
    have h := frame (row dirs f x)
    have hl : (row dirs f x).length = dirs.length := List.length_map _
    rw [hl] at h
    simp only [tot, List.map_cons, List.sum_cons] at ih ⊢
    rw [Int.mul_add, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    omega

/-- Exact defect of the sum of incoming shifts. The hypothesis is the
preservation of squared mass by each shift on the ambient lattice. -/
theorem latticeDefect (sites : List α) (dirs : List β) (f : β → α → Int)
    (mass : Int) (iso : ∀ j, tot sites (fun x => f j x * f j x) = mass) :
    tot sites (fun x => spread (row dirs f x)) +
    tot sites (fun x => (row dirs f x).sum ^ 2) =
    (dirs.length : Int) ^ 2 * mass := by
  rw [rowIdentity]
  have h : tot sites (fun x => squares (row dirs f x)) =
           tot dirs (fun j => tot sites (fun x => f j x * f j x)) := by
    rw [← swapSums sites dirs (fun x j => f j x * f j x)]
    simp [tot, squares, row, Function.comp_def]
  rw [h]
  have he : tot dirs (fun j => tot sites (fun x => f j x * f j x)) =
      (dirs.length : Int) * mass := by
    clear h
    induction dirs with
    | nil => simp [tot]
    | cons j js ih =>
      change tot sites (fun x => f j x * f j x) +
        tot js (fun i => tot sites (fun x => f i x * f i x)) = _
      rw [iso, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
      collectZ
  rw [he]
  collectZ

theorem variance (xs : List Int) (a : Int) :
    (xs.length : Int) * tot xs (fun x => (x-a)*(x-a)) =
      spread xs + (xs.sum - (xs.length : Int)*a)^2 := by
  have h : tot xs (fun x => (x-a)*(x-a)) = tot xs (fun x => (a-x)*(a-x)) := by
    have e : (fun x : Int => (x-a)*(x-a)) = (fun x => (a-x)*(a-x)) := by
      funext x; collectZ
    rw [e]
  rw [h, distanceSum]
  have he := frame xs
  collectZ


theorem addTotal (xs : List α) (f g : α → Int) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih => simp only [tot, List.map_cons, List.sum_cons] at *; omega

theorem mulTotal (xs : List α) (c : Int) (f : α → Int) :
    tot xs (fun x => c * f x) = c * tot xs f := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih => simp only [tot, List.map_cons, List.sum_cons] at *; rw [ih, Int.mul_add]

def block (xs : List α) (a : α → α → Int) :=
  tot xs (fun i => tot xs (a i))

theorem blockAdd (xs : List α) (a b : α → α → Int) :
    block xs (fun i j => a i j + b i j) = block xs a + block xs b := by
  unfold block
  simp only [addTotal]

theorem blockScale (xs : List α) (c : Int) (a : α → α → Int) :
    block xs (fun i j => c * a i j) = c * block xs a := by
  unfold block
  simp only [mulTotal]

theorem blockReverse (xs : List α) (a : α → α → Int) :
    block xs (fun i j => a j i) = block xs a := (swapSums xs xs a).symm

/-- Symmetric localization with w(i,j) = v(i) A(i,j) v(j), m(i) = v(i)^2.
The row equation is the tilted eigenvector equation multiplied by v(i). -/
theorem localization (xs : List α) (w : α → α → Int) (m g u : α → Int) (E t : Int)
    (sym : ∀ i j, w i j = w j i)
    (eig : ∀ i, tot xs (w i) = (E + t*g i)*m i) :
    block xs (fun i j => w i j * (u i - u j)^2) +
      2 * block xs (fun i j => w i j * u i * u j) =
    2 * tot xs (fun i => (u i)^2 * ((E + t*g i)*m i)) := by
  let a := fun i j => (u i)^2 * w i j
  have e : (fun i j => w i j * (u i - u j)^2 + 2 * (w i j * u i * u j)) =
      (fun i j => a i j + a j i) := by
    funext i j
    unfold a
    rw [sym j i]
    collectZ
  rw [← blockScale, ← blockAdd, e, blockAdd, blockReverse xs a]
  change tot xs (fun i => tot xs (fun j => (u i)^2 * w i j)) +
    tot xs (fun i => tot xs (fun j => (u i)^2 * w i j)) = _
  simp only [mulTotal, eig]
  omega

theorem totalMono (xs : List α) (f g : α → Int) (h : ∀ i, f i ≤ g i) :
    tot xs f ≤ tot xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_le_add (h x) ih

/-- A Lipschitz bound on the support of the weighted graph gives a
global localization error, with each directed edge counted once. -/
theorem localizationBound (xs : List α) (w : α → α → Int) (m g u : α → Int)
    (E t B : Int) (sym : ∀ i j, w i j = w j i)
    (eig : ∀ i, tot xs (w i) = (E + t*g i)*m i)
    (pos : ∀ i j, 0 ≤ w i j)
    (lip : ∀ i j, 0 < w i j → (u i - u j)^2 ≤ B) :
    2 * tot xs (fun i => (u i)^2 * ((E + t*g i)*m i)) ≤
    B * block xs w + 2 * block xs (fun i j => w i j * u i * u j) := by
  rw [← localization xs w m g u E t sym eig, ← blockScale xs B w]
  apply Int.add_le_add_right
  unfold block
  apply totalMono
  intro i
  apply totalMono
  intro j
  change w i j * (u i - u j)^2 ≤ B * w i j
  have hp := pos i j
  rcases Int.lt_or_eq_of_le hp with h | h
  · rw [Int.mul_comm B]
    exact Int.mul_le_mul_of_nonneg_left (lip i j h) hp
  · have hz : w i j = 0 := h.symm
    rw [hz, Int.zero_mul, Int.mul_zero]; exact Int.le_refl _

/-- Algebra for the norm growth along iterates of the raising map.
Here c is the squared norm at this rung and b at the previous rung.
The input inequalities come from the positive commutator and Schwarz. -/
theorem ladderStep (a b c e : Int) (hb : 0 < b) (hc : 0 ≤ c)
    (prev : a*b ≤ c) (logconvex : c*c ≤ b*e) : a*c ≤ e := by
  apply Int.le_of_mul_le_mul_left _ hb
  have p := Int.mul_le_mul_of_nonneg_right prev hc
  rw [Int.mul_comm a b, Int.mul_assoc] at p
  exact Int.le_trans p logconvex

theorem ladder (a : Int) (norms : Nat → Int) (pos : ∀ n, 0 < norms n)
    (seed : a * norms 0 ≤ norms 1)
    (logconvex : ∀ n, norms (n+1)*norms (n+1) ≤ norms n*norms (n+2)) :
    ∀ n, a * norms n ≤ norms (n+1) := by
  intro n
  induction n with
  | zero => exact seed
  | succ n ih =>
    exact ladderStep _ _ _ _ (pos n) (Int.le_of_lt (pos (n+1))) ih (logconvex n)

/-- Square completion in the perturbation of a strongly convex minimum. -/
theorem envelope (d k x p : Int) :
    4*k*d*(k*d*x*x - p*x) + p*p = (2*k*d*x-p)^2 := by
  collectZ

/-- Normalization with the staircase in positive coordinates. -/
theorem traceShift (d n m : Int) (h : 2*m = d*(d+1)) :
    2*(n+m) = 2*n + d*d + d := by
  rw [Int.mul_add, h]; collectZ

theorem deviationsNonneg (x : Int) (xs : List Int) :
    0 ≤ tot xs (fun z => (x-z)*(x-z)) := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons z zs ih =>
    have q : 0 ≤ (x-z)*(x-z) := by
      by_cases hl : z ≤ x
      · exact Int.mul_nonneg (by omega) (by omega)
      · have hn : 0 ≤ -(x-z) := by omega
        simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn
    exact Int.add_nonneg q ih

theorem spreadNonneg (xs : List Int) : 0 ≤ spread xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_nonneg (deviationsNonneg x xs) ih

/-- Finite strict moment inequality used in the curvature calculation. -/
theorem momentStrict (x y : Int) (xs : List Int) (h : x ≠ y) :
    (x::y::xs).sum^2 < ((x::y::xs).length : Int)*squares (x::y::xs) := by
  have hs : 0 < (x-y)*(x-y) := by
    by_cases hl : y < x
    · exact Int.mul_pos (by omega) (by omega)
    · have hn : 0 < -(x-y) := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_pos hn hn
  have hs' := deviationsNonneg x xs
  have h2 := spreadNonneg (y::xs)
  have h3 := frame (x::y::xs)
  rw [spread] at h3
  change (x-y)*(x-y) + tot xs (fun z => (x-z)*(x-z)) + spread (y::xs) + _ = _ at h3
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  omega


theorem squareNonneg (x : Int) : 0 ≤ x^2 := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn

/-- Two tails of a clipped ramp, represented by submasses l and r of m.
The lower bound holds about every center, in particular the mean. -/
theorem tails (xs : List α) (m l r f : α → Int) (L c : Int)
    (submass : ∀ i, l i + r i ≤ m i)
    (left : ∀ i, l i = 0 ∨ f i = -L) (right : ∀ i, r i = 0 ∨ f i = L)
    (ql : tot xs m ≤ 4 * tot xs l) (qr : tot xs m ≤ 4 * tot xs r)
    (hp : 0 ≤ tot xs m) :
    tot xs m * L^2 ≤ 2 * tot xs (fun i => m i * (f i-c)^2) := by
  have bound : tot xs (fun i => (-L-c)^2 * l i + (L-c)^2 * r i) ≤
      tot xs (fun i => m i * (f i-c)^2) := by
    apply totalMono
    intro i
    have e1 : (-L-c)^2 * l i = l i * (f i-c)^2 := by
      rcases left i with h|h
      · rw [h, Int.mul_zero, Int.zero_mul]
      · rw [h, Int.mul_comm]
    have e2 : (L-c)^2 * r i = r i * (f i-c)^2 := by
      rcases right i with h|h
      · rw [h, Int.mul_zero, Int.zero_mul]
      · rw [h, Int.mul_comm]
    change (-L-c)^2 * l i + (L-c)^2 * r i ≤ m i * (f i-c)^2
    rw [e1, e2, ← Int.add_mul]
    exact Int.mul_le_mul_of_nonneg_right (submass i) (squareNonneg _)
  rw [addTotal, mulTotal, mulTotal] at bound
  have hl := Int.mul_le_mul_of_nonneg_left ql (squareNonneg (-L-c))
  have hr := Int.mul_le_mul_of_nonneg_left qr (squareNonneg (L-c))
  have he : (-L-c)^2 * tot xs m + (L-c)^2 * tot xs m =
    2*(tot xs m * L^2 + tot xs m * c^2) := by
      rw [Int.two_mul]; collectZ
  rw [Int.mul_left_comm _ 4] at hl hr
  have hc := Int.mul_nonneg hp (squareNonneg c)
  omega

/-- The window estimate for a finite weighted graph. The last three
hypotheses are the spectral gap inequality, domination by the weights
on internal edges, and a bound on the sum of those weights. -/
theorem medianWindow (xs : List α) (m l r f : α → Int) (L c gap d P : Int)
    (w inner : α → α → Int)
    (submass : ∀ i, l i + r i ≤ m i)
    (left : ∀ i, l i = 0 ∨ f i = -L) (right : ∀ i, r i = 0 ∨ f i = L)
    (ql : tot xs m ≤ 4 * tot xs l) (qr : tot xs m ≤ 4 * tot xs r)
    (hp : 0 ≤ tot xs m) (hg : 0 ≤ gap)
    (poincare : gap * (2 * tot xs (fun i => m i * (f i-c)^2)) ≤
      block xs (fun i j => w i j * (f i - f j)^2))
    (localCost : ∀ i j, w i j * (f i - f j)^2 ≤ inner i j)
    (windowCost : block xs inner ≤ d * P) :
    gap * (tot xs m * L^2) ≤ d * P := by
  have h := tails xs m l r f L c submass left right ql qr hp
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left h hg) ?_
  refine Int.le_trans poincare (Int.le_trans ?_ windowCost)
  unfold block
  exact totalMono xs _ _ (fun i => totalMono xs _ _ (localCost i))

end Port
