import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2SJ5Q76B8H81QTTF/
  Paper: Spectral fibers of antipodal tridiagonal matrices
  Source: papers/2026/12/2S/ARR-2026-2SJ5Q76B8H81QTTF/src/lean/Antipodal.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

namespace Antipodal

/- Read the edge list from right to left. The two entries of a state
   for a path of size k are W_k and W_(k−1). -/
def chain (a z : Int) : List Int → Int × Int
  | [] => (z + a, 1)
  | x :: xs =>
    let w := chain a z xs
    (z * w.1 + x * w.2, w.1)

def cross (u v : Int × Int) := u.1 * v.2 + v.1 * u.2

def P (a b z : Int) (xs : List Int) :=
  (chain a z xs).1 - b * (chain a z xs).2

def Q (a b z : Int) (xs : List Int) :=
  (chain a z xs).1 + b * (chain a z xs).2

theorem crossStep (z x u v s t : Int) :
    cross (z * u + x * v, u) (-z * s + x * t, s) =
      x * cross (u,v) (s,t) := by
  simp only [cross, Int.add_mul, Int.mul_add, Int.neg_mul]
  rw [show z*u*s = z*s*u by ac_rfl, show x*v*s = x*(s*v) by ac_rfl,
      show x*t*u = x*(u*t) by ac_rfl]
  omega

theorem reflectedContinuants (a z : Int) (xs : List Int) :
    cross (chain a z xs) (chain a (-z) xs) = 2 * a * xs.prod := by
  induction xs with
  | nil => simp only [chain, cross, List.prod_nil, Int.mul_one]; omega
  | cons x xs ih =>
    simp only [chain, crossStep, ih, List.prod_cons]
    ac_rfl

theorem flipStep (b u v s t : Int) :
    (u + b * v) * (s + b * t) - (u - b * v) * (s - b * t) =
       2 * (b * cross (u,v) (s,t)) := by
  simp only [cross, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.neg_mul, Int.mul_neg]
  rw [show u*(b*t) = b*(u*t) by ac_rfl, show b*v*s = b*(s*v) by ac_rfl]
  omega

theorem reflectedProduct (a b z : Int) (xs : List Int) :
    Q a b z xs * Q a b (-z) xs - P a b z xs * P a b (-z) xs =
      4 * a * b * xs.prod := by
  unfold P Q
  rw [flipStep]
  change 2 * (b * cross (chain a z xs) (chain a (-z) xs)) = _
  rw [reflectedContinuants, show (4:Int) = 2 * 2 from rfl]
  ac_rfl

theorem edgeProduct (xs : List Int) (h : ∀ x ∈ xs, x ≠ 0) : xs.prod ≠ 0 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [List.prod_cons]
    exact Int.mul_ne_zero (h x (by simp)) (ih (by
      intro y hy
      exact h y (by simp [hy])))

theorem noCommonZero (a b z : Int) (xs : List Int) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ x ∈ xs, x ≠ 0) (hp : P a b z xs = 0) : Q a b z xs ≠ 0 := by
  intro hq
  have he := reflectedProduct a b z xs
  rw [hp, hq, Int.zero_mul, Int.zero_mul, Int.sub_zero] at he
  exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) ha) hb)
    (edgeProduct xs hx) he.symm

theorem nilScalePositive (a b : Int) (xs : List Int) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ x ∈ xs, x ≠ 0) (hp : P a b 0 xs = 0) : 0 < 4 * a * b * xs.prod := by
  have h := noCommonZero a b 0 xs ha hb hx hp
  have he := reflectedProduct a b 0 xs
  rw [Int.neg_zero, hp, Int.zero_mul, Int.sub_zero] at he
  rw [← he]
  cases Int.lt_or_gt_of_ne h with
  | inl hl => exact Int.mul_pos_of_neg_of_neg hl hl
  | inr hr => exact Int.mul_pos hr hr

/- Descending coefficient streams with zero padding. -/
abbrev Coeff := Nat → Int

def low (a : Int) : Coeff
  | 0 => 1
  | 1 => a
  | _ => 0

def up (x : Int) (u v : Coeff) : Coeff
  | 0 => u 0
  | 1 => u 1
  | j+2 => u (j+2) + x * v j

def rows (a : Int) : List Int → Coeff × Coeff
  | [] => (low a, low 0)
  | x :: xs =>
    let w := rows a xs
    (up x w.1 w.2, w.1)

def endRow (a b : Int) (xs : List Int) : Coeff
  | 0 => 1
  | j+1 => (rows a xs).1 (j+1) + b * (rows a xs).2 j

theorem leading (a : Int) (xs : List Int) :
    (rows a xs).1 0 = 1 ∧ (rows a xs).2 0 = 1 ∧ (rows a xs).1 1 = a := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih => exact ⟨ih.1, ih.1, ih.2.2⟩

theorem firstCoeff (a b : Int) (xs : List Int) :
    endRow a b xs 1 = a + b := by
  simp only [endRow, (leading a xs).2.2, (leading a xs).2.1, Int.mul_one]

theorem peelCoeff (a x : Int) (xs : List Int) (j : Nat) :
    (rows a (x :: xs)).1 (j+2) - (rows a (x :: xs)).2 (j+2)
      = x * (rows a xs).2 j := by
  simp only [rows, up]
  omega

theorem lastEdge (a x : Int) (xs : List Int) :
    (rows a (x :: xs)).1 2 - (rows a (x :: xs)).2 2 = x := by
  rw [peelCoeff a x xs 0, (leading a xs).2.1, Int.mul_one]

theorem rowsUnique (a : Int) (xs ys : List Int)
    (hx : ∀ x ∈ xs, x ≠ 0) (hl : xs.length = ys.length)
    (hu : ∀ j, (rows a xs).1 j = (rows a ys).1 j)
    (hv : ∀ j, (rows a xs).2 j = (rows a ys).2 j) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.succ_ne_zero _ hl.symm)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (Nat.succ_ne_zero _ hl)
    | cons y ys =>
      have xy : x = y := by
        have h := lastEdge a x xs
        rw [hu 2, hv 2, lastEdge] at h
        exact h.symm
      subst y
      have nz := hx x (by simp)
      apply congrArg (List.cons x)
      apply ih ys (fun t ht => hx t (List.Mem.tail x ht)) (Nat.succ.inj hl) hv
      intro j
      apply Int.eq_of_mul_eq_mul_left nz
      rw [← peelCoeff, ← peelCoeff, hu, hv]

theorem inverseUnique (a b c d : Int) (xs ys : List Int)
    (hb : b ≠ 0) (hx : ∀ x ∈ xs, x ≠ 0) (hl : xs.length = ys.length)
    (hp : ∀ j, endRow a (-b) xs j = endRow c (-d) ys j)
    (hq : ∀ j, endRow a b xs j = endRow c d ys j) :
    a = c ∧ b = d ∧ xs = ys := by
  have ht := hp 1
  have hs := hq 1
  simp only [firstCoeff] at ht hs
  have ha : a = c := by omega
  have he : b = d := by omega
  subst c d
  refine ⟨rfl,rfl,rowsUnique a xs ys hx hl ?_ ?_⟩
  · intro j
    cases j with
    | zero => rw [(leading a xs).1, (leading a ys).1]
    | succ k =>
      specialize hp (k+1)
      specialize hq (k+1)
      simp only [endRow, Int.neg_mul] at hp hq
      omega
  · intro j
    specialize hp (j+1)
    specialize hq (j+1)
    simp only [endRow, Int.neg_mul] at hp hq
    apply Int.eq_of_mul_eq_mul_left hb
    omega

def value (f : Coeff) (z : Int) : Nat → Int
  | 0 => f 0
  | j+1 => z * value f z j + f (j+1)

theorem valueUp (u v : Coeff) (x z : Int) (k : Nat) :
    value (up x u v) z (k+2) = value u z (k+2) + x * value v z k := by
  induction k with
  | zero => simp only [value, up, Nat.reduceAdd]; omega
  | succ k ih =>
    rw [value, ih, value.eq_2 u z (k+2), value.eq_2 v, up, Int.mul_add, Int.mul_add x,
        Int.mul_left_comm z x]
    simp only [Nat.add_zero, Nat.add_succ]
    omega

theorem rowsTail (a : Int) (xs : List Int) (i : Nat) :
    (rows a xs).1 (xs.length+i+2) = 0 ∧ (rows a xs).2 (xs.length+i+1) = 0 := by
  induction xs generalizing i with
  | nil => cases i <;> simp [rows, low]
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_add]
    refine ⟨?_, (ih i).1⟩
    change (rows a xs).1 (xs.length+i.succ+2) +
      x * (rows a xs).2 (xs.length+i+1) = 0
    rw [(ih i.succ).1, (ih i).2, Int.mul_zero, Int.add_zero]

theorem rowsValue (a z : Int) (xs : List Int) :
    value (rows a xs).1 z (xs.length+1) = (chain a z xs).1 ∧
    value (rows a xs).2 z xs.length = (chain a z xs).2 := by
  induction xs with
  | nil => simp only [rows, chain, List.length_nil, value, low, Int.mul_one, and_self]
  | cons x xs ih =>
    simp only [rows, chain, List.length_cons, valueUp, ih.1, ih.2]
    rw [value, ih.1, (rowsTail a xs 0).1, Int.add_zero]
    exact ⟨rfl,True.intro⟩

theorem endValue (a b z : Int) (xs : List Int) (k : Nat) :
    value (endRow a b xs) z (k+1) =
      value (rows a xs).1 z (k+1) + b * value (rows a xs).2 z k := by
  induction k with
  | zero => simp only [value, endRow, (leading a xs).1]; omega
  | succ k ih =>
    rw [value, ih, value.eq_2 (rows a xs).1 z (k+1), value.eq_2 (rows a xs).2,
        endRow, Int.mul_add, Int.mul_add b, Int.mul_left_comm z b]
    omega

theorem coefficientProduct (a b z : Int) (xs : List Int) :
    let k := xs.length + 1
    let p := endRow a (-b) xs
    let q := endRow a b xs
    value q z k * value q (-z) k - value p z k * value p (-z) k =
      4 * a * b * xs.prod := by
  simp only [endValue, (rowsValue a z xs).1, (rowsValue a z xs).2,
    (rowsValue a (-z) xs).1, (rowsValue a (-z) xs).2, Int.neg_mul, ← Int.sub_eq_add_neg]
  exact reflectedProduct a b z xs

/- A common spectrum and common product on one mixed sign pattern. -/
def cubic (a b x y : Int) : Prop :=
  a > 0 ∧ b > 0 ∧ x > 0 ∧ y < 0 ∧
  a - b = 2 ∧ x + y - a * b = -593 ∧
  a * y - b * x = -5130 ∧ 4 * a * b * (y * x) = -14414400

theorem cubicRows (a b x y : Int) (h : cubic a b x y) :
    endRow a (-b) [y,x] 0 = 1 ∧ endRow a (-b) [y,x] 1 = 2 ∧
    endRow a (-b) [y,x] 2 = -593 ∧ endRow a (-b) [y,x] 3 = -5130 ∧
    4 * a * b * [y,x].prod = -14414400 := by
  obtain ⟨_,_,_,_,h1,h2,h3,h4⟩ := h
  simp only [endRow, rows, up, low, Int.mul_zero, Int.mul_one,
    Int.add_zero, Int.zero_add, Int.neg_mul, List.prod_cons, List.prod_nil]
  rw [Int.mul_comm y a, Int.mul_comm b a]
  simp only [← Int.sub_eq_add_neg]
  exact ⟨True.intro, h1, h2, h3, h4⟩

theorem fourWitnesses :
    cubic 22 20 42 (-195) ∧ cubic 5 3 280 (-858) ∧
    cubic 3 1 840 (-1430) ∧ cubic 28 26 165 (-30) ∧
    ([22,5,3,28] : List Int).Nodup := by unfold cubic; decide

theorem cubicProducts :
    10^2 + 19^2 + 27^2 = (6^2 + 23^2 + 25^2 : Int) ∧
    (10*19)^2 + (10*27)^2 + (19*27)^2 =
      ((6*23)^2 + (6*25)^2 + (23*25)^2 : Int) ∧
    (6*23*25)^2 - (10*19*27)^2 = (-14414400 : Int) := by decide

/- The step at a nonzero pivot in the generating function proof. -/
theorem kernelSplit (t u d g h : Int) :
    t * (1 - d*u - u*u*h) - u * (1 - d*t - t*t*g) =
      t - u + t*u*(t*g - u*h) := by
  simp only [Int.mul_sub, Int.mul_one]
  rw [show t*(d*u) = u*(d*t) by ac_rfl, show t*(u*u*h) = t*u*(u*h) by ac_rfl,
      show u*(t*t*g) = t*u*(t*g) by ac_rfl]
  omega

/- A direct determinant check independent of the path recurrence. -/
def det3 (a b c d e f g h i : Int) : Int :=
  a*e*i + b*f*g + c*d*h - c*e*g - b*d*i - a*f*h

def pathDet (a b x y z : Int) :=
  det3 (z+a) (-1) 0 x z (-1) 0 y (z-b)

theorem pathExpansion (a b x y z : Int) :
    pathDet a b x y z = z*z*z + (a-b)*(z*z) + (x+y-a*b)*z + (a*y-b*x) := by
  simp only [pathDet, det3, Int.mul_zero, Int.zero_mul, Int.neg_mul, Int.mul_neg,
    Int.one_mul, Int.mul_one, Int.mul_sub, Int.sub_mul, Int.add_mul,
    Int.neg_neg]
  rw [show z*z*b = b*(z*z) by ac_rfl, show a*z*z = a*(z*z) by ac_rfl,
    show a*z*b = a*b*z by ac_rfl, show x*b = b*x by ac_rfl, show z*y = y*z by ac_rfl]
  omega

theorem cubicDet (a b x y z : Int) (h : cubic a b x y) :
    pathDet a b x y z = z*z*z + 2*(z*z) + (-593)*z + (-5130) := by
  obtain ⟨_,_,_,_,h1,h2,h3,_⟩ := h
  rw [pathExpansion, h1, h2, h3]

theorem cubicLevel (z : Int) :
    let target := z*z*z + 2*(z*z) + (-593)*z + (-5130)
    pathDet 22 20 42 (-195) z = target ∧
    pathDet 5 3 280 (-858) z = target ∧
    pathDet 3 1 840 (-1430) z = target ∧
    pathDet 28 26 165 (-30) z = target := by
  obtain ⟨h1,h2,h3,h4,_⟩ := fourWitnesses
  exact ⟨cubicDet _ _ _ _ _ h1, cubicDet _ _ _ _ _ h2,
    cubicDet _ _ _ _ _ h3, cubicDet _ _ _ _ _ h4⟩

/- Section 10. Polynomials in t as coefficient lists, constant term first. -/
def addL : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

def mulL : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => addL (ys.map (x * ·)) (0 :: mulL xs ys)

/- Substitute the negative of t. -/
def altL : List Int → List Int
  | [] => []
  | [x] => [x]
  | x :: y :: xs => x :: (-y) :: altL xs

/- The polynomial 1 + s t^k. -/
def binom (k : Nat) (s : Int) : List Int := 1 :: (List.replicate (k-1) 0 ++ [s])

/- The rational factor of order fifteen. Entry j is q_j. -/
def q15 : List Int := [1, 2, 2, 0, -2, -4, -4, -2, 2, 4, 4, 2, 0, -2, -2, -1]

/- It is the quotient displayed in Section 10, after clearing denominators. -/
theorem fifteenQuotient :
    mulL q15 (mulL (mulL (binom 3 1) (binom 5 1)) (binom 1 (-1))) =
      mulL (mulL (mulL (binom 15 1) (binom 3 (-1))) (binom 5 (-1))) (binom 1 1) := by
  decide

/- It solves q(t) q(-t) = 1 - t^30, the unit equation in order fifteen. -/
theorem fifteenUnit : mulL q15 (altL q15) = binom 30 (-1) := by decide

/- Hankel entry q_(1+i+j), with zero padding beyond the degree. -/
def hank (q : List Int) (i j : Nat) : Int := q.getD (1+i+j) 0

def minor2 (q : List Int) : Int :=
  hank q 0 0 * hank q 1 1 - hank q 0 1 * hank q 1 0

def minor3 (q : List Int) : Int :=
  det3 (hank q 0 0) (hank q 0 1) (hank q 0 2)
       (hank q 1 0) (hank q 1 1) (hank q 1 2)
       (hank q 2 0) (hank q 2 1) (hank q 2 2)

/- Expansion of the leading minor of order four along its last row. -/
def minor4 (q : List Int) : Int :=
  hank q 3 1 * det3 (hank q 0 0) (hank q 0 2) (hank q 0 3)
                      (hank q 1 0) (hank q 1 2) (hank q 1 3)
                      (hank q 2 0) (hank q 2 2) (hank q 2 3)
  - hank q 3 0 * det3 (hank q 0 1) (hank q 0 2) (hank q 0 3)
                      (hank q 1 1) (hank q 1 2) (hank q 1 3)
                      (hank q 2 1) (hank q 2 2) (hank q 2 3)
  + hank q 3 3 * det3 (hank q 0 0) (hank q 0 1) (hank q 0 2)
                      (hank q 1 0) (hank q 1 1) (hank q 1 2)
                      (hank q 2 0) (hank q 2 1) (hank q 2 2)
  - hank q 3 2 * det3 (hank q 0 0) (hank q 0 1) (hank q 0 3)
                      (hank q 1 0) (hank q 1 1) (hank q 1 3)
                      (hank q 2 0) (hank q 2 1) (hank q 2 3)

/- The first four leading minors are 2, -4, 8, 0. -/
theorem fifteenMinors :
    hank q15 0 0 = 2 ∧ minor2 q15 = -4 ∧ minor3 q15 = 8 ∧ minor4 q15 = 0 := by decide

/- The reason for the vanishing: rows one and four add up to row three. -/
theorem fifteenRows (j : Nat) (hj : j < 4) :
    hank q15 0 j + hank q15 3 j = hank q15 2 j := by
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide

/- A determinant of order four with a row relation of that kind vanishes. -/
theorem minor4Dependent (q : List Int)
    (h : ∀ j, j < 4 → hank q 0 j + hank q 3 j = hank q 2 j) : minor4 q = 0 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have e0 : hank q 3 0 = hank q 2 0 - hank q 0 0 := by omega
  have e1 : hank q 3 1 = hank q 2 1 - hank q 0 1 := by omega
  have e2 : hank q 3 2 = hank q 2 2 - hank q 0 2 := by omega
  have e3 : hank q 3 3 = hank q 2 3 - hank q 0 3 := by omega
  simp only [minor4, e0, e1, e2, e3]
  generalize hank q 0 0 = a0
  generalize hank q 0 1 = a1
  generalize hank q 0 2 = a2
  generalize hank q 0 3 = a3
  generalize hank q 1 0 = b0
  generalize hank q 1 1 = b1
  generalize hank q 1 2 = b2
  generalize hank q 1 3 = b3
  generalize hank q 2 0 = c0
  generalize hank q 2 1 = c1
  generalize hank q 2 2 = c2
  generalize hank q 2 3 = c3
  simp only [det3, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_assoc]
  ac_nf
  omega

/- Fraction free elimination of the first row and column modulo p. -/
def condense (p : Nat) (a : List (List Nat)) : List (List Nat) :=
  let r := a.headD []
  a.tail.map fun v =>
    List.zipWith (fun y z => (r.headD 0 * y + (p-1) * v.headD 0 * z) % p) v.tail r.tail

def passes (p : Nat) (a : List (List Nat)) : Nat → Bool
  | 0 => true
  | k+1 => (a.headD []).headD 0 != 0 && passes p (condense p a) k

def testLeading (p k : Nat) (q : List Nat) : Bool :=
  let a := (List.range k).map fun i => (List.range k).map fun j => q.getD (1+i+j) 0
  passes p a k

/- Build products of 1 + x t + t^2, allowing both signs after the first. -/
def extendQ (p x : Nat) (q : List Nat) : List Nat :=
  let r := List.zipWith (fun a b => a + x*b) (q ++ [0,0]) (0 :: q ++ [0])
  List.zipWith (fun a b => (a+b) % p) r (0 :: 0 :: q)

def evenTests (n p g : Nat) : Nat :=
  let c := fun j => (g^(n-1-2*j) + g^(3*n+1+2*j)) % p
  let k := n/2
  let qs := (List.range (k-1)).foldl (fun u j =>
    u.flatMap fun q => [extendQ p (c (j+1)) q, extendQ p (p-c (j+1)) q])
    [extendQ p (c 0) [1]]
  (qs.filter (testLeading p k)).length

theorem sixTenResidues : evenTests 6 73 52 = 3 ∧ evenTests 10 41 6 = 15 := by decide

theorem twelveResidues : evenTests 12 97 25 = 30 := by decide

theorem fourteenResidues : evenTests 14 113 9 = 56 := by decide

/- Take r pairs from a list of representatives. -/
def choosePairs : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | r+1, j :: js => (choosePairs r js).map (j :: ·) ++ choosePairs (r+1) js

def oddTest (n p g : Nat) (s : List Nat) : Bool :=
  let m := n/2
  let q := (List.range n).foldl (fun u j =>
    let neg := (j == 0 && m%2 == 1) || s.contains (min j (n-j))
    let x := ((if neg then p-1 else 1) * g^j) % p
    List.zipWith (fun a b => (a + x*b) % p) (u ++ [0]) (0 :: u)) [1]
  testLeading p m q

def oddTests (n p g : Nat) : Nat × List (List Nat) :=
  let m := n/2
  let ss := choosePairs (m/2) ((List.range m).map Nat.succ)
  ((ss.filter (oddTest n p g)).length, ss.filter (fun s => !(oddTest n p g s)))

theorem nineResidues : oddTests 9 19 4 = (6, []) := by decide

theorem fifteenResidues :
    oddTests 15 61 12 = (32, [[1,4,5], [2,5,7], [3,5,6]]) := by decide

end Antipodal
