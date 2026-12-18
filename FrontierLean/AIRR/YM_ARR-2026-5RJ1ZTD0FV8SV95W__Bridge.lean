import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5RJ1ZTD0FV8SV95W/
  Paper: A positive cubic on a product of free groups
  Source: papers/2026/12/5R/ARR-2026-5RJ1ZTD0FV8SV95W/src/lean/Bridge.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/- Algebraic certificates for the free group example.
   All variables are integers. Powers of a common denominator are explicit. -/
namespace Bridge

local macro "collectTerms" : tactic =>
  `(tactic| (
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
      Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    try simp only [← Int.mul_assoc]
    all_goals omega))

def first (u z : Int) := z^6 - 3*u^2*z^2 + 2*u^3

theorem firstFactor (u z : Int) :
    first u z = (z^2-u)^2*(z^2+2*u) := by
  unfold first
  collectTerms

def alpha (p r : Int) := p^3*(2*r^2-p^2)
def beta (p r : Int) := r^3*(r-p)^2
def scale (p r : Int) := p^3*(r-p)*(2*r-p)

def sameSign (p r n u v : Int) :=
  alpha p r*n^2*(u-v)^2 + beta p r*v^4 + scale p r*n*u*(v^2-u^2)

def diffSign (p r n u v : Int) :=
  alpha p r*n^2*(u+v)^2 + beta p r*v^4 - scale p r*n*u*(v^2+u^2)

theorem sameFactor (p r n u v : Int) :
    sameSign p r n u v =
      r*(r*(r-p)*v^2-p^2*n*(u-v))^2 +
      p^3*(r-p)*(2*r+p)*n*(n-u)*(u-v)^2 +
      2*p^2*(r-p)*n*(r*v-p*u)^2*(u-v) := by
  unfold sameSign alpha beta scale
  collectTerms

theorem firstNonneg (u z : Int) (hu : 0 ≤ u) : 0 ≤ first u z := by
  rw [firstFactor]
  exact Int.mul_nonneg (Int.sq_nonneg _) (Int.add_nonneg (Int.sq_nonneg _)
    (Int.mul_nonneg (by decide) hu))

theorem alphaMargin (p r : Int) :
    alpha p r = scale p r + p^4*(3*r-2*p) := by
  unfold alpha scale
  collectTerms

theorem scaleNonneg (p r : Int) (hp : 0 ≤ p) (hr : p ≤ r) :
    0 ≤ scale p r :=
  Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg hp) (Int.sub_nonneg_of_le hr))
    (by omega)

theorem betaNonneg (p r : Int) (hr : 0 ≤ r) : 0 ≤ beta p r :=
  Int.mul_nonneg (Int.pow_nonneg hr) (Int.sq_nonneg _)

theorem alphaNonneg (p r : Int) (hp : 0 ≤ p) (hr : p ≤ r) :
    0 ≤ alpha p r := by
  rw [alphaMargin]
  exact Int.add_nonneg (scaleNonneg p r hp hr)
    (Int.mul_nonneg (Int.pow_nonneg hp) (by omega))

theorem diffFactor (a b k n u v : Int) :
    a*n^2*(u+v)^2 + b*v^4 - k*n*u*(v^2+u^2) =
      (a-k)*n^2*(u+v)^2 + b*v^4 + k*n*(n-u)*(v^2+u^2) + 2*k*n^2*u*v := by
  collectTerms

theorem squareGap (x y : Int) (hx : 0 ≤ x) (h : x ≤ y) : 0 ≤ y^2-x^2 := by
  rw [show y^2-x^2 = (y+x)*(y-x) by collectTerms]
  exact Int.mul_nonneg (by omega) (by omega)

theorem sameNonneg (p r n u v : Int) (hp : 0 ≤ p) (hr : p ≤ r)
    (hu : 0 ≤ u) (hn : u ≤ n) : 0 ≤ sameSign p r n u v := by
  have n0 : 0 ≤ n := by omega
  have r0 : 0 ≤ r := by omega
  have delta := Int.sub_nonneg_of_le hr
  cases Int.le_total v u with
  | inl h =>
    rw [sameFactor]
    exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg r0 (Int.sq_nonneg _))
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
        (Int.mul_nonneg (Int.pow_nonneg hp) delta) (by omega)) n0)
          (Int.sub_nonneg_of_le hn)) (Int.sq_nonneg _)))
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
        (Int.mul_nonneg (by decide) (Int.sq_nonneg _)) delta) n0)
          (Int.sq_nonneg _)) (Int.sub_nonneg_of_le h))
  | inr h =>
    exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (alphaNonneg p r hp hr) (Int.sq_nonneg _)) (Int.sq_nonneg _))
      (Int.mul_nonneg (betaNonneg p r r0) (Int.pow_nonneg (Int.le_trans hu h))))
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
        (scaleNonneg p r hp hr) n0) hu) (squareGap u v hu h))

theorem diffNonneg (p r n u v : Int) (hp : 0 ≤ p) (hr : p ≤ r)
    (hu : 0 ≤ u) (hn : u ≤ n) (hv : 0 ≤ v) : 0 ≤ diffSign p r n u v := by
  have k := scaleNonneg p r hp hr
  have margin : 0 ≤ alpha p r - scale p r := by
    rw [alphaMargin]
    have hm : 0 ≤ p^4*(3*r-2*p) := Int.mul_nonneg (Int.pow_nonneg hp) (by omega)
    omega
  unfold diffSign
  rw [diffFactor]
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
    (Int.mul_nonneg (Int.mul_nonneg margin (Int.sq_nonneg _)) (Int.sq_nonneg _))
    (Int.mul_nonneg (betaNonneg p r (by omega)) (Int.pow_nonneg hv)))
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg k (by omega))
      (Int.sub_nonneg_of_le hn)) (Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _))))
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (by decide) k) (Int.sq_nonneg _)) hu) hv)

theorem contact (p r : Int) : sameSign p r r r p = 0 := by
  rw [sameFactor]
  have e : r*(r-p)*p^2-p^2*r*(r-p) = 0 := by collectTerms
  rw [e, Int.mul_comm p r, Int.sub_self, Int.sub_self]
  simp

theorem midpoint : alpha 1 2 = 7 ∧ beta 1 2 = 8 ∧ scale 1 2 = 3 := by decide

/- The slice sets D = xy on scalar characters. Multiplication by scale
   clears parameter denominators. -/
def motzkin (x y z : Int) :=
  x^4*y^2 + x^2*y^4 + z^6 - 3*x^2*y^2*z^2

theorem restriction (k b x y z : Int) :
    k*((x^2+y^2)*(x*y)^2+z^6-3*(x*y)^2*z^2) + b*(x*y)^4 =
    k*motzkin x y z + b*x^4*y^4 := by
  unfold motzkin
  collectTerms

/- Cubic coefficients in the order
   x³, xy², xz², y³, yx², yz², zx², zy², z³, xyz. -/
structure Cubic where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int
  i : Int
  j : Int

/- Only the even exponent coordinates of a sextic are needed. -/
structure EvenSix where
  m600 : Int
  m060 : Int
  m006 : Int
  m420 : Int
  m240 : Int
  m402 : Int
  m042 : Int
  m204 : Int
  m024 : Int
  m222 : Int

def squarePart (q : Cubic) : EvenSix :=
  ⟨q.a^2, q.d^2, q.i^2, 2*q.a*q.b+q.e^2, q.b^2+2*q.d*q.e,
   2*q.a*q.c+q.g^2, 2*q.d*q.f+q.h^2, q.c^2+2*q.g*q.i,
   q.f^2+2*q.h*q.i, 2*q.b*q.c+2*q.e*q.f+2*q.g*q.h+q.j^2⟩

def join (q r : EvenSix) : EvenSix :=
  ⟨q.m600+r.m600, q.m060+r.m060, q.m006+r.m006,
   q.m420+r.m420, q.m240+r.m240, q.m402+r.m402, q.m042+r.m042,
   q.m204+r.m204, q.m024+r.m024, q.m222+r.m222⟩

def evalDual (s : EvenSix) :=
  442*(s.m600+s.m060)+2*s.m006+s.m420+s.m240+23*(s.m402+s.m042)+
  5*(s.m204+s.m024)+2*s.m222

def block (a b c : Int) := (a+b+2*c)^2+(21*a+c)^2

theorem dualIdentity (q : Cubic) :
    2*evalDual (squarePart q) =
      2*block q.a q.b q.c + 2*block q.d q.e q.f +
      (5*q.g+5*q.h+2*q.i)^2 + 21*(q.g-q.h)^2 + 4*q.j^2 := by
  cases q
  simp only [evalDual, squarePart, block]
  collectTerms

theorem blockNonneg (a b c : Int) : 0 ≤ block a b c :=
  Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)

theorem dualSquare (q : Cubic) : 0 ≤ evalDual (squarePart q) := by
  have eq := dualIdentity q
  have h1 := blockNonneg q.a q.b q.c
  have h2 := blockNonneg q.d q.e q.f
  have h3 := Int.sq_nonneg (5*q.g+5*q.h+2*q.i)
  have h4 := Int.sq_nonneg (q.g-q.h)
  have h5 := Int.sq_nonneg q.j
  omega

theorem dualAdd (q r : EvenSix) : evalDual (join q r) = evalDual q + evalDual r := by
  simp only [evalDual, join]
  omega

def squares : List Cubic → EvenSix
  | [] => ⟨0,0,0,0,0,0,0,0,0,0⟩
  | q :: qs => join (squarePart q) (squares qs)

theorem dualSquares (qs : List Cubic) : 0 ≤ evalDual (squares qs) := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    rw [squares, dualAdd]
    exact Int.add_nonneg (dualSquare q) ih

def target (k : Int) : EvenSix := ⟨0,0,k,k,k,0,0,0,0,-3*k⟩

theorem separation (k : Int) : evalDual (target k) = -2*k := by
  simp only [evalDual, target]
  omega

theorem noCubicSquares (qs : List Cubic) (k : Int) (hk : 0 < k) :
    squares qs ≠ target k := by
  intro eq
  have h := dualSquares qs
  rw [eq, separation] at h
  omega

/- Radius three witness. The only possible loss in the comparison
   of |B| to A occurs on opposite signs of B and D. -/
theorem penaltyId (n u v : Int) :
    n*(u+v)^2 - 4*u*v^2 = n*(u-v)^2 + 4*(n-v)*u*v := by
  collectTerms

theorem penalty (n u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : v ≤ n) :
    4*u*v^2 ≤ n*(u+v)^2 := by
  apply Int.le_of_sub_nonneg
  rw [penaltyId]
  exact Int.add_nonneg (Int.mul_nonneg (Int.le_trans hv hn) (Int.sq_nonneg _))
    (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le hn)) hu) hv)

def mag (a : Int) := if a < 0 then -a else a

theorem comparison (n b d : Int) (lo : -n ≤ d) (hi : d ≤ n) :
    0 ≤ n*(b-d)^2 + 2*b*d*mag d - 2*mag b*d^2 := by
  have hn : 0 ≤ n := by omega
  have hh := Int.mul_nonneg hn (Int.sq_nonneg (b-d))
  unfold mag
  split <;> split
  · rw [show 2*b*d*(-d) = 2*(-b)*d^2 by collectTerms]
    omega
  · have h := penalty n b (-d) (by omega) (by omega) (by omega)
    rw [show 2*b*d*(-d) = -(2*b*(-d)^2) by collectTerms,
        show 2*b*d^2 = 2*b*(-d)^2 by collectTerms,
        show b-d = b+(-d) from Int.sub_eq_add_neg]
    rw [show 4*b*(-d)^2 = 2*(2*b*(-d)^2) by collectTerms] at h
    omega
  · have h := penalty n (-b) d (by omega) (by omega) hi
    rw [show 2*b*d*d = -(2*(-b)*d^2) by collectTerms,
        show (b-d)^2 = (-b+d)^2 by collectTerms]
    rw [show 4*(-b)*d^2 = 2*(2*(-b)*d^2) by collectTerms] at h
    omega
  · rw [show 2*b*d*d = 2*b*d^2 by collectTerms]
    omega

/- cd and dc are separate placeholders for the two ordered products. -/
theorem cubicExpansion (s e c d cd dc : Int) (he : e^2 = 1) :
    c*(c-s)^2+2*s*(c^2-e*(cd+dc)+e^2*d^2) =
      c^3+s^2*c-2*(s*e)*(cd+dc)+2*s*d^2 := by
  rw [he]
  collectTerms

theorem cubicSlice (x y z : Int) :
    (z^2)^3+(x*y)^2*z^2-2*(x*y)*(z^2*(x*y)+x*y*z^2)+(x^2+y^2)*(x*y)^2 =
    motzkin x y z := by
  unfold motzkin
  collectTerms

end Bridge
