import Init

/-!
A quantitative, ordered Bianchi identity through dyadic blocking.
The two three-face paths are expanded down to the actual finest links.
The link group need not commute. The scalar algebra is for error bounds only.
-/
namespace DyadicBianchi

abbrev Axis := Fin 4
abbrev Torus (N : Nat) := Axis → Fin N

def step {N : Nat} [NeZero N] (x : Torus N) (i : Axis) : Torus N :=
  fun l => if l = i then x l + 1 else x l

theorem step_comm {N : Nat} [NeZero N] (x : Torus N) (i j : Axis) :
    step (step x i) j = step (step x j) i := by
  funext l
  unfold step
  split <;> split <;> rfl

/-- Only group identities are used. -/
class Gauge (G : Type) extends Mul G, One G, Inv G where
  assoc : ∀ a b c : G, a * b * c = a * (b * c)
  left : ∀ a : G, 1 * a = a
  right : ∀ a : G, a * 1 = a
  cancel : ∀ a : G, a⁻¹ * a = 1
  rev : ∀ a : G, a * a⁻¹ = 1
  backwards : ∀ a b : G, (a * b)⁻¹ = b⁻¹ * a⁻¹

variable {X G : Type} [Gauge G]
open Gauge

local instance : Std.Associative (fun a b : G => a * b) := ⟨assoc⟩
local instance : Std.LeftIdentity (fun a b : G => a * b) 1 := ⟨⟩
local instance : Std.LawfulLeftIdentity (fun a b : G => a * b) 1 := ⟨left⟩

theorem dropInv (a b : G) : a⁻¹ * (a * b) = b := by rw [← assoc, cancel, left]

def ad (t h : G) : G := t * h * t⁻¹

theorem ad_mul (t a b : G) : ad t a * ad t b = ad t (a * b) := by
  simp only [ad, assoc, dropInv]

def carry (t : G) (w : List G) := w.map (ad t)

theorem carry_prod (t : G) (w : List G) : (carry t w).prod = ad t w.prod := by
  induction w with
  | nil => simp only [carry, List.map_nil, List.prod_nil, ad, right, rev]
  | cons g w ih =>
    change ad t g * (carry t w).prod = ad t (g * w.prod)
    rw [ih, ad_mul]

/-- At each scale we keep all origins. At spacing 2^k the coarse torus
    is the orbit of the origin when the side is a multiple of 2^k. -/
structure Field (X G : Type) where
  go : X → Axis → X
  commute : ∀ x i j, go (go x i) j = go (go x j) i
  link : X → Axis → G

def periodic {N : Nat} [NeZero N] (U : Torus N → Axis → G) : Field (Torus N) G :=
  ⟨step, step_comm, U⟩

namespace Field
variable (A : Field X G)

def path (x : X) (i j : Axis) := A.link x i * A.link (A.go x i) j

def face (x : X) (i j : Axis) := A.path x i j * (A.path x j i)⁻¹

def double : Field X G where
  go x i := A.go (A.go x i) i
  link x i := A.path x i i
  commute x i j := by
    rw [A.commute (A.go x i) i j, A.commute x i j,
        A.commute (A.go (A.go x j) i) i j, A.commute (A.go x j) i j]

def scale : Nat → Field X G
  | 0 => A
  | k+1 => (scale k).double

/-- Reorder the path iijj to jjii. In an axial tree with i < j the
    three transporters reduce to the identity, recovering 10,11,00,01. -/
theorem square (x : X) (i j : Axis) :
    ad (A.link x i) (A.face (A.go x i) i j) *
    ad (A.path x i j) (A.face (A.go (A.go x i) j) i j) *
    A.face x i j * ad (A.link x j) (A.face (A.go x j) i j) =
    A.double.face x i j := by
  simp only [face, double, path, ad, backwards, A.commute, assoc, dropInv]

/-- Reorder ijl to lji in the two possible shortest ways. -/
theorem cube (x : X) (i j l : Axis) :
    A.face x i j * ad (A.link x j) (A.face (A.go x j) i l) * A.face x j l =
    ad (A.link x i) (A.face (A.go x i) j l) * A.face x i l *
    ad (A.link x l) (A.face (A.go x l) i j) := by
  simp only [face, path, ad, backwards, A.commute, assoc, dropInv]

/-- Recursively ordered, finest-scale face holonomies, all based at x. -/
def patch (i j : Axis) : Nat → X → List G
  | 0, x => [A.face x i j]
  | k+1, x =>
    let B := A.scale k
    carry (B.link x i) (patch i j k (B.go x i)) ++
    carry (B.path x i j) (patch i j k (B.go (B.go x i) j)) ++
    patch i j k x ++ carry (B.link x j) (patch i j k (B.go x j))

theorem patch_prod (i j : Axis) (k : Nat) (x : X) :
    (A.patch i j k x).prod = (A.scale k).face x i j := by
  induction k generalizing x with
  | zero => simp only [patch, List.prod_cons, List.prod_nil, right, scale]
  | succ k ih =>
    simp only [patch, List.prod_append, carry_prod, ih]
    exact (A.scale k).square x i j

theorem patch_length (i j : Axis) (k : Nat) (x : X) :
    (A.patch i j k x).length = 4^k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [patch, List.length_append, carry, List.length_map, ih, Nat.pow_succ]
    omega

def lhs (k : Nat) (x : X) (i j l : Axis) :=
  let B := A.scale k
  A.patch i j k x ++ carry (B.link x j) (A.patch i l k (B.go x j)) ++ A.patch j l k x

def rhs (k : Nat) (x : X) (i j l : Axis) :=
  let B := A.scale k
  carry (B.link x i) (A.patch j l k (B.go x i)) ++ A.patch i l k x ++
  carry (B.link x l) (A.patch i j k (B.go x l))

theorem panels_length (k : Nat) (x : X) (i j l : Axis) :
    (A.lhs k x i j l).length = 3*4^k ∧ (A.rhs k x i j l).length = 3*4^k := by
  simp only [lhs, rhs, List.length_append, carry, List.length_map, patch_length]
  constructor <;> omega

theorem bianchi (k : Nat) (x : X) (i j l : Axis) :
    (A.lhs k x i j l).prod = (A.rhs k x i j l).prod := by
  simp only [lhs, rhs, List.prod_append, carry_prod, patch_prod]
  exact (A.scale k).cube x i j l

end Field

open Lean.Grind
open Semiring
attribute [local instance] Semiring.natCast

/-- Scalar inequalities take values in the nonnegative cone. -/
class Cone (R : Type) [CommSemiring R] [LE R] extends Std.IsPreorder R where
  positive : ∀ a : R, 0 ≤ a
  addMono : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d
  mulMono : ∀ {a b c d : R}, a ≤ b → c ≤ d → a * c ≤ b * d

variable {V R : Type} [Ring V] [CommSemiring R] [LE R]

/-- A unitary matrix representation with a translation-invariant,
    submultiplicative pseudometric. No lattice-specific hypothesis. -/
structure Model (G V R : Type) [Gauge G] [Ring V] [CommSemiring R] [LE R] where
  rep : G → V
  unit : rep 1 = 1
  mult : ∀ a b, rep (a*b) = rep a * rep b
  d : V → V → R
  diag : ∀ a, d a a = 0
  sym : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c
  shift : ∀ a b c, d (a+c) (b+c) = d a b
  isoL : ∀ g a b, d (rep g * a) (rep g * b) = d a b
  isoR : ∀ g a b, d (a * rep g) (b * rep g) = d a b
  submult : ∀ a b, d (a*b) 0 ≤ d a 0 * d b 0

open Cone
local instance {T : Type} [Semiring T] : Std.Associative (fun a b : T => a + b) :=
  ⟨add_assoc⟩
local instance {T : Type} [Semiring T] : Std.Commutative (fun a b : T => a + b) :=
  ⟨add_comm⟩

namespace Model
variable (M : Model G V R)

def flux (g : G) := M.rep g - 1
def rad (g : G) := M.d (M.flux g) 0

theorem flux_add (g : G) : M.flux g + 1 = M.rep g :=
  AddCommGroup.sub_add_cancel

theorem flux_mul (g h : G) :
    M.flux (g*h) = M.flux g + (M.flux h + M.flux g * M.flux h) := by
  apply AddCommGroup.sub_eq_iff.mpr
  rw [M.mult, ← M.flux_add g, ← M.flux_add h, right_distrib, left_distrib,
      mul_one, one_mul]
  ac_rfl

theorem dist_flux (g h : G) : M.d (M.flux g) (M.flux h) = M.d (M.rep g) (M.rep h) := by
  rw [← M.shift _ _ 1, M.flux_add, M.flux_add]

theorem rad_eq (g : G) : M.rad g = M.d (M.rep g) 1 := by
  rw [rad, ← M.shift _ _ 1, M.flux_add, AddCommMonoid.zero_add]

theorem rad_ad (t g : G) : M.rad (ad t g) = M.rad g := by
  have he : M.rep t * 1 * M.rep t⁻¹ = 1 := by rw [mul_one, ← M.mult, rev, M.unit]
  rw [M.rad_eq, M.rad_eq, ad, M.mult, M.mult]
  exact (congrArg (M.d _) he.symm).trans ((M.isoR _ _ _).trans (M.isoL _ _ _))

theorem rad_mul (g h : G) : M.rad (g*h) ≤ M.rad h + M.rad g := by
  have e : M.d (M.rep (g*h)) (M.rep g) = M.rad h := by
    rw [M.mult, M.rad_eq]
    exact (congrArg (M.d _) (mul_one (M.rep g)).symm).trans (M.isoL _ _ _)
  rw [M.rad_eq, M.rad_eq g, ← e]
  exact M.tri _ _ _

theorem dist_add (a b c d : V) :
    M.d (a+b) (c+d) ≤ M.d a c + M.d b d := by
  have h := M.tri (a+b) (c+b) (c+d)
  rw [M.shift, add_comm c b, add_comm c d, M.shift, add_comm d c] at h
  exact h

theorem dist_mul (a b c : V) : M.d (a*b) (a*c) ≤ M.d a 0 * M.d b c := by
  have h := M.submult a (b-c)
  have he : a*(b-c) + a*c = a*b := by rw [← left_distrib, AddCommGroup.sub_add_cancel]
  rw [← M.shift (a*(b-c)) 0 (a*c), he, AddCommMonoid.zero_add,
      ← M.shift (b-c) 0 c, AddCommGroup.sub_add_cancel, AddCommMonoid.zero_add] at h
  exact h

/-- Sum over r-element subsequences of the products of their radii. -/
def elem : Nat → List G → R
  | 0, _ => 1
  | _+1, [] => 0
  | r+1, g::w => elem (r+1) w + M.rad g * elem r w

/-- Ordered positive-degree terms of degree at most r in ∏ (1 + flux). -/
def jet : Nat → List G → V
  | 0, _ => 0
  | _+1, [] => 0
  | r+1, g::w => M.flux g + (jet (r+1) w + M.flux g * jet r w)

variable [Cone R]

theorem rad_prod (w : List G) : M.rad w.prod ≤ M.elem 1 w := by
  induction w with
  | nil => simp only [List.prod_nil, M.rad_eq, M.unit, M.diag, elem]; exact Std.le_refl _
  | cons g w ih =>
    rw [List.prod_cons, elem, elem, mul_one]
    exact Std.le_trans (M.rad_mul _ _) (addMono ih (Std.le_refl _))

/-- Unitarity controls the unexpanded tail. No exponential factor. -/
theorem ordered_error (r : Nat) (w : List G) :
    M.d (M.flux w.prod) (M.jet r w) ≤ M.elem (r+1) w := by
  induction w generalizing r with
  | nil =>
    cases r <;> simp only [List.prod_nil, jet, flux, M.unit, AddCommGroup.sub_self,
                           M.diag, elem] <;> exact Std.le_refl _
  | cons g w ih =>
    cases r with
    | zero => exact M.rad_prod _
    | succ r =>
      rw [List.prod_cons, M.flux_mul, jet, elem, add_comm (M.flux g),
          add_comm (M.flux g), M.shift]
      exact Std.le_trans (M.dist_add _ _ _ _) (addMono (ih (r+1))
        (Std.le_trans (M.dist_mul _ _ _) (mulMono (Std.le_refl _) (ih r))))

theorem same_product (u v : List G) (h : u.prod = v.prod) (r : Nat) :
    M.d (M.jet r u) (M.jet r v) ≤ M.elem (r+1) u + M.elem (r+1) v := by
  refine Std.le_trans (M.tri _ (M.flux u.prod) _) (addMono ?_ ?_)
  · rw [M.sym]; exact M.ordered_error r u
  · rw [h]; exact M.ordered_error r v

/-- Count a marked factor among the distinct positions of a subsequence. -/
theorem marked (r : Nat) (w : List G) :
    ((r+1 : Nat) : R) * M.elem (r+1) w ≤ M.elem r w * M.elem 1 w := by
  induction w generalizing r with
  | nil => rw [elem, mul_zero]; exact positive _
  | cons g w ih =>
    cases r with
    | zero => rw [natCast_one, elem.eq_1, one_mul]; exact Std.le_refl _
    | succ r =>
      let a := M.elem (r+2) w
      let b := M.elem (r+1) w
      let c := M.elem r w
      let m := M.elem 1 w
      let x := M.rad g
      let z : R := ((r+1 : Nat) : R)
      rw [elem.eq_3, elem.eq_3 M r g w, elem.eq_3 M 0 g w, elem.eq_1, mul_one, Semiring.natCast_succ (α:=R) (r+1)]
      change (z+1) * (a+x*b) ≤ (b+x*c) * (m+x)
      have ha : (z+1)*a ≤ b*m := by
        have h := ih (r+1)
        rw [Semiring.natCast_succ (α:=R) (r+1)] at h
        exact h
      calc
        _ = (z+1)*a + (x*(z*b) + b*x) := by
          rw [left_distrib, CommSemiring.mul_comm (z+1) (x*b), mul_assoc,
              left_distrib b, mul_one, CommSemiring.mul_comm b z,
              left_distrib x, CommSemiring.mul_comm x b]
        _ ≤ b*m + (x*(c*m) + b*x) :=
          addMono ha (addMono (mulMono (Std.le_refl x) (ih r)) (Std.le_refl _))
        _ ≤ b*m + (x*(c*m) + b*x) + (x*c)*x := by
          exact Std.le_trans (b := b*m + (x*(c*m) + b*x) + 0)
            (by rw [add_zero]; exact Std.le_refl _) (addMono (Std.le_refl _) (positive _))
        _ = _ := by
          rw [right_distrib, left_distrib b, left_distrib (x*c), mul_assoc x c m]
          ac_rfl

end Model

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

namespace Model
variable (M : Model G V R) [Cone R]

theorem factorial_bound (r : Nat) (w : List G) :
    (fact r : R) * M.elem r w ≤ (M.elem 1 w)^r := by
  induction r with
  | zero =>
    rw [fact, natCast_one, elem, one_mul, pow_zero]; exact Std.le_refl _
  | succ r ih =>
    rw [fact, Semiring.natCast_mul (α:=R) (fact r) (r+1), mul_assoc, pow_succ]
    refine Std.le_trans (mulMono (Std.le_refl _) (M.marked r w)) ?_
    rw [← mul_assoc]
    exact mulMono ih (Std.le_refl _)

end Model

/-- Uniform per-plaquette cut on the *fine* field, in one orientation. -/
def FineCut (M : Model G V R) (A : Field X G) (i j : Axis) (δ : R) :=
  ∀ x, M.rad (A.face x i j) ≤ δ

/-- Three orientations of the cube. Use i < j < l for Wilson indexing. -/
def Cut (M : Model G V R) (A : Field X G) (i j l : Axis) (δ : R) :=
  FineCut M A i j δ ∧ FineCut M A i l δ ∧ FineCut M A j l δ

namespace Model
variable (M : Model G V R) (A : Field X G)

def small (δ : R) (w : List G) := ∀ g ∈ w, M.rad g ≤ δ

theorem small_join {δ : R} {u v : List G} (a : M.small δ u) (b : M.small δ v) :
    M.small δ (u ++ v) := by
  intro g h
  exact (List.mem_append.mp h).elim (a g) (b g)

theorem small_carry (t : G) {δ : R} {u : List G} (a : M.small δ u) :
    M.small δ (carry t u) := by
  intro g h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  rw [M.rad_ad]
  exact a y hy

theorem patch_small {i j : Axis} {δ : R} (h : FineCut M A i j δ) (k : Nat) (x : X) :
    M.small δ (A.patch i j k x) := by
  induction k generalizing x with
  | zero =>
    intro g hg
    have e : g = A.face x i j := List.mem_singleton.mp hg
    rw [e]; exact h x
  | succ k ih =>
    rw [Field.patch]
    exact M.small_join (M.small_join (M.small_join (M.small_carry _ (ih _))
      (M.small_carry _ (ih _))) (ih _)) (M.small_carry _ (ih _))

theorem panels_small {i j l : Axis} {δ : R} (h : Cut M A i j l δ) (k : Nat) (x : X) :
    M.small δ (A.lhs k x i j l) ∧ M.small δ (A.rhs k x i j l) := by
  have a := M.patch_small A h.1 k
  have b := M.patch_small A h.2.1 k
  have c := M.patch_small A h.2.2 k
  exact ⟨M.small_join (M.small_join (a x) (M.small_carry _ (b _))) (c x),
    M.small_join (M.small_join (M.small_carry _ (c _)) (b x)) (M.small_carry _ (a _))⟩

variable [Cone R]

theorem mass_le {δ : R} {w : List G} (h : M.small δ w) :
    M.elem 1 w ≤ (w.length : R) * δ := by
  induction w with
  | nil =>
    rw [elem, List.length_nil, natCast_zero, zero_mul]; exact Std.le_refl _
  | cons g w ih =>
    rw [elem, elem.eq_1, mul_one, List.length_cons, natCast_succ, right_distrib, one_mul]
    exact addMono (ih fun a ha => h a (List.mem_cons_of_mem _ ha)) (h g List.mem_cons_self)

theorem blocked_radius {i j : Axis} {δ : R} (h : FineCut M A i j δ) (k : Nat) (x : X) :
    M.rad ((A.scale k).face x i j) ≤ ((4^k : Nat) : R)*δ := by
  rw [← A.patch_prod, ← A.patch_length i j k x]
  exact Std.le_trans (M.rad_prod _) (M.mass_le (M.patch_small A h k x))

/-- The measured discrepancy. Both lists consist of transported fine faces. -/
def defect (i j l : Axis) (r k : Nat) (x : X) :=
  M.d (M.jet r (A.lhs k x i j l)) (M.jet r (A.rhs k x i j l))

theorem power_le {a b : R} (h : a ≤ b) (r : Nat) : a^r ≤ b^r := by
  induction r with
  | zero => rw [pow_zero, pow_zero]; exact Std.le_refl _
  | succ r ih => rw [pow_succ, pow_succ]; exact mulMono ih h

theorem bianchi_bound {i j l : Axis} {δ : R} (h : Cut M A i j l δ)
    (r k : Nat) (x : X) :
    (fact (r+1) : R) * M.defect A i j l r k x ≤
      2 * (((3*4^k : Nat) : R)*δ)^(r+1) := by
  have hu := M.same_product _ _ (A.bianchi k x i j l) r
  have H := M.panels_small A h k x
  have oneSide (w : List G) (hw : M.small δ w) (hl : w.length = 3*4^k) :
      (fact (r+1) : R) * M.elem (r+1) w ≤ (((3*4^k : Nat) : R)*δ)^(r+1) := by
    have a := M.mass_le hw
    rw [hl] at a
    exact Std.le_trans (M.factorial_bound _ _) (power_le a _)
  refine Std.le_trans (mulMono (Std.le_refl _) hu) ?_
  have e : (2 : R) = 1+1 := ofNat_succ 1
  rw [left_distrib, e, right_distrib, one_mul]
  exact addMono (oneSide _ H.1 (A.panels_length k x i j l).1)
    (oneSide _ H.2 (A.panels_length k x i j l).2)

end Model

/- The sum over all dyadic subblocks includes the root. At a node of
    depth k+1, the 16 children have offsets in {0, 2^k}^4. -/
namespace Field
variable (A : Field X G)

def corners (f : X → R) : List Axis → X → R
  | [], x => f x
  | i::is, x => corners f is x + corners f is (A.go x i)

def treeSum (f : Nat → X → R) : Nat → X → R
  | 0, x => f 0 x
  | k+1, x => f (k+1) x + (A.scale k).corners (treeSum f k) [0,1,2,3] x

end Field

/-- Scalar multiplication by an explicit counting factor. -/
def times (n : Nat) (x : R) := (n : R) * x

omit [LE R] in
theorem times_add (m n : Nat) (x : R) : times (m+n) x = times m x + times n x := by
  unfold times
  rw [Semiring.natCast_add (α:=R) m n, right_distrib]

omit [LE R] in
theorem times_mul (m n : Nat) (x : R) : times (m*n) x = times m (times n x) := by
  unfold times
  rw [Semiring.natCast_mul (α:=R) m n, mul_assoc]

omit [LE R] in
theorem times_split (m : Nat) (x y : R) : times m (x+y) = times m x + times m y :=
  left_distrib _ _ _

omit [LE R] in
theorem times_one (x : R) : times 1 x = x := by rw [times, natCast_one, one_mul]

theorem times_mono [Cone R] (n : Nat) {a b : R} (h : a ≤ b) : times n a ≤ times n b :=
  mulMono (Std.le_refl _) h

omit [Gauge G] in
theorem corners_bound [Cone R] (A : Field X G) (f : X → R) (n : Nat) (b : R)
    (h : ∀ x, times n (f x) ≤ b) (dirs : List Axis) (x : X) :
    times n (A.corners f dirs x) ≤ times (2^dirs.length) b := by
  induction dirs generalizing x with
  | nil => rw [Field.corners, List.length_nil, Nat.pow_zero, times_one]; exact h x
  | cons i dirs ih =>
    rw [Field.corners, times_split, List.length_cons, Nat.pow_succ, Nat.mul_two, times_add]
    exact addMono (ih _) (ih _)

def budget (k : Nat) (δ : R) := (times (3*4^k) δ)^3

omit [LE R] in
theorem times_cube (n : Nat) (x : R) : (times n x)^3 = times (n*n*n) (x^3) := by
  rw [pow_succ _ 2, pow_two, pow_succ x 2, pow_two, times_mul, times_mul]
  unfold times
  have move (b c : R) : b * ((n : R) * c) = (n : R) * (b*c) := by
    rw [← mul_assoc, CommSemiring.mul_comm b, mul_assoc]
  simp only [mul_assoc, move x]

omit [LE R] in
theorem budget_succ (k : Nat) (δ : R) : budget (k+1) δ = times 64 (budget k δ) := by
  have e : 3*4^(k+1) = 4*(3*4^k) := by rw [Nat.pow_succ]; omega
  rw [budget, e, times_mul, times_cube, budget]

namespace Model
variable (M : Model G V R) (A : Field X G) [Cone R]

/-- At each base point and each orientation, the quadratic correction
    reduces the per-node error to a cubic in the blocked area budget. -/
theorem cubic {i j l : Axis} {δ : R} (h : Cut M A i j l δ) (k : Nat) (x : X) :
    times 18 (M.defect A i j l 2 k x) ≤ times 6 (budget k δ) := by
  have H := M.bianchi_bound A h 2 k x
  rw [Semiring.ofNat_eq_natCast (α:=R) 2] at H
  calc
    _ = times 3 (times 6 (M.defect A i j l 2 k x)) := times_mul 3 6 _
    _ ≤ times 3 (times 2 (budget k δ)) := times_mono 3 H
    _ = _ := (times_mul 3 2 _).symm

/-- Wall 1A. Arbitrary depth, one orientation per 4D block. The LHS
    sums the nonnegative errors at every node. -/
theorem dyadic_bianchi {i j l : Axis} {δ : R} (h : Cut M A i j l δ) (K : Nat) (x : X) :
    times 18 (A.treeSum (M.defect A i j l 2) K x) ≤ times 8 (budget K δ) := by
  induction K generalizing x with
  | zero =>
    rw [Field.treeSum]
    have a := M.cubic A h 0 x
    have b := addMono a (positive (times 2 (budget 0 δ)))
    rw [add_zero, ← times_add] at b
    exact b
  | succ k ih =>
    rw [Field.treeSum, times_split]
    have a := M.cubic A h (k+1) x
    have b := corners_bound (A.scale k) _ 18 _ ih [0,1,2,3] x
    have c : times 16 (times 8 (budget k δ)) = times 2 (budget (k+1) δ) := by
      rw [budget_succ, ← times_mul, ← times_mul]
    have e := addMono a (Std.le_trans b (show times 16 (times 8 (budget k δ)) ≤
        times 2 (budget (k+1) δ) from by rw [c]; exact Std.le_refl _))
    rw [← times_add] at e
    exact e

end Model

/-- On the periodic 4-torus, the constant in this estimate is independent
    of K and N. The cut is imposed on the elementary plaquettes alone. -/
theorem periodic_bianchi [Cone R] {N : Nat} [NeZero N] (M : Model G V R)
    (U : Torus N → Axis → G) {i j l : Axis} {δ ε : R}
    (h : Cut M (periodic U) i j l δ) (K : Nat) (x : Torus N) (hs : times (4^K) δ ≤ ε) :
    times 18 ((periodic U).treeSum (M.defect (periodic U) i j l 2) K x) ≤
      times 216 (ε^3) := by
  refine Std.le_trans (M.dyadic_bianchi _ h K x) ?_
  rw [budget, times_mul, times_cube, ← times_mul]
  exact times_mono (8*27) (Model.power_le hs _)

/- Gauge covariance of the individual transported factors and the jets. -/

theorem inverse_inverse (a : G) : (a⁻¹)⁻¹ = a := by
  rw [← right ((a⁻¹)⁻¹), ← cancel a, dropInv]

theorem carry_change (a b t : G) (w : List G) :
    carry (a*t*b⁻¹) (carry b w) = carry a (carry t w) := by
  simp only [carry, List.map_map]
  apply congrArg (fun f => w.map f)
  funext g
  simp only [Function.comp_apply, ad, backwards, inverse_inverse, assoc, dropInv]

namespace Field
variable (A : Field X G) (u : X → G)

def gauge : Field X G :=
  { A with link := fun x i => u x * A.link x i * (u (A.go x i))⁻¹ }

theorem gauge_path (x : X) (i j : Axis) :
    (A.gauge u).path x i j = u x * A.path x i j * (u (A.go (A.go x i) j))⁻¹ := by
  simp only [path, gauge, assoc, dropInv]

theorem gauge_face (x : X) (i j : Axis) :
    (A.gauge u).face x i j = ad (u x) (A.face x i j) := by
  simp only [face, A.gauge_path, A.commute, ad, backwards, inverse_inverse, assoc, dropInv]

theorem gauge_double : (A.gauge u).double = A.double.gauge u := by
  simp only [double, gauge, path, assoc, dropInv]

theorem gauge_scale (k : Nat) : (A.gauge u).scale k = (A.scale k).gauge u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scale, ih, gauge_double, scale]

theorem carry_append (t : G) (p q : List G) :
    carry t (p ++ q) = carry t p ++ carry t q := List.map_append

theorem gauge_patch (i j : Axis) (k : Nat) (x : X) :
    (A.gauge u).patch i j k x = carry (u x) (A.patch i j k x) := by
  induction k generalizing x with
  | zero => rw [patch, patch, gauge_face]; rfl
  | succ k ih =>
    simp only [patch, gauge_scale, gauge_path, ih, carry_append]
    simp only [gauge, carry_change]

theorem gauge_lists (k : Nat) (x : X) (i j l : Axis) :
    (A.gauge u).lhs k x i j l = carry (u x) (A.lhs k x i j l) ∧
    (A.gauge u).rhs k x i j l = carry (u x) (A.rhs k x i j l) := by
  constructor <;> simp only [lhs, rhs, gauge_scale, gauge_patch, carry_append]
      <;> simp only [gauge, carry_change]

end Field

namespace Model
variable (M : Model G V R)

def rotate (a : G) (v : V) := M.rep a * v * M.rep a⁻¹

theorem rotate_add (a : G) (v w : V) :
    M.rotate a (v+w) = M.rotate a v + M.rotate a w := by
  rw [rotate, left_distrib, right_distrib]; rfl

theorem rotate_mul (a : G) (v w : V) :
    M.rotate a (v*w) = M.rotate a v * M.rotate a w := by
  have inv (b : V) : M.rep a⁻¹ * (M.rep a * b) = b := by
    rw [← mul_assoc, ← M.mult, cancel, M.unit, one_mul]
  simp only [rotate, mul_assoc, inv]

theorem rotate_flux (a g : G) : M.flux (ad a g) = M.rotate a (M.flux g) := by
  have h : M.rotate a 1 = 1 := by rw [rotate, mul_one, ← M.mult, rev, M.unit]
  have e := M.rotate_add a (M.flux g) 1
  rw [M.flux_add, h] at e
  apply AddCommGroup.sub_eq_iff.mpr
  rw [ad, M.mult, M.mult]
  exact e

theorem jet_carry (a : G) (w : List G) (r : Nat) :
    M.jet r (carry a w) = M.rotate a (M.jet r w) := by
  have h : M.rotate a 0 = 0 := by rw [rotate, mul_zero, zero_mul]
  induction w generalizing r with
  | nil => cases r <;> simp only [carry, List.map_nil, jet, h]
  | cons g w ih =>
    rw [show carry a (g::w) = ad a g :: carry a w from rfl]
    cases r with
    | zero => exact h.symm
    | succ r =>
      rw [jet, jet, M.rotate_flux, ih, ih, M.rotate_add, M.rotate_add, M.rotate_mul]

theorem gauge_defect (A : Field X G) (u : X → G) (i j l : Axis) (r k : Nat) (x : X) :
    M.defect (A.gauge u) i j l r k x = M.defect A i j l r k x := by
  obtain ⟨hl,hr⟩ := A.gauge_lists u k x i j l
  rw [defect, hl, hr, M.jet_carry, M.jet_carry, rotate, rotate, M.isoR, M.isoL]
  rfl

end Model
end DyadicBianchi
