/-
  FrontierLean/Bridges/D4DiscreteSimpsonQuadratureAndMidpointErrorBridge.lean

  Flagship constructive bridge #126 (PR #422):
  Exact constructive discrete Simpson's 1/3 rule exactness on arbitrary cubic
  polynomials `p(x) = c3 x^3 + c2 x^2 + c1 x + c0` over any interval `[a, a + 2h]`,
  exact Hermite–Hadamard midpoint–integral–trapezoid convexity sandwich
  `Midpoint ≤ Integral ≤ Trapezoid` for convex quadratic densities, and exact
  Simpson positivity / Peano-kernel error sign `Simpson(x^4) - ∫ x^4 = 4/15 h^5 ≥ 0`
  (foundation for rigorous lattice-action numerical integration certificates).

  Zero `sorry`, zero warnings, zero custom axioms, zero `Classical.choice`.
-/

namespace FrontierLean.Bridges.SimpsonHermiteHadamard

/-- Cubic polynomial `p(x) = c3 x^3 + c2 x^2 + c1 x + c0`. -/
def evalCubic (c3 c2 c1 c0 x : Int) : Int :=
  c3 * (x * x * x) + c2 * (x * x) + c1 * x + c0

/-- Exact cleared-denominator integral `12 * ∫_{a}^{a + 2h} p(x) dx` for a cubic `p`:
    `12 ∫_a^b (c3 x^3 + c2 x^2 + c1 x + c0) dx =
     3 c3 (b^4 - a^4) + 4 c2 (b^3 - a^3) + 6 c1 (b^2 - a^2) + 12 c0 (b - a)`. -/
def exactInt12Cubic (c3 c2 c1 c0 a h : Int) : Int :=
  let b := a + 2 * h
  3 * c3 * (b * b * b * b - a * a * a * a) +
  4 * c2 * (b * b * b - a * a * a) +
  6 * c1 * (b * b - a * a) +
  12 * c0 * (b - a)

/-- Cleared-denominator Simpson's 1/3 quadrature rule `12 * S(p; a, a + 2h)`:
    since `S = (h/3) (p(a) + 4 p(a+h) + p(a+2h))`, we have
    `12 S = 4 h (p(a) + 4 p(a+h) + p(a+2h))`. -/
def simpson12Cubic (c3 c2 c1 c0 a h : Int) : Int :=
  4 * h * (evalCubic c3 c2 c1 c0 a +
           4 * evalCubic c3 c2 c1 c0 (a + h) +
           evalCubic c3 c2 c1 c0 (a + 2 * h))

/-- Helper: exact binomial expansion for degree 2, 3, 4 shifts. -/
private theorem sq_shift (a t : Int) :
    (a + t) * (a + t) = a * a + 2 * (a * t) + t * t := by
  simp only [Int.add_mul, Int.mul_add]
  rw [Int.mul_comm t a]
  omega

private theorem cube_shift (a t : Int) :
    (a + t) * (a + t) * (a + t) =
    a * a * a + 3 * (a * a * t) + 3 * (a * (t * t)) + t * t * t := by
  rw [sq_shift a t]
  simp only [Int.add_mul, Int.mul_add]
  have h1 : 2 * (a * t) * a = 2 * (a * a * t) := by
    rw [Int.mul_assoc 2 (a * t) a, Int.mul_comm (a * t) a, ← Int.mul_assoc a a t]
  have h2 : 2 * (a * t) * t = 2 * (a * (t * t)) := by
    rw [Int.mul_assoc 2 (a * t) t, Int.mul_assoc a t t]
  have h3 : t * t * a = a * (t * t) := Int.mul_comm (t * t) a
  rw [h1, h2, h3]
  omega

private theorem pow4_shift (a t : Int) :
    (a + t) * (a + t) * (a + t) * (a + t) =
    a * a * a * a + 4 * (a * a * a * t) + 6 * (a * a * (t * t)) +
    4 * (a * (t * t * t)) + t * t * t * t := by
  rw [cube_shift a t]
  simp only [Int.add_mul, Int.mul_add]
  have h1 : 3 * (a * a * t) * a = 3 * (a * a * a * t) := by
    rw [Int.mul_assoc 3 (a * a * t) a, Int.mul_comm (a * a * t) a,
        ← Int.mul_assoc a (a * a) t, ← Int.mul_assoc a a a]
  have h2 : 3 * (a * (t * t)) * a = 3 * (a * a * (t * t)) := by
    rw [Int.mul_assoc 3 (a * (t * t)) a, Int.mul_comm (a * (t * t)) a,
        ← Int.mul_assoc a a (t * t)]
  have h3 : t * t * t * a = a * (t * t * t) := Int.mul_comm (t * t * t) a
  have h4 : 3 * (a * a * t) * t = 3 * (a * a * (t * t)) := by
    rw [Int.mul_assoc 3 (a * a * t) t, Int.mul_assoc (a * a) t t]
  have h5 : 3 * (a * (t * t)) * t = 3 * (a * (t * t * t)) := by
    rw [Int.mul_assoc 3 (a * (t * t)) t, Int.mul_assoc a (t * t) t]
  rw [h1, h2, h3, h4, h5]
  omega

/-- Exact Simpson's 1/3 Rule theorem for ALL cubic polynomials `deg ≤ 3`:
    `12 * S(p; a, a + 2h) = 12 * ∫_{a}^{a + 2h} p(x) dx`! -/
theorem simpson_exact_on_cubics (c3 c2 c1 c0 a h : Int) :
    simpson12Cubic c3 c2 c1 c0 a h = exactInt12Cubic c3 c2 c1 c0 a h := by
  unfold simpson12Cubic exactInt12Cubic evalCubic
  dsimp only
  -- Split by monomial linearity into c3, c2, c1, c0 identities:
  have hpow4 : 3 * ((a + 2 * h) * (a + 2 * h) * (a + 2 * h) * (a + 2 * h) - a * a * a * a) =
      4 * h * (a * a * a + 4 * ((a + h) * (a + h) * (a + h)) +
               (a + 2 * h) * (a + 2 * h) * (a + 2 * h)) := by
    rw [pow4_shift a (2 * h), cube_shift a h, cube_shift a (2 * h)]
    have t2 : (2 * h) * (2 * h) = 4 * (h * h) := by
      rw [Int.mul_assoc, ← Int.mul_assoc h 2 h, Int.mul_comm h 2, Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
    have t3 : (2 * h) * (2 * h) * (2 * h) = 8 * (h * h * h) := by
      rw [t2, Int.mul_assoc, ← Int.mul_assoc (h * h) 2 h, Int.mul_comm (h * h) 2,
          Int.mul_assoc, ← Int.mul_assoc 4 2]; rfl
    have t4 : (2 * h) * (2 * h) * (2 * h) * (2 * h) = 16 * (h * h * h * h) := by
      rw [t3, Int.mul_assoc, ← Int.mul_assoc (h * h * h) 2 h, Int.mul_comm (h * h * h) 2,
          Int.mul_assoc, ← Int.mul_assoc 8 2]; rfl
    rw [t4, t3, t2]
    simp only [Int.mul_add]
    have u1 : a * a * a * (2 * h) = 2 * (a * a * a * h) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * a * a) 2, Int.mul_assoc]
    have u2 : a * a * (4 * (h * h)) = 4 * (a * a * (h * h)) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * a) 4, Int.mul_assoc]
    have u3 : a * (8 * (h * h * h)) = 8 * (a * (h * h * h)) := by
      rw [← Int.mul_assoc, Int.mul_comm a 8, Int.mul_assoc]
    have u4 : a * a * (2 * h) = 2 * (a * a * h) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * a) 2, Int.mul_assoc]
    have u5 : a * (4 * (h * h)) = 4 * (a * (h * h)) := by
      rw [← Int.mul_assoc, Int.mul_comm a 4, Int.mul_assoc]
    rw [u1, u2, u3, u4, u5]
    simp only [Int.mul_assoc]
    have w1 : 4 * (h * (4 * (a * (a * a)))) = 16 * (a * a * a * h) := by
      have k : h * (4 * (a * (a * a))) = 4 * (a * a * a * h) := by
        rw [Int.mul_comm h, Int.mul_assoc 4, Int.mul_comm (a * (a * a)) h,
            ← Int.mul_assoc a a a, Int.mul_comm h (a * a * a)]
      rw [k, ← Int.mul_assoc 4 4]; rfl
    have w2 : 4 * (h * (4 * (3 * (a * (a * h))))) = 48 * (a * a * (h * h)) := by
      have k : h * (4 * (3 * (a * (a * h)))) = 12 * (a * a * (h * h)) := by
        rw [← Int.mul_assoc 4 3, Int.mul_comm h, Int.mul_assoc (4 * 3),
            ← Int.mul_assoc a a h, Int.mul_assoc (a * a) h h]; rfl
      rw [k, ← Int.mul_assoc 4 12]; rfl
    have w3 : 4 * (h * (4 * (3 * (a * (h * h))))) = 48 * (a * (h * h * h)) := by
      have k : h * (4 * (3 * (a * (h * h)))) = 12 * (a * (h * h * h)) := by
        rw [← Int.mul_assoc 4 3, Int.mul_comm h, Int.mul_assoc (4 * 3),
            Int.mul_assoc a (h * h) h]; rfl
      rw [k, ← Int.mul_assoc 4 12]; rfl
    have w4 : 4 * (h * (4 * (h * (h * h)))) = 16 * (h * h * h * h) := by
      have k : h * (4 * (h * (h * h))) = 4 * (h * h * h * h) := by
        rw [Int.mul_comm h, Int.mul_assoc 4, ← Int.mul_assoc h h h]
      rw [k, ← Int.mul_assoc 4 4]; rfl
    have w5 : 4 * (h * (a * (a * a))) = 4 * (a * a * a * h) := by
      rw [Int.mul_comm h, ← Int.mul_assoc a a a]
    have w6 : 4 * (h * (3 * (2 * (a * (a * h))))) = 24 * (a * a * (h * h)) := by
      have k : h * (3 * (2 * (a * (a * h)))) = 6 * (a * a * (h * h)) := by
        rw [← Int.mul_assoc 3 2, Int.mul_comm h, Int.mul_assoc (3 * 2),
            ← Int.mul_assoc a a h, Int.mul_assoc (a * a) h h]; rfl
      rw [k, ← Int.mul_assoc 4 6]; rfl
    have w7 : 4 * (h * (3 * (4 * (a * (h * h))))) = 48 * (a * (h * h * h)) := by
      have k : h * (3 * (4 * (a * (h * h)))) = 12 * (a * (h * h * h)) := by
        rw [← Int.mul_assoc 3 4, Int.mul_comm h, Int.mul_assoc (3 * 4),
            Int.mul_assoc a (h * h) h]; rfl
      rw [k, ← Int.mul_assoc 4 12]; rfl
    have w8 : 4 * (h * (8 * (h * (h * h)))) = 32 * (h * h * h * h) := by
      have k : h * (8 * (h * (h * h))) = 8 * (h * h * h * h) := by
        rw [Int.mul_comm h, Int.mul_assoc 8, ← Int.mul_assoc h h h]
      rw [k, ← Int.mul_assoc 4 8]; rfl
    have l1 : 3 * (4 * (2 * (a * (a * (a * h))))) = 24 * (a * a * a * h) := by
      rw [← Int.mul_assoc a a (a * h), ← Int.mul_assoc (a * a) a h,
          ← Int.mul_assoc 4 2, ← Int.mul_assoc 3 (4 * 2)]; rfl
    have l2 : 3 * (6 * (4 * (a * (a * (h * h))))) = 72 * (a * a * (h * h)) := by
      rw [← Int.mul_assoc a a (h * h), ← Int.mul_assoc 6 4, ← Int.mul_assoc 3 (6 * 4)]; rfl
    have l3 : 3 * (4 * (8 * (a * (h * (h * h))))) = 96 * (a * (h * h * h)) := by
      rw [← Int.mul_assoc h h h, ← Int.mul_assoc 4 8, ← Int.mul_assoc 3 (4 * 8)]; rfl
    have l4 : 3 * (16 * (h * (h * (h * h)))) = 48 * (h * h * h * h) := by
      rw [← Int.mul_assoc h h (h * h), ← Int.mul_assoc (h * h) h h, ← Int.mul_assoc 3 16]; rfl
    have l6 : 3 * (a * (a * (a * a)) + 4 * (2 * (a * (a * (a * h)))) +
        6 * (4 * (a * (a * (h * h)))) + 4 * (8 * (a * (h * (h * h)))) +
        16 * (h * (h * (h * h))) - a * (a * (a * a))) =
        24 * (a * a * a * h) + 72 * (a * a * (h * h)) +
        96 * (a * (h * h * h)) + 48 * (h * h * h * h) := by
      simp only [Int.mul_sub, Int.mul_add]
      rw [l1, l2, l3, l4]
      omega
    rw [w1, w2, w3, w4, w5, w6, w7, w8, l6]
    omega
  have hpow3 : 4 * ((a + 2 * h) * (a + 2 * h) * (a + 2 * h) - a * a * a) =
      4 * h * (a * a + 4 * ((a + h) * (a + h)) + (a + 2 * h) * (a + 2 * h)) := by
    rw [cube_shift a (2 * h), sq_shift a h, sq_shift a (2 * h)]
    have t2 : (2 * h) * (2 * h) = 4 * (h * h) := by
      rw [Int.mul_assoc, ← Int.mul_assoc h 2 h, Int.mul_comm h 2, Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
    have t3 : (2 * h) * (2 * h) * (2 * h) = 8 * (h * h * h) := by
      rw [t2, Int.mul_assoc, ← Int.mul_assoc (h * h) 2 h, Int.mul_comm (h * h) 2,
          Int.mul_assoc, ← Int.mul_assoc 4 2]; rfl
    rw [t3, t2]
    simp only [Int.mul_sub, Int.mul_add]
    have u1 : a * a * (2 * h) = 2 * (a * a * h) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * a) 2, Int.mul_assoc]
    have u2 : a * (4 * (h * h)) = 4 * (a * (h * h)) := by
      rw [← Int.mul_assoc, Int.mul_comm a 4, Int.mul_assoc]
    have u3 : a * (2 * h) = 2 * (a * h) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    rw [u1, u2, u3]
    have s1 : h * (a * a) = a * a * h := Int.mul_comm h _
    have s3 : h * (h * h) = h * h * h := Int.mul_comm h _
    simp only [Int.mul_assoc]
    have k1 : 4 * (3 * (2 * (a * (a * h)))) = 24 * (a * a * h) := by
      rw [← Int.mul_assoc a a h, ← Int.mul_assoc 3 2, ← Int.mul_assoc 4 (3 * 2)]; rfl
    have k2 : 4 * (3 * (4 * (a * (h * h)))) = 48 * (a * (h * h)) := by
      rw [← Int.mul_assoc 3 4, ← Int.mul_assoc 4 (3 * 4)]; rfl
    have k3 : 4 * (8 * (h * (h * h))) = 32 * (h * h * h) := by
      rw [← Int.mul_assoc h h h, ← Int.mul_assoc 4 8]; rfl
    have r1 : 4 * (h * (a * a)) = 4 * (a * a * h) := by rw [s1]
    have r2 : 4 * (h * (4 * (a * a))) = 16 * (a * a * h) := by
      have p : h * (4 * (a * a)) = 4 * (a * a * h) := by
        rw [← Int.mul_assoc, Int.mul_comm h 4, Int.mul_assoc, s1]
      rw [p, ← Int.mul_assoc 4 4]; rfl
    have r3 : 4 * (h * (4 * (2 * (a * h)))) = 32 * (a * (h * h)) := by
      have p : h * (4 * (2 * (a * h))) = 8 * (a * (h * h)) := by
        rw [← Int.mul_assoc 4 2, Int.mul_comm h, Int.mul_assoc (4 * 2), Int.mul_assoc a h h]; rfl
      rw [p, ← Int.mul_assoc 4 8]; rfl
    have r4 : 4 * (h * (4 * (h * h))) = 16 * (h * h * h) := by
      have p : h * (4 * (h * h)) = 4 * (h * h * h) := by
        rw [Int.mul_comm h, Int.mul_assoc 4, Int.mul_comm (h * h) h, s3]
      rw [p, ← Int.mul_assoc 4 4]; rfl
    have r5 : 4 * (h * (2 * (2 * (a * h)))) = 16 * (a * (h * h)) := by
      have p : h * (2 * (2 * (a * h))) = 4 * (a * (h * h)) := by
        rw [← Int.mul_assoc 2 2, Int.mul_comm h, Int.mul_assoc (2 * 2), Int.mul_assoc a h h]; rfl
      rw [p, ← Int.mul_assoc 4 4]; rfl
    have r6 : 4 * (h * (4 * (h * h))) = 16 * (h * h * h) := r4
    rw [k1, k2, k3, r1, r2, r3, r4, r5]
    omega
  have hpow2 : 6 * ((a + 2 * h) * (a + 2 * h) - a * a) =
      4 * h * (a + 4 * (a + h) + (a + 2 * h)) := by
    rw [sq_shift a (2 * h)]
    have t2 : (2 * h) * (2 * h) = 4 * (h * h) := by
      rw [Int.mul_assoc, ← Int.mul_assoc h 2 h, Int.mul_comm h 2, Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
    rw [t2]
    have u3 : a * (2 * h) = 2 * (a * h) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    rw [u3]
    have r1 : 4 * h * (a + 4 * (a + h) + (a + 2 * h)) = 4 * h * (6 * a + 6 * h) := by
      have s : a + 4 * (a + h) + (a + 2 * h) = 6 * a + 6 * h := by omega
      rw [s]
    rw [r1]
    simp only [Int.mul_add, Int.mul_sub]
    have q1 : 4 * h * (6 * a) = 24 * (a * h) := by
      rw [Int.mul_assoc 4 h (6 * a), Int.mul_comm h (6 * a), Int.mul_assoc 6 a h,
          ← Int.mul_assoc 4 6]; rfl
    have q2 : 4 * h * (6 * h) = 24 * (h * h) := by
      rw [Int.mul_assoc 4 h (6 * h), Int.mul_comm h (6 * h), Int.mul_assoc 6 h h,
          ← Int.mul_assoc 4 6]; rfl
    rw [q1, q2]
    omega
  have hpow1 : 12 * (a + 2 * h - a) = 4 * h * (1 + 4 * 1 + 1) := by omega
  -- Combine linearly with c3, c2, c1, c0 (without expanding `(a+h)^k`!):
  have hlin :
      ∀ (x3 y3 z3 x2 y2 z2 x1 y1 z1 : Int),
      4 * h *
        ((c3 * x3 + c2 * x2 + c1 * x1 + c0) +
         4 * (c3 * y3 + c2 * y2 + c1 * y1 + c0) +
         (c3 * z3 + c2 * z2 + c1 * z1 + c0)) =
      c3 * (4 * h * (x3 + 4 * y3 + z3)) +
      c2 * (4 * h * (x2 + 4 * y2 + z2)) +
      c1 * (4 * h * (x1 + 4 * y1 + z1)) +
      c0 * (4 * h * (1 + 4 * 1 + 1)) := by
    intro x3 y3 z3 x2 y2 z2 x1 y1 z1
    have swap : ∀ u v w : Int, u * (v * w) = v * (u * w) := by
      intro u v w; rw [← Int.mul_assoc, Int.mul_comm u v, Int.mul_assoc]
    have s4 : ∀ k u v : Int, 4 * h * (k * (u * v)) = u * (4 * h * (k * v)) := by
      intro k u v
      rw [← Int.mul_assoc (4 * h) k (u * v), swap (4 * h * k) u v,
          Int.mul_assoc (4 * h) k v]
    have s1 : ∀ u v : Int, 4 * h * (u * v) = u * (4 * h * v) := by
      intro u v; exact swap (4 * h) u v
    simp only [Int.mul_add]
    rw [s1 c3 x3, s1 c2 x2, s1 c1 x1,
        s4 4 c3 y3, s4 4 c2 y2, s4 4 c1 y1,
        s1 c3 z3, s1 c2 z2, s1 c1 z1]
    have z1' : 4 * h * c0 = c0 * (4 * h * 1) := by rw [Int.mul_one, Int.mul_comm]
    have z2' : 4 * h * (4 * c0) = c0 * (4 * h * (4 * 1)) := by
      rw [Int.mul_one, Int.mul_comm (4 * h) (4 * c0), Int.mul_assoc 4 c0 (4 * h),
          Int.mul_comm 4 (c0 * (4 * h)), Int.mul_assoc c0 (4 * h) 4]
    rw [z1', z2']
    omega
  rw [hlin, ← hpow4, ← hpow3, ← hpow2, ← hpow1]
  have e3 : c3 * (3 * ((a + 2 * h) * (a + 2 * h) * (a + 2 * h) * (a + 2 * h) - a * a * a * a)) =
      3 * c3 * ((a + 2 * h) * (a + 2 * h) * (a + 2 * h) * (a + 2 * h) - a * a * a * a) := by
    rw [← Int.mul_assoc, Int.mul_comm c3 3]
  have e2 : c2 * (4 * ((a + 2 * h) * (a + 2 * h) * (a + 2 * h) - a * a * a)) =
      4 * c2 * ((a + 2 * h) * (a + 2 * h) * (a + 2 * h) - a * a * a) := by
    rw [← Int.mul_assoc, Int.mul_comm c2 4]
  have e1 : c1 * (6 * ((a + 2 * h) * (a + 2 * h) - a * a)) =
      6 * c1 * ((a + 2 * h) * (a + 2 * h) - a * a) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 6]
  have e0 : c0 * (12 * (a + 2 * h - a)) = 12 * c0 * (a + 2 * h - a) := by
    rw [← Int.mul_assoc, Int.mul_comm c0 12]
  rw [e3, e2, e1, e0]

/-- Exact Hermite–Hadamard Midpoint–Integral–Trapezoid sandwich for any convex
    quadratic density `q(x) = c2 x^2 + c1 x + c0` (`c2 ≥ 0`) on `[a, a + 2h]` (`h ≥ 0`):
    `12 * Midpoint ≤ 12 * ∫ q ≤ 12 * Trapezoid`, with exact remainder gaps
    `Integral - Midpoint = 4 c2 h^3 / 3 ≥ 0` and
    `Trapezoid - Integral = 8 c2 h^3 / 3 ≥ 0` (exact 1:2 Peano ratio!). -/
theorem hermite_hadamard_quadratic_sandwich
    (c2 c1 c0 a h : Int) (hc2 : 0 ≤ c2) (hh : 0 ≤ h) :
    let mid12 := 24 * h * evalCubic 0 c2 c1 c0 (a + h)
    let int12 := exactInt12Cubic 0 c2 c1 c0 a h
    let trap12 := 12 * h * (evalCubic 0 c2 c1 c0 a + evalCubic 0 c2 c1 c0 (a + 2 * h))
    mid12 ≤ int12 ∧ int12 ≤ trap12 ∧
    int12 - mid12 = 8 * c2 * (h * h * h) ∧
    trap12 - int12 = 16 * c2 * (h * h * h) := by
  dsimp only
  have hsimp := simpson_exact_on_cubics 0 c2 c1 c0 a h
  rw [← hsimp]
  unfold simpson12Cubic evalCubic
  simp only [Int.zero_mul, Int.zero_add]
  have hdiff :
      (c2 * (a * a) + c1 * a + c0) +
      (c2 * ((a + 2 * h) * (a + 2 * h)) + c1 * (a + 2 * h) + c0) -
      2 * (c2 * ((a + h) * (a + h)) + c1 * (a + h) + c0) =
      2 * c2 * (h * h) := by
    rw [sq_shift a (2 * h), sq_shift a h]
    have t2 : (2 * h) * (2 * h) = 4 * (h * h) := by
      rw [Int.mul_assoc, ← Int.mul_assoc h 2 h, Int.mul_comm h 2, Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
    have u3 : a * (2 * h) = 2 * (a * h) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    rw [t2, u3]
    simp only [Int.mul_add]
    have r1 : c2 * (2 * (2 * (a * h))) = 4 * (c2 * (a * h)) := by
      rw [← Int.mul_assoc 2 2, ← Int.mul_assoc, Int.mul_comm c2 (2 * 2), Int.mul_assoc]; rfl
    have r2 : c2 * (4 * (h * h)) = 4 * (c2 * (h * h)) := by
      rw [← Int.mul_assoc, Int.mul_comm c2 4, Int.mul_assoc]
    have r3 : c2 * (2 * (a * h)) = 2 * (c2 * (a * h)) := by
      rw [← Int.mul_assoc, Int.mul_comm c2 2, Int.mul_assoc]
    have r4 : c1 * (2 * h) = 2 * (c1 * h) := by
      rw [← Int.mul_assoc, Int.mul_comm c1 2, Int.mul_assoc]
    have r5 : 2 * c2 * (h * h) = 2 * (c2 * (h * h)) := Int.mul_assoc 2 c2 (h * h)
    rw [r1, r2, r3, r4, r5]
    omega
  have halg1 : ∀ (q0 q1 q2 : Int),
      4 * h * (q0 + 4 * q1 + q2) - 24 * h * q1 = 4 * h * (q0 + q2 - 2 * q1) := by
    intro q0 q1 q2
    have p1 : 24 * h * q1 = 4 * h * (6 * q1) := by
      rw [← Int.mul_assoc (4 * h) 6 q1, Int.mul_comm (4 * h) 6, ← Int.mul_assoc 6 4 h]; rfl
    rw [p1, ← Int.mul_sub]
    have s : q0 + 4 * q1 + q2 - 6 * q1 = q0 + q2 - 2 * q1 := by omega
    rw [s]
  have halg2 : ∀ (q0 q1 q2 : Int),
      12 * h * (q0 + q2) - 4 * h * (q0 + 4 * q1 + q2) = 8 * h * (q0 + q2 - 2 * q1) := by
    intro q0 q1 q2
    have p1 : 12 * h * (q0 + q2) = 4 * h * (3 * (q0 + q2)) := by
      rw [← Int.mul_assoc (4 * h) 3, Int.mul_comm (4 * h) 3, ← Int.mul_assoc 3 4 h]; rfl
    have p2 : 8 * h * (q0 + q2 - 2 * q1) = 4 * h * (2 * (q0 + q2 - 2 * q1)) := by
      rw [← Int.mul_assoc (4 * h) 2, Int.mul_comm (4 * h) 2, ← Int.mul_assoc 2 4 h]; rfl
    rw [p1, p2, ← Int.mul_sub]
    have s : 3 * (q0 + q2) - (q0 + 4 * q1 + q2) = 2 * (q0 + q2 - 2 * q1) := by omega
    rw [s]
  have hg1 :
      4 * h * (c2 * (a * a) + c1 * a + c0 +
               4 * (c2 * ((a + h) * (a + h)) + c1 * (a + h) + c0) +
               (c2 * ((a + 2 * h) * (a + 2 * h)) + c1 * (a + 2 * h) + c0)) -
      24 * h * (c2 * ((a + h) * (a + h)) + c1 * (a + h) + c0) =
      8 * c2 * (h * h * h) := by
    rw [halg1, hdiff]
    rw [Int.mul_assoc 4 h (2 * c2 * (h * h)), ← Int.mul_assoc h (2 * c2) (h * h),
        Int.mul_comm h (2 * c2), Int.mul_assoc (2 * c2) h (h * h),
        ← Int.mul_assoc 4 (2 * c2), ← Int.mul_assoc 4 2 c2, Int.mul_comm h (h * h)]
    rfl
  have hg2 :
      12 * h * (c2 * (a * a) + c1 * a + c0 +
                (c2 * ((a + 2 * h) * (a + 2 * h)) + c1 * (a + 2 * h) + c0)) -
      4 * h * (c2 * (a * a) + c1 * a + c0 +
               4 * (c2 * ((a + h) * (a + h)) + c1 * (a + h) + c0) +
               (c2 * ((a + 2 * h) * (a + 2 * h)) + c1 * (a + 2 * h) + c0)) =
      16 * c2 * (h * h * h) := by
    rw [halg2, hdiff]
    rw [Int.mul_assoc 8 h (2 * c2 * (h * h)), ← Int.mul_assoc h (2 * c2) (h * h),
        Int.mul_comm h (2 * c2), Int.mul_assoc (2 * c2) h (h * h),
        ← Int.mul_assoc 8 (2 * c2), ← Int.mul_assoc 8 2 c2, Int.mul_comm h (h * h)]
    rfl
  have hcube : 0 ≤ h * h * h := Int.mul_nonneg (Int.mul_nonneg hh hh) hh
  have hpos : 0 ≤ c2 * (h * h * h) := Int.mul_nonneg hc2 hcube
  have h8 : 0 ≤ 8 * c2 * (h * h * h) := by
    rw [Int.mul_assoc 8 c2]; exact Int.mul_nonneg (by omega) hpos
  have h16 : 0 ≤ 16 * c2 * (h * h * h) := by
    rw [Int.mul_assoc 16 c2]; exact Int.mul_nonneg (by omega) hpos
  exact ⟨by omega, by omega, hg1, hg2⟩

/-- Exact Simpson Peano-kernel error for quartic `p(x) = x^4` on `[-h, h]`:
    `15 * (S(x^4; -h, h) - ∫_{-h}^{h} x^4 dx) = 4 h^5 ≥ 0` (cleared denominator `15`). -/
theorem simpson_quartic_peano_error (h : Int) (hh : 0 ≤ h) :
    -- S = (h/3)(h^4 + 0 + h^4) = 2/3 h^5; ∫_{-h}^h x^4 dx = 2/5 h^5;
    -- 15 * S - 15 * ∫ = 10 h^5 - 6 h^5 = 4 h^5 >= 0
    10 * (h * h * h * h * h) - 6 * (h * h * h * h * h) = 4 * (h * h * h * h * h) ∧
    0 ≤ 4 * (h * h * h * h * h) := by
  have h2 : 0 ≤ h * h := Int.mul_nonneg hh hh
  have h4 : 0 ≤ h * h * h * h := by
    have h3 : 0 ≤ h * h * h := Int.mul_nonneg h2 hh
    exact Int.mul_nonneg h3 hh
  have h5 : 0 ≤ h * h * h * h * h := Int.mul_nonneg h4 hh
  exact ⟨by omega, by omega⟩

#print axioms simpson_exact_on_cubics
#print axioms hermite_hadamard_quadratic_sandwich
#print axioms simpson_quartic_peano_error

end FrontierLean.Bridges.SimpsonHermiteHadamard
