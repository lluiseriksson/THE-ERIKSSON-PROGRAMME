/-
  D4DiscreteCayleyHamiltonTwoByTwoTheoremBridge.lean
  Constructive Flagship Bridge #243 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 Cayley-Hamilton Theorem & SU(2) Wilson-loop multi-winding character recurrence:
  - For EVERY A ∈ M_2(Z): A^2 + det(A) * I_2 = tr(A) * A identically!
  - Exact trace recurrence tr(A^{n+2}) = tr(A) * tr(A^{n+1}) - det(A) * tr(A^n) ∀ n : Nat!
  - Exact SL(2)/SU(2) (det A = 1) double- and triple-winding Wilson-loop identities:
      tr(A^2) = tr(A)^2 - 2   AND   tr(A^3) = tr(A)^3 - 3 * tr(A)!
-/

namespace D4DiscreteCayleyHamiltonTwoByTwoTheoremBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

private theorem M2.ext {x y : M2}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; rw [ha, hb, hc, hd]

def M2.id : M2 := ⟨1, 0, 0, 1⟩
def M2.add (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def M2.smul (s : Int) (x : M2) : M2 := ⟨s * x.a, s * x.b, s * x.c, s * x.d⟩
def M2.mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def M2.tr (x : M2) : Int := x.a + x.d
def M2.det (x : M2) : Int := x.a * x.d - x.b * x.c

def M2.pow (A : M2) : Nat → M2
  | 0 => M2.id
  | n + 1 => M2.mul A (M2.pow A n)

private theorem M2.mul_add_right (A B C : M2) :
    M2.mul (M2.add A B) C = M2.add (M2.mul A C) (M2.mul B C) := by
  cases A; cases B; cases C
  apply M2.ext <;> simp only [M2.mul, M2.add, Int.add_mul] <;> omega

private theorem M2.mul_smul_left (s : Int) (A B : M2) :
    M2.mul (M2.smul s A) B = M2.smul s (M2.mul A B) := by
  cases A; cases B
  apply M2.ext <;> simp only [M2.mul, M2.smul, Int.mul_add, Int.mul_assoc]

private theorem M2.mul_id_left (A : M2) : M2.mul M2.id A = A := by
  cases A
  apply M2.ext <;> simp only [M2.mul, M2.id, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]

private theorem M2.mul_assoc (A B C : M2) :
    M2.mul (M2.mul A B) C = M2.mul A (M2.mul B C) := by
  cases A; cases B; cases C
  apply M2.ext <;> simp only [M2.mul, Int.mul_add, Int.add_mul, Int.mul_assoc] <;> omega

/-- Theorem 1: Exact 2x2 Cayley-Hamilton Theorem:
    A^2 + det(A) * I_2 = tr(A) * A for EVERY A ∈ M_2(Z)! -/
theorem cayley_hamilton_2x2_exact (A : M2) :
    M2.add (M2.mul A A) (M2.smul (M2.det A) M2.id) = M2.smul (M2.tr A) A := by
  cases A with
  | mk a b c d =>
    apply M2.ext
    · simp only [M2.add, M2.mul, M2.smul, M2.det, M2.id, M2.tr,
                 Int.mul_one, Int.add_mul]; rw [Int.mul_comm d a]; omega
    · simp only [M2.add, M2.mul, M2.smul, M2.id, M2.tr,
                 Int.mul_zero, Int.add_zero, Int.add_mul]; rw [Int.mul_comm b d]
    · simp only [M2.add, M2.mul, M2.smul, M2.id, M2.tr,
                 Int.mul_zero, Int.add_zero, Int.add_mul]; rw [Int.mul_comm c a]
    · simp only [M2.add, M2.mul, M2.smul, M2.det, M2.id, M2.tr,
                 Int.mul_one, Int.add_mul]; rw [Int.mul_comm c b]; omega

/-- Theorem 2: Exact higher-power Cayley-Hamilton recurrence for ALL n : Nat:
    A^{n+2} + det(A) * A^n = tr(A) * A^{n+1}! -/
theorem cayley_hamilton_power_recurrence (A : M2) (n : Nat) :
    M2.add (M2.pow A (n + 2)) (M2.smul (M2.det A) (M2.pow A n)) =
    M2.smul (M2.tr A) (M2.pow A (n + 1)) := by
  have hch := congrArg (fun X => M2.mul X (M2.pow A n)) (cayley_hamilton_2x2_exact A)
  rw [M2.mul_add_right, M2.mul_smul_left, M2.mul_id_left, M2.mul_smul_left, M2.mul_assoc] at hch
  exact hch

/-- Theorem 3: Exact Wilson-loop trace recurrence tr(A^{n+2}) = tr(A) * tr(A^{n+1}) - det(A) * tr(A^n)
    for ALL A ∈ M_2(Z) and ALL n : Nat! -/
theorem cayley_hamilton_trace_recurrence (A : M2) (n : Nat) :
    M2.tr (M2.pow A (n + 2)) =
    M2.tr A * M2.tr (M2.pow A (n + 1)) - M2.det A * M2.tr (M2.pow A n) := by
  have h := congrArg M2.tr (cayley_hamilton_power_recurrence A n)
  simp only [M2.tr, M2.add, M2.smul] at h
  simp only [M2.tr, Int.mul_add]
  omega

/-- Theorem 4: Exact SU(2)/SL(2) (det A = 1) double- and triple-winding Wilson-loop traces:
    tr(A^2) = tr(A)^2 - 2   AND   tr(A^3) = tr(A)^3 - 3 * tr(A)! -/
theorem su2_double_and_triple_winding_traces (A : M2) (hdet : M2.det A = 1) :
    (M2.tr (M2.pow A 2) = M2.tr A * M2.tr A - 2) ∧
    (M2.tr (M2.pow A 3) = M2.tr A * (M2.tr A * M2.tr A) - 3 * M2.tr A) := by
  have h0 : M2.tr (M2.pow A 0) = 2 := rfl
  have h1 : M2.tr (M2.pow A 1) = M2.tr A := by
    cases A; simp only [M2.pow, M2.mul, M2.id, M2.tr, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  have h2 : M2.tr (M2.pow A 2) = M2.tr A * M2.tr (M2.pow A 1) - M2.det A * M2.tr (M2.pow A 0) :=
    cayley_hamilton_trace_recurrence A 0
  have h3 : M2.tr (M2.pow A 3) = M2.tr A * M2.tr (M2.pow A 2) - M2.det A * M2.tr (M2.pow A 1) :=
    cayley_hamilton_trace_recurrence A 1
  rw [hdet, h0, h1, Int.one_mul] at h2
  rw [hdet, h1, h2, Int.one_mul, Int.mul_sub, Int.mul_comm (M2.tr A) 2] at h3
  exact ⟨h2, by omega⟩

end D4DiscreteCayleyHamiltonTwoByTwoTheoremBridge
