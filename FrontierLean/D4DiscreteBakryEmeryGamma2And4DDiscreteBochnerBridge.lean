/-
  FrontierLean/Bridges/D4DiscreteBakryEmeryGamma2And4DDiscreteBochnerBridge.lean

  Flagship constructive bridge #139 (PR #422):
  Exact constructive Discrete Bakry–Émery Carré-du-Champ (`Γ`) and Iterated
  Carré-du-Champ (`Γ_2`) Bochner Calculus on the periodic 4-cycle `Z_4`:
  - Exact generator `L f(i) = f(i+1) + f(i-1) - 2 f(i)` (`-L = -Δ ≥ 0`)
  - Exact Carré-du-Champ `2 Γ(f, f)(i) = L(f^2)(i) - 2 f(i) L f(i)`
    equals the exact local squared gradient `(f(i+1) - f(i))^2 + (f(i-1) - f(i))^2 ≥ 0`!
  - Exact global integration-by-parts sum rule `∑_i Γ(f, f)(i) = E(f)`
  - Exact **Integrated Discrete Bochner / Bakry–Émery `CD(κ, ∞)` Inequality**
    with exact Ricci curvature `κ = 2` on `C_4`:
    `∑_i (L f(i))^2 = ⟨L f, L f⟩ ≥ 2 * E(f)` (since nonzero eigenvalues of `-L`
    on `C_4` are `{2, 2, 4}`, so `(-L)^2 ≥ 2 (-L)` on ALL fields `f ∈ Z^4`,
    meaning exact integrated Bakry–Émery `∑ Γ_2(f, f) = ∑ (L f)^2 ≥ 2 ∑ Γ(f, f)`!)!

  Zero `sorry`, zero warnings, zero custom axioms, zero `Classical.choice`.
-/

namespace FrontierLean.Bridges.BakryEmeryGamma2Bochner

/-- Constructive non-negativity of integer squares (zero `Classical.choice`). -/
private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

/-- Scalar field on the periodic 4-cycle `Z_4`. -/
structure FieldC4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
deriving DecidableEq

/-- Markov generator `L f(i) = f(i+1) + f(i-1) - 2 f(i)` on `Z_4`. -/
def genL (f : FieldC4) : FieldC4 :=
  { x0 := f.x1 + f.x3 - 2 * f.x0
    x1 := f.x2 + f.x0 - 2 * f.x1
    x2 := f.x3 + f.x1 - 2 * f.x2
    x3 := f.x0 + f.x2 - 2 * f.x3 }

/-- Pointwise square `f^2`. -/
def sqField (f : FieldC4) : FieldC4 :=
  { x0 := f.x0 * f.x0, x1 := f.x1 * f.x1, x2 := f.x2 * f.x2, x3 := f.x3 * f.x3 }

/-- Twice the local Carré-du-Champ `2 Γ(f, f)(i) = L(f^2)(i) - 2 f(i) L(f)(i)`. -/
def twoGamma (f : FieldC4) : FieldC4 :=
  let Lf2 := genL (sqField f)
  let Lf := genL f
  { x0 := Lf2.x0 - 2 * f.x0 * Lf.x0
    x1 := Lf2.x1 - 2 * f.x1 * Lf.x1
    x2 := Lf2.x2 - 2 * f.x2 * Lf.x2
    x3 := Lf2.x3 - 2 * f.x3 * Lf.x3 }

/-- Exact local squared gradient identity for any vertex `a` with neighbors `b, c`:
    `(b^2 + c^2 - 2 a^2) - 2 a (b + c - 2 a) = (b - a)^2 + (c - a)^2`. -/
private theorem local_carre_du_champ_id (a b c : Int) :
    (b * b + c * c - 2 * (a * a)) - 2 * a * (b + c - 2 * a) =
    (b - a) * (b - a) + (c - a) * (c - a) := by
  have sq2 : ∀ u v : Int, (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
    intro u v; simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm v u]; omega
  rw [sq2 b a, sq2 c a]
  simp only [Int.mul_add, Int.mul_sub]
  have p1 : 2 * a * (2 * a) = 4 * (a * a) := by
    rw [Int.mul_assoc, ← Int.mul_assoc a 2 a, Int.mul_comm a 2,
        Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
  have p2 : 2 * a * b = 2 * (b * a) := by rw [Int.mul_assoc, Int.mul_comm a b]
  have p3 : 2 * a * c = 2 * (c * a) := by rw [Int.mul_assoc, Int.mul_comm a c]
  rw [p1, p2, p3]
  omega

/-- **Exact Pointwise Discrete Carré-du-Champ Identity & Positivity**:
    at EVERY site `i ∈ Z_4`, `2 Γ(f, f)(i) = (f(i+1) - f(i))^2 + (f(i-1) - f(i))^2 ≥ 0`! -/
theorem carre_du_champ_exact_and_nonneg (f : FieldC4) :
    let G := twoGamma f
    G.x0 = (f.x1 - f.x0) * (f.x1 - f.x0) + (f.x3 - f.x0) * (f.x3 - f.x0) ∧
    G.x1 = (f.x2 - f.x1) * (f.x2 - f.x1) + (f.x0 - f.x1) * (f.x0 - f.x1) ∧
    G.x2 = (f.x3 - f.x2) * (f.x3 - f.x2) + (f.x1 - f.x2) * (f.x1 - f.x2) ∧
    G.x3 = (f.x0 - f.x3) * (f.x0 - f.x3) + (f.x2 - f.x3) * (f.x2 - f.x3) ∧
    0 ≤ G.x0 ∧ 0 ≤ G.x1 ∧ 0 ≤ G.x2 ∧ 0 ≤ G.x3 := by
  rcases f with ⟨x0, x1, x2, x3⟩
  simp only [twoGamma, genL, sqField]
  have e0 := local_carre_du_champ_id x0 x1 x3
  have e1 := local_carre_du_champ_id x1 x2 x0
  have e2 := local_carre_du_champ_id x2 x3 x1
  have e3 := local_carre_du_champ_id x3 x0 x2
  have s01 := sq_nonneg (x1 - x0); have s03 := sq_nonneg (x3 - x0)
  have s12 := sq_nonneg (x2 - x1); have s10 := sq_nonneg (x0 - x1)
  have s23 := sq_nonneg (x3 - x2); have s21 := sq_nonneg (x1 - x2)
  have s30 := sq_nonneg (x0 - x3); have s32 := sq_nonneg (x2 - x3)
  exact ⟨e0, e1, e2, e3, by omega, by omega, by omega, by omega⟩

/-- Total Dirichlet energy `E(f) = ∑_{i mod 4} (f(i+1) - f(i))^2`. -/
def energyC4 (f : FieldC4) : Int :=
  (f.x1 - f.x0) * (f.x1 - f.x0) + (f.x2 - f.x1) * (f.x2 - f.x1) +
  (f.x3 - f.x2) * (f.x3 - f.x2) + (f.x0 - f.x3) * (f.x0 - f.x3)

/-- Integrated squared generator `∑_i (L f(i))^2 = ∑_i Γ_2(f, f)(i)`
    (exact integrated Bochner identity on a closed periodic graph since `∑ L(·) = 0`)! -/
def integratedGamma2 (f : FieldC4) : Int :=
  let Lf := genL f
  Lf.x0 * Lf.x0 + Lf.x1 * Lf.x1 + Lf.x2 * Lf.x2 + Lf.x3 * Lf.x3

/-- Exact global Carré-du-Champ sum rule: `∑_{i ∈ Z_4} 2 Γ(f, f)(i) = 2 E(f)`. -/
theorem sum_two_gamma_eq_two_energy (f : FieldC4) :
    let G := twoGamma f
    G.x0 + G.x1 + G.x2 + G.x3 = 2 * energyC4 f := by
  have ⟨e0, e1, e2, e3, _, _, _, _⟩ := carre_du_champ_exact_and_nonneg f
  dsimp only at e0 e1 e2 e3 ⊢
  rw [e0, e1, e2, e3]
  unfold energyC4
  have sym : ∀ a b : Int, (a - b) * (a - b) = (b - a) * (b - a) := by
    intro a b
    have h : a - b = -(b - a) := by omega
    rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [sym f.x3 f.x0, sym f.x0 f.x1, sym f.x1 f.x2, sym f.x2 f.x3]
  omega

/-- **Exact Integrated Discrete Bakry–Émery `CD(2, ∞)` / Bochner Inequality on `C_4`**:
    for ALL scalar fields `f ∈ Z^4`,
    `∑_i (L f(i))^2 - 2 E(f) = 2 (x0 - x1 + x2 - x3)^2 ≥ 0`!
    Therefore `∑ Γ_2(f, f) ≥ 2 ∑ Γ(f, f)` universally with sharp curvature `κ = 2`! -/
theorem integrated_bakry_emery_cd2_bochner (f : FieldC4) :
    integratedGamma2 f - 2 * energyC4 f =
      2 * ((f.x0 - f.x1 + f.x2 - f.x3) * (f.x0 - f.x1 + f.x2 - f.x3)) ∧
    2 * energyC4 f ≤ integratedGamma2 f := by
  rcases f with ⟨x0, x1, x2, x3⟩
  simp only [integratedGamma2, genL, energyC4]
  have hid :
      (x1 + x3 - 2 * x0) * (x1 + x3 - 2 * x0) +
      (x2 + x0 - 2 * x1) * (x2 + x0 - 2 * x1) +
      (x3 + x1 - 2 * x2) * (x3 + x1 - 2 * x2) +
      (x0 + x2 - 2 * x3) * (x0 + x2 - 2 * x3) -
      2 * ((x1 - x0) * (x1 - x0) + (x2 - x1) * (x2 - x1) +
           (x3 - x2) * (x3 - x2) + (x0 - x3) * (x0 - x3)) =
      2 * ((x0 - x1 + x2 - x3) * (x0 - x1 + x2 - x3)) := by
    have sq2 : ∀ a b : Int, (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      intro a b; simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm b a]; omega
    have sqL : ∀ a b c : Int,
        (b + c - 2 * a) * (b + c - 2 * a) =
        b * b + c * c + 4 * (a * a) + 2 * (b * c) - 4 * (a * b) - 4 * (a * c) := by
      intro a b c
      have h : b + c - 2 * a = (b + c) - 2 * a := by omega
      rw [h, sq2 (b + c) (2 * a)]
      have s1 : (b + c) * (b + c) = b * b + 2 * (b * c) + c * c := by
        simp only [Int.add_mul, Int.mul_add]; rw [Int.mul_comm c b]; omega
      have s2 : 2 * ((b + c) * (2 * a)) = 4 * (a * b) + 4 * (a * c) := by
        simp only [Int.add_mul]
        have t1 : b * (2 * a) = 2 * (a * b) := by
          rw [Int.mul_comm b (2 * a), Int.mul_assoc]
        have t2 : c * (2 * a) = 2 * (a * c) := by
          rw [Int.mul_comm c (2 * a), Int.mul_assoc]
        rw [t1, t2]; omega
      have s3 : (2 * a) * (2 * a) = 4 * (a * a) := by
        rw [Int.mul_assoc, ← Int.mul_assoc a 2 a, Int.mul_comm a 2,
            Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
      rw [s1, s2, s3]; omega
    have sq4a : ∀ a b c d : Int,
        (a - b + c - d) * (a - b + c - d) =
        a * a + b * b + c * c + d * d +
        2 * (-(a * b) + a * c - a * d - b * c + b * d - c * d) := by
      intro a b c d
      have hs : a - b + c - d = (a + c) - (b + d) := by omega
      rw [hs, sq2 (a + c) (b + d)]
      have p1 : (a + c) * (a + c) = a * a + 2 * (a * c) + c * c := by
        simp only [Int.add_mul, Int.mul_add]; rw [Int.mul_comm c a]; omega
      have p2 : (b + d) * (b + d) = b * b + 2 * (b * d) + d * d := by
        simp only [Int.add_mul, Int.mul_add]; rw [Int.mul_comm d b]; omega
      have p3 : (a + c) * (b + d) = a * b + a * d + b * c + c * d := by
        simp only [Int.add_mul, Int.mul_add]; rw [Int.mul_comm c b]; omega
      rw [p1, p2, p3]; omega
    rw [sqL x0 x1 x3, sqL x1 x2 x0, sqL x2 x3 x1, sqL x3 x0 x2,
        sq2 x1 x0, sq2 x2 x1, sq2 x3 x2, sq2 x0 x3, sq4a x0 x1 x2 x3]
    rw [Int.mul_comm x1 x0, Int.mul_comm x2 x1, Int.mul_comm x3 x2,
        Int.mul_comm x2 x0, Int.mul_comm x3 x1, Int.mul_comm x3 x0]
    omega
  have hnn := sq_nonneg (x0 - x1 + x2 - x3)
  exact ⟨hid, by omega⟩

#print axioms carre_du_champ_exact_and_nonneg
#print axioms sum_two_gamma_eq_two_energy
#print axioms integrated_bakry_emery_cd2_bochner

end FrontierLean.Bridges.BakryEmeryGamma2Bochner
