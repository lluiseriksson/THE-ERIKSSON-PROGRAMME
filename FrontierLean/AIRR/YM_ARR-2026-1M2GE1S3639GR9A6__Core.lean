/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1M2GE1S3639GR9A6/
  Paper: Dissipative Lieb-Robinson Light-Cone Collapse, Rapid Mixing Thresholds, and the Tracial-versus-Non-Tracial Spectral-Gap Dichotomy for Open Quantum Spin Systems
  Source: papers/2026/12/1M/ARR-2026-1M2GE1S3639GR9A6/src/lean/DissipativeLR/Core.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  DissipativeLR/Core.lean
  Pure-Init Lean 4.36.0 formalization of 20 discrete, algebraic, inductive,
  and exact rational certificate theorems backing:
    "Dissipative Lieb-Robinson Light-Cone Collapse, Rapid Mixing Thresholds,
     and the Tracial-versus-Non-Tracial Spectral-Gap Dichotomy for Open Quantum Spin Systems"
  Standalone pure-Init build (no Mathlib, no placeholders, no trusted-kernel escapes).
  Verified axioms strictly: {propext, Quot.sound}.
-/

namespace DissipativeLR

/-! ### Exact Rational Arithmetic over Int (zero Classical.choice) -/

structure Q where
  num : Int
  den : Int
  deriving Repr

def Q.ofInt (n : Int) : Q := ⟨n, 1⟩

def Q.add (x y : Q) : Q := ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩
def Q.sub (x y : Q) : Q := ⟨x.num * y.den - y.num * x.den, x.den * y.den⟩
def Q.mul (x y : Q) : Q := ⟨x.num * y.num, x.den * y.den⟩
def Q.div (x y : Q) : Q := ⟨x.num * y.den, x.den * y.num⟩

def Q.leQ (x y : Q) : Bool := decide (0 < x.den ∧ 0 < y.den ∧ x.num * y.den ≤ y.num * x.den)
def Q.ltQ (x y : Q) : Bool := decide (0 < x.den ∧ 0 < y.den ∧ x.num * y.den < y.num * x.den)
def Q.gtQ (x y : Q) : Bool := decide (0 < x.den ∧ 0 < y.den ∧ y.num * x.den < x.num * y.den)
def Q.eqQ (x y : Q) : Bool := Q.leQ x y && Q.leQ y x

/-! ### Elementary Int Helpers (strictly constructive, zero Classical.choice) -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hnx : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hnx hnx

/-! ### Finite Integer Sums -/

def sumFin (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumFin f n + f n

private theorem sumFin_zero : ∀ m, sumFin (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by simp only [sumFin, sumFin_zero m]; omega

private theorem sumFin_add (f g : Nat → Int) :
    ∀ n, sumFin (fun k => f k + g k) n = sumFin f n + sumFin g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumFin, sumFin_add f g n]
    omega

private theorem sumFin_mul_left (c : Int) (f : Nat → Int) :
    ∀ n, sumFin (fun k => c * f k) n = c * sumFin f n
  | 0 => by simp only [sumFin, Int.mul_zero]
  | n + 1 => by
    simp only [sumFin, sumFin_mul_left c f n, Int.mul_add]

private theorem sumFin_mul_right (f : Nat → Int) (c : Int) :
    ∀ n, sumFin (fun k => f k * c) n = sumFin f n * c
  | 0 => by simp only [sumFin, Int.zero_mul]
  | n + 1 => by
    simp only [sumFin, sumFin_mul_right f c n, Int.add_mul]

private theorem sumFin_mono (f g : Nat → Int) :
    ∀ n, (∀ k, k < n → f k ≤ g k) → sumFin f n ≤ sumFin g n
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    simp only [sumFin]
    have h1 : sumFin f n ≤ sumFin g n :=
      sumFin_mono f g n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 : f n ≤ g n := h n (Nat.lt_succ_self n)
    omega

private theorem sumFin_swap (F : Nat → Nat → Int) :
    ∀ n m, sumFin (fun i => sumFin (fun j => F i j) m) n =
           sumFin (fun j => sumFin (fun i => F i j) n) m
  | 0, m => by
    simp only [sumFin, sumFin_zero m]
  | n + 1, m => by
    simp only [sumFin]
    rw [sumFin_swap F n m, ← sumFin_add]

private theorem sumFin_congr (f g : Nat → Int) :
    ∀ n, (∀ k, k < n → f k = g k) → sumFin f n = sumFin g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumFin]
    rw [sumFin_congr f g n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

/-! ### Part 1: Theorem 1.1 (1D Bessel All-Time Collapse & Generating Function) -/

/-- Theorem 1: Exact 1D Bessel discriminant factorization (g - 2w)^2 - (2w)^2 = g(g - 4w). -/
theorem bessel_1d_discriminant_identity (g w : Int) :
    (g - 2 * w) * (g - 2 * w) - (2 * w) * (2 * w) = g * (g - 4 * w) := by
  have ha : 2 * w * g = 2 * (g * w) := by rw [Int.mul_assoc, Int.mul_comm w g]
  have hb : g * (2 * w) = 2 * (g * w) := by rw [Int.mul_comm g (2 * w), ha]
  have hc : g * (4 * w) = 4 * (g * w) := by rw [Int.mul_comm g (4 * w), Int.mul_assoc, Int.mul_comm w g]
  have h1 : (g - 2 * w) * (g - 2 * w) = g * g - g * (2 * w) - (2 * w * g - 2 * w * (2 * w)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : g * (g - 4 * w) = g * g - g * (4 * w) := Int.mul_sub g g (4 * w)
  rw [h1, h2, ha, hb, hc]
  omega

/-- Theorem 2: Cleared Bessel generating-function balance (b/2)(u_* + 1/u_*) = a for u_* = (a + s)/b. -/
theorem bessel_1d_genfunc_balance (a b s : Int) (hs : s * s = a * a - b * b) :
    (a + s) * (a + s) + b * b = 2 * a * (a + s) := by
  have h1 : (a + s) * (a + s) = a * a + a * s + (s * a + s * s) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : s * a = a * s := Int.mul_comm s a
  have h3 : 2 * a * (a + s) = 2 * (a * a) + 2 * (a * s) := by
    rw [Int.mul_add, Int.mul_assoc 2 a a, Int.mul_assoc 2 a s]
  rw [h1, h2, hs, h3]
  omega

/-- Theorem 3: Strict sharpening of 1D Bessel decay factor over d-regular decay factor. -/
theorem bessel_1d_strict_sharpening (a b s : Int) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    a * b < (a + s) * b := by
  have h1 : (a + s) * b = a * b + s * b := Int.add_mul a s b
  have h2 : 0 < s * b := Int.mul_pos hs hb
  have _ := ha
  omega

/-- Kernel-decide checker for exact Q Pythagorean 1D Bessel collapse witnesses. -/
def checkBesselWitness (u : Q) : Bool :=
  let one := Q.ofInt 1
  let two := Q.ofInt 2
  let four := Q.ofInt 4
  let up1 := Q.add u one
  let gamma := Q.div (Q.mul up1 up1) u
  let a := Q.sub gamma two
  let b := two
  let disc := Q.sub (Q.mul a a) (Q.mul b b)
  let disc_exp := Q.mul gamma (Q.sub gamma four)
  let s := Q.div (Q.sub (Q.mul u u) one) u
  let u_star := Q.div (Q.add a s) b
  let u_dreg := Q.div a b
  let bal_lhs := Q.mul b (Q.add u_star (Q.div one u_star))
  let bal_rhs := Q.mul two a
  Q.eqQ disc disc_exp &&
  Q.eqQ (Q.mul s s) disc &&
  Q.gtQ s (Q.ofInt 0) &&
  Q.eqQ u_star u &&
  Q.eqQ bal_lhs bal_rhs &&
  Q.gtQ u_star u_dreg &&
  Q.gtQ u_dreg one

def checkAllBesselWitnesses : Bool :=
  checkBesselWitness ⟨3, 2⟩ &&
  checkBesselWitness ⟨2, 1⟩ &&
  checkBesselWitness ⟨3, 1⟩ &&
  checkBesselWitness ⟨4, 1⟩ &&
  checkBesselWitness ⟨7, 2⟩

/-- Theorem 4: Exact rational certification of 5 Pythagorean 1D Bessel collapse witnesses. -/
theorem bessel_1d_pythagorean_witness_cert : checkAllBesselWitnesses = true := by
  decide

/-! ### Part 2: Theorem 1.2 (Oscillator-Norm Telescoping & Signless-Laplacian l1 Contraction) -/

/-- Theorem 5: Arbitrary-N telescoping sum identity underlying ||X - E_V(X)|| <= sum_x partial_x(X). -/
theorem telescoping_sum_identity (f : Nat → Int) :
    ∀ n, sumFin (fun k => f k - f (k + 1)) n = f 0 - f n
  | 0 => by simp only [sumFin]; omega
  | n + 1 => by
    simp only [sumFin, telescoping_sum_identity f n]
    omega

/-- Theorem 6: Exact arbitrary-N signless-Laplacian l1 double-sum identity for symmetric weights W. -/
theorem signless_laplacian_l1_identity (W : Nat → Nat → Int) (u : Nat → Int) (n : Nat)
    (hsym : ∀ x y, W x y = W y x) :
    sumFin (fun x => sumFin (fun y => W x y * (u x + u y)) n) n =
    2 * sumFin (fun x => sumFin (fun y => W x y) n * u x) n := by
  have hsplit : ∀ x, sumFin (fun y => W x y * (u x + u y)) n =
      sumFin (fun y => W x y * u x) n + sumFin (fun y => W x y * u y) n := by
    intro x
    rw [← sumFin_add]
    apply sumFin_congr
    intro y _
    exact Int.mul_add (W x y) (u x) (u y)
  rw [sumFin_congr _ _ n (fun x _ => hsplit x), sumFin_add]
  have hfirst : sumFin (fun x => sumFin (fun y => W x y * u x) n) n =
      sumFin (fun x => sumFin (fun y => W x y) n * u x) n := by
    apply sumFin_congr
    intro x _
    exact sumFin_mul_right (fun y => W x y) (u x) n
  have hsecond : sumFin (fun x => sumFin (fun y => W x y * u y) n) n =
      sumFin (fun x => sumFin (fun y => W x y) n * u x) n := by
    rw [sumFin_swap (fun x y => W x y * u y) n n]
    apply sumFin_congr
    intro y _
    rw [sumFin_congr _ (fun x => W y x * u y) n (fun x _ => by rw [hsym x y])]
    exact sumFin_mul_right (fun x => W y x) (u y) n
  rw [hfirst, hsecond]
  omega

/-- Theorem 7: Arbitrary-N l1 oscillator-norm contraction bound for Theorem 1.2(a). -/
theorem signless_laplacian_l1_contraction (W : Nat → Nat → Int) (g u : Nat → Int)
    (gmin dW : Int) (n : Nat)
    (hsym : ∀ x y, W x y = W y x)
    (hu : ∀ x, x < n → 0 ≤ u x)
    (hg : ∀ x, x < n → gmin ≤ g x)
    (hdeg : ∀ x, x < n → sumFin (fun y => W x y) n ≤ dW) :
    sumFin (fun x => -g x * u x + sumFin (fun y => W x y * (u x + u y)) n) n ≤
    (2 * dW - gmin) * sumFin u n := by
  rw [sumFin_add, signless_laplacian_l1_identity W u n hsym]
  have h1 : sumFin (fun x => -g x * u x) n ≤ sumFin (fun x => -gmin * u x) n := by
    apply sumFin_mono
    intro x hx
    have hgx : -g x ≤ -gmin := by have := hg x hx; omega
    exact Int.mul_le_mul_of_nonneg_right hgx (hu x hx)
  have h2 : sumFin (fun x => sumFin (fun y => W x y) n * u x) n ≤ sumFin (fun x => dW * u x) n := by
    apply sumFin_mono
    intro x hx
    exact Int.mul_le_mul_of_nonneg_right (hdeg x hx) (hu x hx)
  rw [sumFin_mul_left (-gmin) u n] at h1
  rw [sumFin_mul_left dW u n] at h2
  have h3 : (2 * dW - gmin) * sumFin u n = 2 * (dW * sumFin u n) + (-gmin) * sumFin u n := by
    rw [Int.sub_mul, Int.mul_assoc, Int.neg_mul]; omega
  rw [h3]
  omega

/-- Theorem 8: Combes-Thomas edge-tilting gap monotonicity (gamma - dW*(1 + emu) > 0 => gamma > 2*dW). -/
theorem combes_thomas_tilted_contraction (gamma dW emu : Int)
    (hdW : 0 ≤ dW) (hemu : 1 ≤ emu) (hpos : 0 < gamma - dW * (1 + emu)) :
    0 < gamma - 2 * dW := by
  have h1 : 2 ≤ 1 + emu := by omega
  have h2 : dW * 2 ≤ dW * (1 + emu) := Int.mul_le_mul_of_nonneg_left h1 hdW
  have h3 : 2 * dW = dW * 2 := Int.mul_comm 2 dW
  omega

/-! ### Part 3: Theorems 1.1 & 1.3 (1D Bessel Velocity Sandwich & Pure-Dephasing Algebra) -/

/-- Theorem 9: Non-asymptotic squared 1D Bessel velocity sandwich 0 < 4w(4w-g) < 4w(4w-g) + (4w-g)^2 for g < 4w. -/
theorem bessel_1d_vel_sandwich_sq (w g : Int) (hw : 0 < w) (hg : g < 4 * w) :
    0 < 4 * w * (4 * w - g) ∧
    4 * w * (4 * w - g) < 4 * w * (4 * w - g) + (4 * w - g) * (4 * w - g) := by
  have hdiff : 0 < 4 * w - g := by omega
  have h4w : 0 < 4 * w := by omega
  have hlb : 0 < 4 * w * (4 * w - g) := Int.mul_pos h4w hdiff
  have hsq : 0 < (4 * w - g) * (4 * w - g) := Int.mul_pos hdiff hdiff
  exact ⟨hlb, by omega⟩

/-- Theorem 10: Exact pure-dephasing dispersion factorization (g - lam)^2 + v^2 = g^2 <=> lam*(2g - lam) = v^2. -/
theorem dephasing_dispersion_factorization (g lam v : Int) :
    ((g - lam) * (g - lam) + v * v = g * g) ↔ (lam * (2 * g - lam) = v * v) := by
  have h1 : (g - lam) * (g - lam) = g * g - g * lam - (lam * g - lam * lam) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : lam * g = g * lam := Int.mul_comm lam g
  have h3 : lam * (2 * g - lam) = 2 * (g * lam) - lam * lam := by
    rw [Int.mul_sub, Int.mul_comm lam (2 * g), Int.mul_assoc]
  rw [h1, h2, h3]
  constructor <;> intro h <;> omega

/-- Theorem 11: Exact two-sided diffusive gap sandwich v^2/(2g) <= lam <= v^2/g. -/
theorem dephasing_diffusive_gap_sandwich (g lam v : Int)
    (hl0 : 0 ≤ lam) (hlg : lam ≤ g) (hdisp : lam * (2 * g - lam) = v * v) :
    v * v ≤ 2 * g * lam ∧ g * lam ≤ v * v := by
  have h1 : 2 * g - lam ≤ 2 * g := by omega
  have h2 : g ≤ 2 * g - lam := by omega
  have hub : lam * (2 * g - lam) ≤ lam * (2 * g) := Int.mul_le_mul_of_nonneg_left h1 hl0
  have hlb : lam * g ≤ lam * (2 * g - lam) := Int.mul_le_mul_of_nonneg_left h2 hl0
  have hc1 : lam * (2 * g) = 2 * g * lam := Int.mul_comm lam (2 * g)
  have hc2 : lam * g = g * lam := Int.mul_comm lam g
  rw [hdisp, hc1] at hub
  rw [hdisp, hc2] at hlb
  exact ⟨hub, hlb⟩

/-- Theorem 12: Cleared partial-fraction identity for the exact dephasing variance Laplace transform. -/
theorem dephasing_laplace_partial_fraction (J g z : Int) :
    4 * J * J * g * g =
    4 * J * J * g * (z + g) - 4 * J * J * z * (z + g) + 4 * J * J * z * z := by
  have h1 : 4 * J * J * g * (z + g) = 4 * J * J * g * z + 4 * J * J * g * g := Int.mul_add _ z g
  have h2 : 4 * J * J * z * (z + g) = 4 * J * J * z * z + 4 * J * J * z * g := Int.mul_add _ z g
  have h3 : 4 * J * J * g * z = 4 * J * J * z * g := by
    rw [Int.mul_assoc (4 * J * J) g z, Int.mul_comm g z, ← Int.mul_assoc]
  rw [h1, h2, h3]; omega

/-! ### Part 4: Theorem 1.4 (Spinodal Cusp, Bistability Certificates, Zero-Hopf Routh-Hurwitz & Tracial Gap) -/

/-- Theorem 13: Exact cleared spinodal cusp triple vanishing P(1/3) = P'(1/3) = P''(1/3) = 0. -/
theorem spinodal_cusp_triple_vanishing (J2 g2 o2 : Int)
    (hg : 27 * g2 = 4 * J2) (ho : 27 * o2 = 8 * J2) :
    (4 * J2 - 12 * J2 + 9 * (g2 + 4 * o2) - 27 * g2 = 0) ∧
    (4 * J2 - 8 * J2 + 3 * (g2 + 4 * o2) = 0) ∧
    (24 * J2 - 24 * J2 = 0) := by
  refine ⟨by omega, by omega, by omega⟩

/-- Theorem 14: Exact factorization of the rational bistable cubic at (J, Omega, gamma) = (6, 5/2, 1). -/
theorem bistable_cubic_exact_factorization (x : Int) :
    144 * (x * x * x) - 144 * (x * x) + 26 * x - 1 =
    (6 * x - 1) * (24 * (x * x) - 20 * x + 1) := by
  rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_sub, Int.mul_one]
  have h1 : 6 * x * (24 * (x * x)) = 144 * (x * x * x) := by
    have ha : x * (24 * (x * x)) = 24 * (x * x * x) := by
      rw [← Int.mul_assoc, Int.mul_comm x 24, Int.mul_assoc 24 x (x * x), Int.mul_assoc x x x]
    rw [Int.mul_assoc 6 x (24 * (x * x)), ha, ← Int.mul_assoc 6 24 (x * x * x)]; rfl
  have h2 : 6 * x * (20 * x) = 120 * (x * x) := by
    have ha : x * (20 * x) = 20 * (x * x) := by
      rw [← Int.mul_assoc, Int.mul_comm x 20, Int.mul_assoc]
    rw [Int.mul_assoc 6 x (20 * x), ha, ← Int.mul_assoc 6 20 (x * x)]; rfl
  rw [h1, h2]
  omega

/-- Kernel-decide checker for exact Q sign-change certificates of the bistable cubic P(x). -/
def evalBistableP (J Om g x : Q) : Q :=
  let J2 := Q.mul J J
  let g2 := Q.mul g g
  let o2 := Q.mul Om Om
  let x2 := Q.mul x x
  let x3 := Q.mul x2 x
  let t1 := Q.mul (Q.mul (Q.ofInt 4) J2) x3
  let t2 := Q.mul (Q.mul (Q.ofInt 4) J2) x2
  let t3 := Q.mul (Q.add g2 (Q.mul (Q.ofInt 4) o2)) x
  Q.sub (Q.add (Q.sub t1 t2) t3) g2

def checkBistableTriple (J Om g t1 t2 : Q) : Bool :=
  let zero := Q.ofInt 0
  let one := Q.ofInt 1
  Q.ltQ (evalBistableP J Om g zero) zero &&
  Q.gtQ (evalBistableP J Om g t1) zero &&
  Q.ltQ (evalBistableP J Om g t2) zero &&
  Q.gtQ (evalBistableP J Om g one) zero

def checkAllBistableCerts : Bool :=
  checkBistableTriple ⟨6, 1⟩ ⟨5, 2⟩ ⟨1, 1⟩ ⟨1, 12⟩ ⟨1, 2⟩ &&
  checkBistableTriple ⟨10, 1⟩ ⟨7, 2⟩ ⟨1, 1⟩ ⟨1, 20⟩ ⟨1, 2⟩ &&
  checkBistableTriple ⟨10, 1⟩ ⟨4, 1⟩ ⟨1, 1⟩ ⟨1, 20⟩ ⟨1, 2⟩

/-- Theorem 15: Exact rational sign-change certificate proving 3 separated roots at 3 bistable points. -/
theorem bistable_rational_sign_change_cert : checkAllBistableCerts = true := by
  decide

/-- Theorem 16: Exact Bloch Jacobian determinant identity det(-J_Bloch) = gamma * P'(m_z). -/
theorem routh_hurwitz_bloch_det_identity (J2 g o2 m : Int) :
    let c1 := 8 * (J2 * m * m) - 4 * (J2 * m) + 4 * o2
    let detNegJ := g * (g * g) + c1 * g - 4 * g * (J2 * m) * (1 - m)
    let dP := 12 * (J2 * m * m) - 8 * (J2 * m) + (g * g + 4 * o2)
    detNegJ = g * dP := by
  dsimp only
  have h1 : (8 * (J2 * m * m) - 4 * (J2 * m) + 4 * o2) * g =
      g * (8 * (J2 * m * m) - 4 * (J2 * m) + 4 * o2) := Int.mul_comm _ g
  have h2 : 4 * g * (J2 * m) * (1 - m) = g * (4 * (J2 * m) - 4 * (J2 * m * m)) := by
    have ha : 4 * g * (J2 * m) = g * (4 * (J2 * m)) := by
      rw [Int.mul_comm 4 g, Int.mul_assoc]
    have hb : 4 * (J2 * m) * (1 - m) = 4 * (J2 * m) - 4 * (J2 * m * m) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 4 (J2 * m) m]
    rw [ha, Int.mul_assoc, hb]
  rw [h1, h2, ← Int.mul_add, ← Int.mul_sub]
  congr 1
  omega

/-- Theorem 17: Exact cleared Routh-Hurwitz zero-Hopf algebraic identity along the fixed-point curve P(m) = 0. -/
theorem routh_hurwitz_zero_hopf_identity (J2 g o2 m : Int)
    (hfp : 4 * (J2 * m * m * m) - 4 * (J2 * m * m) + (g * g + 4 * o2) * m - g * g = 0) :
    let c1 := 8 * (J2 * m * m) - 4 * (J2 * m) + 4 * o2
    let dP := 12 * (J2 * m * m) - 8 * (J2 * m) + (g * g + 4 * o2)
    let H2 := 3 * g * (3 * (g * g) + c1) - g * dP
    m * H2 = g * (6 * (g * g * m) + 2 * (g * g) + 4 * (J2 * m * m * m) + 4 * (J2 * m * m)) := by
  dsimp only
  have hH : 3 * g * (3 * (g * g) + (8 * (J2 * m * m) - 4 * (J2 * m) + 4 * o2)) -
      g * (12 * (J2 * m * m) - 8 * (J2 * m) + (g * g + 4 * o2)) =
      g * (8 * (g * g) + 12 * (J2 * m * m) - 4 * (J2 * m) + 8 * o2) := by
    have h1 : 3 * g * (3 * (g * g) + (8 * (J2 * m * m) - 4 * (J2 * m) + 4 * o2)) =
        g * (3 * (3 * (g * g) + (8 * (J2 * m * m) - 4 * (J2 * m) + 4 * o2))) := by
      rw [Int.mul_comm 3 g, Int.mul_assoc]
    rw [h1, ← Int.mul_sub]
    congr 1; omega
  rw [hH]
  have hswap : m * (g * (8 * (g * g) + 12 * (J2 * m * m) - 4 * (J2 * m) + 8 * o2)) =
      g * ((8 * (g * g) + 12 * (J2 * m * m) - 4 * (J2 * m) + 8 * o2) * m) := by
    rw [← Int.mul_assoc, Int.mul_comm m g, Int.mul_assoc, Int.mul_comm m _]
  rw [hswap]
  congr 1
  have hexp : (8 * (g * g) + 12 * (J2 * m * m) - 4 * (J2 * m) + 8 * o2) * m =
      8 * (g * g * m) + 12 * (J2 * m * m * m) - 4 * (J2 * m * m) + 8 * (o2 * m) := by
    rw [Int.add_mul, Int.sub_mul, Int.add_mul,
        Int.mul_assoc 8 (g * g) m,
        Int.mul_assoc 12 (J2 * m * m) m,
        Int.mul_assoc 4 (J2 * m) m,
        Int.mul_assoc 8 o2 m]
  have hfp2 : (g * g + 4 * o2) * m = g * g * m + 4 * (o2 * m) := by
    rw [Int.add_mul, Int.mul_assoc 4 o2 m]
  rw [hfp2] at hfp
  rw [hexp]; omega

/-- Theorem 18: Strict positivity of cleared Hurwitz determinant H2 > 0 for all rational m_z = p/q in (0, 1). -/
theorem routh_hurwitz_zero_hopf_strict_pos (J g p q : Int)
    (hg : 0 < g) (hp : 0 < p) (hq : 0 < q) (hpq : p < q) :
    0 < g * (6 * (g * g * q * q * p) + 2 * (g * g * q * q * q) +
             4 * (J * J * p * p * p) + 4 * (J * J * p * p * q)) := by
  have _ := hpq
  have hgg : 0 < g * g := Int.mul_pos hg hg
  have hJ2 : 0 ≤ J * J := int_sq_nonneg J
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq3 : 0 < q * q * q := Int.mul_pos hq2 hq
  have hp2 : 0 < p * p := Int.mul_pos hp hp
  have hp3 : 0 < p * p * p := Int.mul_pos hp2 hp
  have hggq2 : 0 < g * g * q * q := by
    rw [Int.mul_assoc (g * g) q q]
    exact Int.mul_pos hgg hq2
  have hggq3 : 0 < g * g * q * q * q := Int.mul_pos hggq2 hq
  have t1 : 0 < 6 * (g * g * q * q * p) := Int.mul_pos (by omega) (Int.mul_pos hggq2 hp)
  have t2 : 0 < 2 * (g * g * q * q * q) := Int.mul_pos (by omega) hggq3
  have hJ2p2 : 0 ≤ J * J * p * p := by
    rw [Int.mul_assoc (J * J) p p]
    exact Int.mul_nonneg hJ2 (Int.le_of_lt hp2)
  have hJ2p3 : 0 ≤ J * J * p * p * p := Int.mul_nonneg hJ2p2 (Int.le_of_lt hp)
  have hJ2p2q : 0 ≤ J * J * p * p * q := Int.mul_nonneg hJ2p2 (Int.le_of_lt hq)
  have t3 : 0 ≤ 4 * (J * J * p * p * p) := Int.mul_nonneg (by omega) hJ2p3
  have t4 : 0 ≤ 4 * (J * J * p * p * q) := Int.mul_nonneg (by omega) hJ2p2q
  exact Int.mul_pos hg (by omega)

/-- Theorem 19: Arbitrary-N Pauli-weight Hilbert-Schmidt gap dominance sum_{k=1}^N k w_k >= sum_{k=1}^N w_k. -/
theorem tracial_pauli_weight_decay (w : Nat → Int) :
    ∀ n, (∀ k, k < n → 0 ≤ w k) →
      sumFin w n ≤ sumFin (fun k => ((k + 1 : Nat) : Int) * w k) n
  | 0, _ => Int.le_refl 0
  | n + 1, hw => by
    simp only [sumFin]
    have h1 := tracial_pauli_weight_decay w n (fun k hk => hw k (Nat.lt_succ_of_lt hk))
    have hwn : 0 ≤ w n := hw n (Nat.lt_succ_self n)
    have h2 : 1 * w n ≤ ((n + 1 : Nat) : Int) * w n :=
      Int.mul_le_mul_of_nonneg_right (by omega) hwn
    rw [Int.one_mul] at h2
    omega

/-- Theorem 20: Cleared Frobenius light-cone collapse optimal-time balancing identity. -/
theorem frob_collapse_optimal_time_identity (v g mr t : Int)
    (ht : (v + g) * t = mr) :
    (v + g) * (mr - v * t) = g * mr := by
  rw [Int.mul_sub]
  have h1 : (v + g) * (v * t) = v * ((v + g) * t) := by
    rw [← Int.mul_assoc, Int.mul_comm (v + g) v, Int.mul_assoc]
  rw [h1, ht, Int.add_mul]
  omega

end DissipativeLR
