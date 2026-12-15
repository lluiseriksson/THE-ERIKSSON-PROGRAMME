/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-3AJVNN15NJ9EKRH7/
  Paper: Boas's Bernstein problem for polynomials without zeros in a disc of radius k < 1: Govil's bound fails for every degree and every radius, and the exact small radius asymptotics
  Source: papers/2026/12/3A/ARR-2026-3AJVNN15NJ9EKRH7/lean/Boas.lean (2026-12-13)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Boas's problem for polynomials without zeros in |z| < k, k < 1: Lean 4 (Init only) formal core.

  (1) `cross`, `key_margin`: for naturals p < q and m, j >= 1,
        p^m q^j + q^m p^j < q^m q^j + p^m p^j,
      i.e. k^m + k^j < 1 + k^(m+j) for k = p/q in [0,1).  With m = 1, j = n - 1 this is the
      inequality k + k^(n-1) < 1 + k^n that makes the deformation of Theorem A admissible.
  (2) `sq_expand`, `frr_value`: the exact value n t - G = 2n/(n+2) of the Fejer-Riesz extremal
      (alpha = n/(n+2), t = 1 + alpha^2, G = 2 n alpha - 2 alpha^2), cleared of denominators,
      proved for every n.
  (3) `rouche_margin`: 4 alpha + alpha^2 < 5 for alpha = n/(n+2) (cleared of denominators),
      the Rouche margin used for the explicit near-extremal polynomials of Theorem B.
  (4) `family_witness_n2`: exact arithmetic of the n = 2 witness (z + 1/2)(z - 5/8) at k = 1/2:
      ratio^2 = 92480/35721 > (8/5)^2 = (2/(1+k^2))^2, and the vertex condition.
  (5) `frr_check`: a kernel-checked table of (2) for 2 <= n <= 60.

  No proof holes and no compiled evaluation; axioms are printed at the end of the file.
-/

namespace Boas

/-- Cross-multiplication lemma: `B < A`, `D < C` give `B*C + A*D < A*C + B*D`. -/
theorem cross (A B C D : Nat) (h1 : B < A) (h2 : D < C) : B * C + A * D < A * C + B * D := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_lt h1
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_lt h2
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  have e1 : x * D = D * x := Nat.mul_comm x D
  have e2 : B * D = D * B := Nat.mul_comm B D
  have e3 : y * B = B * y := Nat.mul_comm y B
  have e4 : x * y = y * x := Nat.mul_comm x y
  omega

/-- `k^m + k^j < 1 + k^(m+j)` for `k = p/q in [0,1)`, cleared of denominators. -/
theorem key_margin (p q m j : Nat) (h : p < q) (hm : m ≠ 0) (hj : j ≠ 0) :
    p ^ m * q ^ j + q ^ m * p ^ j < q ^ m * q ^ j + p ^ m * p ^ j :=
  cross (q ^ m) (p ^ m) (q ^ j) (p ^ j) (Nat.pow_lt_pow_left h hm) (Nat.pow_lt_pow_left h hj)

/-- Theorem A margin: `k + k^(n-1) < 1 + k^n` (here `n = j + 1`, `j >= 1`). -/
theorem theoremA_margin (p q j : Nat) (h : p < q) (hj : j ≠ 0) :
    p * q ^ j + q * p ^ j < q * q ^ j + p * p ^ j := by
  have := key_margin p q 1 j h (by decide) hj
  simpa only [Nat.pow_one] using this

theorem sq_expand (n : Nat) : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

/-- `n (1 + alpha^2) - (2 n alpha - 2 alpha^2) = 2n/(n+2)` with `alpha = n/(n+2)`, multiplied by
`(n+2)^2`:  `n((n+2)^2 + n^2) + 2 n^2 = 2 n^2 (n+2) + 2 n (n+2)`. -/
theorem frr_value (n : Nat) :
    n * ((n + 2) * (n + 2) + n * n) + 2 * (n * n) = 2 * (n * n) * (n + 2) + 2 * n * (n + 2) := by
  rw [sq_expand]
  have a1 : n * (n * n + 4 * n + 4 + n * n) = n * (n * n) + 4 * (n * n) + 4 * n + n * (n * n) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm n 4 n, Nat.mul_comm n 4]
  have a2 : 2 * (n * n) * (n + 2) = 2 * (n * (n * n)) + 4 * (n * n) := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm (n * n) n]
    omega
  have a3 : 2 * n * (n + 2) = 2 * (n * n) + 4 * n := by
    rw [Nat.mul_add, Nat.mul_assoc]
    omega
  rw [a1, a2, a3]
  omega

/-- Rouche margin `4 alpha + alpha^2 < 5`, `alpha = n/(n+2)`: `4 n (n+2) + n^2 < 5 (n+2)^2`. -/
theorem rouche_margin (n : Nat) : 4 * n * (n + 2) + n * n < 5 * ((n + 2) * (n + 2)) := by
  rw [sq_expand]
  have a : 4 * n * (n + 2) = 4 * (n * n) + 8 * n := by
    rw [Nat.mul_add, Nat.mul_assoc]
    omega
  rw [a]
  omega

/-- `alpha = n/(n+2) < 1`. -/
theorem alpha_lt_one (n : Nat) : n < n + 2 := by omega

/-- n = 2 witness at k = 1/2, a = 5/8.  With 2+a-k = 17/8, 4ak = 5/4, a+k = 9/8, 1+ak = 21/16:
ratio^2 = (2+a-k)^2 4ak / ((a+k)^2 (1+ak)^2) = (1445/256) / (35721/16384), and the claim
ratio^2 > (2/(1+k^2))^2 = 4 / (25/16) reads 1445 * 25 * 16384 > 4 * 35721 * 256 * 16. -/
theorem family_witness_n2 :
    (17 * 17 * 5 : Nat) = 1445 ∧ (9 * 9 * 21 * 21 : Nat) = 35721 ∧
    (1445 * 25 * 16384 : Nat) > 4 * 35721 * 256 * 16 := by decide

/-- Vertex condition (a-k)(1-ak) < 4ak at a = 5/8, k = 1/2:  (1/8)(11/16) < 5/4. -/
theorem family_vertex_n2 : (1 * 11 * 4 : Nat) < 5 * (8 * 16) := by decide

/-- Kernel-checked table of `frr_value` for `2 <= n <= 60`. -/
theorem frr_check : (List.range 59).all (fun i =>
    let n := i + 2
    n * ((n + 2) * (n + 2) + n * n) + 2 * n * n == 2 * n * n * (n + 2) + 2 * n * (n + 2)) = true := by
  decide

end Boas

#print axioms Boas.cross
#print axioms Boas.key_margin
#print axioms Boas.theoremA_margin
#print axioms Boas.sq_expand
#print axioms Boas.frr_value
#print axioms Boas.rouche_margin
#print axioms Boas.alpha_lt_one
#print axioms Boas.family_witness_n2
#print axioms Boas.family_vertex_n2
#print axioms Boas.frr_check
