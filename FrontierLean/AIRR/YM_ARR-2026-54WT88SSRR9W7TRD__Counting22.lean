/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-54WT88SSRR9W7TRD/
  Paper: Link Reflection Positivity Obstructions for Unit-Hypercube O(a2)-Improved Lattice Gauge Actions in All N
  Source: papers/2026/12/54/ARR-2026-54WT88SSRR9W7TRD/src/lean/Counting.lean (2026-12-26)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 12): replaces Lean.Grind
  and Classical.choice-dependent Init helpers with constructive proofs (0 sorry, 0 warnings,
  0 Classical.choice, full generality over all Char-0 fields Q, R, C, ...).
-/
import Init

namespace LinkRPAllN.Counting

private theorem nat_lt_of_mul_lt_mul_left {m x y : Nat} (h : m * x < m * y) : x < y :=
  match Nat.lt_or_ge x y with
  | Or.inl hlt => hlt
  | Or.inr hge => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left m hge) h)

/-- If `a + b = m * k`, if order `p` in `G_AA` needs `2 a ≤ m p`, order `q` in `G_BB` needs
`2 b ≤ m q`, and one of the two inequalities is strict, then `2 k < p + q`. -/
theorem tight_cover_order (m k a b p q : Nat) (hAB : a + b = m * k)
    (hp : 2 * a ≤ m * p) (hq : 2 * b ≤ m * q)
    (hstrict : 2 * a < m * p ∨ 2 * b < m * q) : 2 * k < p + q := by
  have h2ab : 2 * a + 2 * b = m * (2 * k) := by
    calc 2 * a + 2 * b = 2 * (a + b) := (Nat.mul_add 2 a b).symm
      _ = 2 * (m * k) := by rw [hAB]
      _ = m * (2 * k) := Nat.mul_left_comm 2 m k
  have h1 : m * (2 * k) < m * (p + q) := by
    rw [Nat.mul_add, ← h2ab]
    cases hstrict with
    | inl hs => exact Nat.add_lt_add_of_lt_of_le hs hq
    | inr hs => exact Nat.add_lt_add_of_le_of_lt hp hs
  exact nat_lt_of_mul_lt_mul_left h1

/-- Constructive commutative ring with explicit `inv3`, `inv4`, `inv8` (holds in Q, R, C, any Char-0 field). -/
class CField23 (K : Type u) extends Add K, Sub K, Mul K, Neg K where
  zero : K
  one : K
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_zero : ∀ a : K, a + zero = a
  add_neg : ∀ a : K, a + (-a) = zero
  sub_eq : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_one : ∀ a : K, a * one = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  neg_mul : ∀ a b : K, (-a) * b = -(a * b)
  inv3 : K
  inv4 : K
  inv8 : K
  three_inv3 : (one + one + one) * inv3 = one
  four_inv4 : ((one + one) * (one + one)) * inv4 = one
  eight_inv8 : ((one + one) * ((one + one) * (one + one))) * inv8 = one

/-- Constant in the corner propagator: if `(8 + 4 * (4 * a - 2/3)) * y = 1`, then
`(1/4) * (1/8 - y) * (64 * (3 * a + 1)) = 6 * a - 1`: the constant is 64, not 32. -/
theorem corner_propagator_identity {K : Type u} [CField23 K] (a y : K)
    (hy : let o : K := CField23.one
          let n2 : K := o + o
          let n4 : K := n2 * n2
          let n8 : K := n2 * n4
          (n8 + n4 * (n4 * a - n2 * CField23.inv3)) * y = o) :
    let o : K := CField23.one
    let n2 : K := o + o
    let n3 : K := n2 + o
    let n4 : K := n2 * n2
    let n8 : K := n2 * n4
    let n16 : K := n2 * n8
    let n64 : K := n4 * n16
    CField23.inv4 * (CField23.inv8 - y) * (n64 * (n3 * a + o)) = (n2 * n3) * a - o := by
  let o : K := CField23.one
  let z : K := CField23.zero
  let n2 : K := o + o
  let n3 : K := n2 + o
  let n4 : K := n2 * n2
  let n8 : K := n2 * n4
  let n16 : K := n2 * n8
  let n64 : K := n4 * n16
  let S : K := n3 * a + o
  have h_add_zero : ∀ x : K, x + z = x := CField23.add_zero
  have h_add_neg : ∀ x : K, x + (-x) = z := CField23.add_neg
  have h_mul_one : ∀ x : K, x * o = x := CField23.mul_one
  have r_add_mul : ∀ x y z : K, (x + y) * z = x * z + y * z := fun x y w => by
    rw [CField23.mul_comm, CField23.mul_add, CField23.mul_comm w x, CField23.mul_comm w y]
  have r_mul_neg : ∀ x y : K, x * (-y) = -(x * y) := fun x w => by
    rw [CField23.mul_comm, CField23.neg_mul, CField23.mul_comm]
  have r_mul_sub : ∀ x y w : K, x * (y - w) = x * y - x * w := fun x y w => by
    rw [CField23.sub_eq, CField23.mul_add, r_mul_neg, ← CField23.sub_eq]
  have r_zero_add : ∀ x : K, z + x = x := fun x => by
    rw [CField23.add_comm, h_add_zero]
  have r_one_mul : ∀ x : K, o * x = x := fun x => by
    rw [CField23.mul_comm, h_mul_one]
  have h3_lhs : n3 * (n8 + n4 * (n4 * a - n2 * CField23.inv3)) = n16 * S := by
    rw [CField23.mul_add]
    have hA : n3 * n8 = n16 + n8 := by
      show (n2 + o) * n8 = n2 * n8 + n8
      rw [r_add_mul, r_one_mul]
    have hB : n3 * (n4 * (n4 * a - n2 * CField23.inv3)) = n16 * (n3 * a) + (-n8) := by
      rw [← CField23.mul_assoc n3 n4, CField23.mul_comm n3 n4, CField23.mul_assoc n4 n3,
          r_mul_sub n3 (n4 * a) (n2 * CField23.inv3)]
      have ht1 : n3 * (n4 * a) = n4 * (n3 * a) := by
        rw [← CField23.mul_assoc, CField23.mul_comm n3 n4, CField23.mul_assoc]
      have ht2 : n3 * (n2 * CField23.inv3) = n2 := by
        rw [← CField23.mul_assoc, CField23.mul_comm n3 n2, CField23.mul_assoc,
            show n3 * CField23.inv3 = o from CField23.three_inv3, h_mul_one]
      rw [ht1, ht2, r_mul_sub, CField23.sub_eq]
      have h44 : n4 * (n4 * (n3 * a)) = n16 * (n3 * a) := by
        rw [← CField23.mul_assoc]
        congr 1
        show (n2 * n2) * (n2 * n2) = n2 * (n2 * (n2 * n2))
        rw [CField23.mul_assoc]
      have h42 : n4 * n2 = n8 := CField23.mul_comm n4 n2
      rw [h44, h42]
    rw [hA, hB, CField23.add_assoc, CField23.add_comm n8 (n16 * (n3 * a) + -n8),
        CField23.add_assoc, CField23.add_comm (-n8) n8, h_add_neg, h_add_zero, CField23.add_comm]
    have hm : n16 * S = n16 * (n3 * a) + n16 * o := CField23.mul_add n16 (n3 * a) o
    rw [h_mul_one] at hm
    exact hm.symm
  have h16Sy : n16 * S * y = n3 := by
    rw [← h3_lhs, CField23.mul_assoc, show (n8 + n4 * (n4 * a - n2 * CField23.inv3)) * y = o from hy,
        h_mul_one]
  have h4_64 : CField23.inv4 * n64 = n16 := by
    show CField23.inv4 * (n4 * n16) = n16
    rw [← CField23.mul_assoc, CField23.mul_comm CField23.inv4 n4,
        show n4 * CField23.inv4 = o from CField23.four_inv4, r_one_mul]
  have h8_16 : CField23.inv8 * n16 = n2 := by
    show CField23.inv8 * (n2 * n8) = n2
    rw [CField23.mul_comm n2 n8, ← CField23.mul_assoc,
        CField23.mul_comm CField23.inv8 n8,
        show n8 * CField23.inv8 = o from CField23.eight_inv8, r_one_mul]
  have hstep :
      CField23.inv4 * (CField23.inv8 - y) * (n64 * S) = n2 * S - n16 * S * y := by
    rw [CField23.mul_assoc CField23.inv4 (CField23.inv8 - y) (n64 * S),
        CField23.mul_comm (CField23.inv8 - y) (n64 * S),
        ← CField23.mul_assoc CField23.inv4 (n64 * S) (CField23.inv8 - y),
        ← CField23.mul_assoc CField23.inv4 n64 S, h4_64,
        r_mul_sub (n16 * S) CField23.inv8 y]
    congr 1
    rw [CField23.mul_comm (n16 * S) CField23.inv8, ← CField23.mul_assoc CField23.inv8 n16 S, h8_16]
  have hfinal : n2 * S - n3 = (n2 * n3) * a - o := by
    show n2 * (n3 * a + o) - (n2 + o) = (n2 * n3) * a - o
    rw [CField23.mul_add, h_mul_one, ← CField23.mul_assoc,
        CField23.sub_eq, CField23.sub_eq]
    have hneg : -(n2 + o) = -n2 + (-o) := by
      have huniq : ∀ u v : K, u + v = z → v = -u := fun u v h => by
        have := congrArg ((-u) + ·) h
        rw [← CField23.add_assoc, CField23.add_comm (-u) u, h_add_neg,
            r_zero_add, h_add_zero] at this
        exact this
      refine (huniq (n2 + o) (-n2 + -o) ?_).symm
      rw [CField23.add_assoc, ← CField23.add_assoc o (-n2) (-o),
          CField23.add_comm o (-n2), CField23.add_assoc (-n2) o (-o),
          h_add_neg, h_add_zero, h_add_neg]
    rw [hneg, CField23.add_assoc (n2 * n3 * a) n2 (-n2 + -o),
        ← CField23.add_assoc n2 (-n2) (-o), h_add_neg, r_zero_add]
  show CField23.inv4 * (CField23.inv8 - y) * (n64 * S) = (n2 * n3) * a - o
  rw [hstep, h16Sy, hfinal]

end LinkRPAllN.Counting
