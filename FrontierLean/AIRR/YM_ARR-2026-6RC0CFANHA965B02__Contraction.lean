import Init
/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6RC0CFANHA965B02/
  Paper: Bell extraction and the four-cut geometry of the seven-party holographic entropy cone
  Source: papers/2026/12/6R/ARR-2026-6RC0CFANHA965B02/src/lean/Contraction.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

namespace FourCuts

abbrev Edge (V : Type) := V × V × Nat
abbrev Graph (V : Type) := List (Edge V)
variable {V : Type}

def sep (a b : Bool) : Nat := if a = b then 0 else 1

def cost (g : Graph V) (f : V → Bool) : Nat :=
  match g with
  | [] => 0
  | (x,y,w) :: t => w * sep (f x) (f y) + cost t f

def fits (p : Nat → V) (z : Nat) (f : V → Bool) : Prop :=
  ∀ i : Nat, i < 8 → f (p i) = z.testBit i

def realizes (g : Graph V) (p : Nat → V) (s : Nat → Nat) : Prop :=
  ∀ z : Nat, z < 256 →
    (∃ f, fits p z f ∧ cost g f = s z) ∧ (∀ f, fits p z f → s z ≤ cost g f)

def pack (a b c d : Bool) : Nat :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

theorem pack_spec (a b c d : Bool) :
    let x := pack a b c d
    x < 16 ∧ x.testBit 0 = a ∧ x.testBit 1 = b ∧ x.testBit 2 = c ∧ x.testBit 3 = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def table : List Nat :=
  [0x0000, 0x0133, 0x008e, 0x007f, 0x008e, 0x0383, 0xf08e, 0x008f,
   0x0474, 0x0f71, 0x00fd, 0x0fff, 0x0cfe, 0x0fb2, 0x009e, 0x0f8e]

def image (x : Nat) : Nat := table[x]?.getD 0

def left (s : Nat → Nat) : Nat := 5*s 202 + 4*s 172 + 4*s 92 + 5*s 58

def right : List Nat := [4,4,4,4,26,26,74,74,124,178,178,178,188,188,220,226]

def total (s : Nat → Nat) : List Nat → Nat
  | [] => 0
  | z :: zs => s z + total s zs

def hin (x y : Nat) : Nat :=
  5*sep (x.testBit 0) (y.testBit 0) + 4*sep (x.testBit 1) (y.testBit 1) +
  4*sep (x.testBit 2) (y.testBit 2) + 5*sep (x.testBit 3) (y.testBit 3)

def hout (x y : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => sep (x.testBit i) (y.testBit i) + hout x y i

def compatible (i n : Nat) : List Nat → Bool
  | [] => true
  | z :: zs => decide (z < 256) && (n.testBit zs.length == z.testBit i) && compatible i n zs

def code (i : Nat) : Nat :=
  pack ((202 : Nat).testBit i) ((172 : Nat).testBit i) ((92 : Nat).testBit i) ((58 : Nat).testBit i)

theorem boundaries : (List.range 8).all (fun i => compatible i (image (code i)) right) = true := by
  decide +kernel

theorem distances : (List.range 16).all (fun x => (List.range 16).all (fun y =>
    decide (hout (image x) (image y) 16 ≤ hin x y))) = true := by
  decide +kernel

theorem contract {x y : Nat} (hx : x < 16) (hy : y < 16) :
    hout (image x) (image y) 16 ≤ hin x y :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp distances x
    (List.mem_range.mpr hx)) y (List.mem_range.mpr hy))

end FourCuts
