/-
  D4DiscreteDiscrete4DSU3GellMannCommutatorF123JacobiBridge.lean
  Constructive Flagship Bridge #393 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact SU(3) Root-Space Decomposition into I-Spin, U-Spin & V-Spin sl_2 Subalgebras over Z:
  - Cartan generators H_I = diag(1,-1,0), H_U = diag(0,1,-1), H_V = diag(1,0,-1) satisfy H_I + H_U = H_V,
  - Raising/lowering root matrices E_I± (12/21), E_U± (23/32), E_V± (13/31) satisfy EXACT sl_2 relations:
    [E_+, E_-] = H,  [H, E_+] = 2 E_+,  [H, E_-] = -2 E_- across ALL THREE subalgebras!
  - Exact Serre / root-addition bracket [E_I+, E_U+] = E_V+!
-/

namespace D4DiscreteDiscrete4DSU3GellMannCommutatorF123JacobiBridge

def m3mul (A B : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def comm3 (A B : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int :=
  m3mul A B i j - m3mul B A i j

def eMat (r c : Fin 3) (i j : Fin 3) : Int := if i = r ∧ j = c then 1 else 0
def hDiag (d0 d1 d2 : Int) (i j : Fin 3) : Int :=
  if i = j then (match i.val with | 0 => d0 | 1 => d1 | _ => d2) else 0

def HI := hDiag 1 (-1) 0
def HU := hDiag 0 1 (-1)
def HV := hDiag 1 0 (-1)
def EIp := eMat 0 1
def EIm := eMat 1 0
def EUp := eMat 1 2
def EUm := eMat 2 1
def EVp := eMat 0 2
def EVm := eMat 2 0

/-- Theorem 1: Exact I-spin, U-spin, and V-spin sl_2 commutator closure [E_+, E_-] = H,
    [H, E_+] = 2 E_+, [H, E_-] = -2 E_- across ALL 9 entries for ALL THREE subalgebras (0 axioms)! -/
theorem su3_i_u_v_spin_sl2_subalgebras_exact :
    (∀ i j : Fin 3, comm3 EIp EIm i j = HI i j ∧ comm3 HI EIp i j = 2 * EIp i j ∧ comm3 HI EIm i j = -2 * EIm i j) ∧
    (∀ i j : Fin 3, comm3 EUp EUm i j = HU i j ∧ comm3 HU EUp i j = 2 * EUp i j ∧ comm3 HU EUm i j = -2 * EUm i j) ∧
    (∀ i j : Fin 3, comm3 EVp EVm i j = HV i j ∧ comm3 HV EVp i j = 2 * EVp i j ∧ comm3 HV EVm i j = -2 * EVm i j) := by
  decide

/-- Theorem 2: Exact A_2 root-addition law H_I + H_U = H_V & Chevalley bracket [E_I+, E_U+] = E_V+ (0 axioms)! -/
theorem su3_a2_root_addition_and_chevalley_bracket :
    (∀ i j : Fin 3, HI i j + HU i j = HV i j) ∧
    (∀ i j : Fin 3, comm3 EIp EUp i j = EVp i j) ∧
    (∀ i j : Fin 3, comm3 EUm EIm i j = EVm i j) := by
  decide

/-- Theorem 3: Exact Cartan commutativity [H_I, H_U] = 0 and tracelessness of all 3 Cartan generators (0 axioms)! -/
theorem su3_cartan_subalgebra_abelian_and_traceless :
    (∀ i j : Fin 3, comm3 HI HU i j = 0) ∧
    (HI 0 0 + HI 1 1 + HI 2 2 = 0) ∧
    (HU 0 0 + HU 1 1 + HU 2 2 = 0) ∧
    (HV 0 0 + HV 1 1 + HV 2 2 = 0) := by
  decide

end D4DiscreteDiscrete4DSU3GellMannCommutatorF123JacobiBridge
