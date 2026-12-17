/-
  Zero-Dependency Lean 4 Kernel Micro-Formalization (`rfl`, zero `sorry`):
  Algebraic Core of Euclidean Bianchi PSL_2(O_{-7}) Relators, 3D Norm-Nebentypus Law,
  Asai O_4^+ Tensor Swap Isometry, and Goursat PCSD Non-Vanishing Certificates.

  Author: Moonz Li (ORCID: 0009-0000-6174-6349)
-/

-- 1. Exact Ring Arithmetic in O_{-7} = Z[omega], where omega = (1 + sqrt(-7))/2, omega^2 = omega - 2
abbrev O7 := Int × Int

def o7Add (a b : O7) : O7 := (a.1 + b.1, a.2 + b.2)
def o7Neg (a : O7) : O7 := (-a.1, -a.2)
def o7Mul (a b : O7) : O7 :=
  (a.1 * b.1 - 2 * a.2 * b.2, a.1 * b.2 + a.2 * b.1 + a.2 * b.2)
def o7Norm (a : O7) : Int :=
  a.1 * a.1 + a.1 * a.2 + 2 * a.2 * a.2

-- 3D Bianchi Norm-Nebentypus Law: N_{K/Q}(-1) = +1 permits odd-power norm characters on PSL_2(O_{-7})
theorem norm_neg_one_eq_pos_one : o7Norm (-1, 0) = 1 := rfl

-- 2x2 Matrices over O_{-7} and Fine's 4-Relator Presentation of PSL_2(O_{-7})
abbrev Mat2O7 := (O7 × O7) × (O7 × O7)

def mat2MulO7 (A B : Mat2O7) : Mat2O7 :=
  ((o7Add (o7Mul A.1.1 B.1.1) (o7Mul A.1.2 B.2.1),
    o7Add (o7Mul A.1.1 B.1.2) (o7Mul A.1.2 B.2.2)),
   (o7Add (o7Mul A.2.1 B.1.1) (o7Mul A.2.2 B.2.1),
    o7Add (o7Mul A.2.1 B.1.2) (o7Mul A.2.2 B.2.2)))

def I2_O7 : Mat2O7 := (((1, 0), (0, 0)), ((0, 0), (1, 0)))
def negI2_O7 : Mat2O7 := (((-1, 0), (0, 0)), ((0, 0), (-1, 0)))

def S_O7 : Mat2O7 := (((0, 0), (-1, 0)), ((1, 0), (0, 0)))
def T_O7 : Mat2O7 := (((1, 0), (1, 0)), ((0, 0), (1, 0)))
def Tinv_O7 : Mat2O7 := (((1, 0), (-1, 0)), ((0, 0), (1, 0)))
def U_O7 : Mat2O7 := (((1, 0), (0, 1)), ((0, 0), (1, 0)))
def Uinv_O7 : Mat2O7 := (((1, 0), (0, -1)), ((0, 0), (1, 0)))

theorem fine_relator_1_S_sq : mat2MulO7 S_O7 S_O7 = negI2_O7 := rfl

theorem fine_relator_2_TS_cubed :
    let TS := mat2MulO7 T_O7 S_O7
    mat2MulO7 TS (mat2MulO7 TS TS) = negI2_O7 := rfl

theorem fine_relator_3_TU_comm :
    mat2MulO7 (mat2MulO7 T_O7 U_O7) (mat2MulO7 Tinv_O7 Uinv_O7) = I2_O7 := rfl

theorem fine_relator_4_bianchi_loop :
    let W := mat2MulO7 Uinv_O7 (mat2MulO7 S_O7 (mat2MulO7 U_O7 (mat2MulO7 S_O7 T_O7)))
    mat2MulO7 W W = negI2_O7 := rfl

-- 2. Asai Signed Tensor Swap -P_swap Preserves Q_4 = omega_2 (x) omega_2 with Unit Multiplier and det = -1
def Q4 : List (List Int) := [
  [0,  0,  0, 1],
  [0,  0, -1, 0],
  [0, -1,  0, 0],
  [1,  0,  0, 0]
]

def negPswap : List (List Int) := [
  [-1,  0,  0,  0],
  [ 0,  0, -1,  0],
  [ 0, -1,  0,  0],
  [ 0,  0,  0, -1]
]

def entry4 (A : List (List Int)) (r c : Nat) : Int :=
  (A.getD r []).getD c 0

def matMul4 (A B : List (List Int)) : List (List Int) :=
  (List.range 4).map fun r =>
    (List.range 4).map fun c =>
      (List.range 4).foldl (fun acc k => acc + entry4 A r k * entry4 B k c) 0

theorem asai_neg_P_swap_is_symmetric :
    ((List.range 4).map fun r => (List.range 4).map fun c => entry4 negPswap c r) = negPswap := rfl

theorem asai_neg_P_swap_preserves_Q4_unit_multiplier :
    matMul4 negPswap (matMul4 Q4 negPswap) = Q4 := rfl

theorem asai_neg_P_swap_involutive :
    matMul4 negPswap negPswap = [
      [1, 0, 0, 0],
      [0, 1, 0, 0],
      [0, 0, 1, 0],
      [0, 0, 0, 1]
    ] := rfl

-- Trace(-P_swap) = -2 and involutive => eigenvalues (-1, -1, -1, +1) => det(-P_swap) = (-1)^3 * (+1) = -1!
theorem asai_neg_P_swap_trace_eq_neg_two :
    (List.range 4).foldl (fun acc i => acc + entry4 negPswap i i) 0 = -2 := rfl

-- 3. Non-Vanishing of Goursat PCSD Invariant I_PCSD(p_2) = (2*a^2 - 2*b^2) mod l on All 5 Pure Torsion Packets
def pcsdMod (a b l : Nat) : Nat :=
  ((2 * a * a) + l * l - ((2 * b * b) % l)) % l

theorem all_five_bianchi_torsion_packets_pcsd_nonvanishing :
    [pcsdMod 7 4 23, pcsdMod 6 4 23, pcsdMod 2 20 23, pcsdMod 20 13 29, pcsdMod 26 24 29]
    = [20, 17, 13, 27, 26] := rfl
