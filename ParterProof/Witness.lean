module

public import ParterProof.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An explicit certificate for G_{m,2}. We check a scaled inverse, with no division in the product. -/

@[expose] public noncomputable section
namespace Parter

open Matrix

variable {m : ℕ}

def witness (m : ℕ) : Matrix (Vertex m) (Vertex m) ℝ :=
  let d : ℝ := m - 2
  Matrix.of fun i j => match i, j with
    | .inl (.inl a), .inl (.inl b) => if a = b then 1 else 0
    | .inl (.inr a), .inl (.inr b) => if a = b then m * d else 0
    | .inr (.inl a), .inr (.inl b) => if a = b then m else 0
    | .inr (.inr a), .inr (.inr b) => if a = b then d else 0
    | .inl (.inl _), .inr (.inl _) | .inr (.inl _), .inl (.inl _) => 1
    | .inl (.inr _), .inr (.inr _) | .inr (.inr _), .inl (.inr _) => d
    | .inr (.inl a), .inr (.inr b) | .inr (.inr b), .inr (.inl a) =>
        if a = b then d else 0
    | _, _ => 0

def scale (m : ℕ) : ℝ := 2 * (m : ℝ) * (m - 2)

def certificate (m : ℕ) : Matrix (Vertex m) (Vertex m) ℝ :=
  let d : ℝ := m - 2
  Matrix.of fun i j => match i, j with
    | .inl (.inl a), .inl (.inl b) => (if a = b then scale m else 0) - scale m
    | .inl (.inr a), .inl (.inr b) => (if a = b then 2 else 0) - 2
    | .inr (.inl a), .inr (.inl b) => if a = b then 0 else -(m * d)
    | .inr (.inr a), .inr (.inr b) => if a = b then 0 else -((m : ℝ) ^ 2)
    | .inl (.inl _), .inl (.inr _) | .inl (.inr _), .inl (.inl _) => -2 * d
    | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => m * d
    | .inl (.inr _), .inr (.inl _) | .inr (.inl _), .inl (.inr _) => d
    | .inl (.inr _), .inr (.inr _) | .inr (.inr _), .inl (.inr _) => m
    | .inr (.inl a), .inr (.inr b) | .inr (.inr b), .inr (.inl a) =>
        if a = b then -(m * d) else 0

theorem witness_symmetric (m : ℕ) : (witness m).IsSymm := by
  apply Matrix.IsSymm.ext
  rintro ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [witness, eq_comm]

theorem witness_graph (hm : 3 ≤ m) : HasGraph (witness m) (base m) := by
  have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (m : ℝ) - 2 ≠ 0 := by linarith
  rintro ((i | i) | (i | i)) ((j | j) | (j | j)) hij <;>
    simp_all [witness, base, SimpleGraph.fromRel_adj, links, eq_comm]

theorem certificate_diagonal (i : Vertex m) : certificate m i i = 0 := by
  rcases i with (i | i) | (i | i) <;> simp [certificate]

set_option maxHeartbeats 1500000 in
theorem check_certificate (m : ℕ) :
    witness m * certificate m = scale m • (1 : Matrix (Vertex m) (Vertex m) ℝ) := by
  ext i j
  rcases i with (i | i) | (a | a) <;> rcases j with (j | j) | (b | b)
  all_goals try cases a
  all_goals try cases b
  all_goals
    simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Fintype.sum_sum_type, witness, certificate, scale,
      ite_mul, mul_ite, mul_sub, Finset.sum_sub_distrib]
  all_goals try split_ifs
  all_goals ring

theorem base_has_property (hm : 3 ≤ m) : PropertyP (base m) := by
  have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : scale m ≠ 0 := by
    unfold scale
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by linarith)) (by linarith)
  have hi : witness m * ((scale m)⁻¹ • certificate m) = 1 := by
    rw [Matrix.mul_smul, check_certificate, inv_smul_smul₀ hs]
  refine (propertyP_iff_inverse _).mpr ⟨witness m, witness_symmetric m, witness_graph hm,
    Matrix.det_ne_zero_of_right_inverse hi, ?_⟩
  intro i
  rw [Matrix.inv_eq_right_inv hi, Matrix.smul_apply, certificate_diagonal, smul_zero]

end Parter
