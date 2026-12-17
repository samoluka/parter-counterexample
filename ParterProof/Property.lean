module

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.Real.Basic

/-!
# Property (P) and the PR-conjecture

Raickwade, *Graph operations preserving property (P)*, arXiv:2612.24884v1,
Definition 1.1, Definition 1.4, and Conjecture 2.
-/

@[expose] public noncomputable section
namespace Parter

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The principal matrix left after deleting the row and column of vertex i. -/
def delete (A : Matrix V V ℝ) (i : V) : Matrix {j // j ≠ i} {j // j ≠ i} ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Only the off-diagonal support is prescribed. -/
def HasGraph (A : Matrix V V ℝ) (G : SimpleGraph V) : Prop :=
  ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)

/-- Definition 1.1, using determinants, not an assumption about inverse entries. -/
def PropertyP (G : SimpleGraph V) : Prop :=
  ∃ A : Matrix V V ℝ, A.IsSymm ∧ HasGraph A G ∧ A.det ≠ 0 ∧
    ∀ i, (delete A i).det = 0

/-- Conjecture 2 concerns every missing edge, not the existence of one (Conjecture 3). -/
def PRConjecture : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
    G ≠ ⊤ → PropertyP G → ∀ a b : W, a ≠ b → ¬ G.Adj a b →
      PropertyP (G ⊔ SimpleGraph.edge a b)

private def first (i : V) : Unit ⊕ {j // j ≠ i} ≃ V where
  toFun := Sum.elim (fun _ => i) Subtype.val
  invFun j := if h : j = i then .inl () else .inr ⟨j, h⟩
  left_inv := by
    rintro (a | ⟨j, hj⟩)
    · cases a; simp
    · simp [hj]
  right_inv := by
    intro j
    by_cases h : j = i <;> simp [h]

/-- Reindexing the cofactor's updated row first gives a block triangular matrix. -/
theorem adjugate_diagonal_delete (A : Matrix V V ℝ) (i : V) :
    A.adjugate i i = (delete A i).det := by
  let col : Matrix {j // j ≠ i} Unit ℝ := Matrix.of fun j _ => A j.val i
  have block :
      (A.updateRow i (Pi.single i 1)).submatrix (first i) (first i) =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 col (delete A i) := by
    ext a b
    rcases a with a | ⟨j, hj⟩ <;> rcases b with b | ⟨k, hk⟩
    · cases a; cases b; simp [first]
    · simp [first, Pi.single_eq_of_ne hk]
    · simp [first, Matrix.updateRow_ne hj, col]
    · simp [first, Matrix.updateRow_ne hj, delete]
  rw [Matrix.adjugate_apply, ← Matrix.det_submatrix_equiv_self (first i),
    block, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

theorem inv_diagonal_iff (A : Matrix V V ℝ) (h : A.det ≠ 0) (i : V) :
    A⁻¹ i i = 0 ↔ (delete A i).det = 0 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    adjugate_diagonal_delete]
  simp [h]

theorem propertyP_iff_inverse (G : SimpleGraph V) :
    PropertyP G ↔ ∃ A : Matrix V V ℝ, A.IsSymm ∧ HasGraph A G ∧
      A.det ≠ 0 ∧ ∀ i, A⁻¹ i i = 0 := by
  constructor
  · rintro ⟨A, hs, hg, hd, h⟩
    exact ⟨A, hs, hg, hd, fun i => (inv_diagonal_iff A hd i).mpr (h i)⟩
  · rintro ⟨A, hs, hg, hd, h⟩
    exact ⟨A, hs, hg, hd, fun i => (inv_diagonal_iff A hd i).mp (h i)⟩

end Parter
