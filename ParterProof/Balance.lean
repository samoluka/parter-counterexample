module

public import ParterProof.Family
import Mathlib.Tactic.Linarith

/-! Cancellation of the original edges in the signed sum of the vertex equations. -/

public noncomputable section
namespace Parter

open Matrix

variable {m : ℕ}

private def side : Vertex m → ℝ
  | .inl (.inl _) | .inr (.inr _) => -1
  | .inl (.inr _) | .inr (.inl _) => 1

private theorem balanced (m : ℕ) : (∑ i : Vertex m, side i) = 0 := by
  simp [Fintype.sum_sum_type, side]

private theorem crosses {i j : Vertex m} (h : (base m).Adj i j) :
    side i + side j = 0 := by
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [base, SimpleGraph.fromRel_adj, links, side] at h ⊢

private theorem signed_sum (w : Vertex m → Vertex m → ℝ)
    (symm : ∀ i j, w i j = w j i) (rows : ∀ i, ∑ j, w i j = 1) :
    (∑ i, ∑ j, (side i + side j) * w i j) = 0 := by
  have left (i : Vertex m) : (∑ j, side i * w i j) = side i := by
    rw [← Finset.mul_sum, rows, mul_one]
  have right (j : Vertex m) : (∑ i, side j * w i j) = side j := by
    calc
      _ = ∑ i, side j * w j i := Finset.sum_congr rfl fun i _ => by rw [symm i j]
      _ = side j := left j
  simp only [add_mul, Finset.sum_add_distrib, left]
  rw [Finset.sum_comm (f := fun i j => side j * w i j)]
  simp only [right, balanced, add_zero]

/-- The added edge is the only edge wholly inside either part of the bipartition. -/
theorem inverse_core_zero {C : Matrix (Vertex m) (Vertex m) ℝ}
    (hs : C.IsSymm) (hg : HasGraph C (augmented m))
    (hmul : C * C⁻¹ = 1) (hdiag : ∀ i, C⁻¹ i i = 0) (a b : Bool) :
    C⁻¹ (x a) (x b) = 0 := by
  let w (i j : Vertex m) := C i j * C⁻¹ j i
  have symm (i j) : w i j = w j i := by
    unfold w
    rw [hs.apply j i, hs.inv.apply i j]
  have rows (i) : ∑ j, w i j = 1 := by
    change (∑ j, C i j * C⁻¹ j i) = 1
    rw [← Matrix.mul_apply, hmul, Matrix.one_apply_eq]
  have total := signed_sum w symm rows
  have only_edge (i j : Vertex m) :
      (side i + side j) * w i j =
        (if j = x true ∧ i = x false then 2 * w (x false) (x true) else 0) +
        (if j = x false ∧ i = x true then 2 * w (x false) (x true) else 0) := by
    by_cases h₁ : j = x true ∧ i = x false
    · rcases h₁ with ⟨rfl, rfl⟩
      simp [side, x, one_add_one_eq_two]
    by_cases h₂ : j = x false ∧ i = x true
    · rcases h₂ with ⟨rfl, rfl⟩
      rw [symm (x true) (x false)]
      simp [side, x, one_add_one_eq_two]
    simp only [h₁, h₂, ↓reduceIte, add_zero]
    by_cases hij : i = j
    · subst j; simp [w, hdiag]
    by_cases hc : C i j = 0
    · simp [w, hc]
    rcases (SimpleGraph.sup_adj _ _ _ _).mp ((hg i j hij).mp hc) with old | new
    · rw [crosses old, zero_mul]
    rcases (SimpleGraph.edge_adj _ _ _ _).mp new with ⟨h | h, _⟩
    · exact (h₁ h.symm).elim
    · exact (h₂ h.symm).elim
  simp only [only_edge, ite_and, Finset.sum_add_distrib, Fintype.sum_ite_eq'] at total
  have hz : w (x false) (x true) = 0 := by linarith only [total]
  have hn : C (x false) (x true) ≠ 0 :=
    (hg _ _ (distinct m)).mpr (added m)
  have he : C⁻¹ (x true) (x false) = 0 := (mul_eq_zero.mp hz).resolve_left hn
  cases a <;> cases b
  · exact hdiag _
  · exact (hs.inv.apply (x true) (x false)).trans he
  · exact he
  · exact hdiag _

end Parter
