module

public import ParterProof.Balance
import Mathlib.LinearAlgebra.Matrix.Rank

/-! If the inverse core is zero then the identity on U factors through the two columns of X. -/

public noncomputable section
namespace Parter

open Matrix

variable {m : ℕ} {C : Matrix (Vertex m) (Vertex m) ℝ}

private theorem u_support (hg : HasGraph C (augmented m))
    (i : Fin m) (k : Vertex m) (hk : k ≠ u i) (hx : ∀ a, k ≠ x a) :
    C (u i) k = 0 := by
  by_contra h
  have adj := (hg _ _ (Ne.symm hk)).mp h
  rcases k with (j | j) | (b | b)
  · simp [augmented, base, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      SimpleGraph.fromRel_adj, links, x, u] at adj
  · simp [augmented, base, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      SimpleGraph.fromRel_adj, links, x, u] at adj
  · exact hx b rfl
  · simp [augmented, base, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      SimpleGraph.fromRel_adj, links, x, u] at adj

private theorem row_equation (hg : HasGraph C (augmented m)) (hmul : C * C⁻¹ = 1)
    (i : Fin m) (j : Vertex m) :
    C (u i) (u i) * C⁻¹ (u i) j + (∑ a, C (u i) (x a) * C⁻¹ (x a) j) =
      if u i = j then 1 else 0 := by
  have hu (k : Fin m) (hk : k ≠ i) : C (u i) (u k) = 0 :=
    u_support hg i _ (by simpa [u] using hk) (by simp [u, x])
  have hv (k : Fin m) : C (u i) (v k) = 0 :=
    u_support hg i _ (by simp [u, v]) (by simp [v, x])
  have hy (a : Bool) : C (u i) (y a) = 0 :=
    u_support hg i _ (by simp [u, y]) (by simp [y, x])
  have h : (C * C⁻¹) (u i) j = (1 : Matrix (Vertex m) (Vertex m) ℝ) (u i) j := by
    rw [hmul]
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Matrix.one_apply] at h
  have single : (∑ k, C (u i) (u k) * C⁻¹ (u k) j) = C (u i) (u i) * C⁻¹ (u i) j :=
    Fintype.sum_eq_single i fun k hk => by rw [hu k hk, zero_mul]
  change ((∑ k, C (u i) (u k) * C⁻¹ (u k) j) + ∑ k, C (u i) (v k) * C⁻¹ (v k) j) +
      ((∑ a, C (u i) (x a) * C⁻¹ (x a) j) + ∑ a, C (u i) (y a) * C⁻¹ (y a) j) = _
    at h
  simpa only [single, hv, hy, zero_mul, Finset.sum_const_zero, add_zero] using h

private theorem diagonal_u_zero (hs : C.IsSymm) (hg : HasGraph C (augmented m))
    (hmul : C * C⁻¹ = 1) (hd : ∀ i, C⁻¹ i i = 0) (i : Fin m) :
    C (u i) (u i) = 0 := by
  by_contra h
  have hz (a : Bool) : C⁻¹ (x a) (u i) = 0 := by
    have e := row_equation hg hmul i (x a)
    have ne : u i ≠ x a := by simp [u, x]
    simp only [inverse_core_zero hs hg hmul hd, mul_zero, Finset.sum_const_zero,
      add_zero, ne, ↓reduceIte] at e
    rw [hs.inv.apply]
    exact (mul_eq_zero.mp e).resolve_left h
  have e := row_equation hg hmul i (u i)
  simp [hz, hd] at e

theorem augmented_not_property (hm : 3 ≤ m) : ¬ PropertyP (augmented m) := by
  intro hp
  obtain ⟨C, hs, hg, hd, hdiag⟩ := (propertyP_iff_inverse _).mp hp
  have hmul := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hd)
  let L : Matrix (Fin m) Bool ℝ := C.submatrix u x
  let R : Matrix Bool (Fin m) ℝ := C⁻¹.submatrix x u
  have hLR : L * R = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := row_equation hg hmul i (u j)
    rw [diagonal_u_zero hs hg hmul hdiag i, zero_mul, zero_add] at h
    simpa only [L, R, Matrix.submatrix_apply, u, Sum.inl.injEq] using h
  have bound := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  rw [hLR, Matrix.rank_one, Fintype.card_fin, Fintype.card_bool] at bound
  exact (Nat.not_le_of_lt hm) bound

end Parter
