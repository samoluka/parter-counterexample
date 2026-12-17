module

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Rank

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
end

/-! The Arunkumar–Samanta family G_{m,2} (arXiv:2608.09869v2, Theorem 4.1). -/

@[expose] public section
namespace Parter

abbrev Vertex (m : ℕ) := (Fin m ⊕ Fin m) ⊕ (Bool ⊕ Bool)

variable {m : ℕ}

def u (i : Fin m) : Vertex m := .inl (.inl i)
def v (i : Fin m) : Vertex m := .inl (.inr i)
def x (a : Bool) : Vertex m := .inr (.inl a)
def y (a : Bool) : Vertex m := .inr (.inr a)

/-- Two complete bipartite pieces, with matching edges between the small parts. -/
def links : Vertex m → Vertex m → Prop
  | .inl (.inl _), .inr (.inl _) => True
  | .inl (.inr _), .inr (.inr _) => True
  | .inr (.inl a), .inr (.inr b) => a = b
  | _, _ => False

def base (m : ℕ) : SimpleGraph (Vertex m) := SimpleGraph.fromRel links

def augmented (m : ℕ) : SimpleGraph (Vertex m) :=
  base m ⊔ SimpleGraph.edge (x false) (x true)

theorem vertex_count (m : ℕ) : Fintype.card (Vertex m) = 2 * m + 4 := by
  simp [Vertex, Fintype.card_sum, two_mul]

theorem distinct (m : ℕ) : (x false : Vertex m) ≠ x true := by simp [x]

theorem missing (m : ℕ) : ¬ (base m).Adj (x false) (x true) := by
  simp [base, SimpleGraph.fromRel_adj, x, links]

theorem noncomplete (m : ℕ) : base m ≠ ⊤ :=
  SimpleGraph.ne_top_iff_exists_not_adj.mpr ⟨_, _, distinct m, missing m⟩

theorem added (m : ℕ) : (augmented m).Adj (x false) (x true) := by
  simp [augmented, SimpleGraph.sup_adj, SimpleGraph.edge_adj, distinct m]

end Parter
end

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
end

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
end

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
end

/-!
# One edge can destroy property (P)

A disproof of Conjecture 2 in P. Raickwade, *Graph operations preserving
property (P)*, arXiv:2612.24884v1, p. 4. The starting graphs are G_{m,2}
from G. Arunkumar and P. Samanta, arXiv:2608.09869v2, Theorem 4.1.
The witness, its inverse, and the impossibility after adding the edge
are all proved here without assuming the result of either paper.
-/

public section
namespace Parter

theorem counterexample_family (m : ℕ) (hm : 3 ≤ m) :
    Fintype.card (Vertex m) = 2 * m + 4 ∧
    base m ≠ ⊤ ∧ PropertyP (base m) ∧
    (x false : Vertex m) ≠ x true ∧ ¬ (base m).Adj (x false) (x true) ∧
    ¬ PropertyP (base m ⊔ SimpleGraph.edge (x false) (x true)) :=
  ⟨vertex_count m, noncomplete m, base_has_property hm, distinct m, missing m,
    augmented_not_property hm⟩

theorem ten_vertex_counterexample :
    Fintype.card (Vertex 3) = 10 ∧
    ∃ (G : SimpleGraph (Vertex 3)) (a b : Vertex 3),
      G ≠ ⊤ ∧ PropertyP G ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      ¬ PropertyP (G ⊔ SimpleGraph.edge a b) := by
  obtain ⟨card, rest⟩ := counterexample_family 3 (by decide)
  exact ⟨card, base 3, x false, x true, rest⟩

theorem not_PRConjecture : ¬ PRConjecture := by
  intro pr
  obtain ⟨_, G, a, b, incomplete, hp, distinct', missing', fails⟩ := ten_vertex_counterexample
  exact fails (pr (Vertex 3) G incomplete hp a b distinct' missing')

end Parter
end

#print Parter.PropertyP
#print Parter.HasGraph
#print Parter.delete
#print Parter.PRConjecture
#check Parter.counterexample_family
#check Parter.ten_vertex_counterexample
#check Parter.not_PRConjecture
#print axioms Parter.propertyP_iff_inverse
#print axioms Parter.base_has_property
#print axioms Parter.augmented_not_property
#print axioms Parter.counterexample_family
#print axioms Parter.ten_vertex_counterexample
#print axioms Parter.not_PRConjecture
