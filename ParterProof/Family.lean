module

public import ParterProof.Property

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
