module

public import ParterProof.Witness
public import ParterProof.Obstruction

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
