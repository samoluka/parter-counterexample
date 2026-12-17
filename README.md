# One edge can destroy property (P)

A Lean 4 counterexample to [Conjecture 2 of P. Raickwade, *Graph operations preserving property (P)*](https://arxiv.org/pdf/2612.24884v1#page=4). The construction works on every even number of vertices from 10 onward.

[Illustrated proof (PDF)](docs/parter-graphs.pdf) · [Standalone Lean file](OneEdge.lean) · [Main theorems](ParterProof.lean) · [Definitions](ParterProof/Property.lean)

## The counterexample

A graph has **property (P)** if it admits an invertible real symmetric matrix whose nonzero off-diagonal entries correspond exactly to the edges and whose inverse has zero diagonal. Equivalently, every principal submatrix obtained by deleting a single vertex is singular. The [formalization](ParterProof/Property.lean) proves this equivalence.

Take two copies of $K_{m,2}$ with $m \ge 3$, with parts $U,X$ and $V,Y$, where $X=\{x_1,x_2\}$ and $Y=\{y_1,y_2\}$. Join the copies by $x_1y_1$ and $x_2y_2$. This is the graph $G_{m,2}$ of [G. Arunkumar and P. Samanta, Theorem 4.1](https://arxiv.org/pdf/2608.09869v2#page=8).

The starting graph has (P). **Adding just $x_1x_2$ destroys it.** A signed sum over the two parts forces a two-by-two block of any proposed inverse to vanish. The $m$ rows indexed by $U$ would then be supported on only two columns, contradicting invertibility.

## What Lean proves

```lean
theorem not_PRConjecture : ¬ PRConjecture
```

[ParterProof.lean](ParterProof.lean) gives the family, the ten-vertex instance, and the negation of the universal conjecture. [Witness.lean](ParterProof/Witness.lean) checks the starting matrix directly. [Balance.lean](ParterProof/Balance.lean) and [Obstruction.lean](ParterProof/Obstruction.lean) rule out every possible witness after the edge addition.

This addresses **Conjecture 2**, not the existential Conjecture 3. The separate shared-vertex result on pages 3–4 of the PDF is an informal proof, not part of the Lean theorem.

## Reproduce

Install [elan](https://lean-lang.org/install/) and Git. From the repository root, run:

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Operations Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.LinearAlgebra.Matrix.Symmetric Mathlib.LinearAlgebra.Matrix.Rank Mathlib.Basic.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build
lake env lean -DwarningAsError=true Check.lean
lake env leanchecker --fresh --verbose ParterProof
```

The toolchain and mathlib are pinned to v4.37.0. [Check.lean](Check.lean) prints the definitions, theorem statements, and axiom dependencies. The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`. The last command replays the proof and its imports in a fresh kernel environment.

To check the standalone version instead, run `lake env lean -DwarningAsError=true OneEdge.lean` after fetching the cache. It imports only mathlib.

The mathematical argument and Lean formalization were developed with AI assistance.
