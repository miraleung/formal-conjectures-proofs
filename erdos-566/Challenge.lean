/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Erdős Problem 566

Statement-only surface for Palomar Comparator verification, matching
the disproved statement `Erdos566.erdos_566` in
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/566.lean`).

*References:*
- [erdosproblems.com/566](https://www.erdosproblems.com/566)
- [EFRS93] Erdős, Faudree, Rousseau and Schelp, _Ramsey size linear graphs_,
  Combin. Probab. Comput. 2 (1993), no. 4, 389–399.
- [HHKK26] Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
  _A locally sparse graph with superlinear Ramsey growth_,
  Hexagon preprint `hexagon:2611.00786v1` (https://hexagonmath.org/2611.00786v1), November 2026.
-/

@[expose] public section

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/--
A graph `G` is **Ramsey size linear** if there exists a constant `c > 0` such that
for all graphs `H` with `m` edges and no isolated vertices, the Ramsey number satisfies
`R(G, H) ≤ c · m`.

Note that this is about the (vertex) Ramsey number `graphRamsey G H`, not the size Ramsey
number `sizeRamsey G H`.
-/
def IsRamseySizeLinear {α : Type*} [Fintype α] (G : SimpleGraph α) : Prop :=
  ∃ c > (0 : ℝ), ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) →
    (graphRamsey G H : ℝ) ≤ c * H.edgeSet.ncard

end SimpleGraph

namespace Erdos566

open SimpleGraph

/--
Let $G$ be such that any subgraph on $k$ vertices has at most $2k-3$ edges.
Is it true that, if $H$ has $m$ edges and no isolated vertices, then $R(G,H) \ll m$?

Disproved by Howe, Huffman, Kohlmeyer, and Kruer (2026): there exists a locally sparse graph $G$
(every $k$-vertex induced subgraph has at most $2k - 3$ edges for $k \ge 2$) that is not
Ramsey size linear.
-/
theorem erdos_566 :
    ¬ ∀ (p : ℕ) (G : SimpleGraph (Fin p)),
      (∀ S : Finset (Fin p), 2 ≤ S.card → (G.induce S).edgeSet.ncard ≤ 2 * S.card - 3) →
      SimpleGraph.IsRamseySizeLinear G := by
  sorry

end Erdos566
