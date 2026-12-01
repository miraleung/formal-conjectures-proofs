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
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Real.CompleteField
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Erdős Problem 569

Statement-only surface for Palomar Comparator verification, matching
`Erdos569.erdos_569` in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/569.lean`).

*References:*
- [erdosproblems.com/569](https://www.erdosproblems.com/569)
- [EFRS93] Erdős, P., Faudree, R. J., Rousseau, C. C., and Schelp, R. H.,
  *Ramsey size linear graphs*, Combin. Probab. Comput. 2 (1993), 389–399.
-/

@[expose] public section

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

Matches `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey.graphRamsey`.
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Erdos569

def erdos_569.answer (k : ℕ) : ℝ := 2 * (k : ℝ) + 1

/--
Let $k\geq 1$. What is the best possible $c_k$ such that
$$R(C_{2k+1},H)\leq c_k m$$
for any graph $H$ on $m$ edges without isolated vertices?

The exact best constant is $c_k = 2k + 1$.
-/
theorem erdos_569 :
    ∀ (k : ℕ) (hk : 1 ≤ k),
      sInf {C : ℝ | 0 < C ∧
        ∀ (m : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
          (∀ v, 0 < H.degree v) →
          H.edgeSet.ncard = m →
          (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph (2 * k + 1)) H : ℝ) ≤ C * m} =
            erdos_569.answer k := by
  sorry

end Erdos569
