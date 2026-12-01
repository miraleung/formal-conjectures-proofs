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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Erdős Problem 573

Statement-only surface for Palomar Comparator verification, matching
`Erdos573.erdos_573` in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/573.lean`).

*References:*
- [erdosproblems.com/573](https://www.erdosproblems.com/573)
- [LLF22] Lv, Z., Lu, M., and Fang, C., *Density of Balanced 3-Partite Graphs without 3-Cycles or
  4-Cycles*. Electronic Journal of Combinatorics 29(4) (2022), #P4.44.
- [HHKK26] Howe, W., Huffman, G., Kohlmeyer, J., and Kruer, L., *A counterexample to the Erdős
  triangle–four-cycle asymptotic* (`hexagon:2611.00749v1`, 2026).
-/

@[expose] public section

open Filter Asymptotics SimpleGraph

namespace Erdos573

open scoped Classical in
/-- $\mathrm{ex}(n;\{C_k : k \in L\})$: the greatest number of edges of a simple graph on `n`
vertices that contains no cycle $C_k$ with $k \in L$ as a (not necessarily induced) subgraph.

`cycleGraph k` is the cycle on `Fin k`. The definition is meaningful only for sets `L` of
lengths `k ≥ 3`, which are the only ones used below: `cycleGraph 0` and `cycleGraph 1` have no
edges, and `cycleGraph 2` is a single edge. -/
noncomputable def cycleExtremalNumber (L : Set ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => ∀ k ∈ L, (cycleGraph k).Free G).sup
    fun G => G.edgeFinset.card

/--
Is it true that
$$\mathrm{ex}(n;\{C_3,C_4\})\sim (n/2)^{3/2}?$$

Disproved by Howe, Huffman, Kohlmeyer, and Kruer [HHKK26].
-/
theorem erdos_573 :
    ¬ ((fun n : ℕ ↦ (cycleExtremalNumber {3, 4} n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) := by
  sorry

end Erdos573
