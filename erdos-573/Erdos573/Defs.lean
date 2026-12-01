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
# Shared Definitions for Erdős Problem 573
-/

@[expose] public section

open SimpleGraph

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

end Erdos573
