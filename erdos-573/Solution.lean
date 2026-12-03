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

public import Erdos573.Asymptotics
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

open Filter Asymptotics SimpleGraph

namespace Erdos573

open scoped Classical in
/-- $\mathrm{ex}(n;\{C_k : k \in L\})$: the greatest number of edges of a simple graph on `n`
vertices that contains no cycle $C_k$ with $k \in L$ as a (not necessarily induced) subgraph. -/
noncomputable def cycleExtremalNumber (L : Set ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => ∀ k ∈ L, (cycleGraph k).Free G).sup
    fun G => G.edgeFinset.card

/-- Disproof of Erdős Problem 573: `ex(n; {C_3, C_4})` is not asymptotic to `(n / 2) ^ (3 / 2)`. -/
theorem erdos_573 :
    ¬ ((fun n : ℕ ↦ (cycleExtremalNumber {3, 4} n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) := by
  classical
  refine Erdos573Clean.erdos_573_disproof (cycleExtremalNumber {3, 4}) ?_
  intro n G _ hfree
  unfold cycleExtremalNumber
  have hmem : G ∈ Finset.univ.filter (fun G' : SimpleGraph (Fin n) =>
      ∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ G, hfree⟩
  have hle := Finset.le_sup (f := fun G' : SimpleGraph (Fin n) => G'.edgeFinset.card) hmem
  convert hle

end Erdos573
