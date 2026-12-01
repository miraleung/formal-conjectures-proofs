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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.CompletePartialOrder

/-!
# Reed's Conjecture for Δ = 6, ω = 2

Statement-only surface for Palomar Comparator verification, matching
`ReedOmegaDeltaChi.reed_conjecture_Δ_6_ω_2` in `google-deepmind/formal-conjectures`
(`FormalConjectures/Paper/ReedOmegaDeltaChi.lean`).

*References:*
- [B. Reed, ω Δ and χ, J. Graph Theory 27 (1998) 177-212.](https://onlinelibrary.wiley.com/doi/10.1002/(SICI)1097-0118(199804)27:4%3C177::AID-JGT1%3E3.0.CO;2-K)
- Gaël Meloux, *Five-colouring triangle-free graphs of maximum degree six*.
-/

@[expose] public section

namespace SimpleGraph

/-- The extended degree of a vertex `v` in `G` (taking values in `ℕ∞`), matching
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees.SimpleGraph.edegree`. -/
noncomputable
def edegree {V : Type*} (G : SimpleGraph V) (v : V) : ℕ∞ := (G.neighborSet v).encard

/-- The extended maximum degree of `G` (taking values in `ℕ∞`), matching
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees.SimpleGraph.emaxDegree`. -/
noncomputable
def emaxDegree {V : Type*} (G : SimpleGraph V) : ℕ∞ := ⨆ v, G.edegree v

end SimpleGraph

namespace ReedOmegaDeltaChi

/--
The simplest open case is when $\Delta(G) = 6$ and $\omega(G) = 2$.
-/
theorem reed_conjecture_Δ_6_ω_2 :
  ∀ {V : Type} (G : SimpleGraph V), G.emaxDegree = 6 ∧ G.cliqueNum = 2 → G.chromaticNumber ≤ 5 := by
  sorry

end ReedOmegaDeltaChi
