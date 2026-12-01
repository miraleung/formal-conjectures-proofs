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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.CompletePartialOrder

/-!
# Shared Definitions for Reed's Conjecture (Δ = 6, ω = 2)

Inlined from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`.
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
