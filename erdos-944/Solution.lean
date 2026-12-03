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

public import Erdos944.Defs
public import Erdos944.Ws42Common
public import Erdos944.Ws42K4Graph
public import Erdos944.Ws42K4Arith
public import Erdos944.Ws42KGe5

@[expose] public section

namespace Erdos944

open Erdos944

universe u

theorem erdos_944 :
    ∀ k ≥ 4, ∀ r ≥ 1, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r := by
  intro k hk r hr
  by_cases h4 : k = 4
  · subst h4
    obtain ⟨D⟩ := WS42K4Arith.exists_cyclicData r hr
    obtain ⟨V, G, hG⟩ := WS42K4Graph.erdos944_k4_of_cyclicData r hr D
    exact WS42Common.isErdos944Prop_ulift hG
  · obtain ⟨V, G, hG⟩ := WS42KGe5.erdos944_k_ge_5 k r (by omega) hr
    exact WS42Common.isErdos944Prop_ulift hG

end Erdos944
