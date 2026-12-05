/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Erdos620.Defs
import Erdos620.Bridge

@[expose] public section

open Asymptotics Filter

namespace Erdos620

/-- The order of growth of `f`. -/
noncomputable def erdos_620.answer : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) * Real.log n)

theorem erdos_620 : (fun n : ℕ => (f n : ℝ)) =Θ[atTop] erdos_620.answer := by
  refine Erdos620.Bridge.erdos_620_isTheta f (fun n G M hK4 hM => ?_) (fun n m hm => ?_)
  · refine le_trans (Nat.sInf_le ⟨G, hK4, rfl⟩) ?_
    classical
    exact Finset.sup_le fun S hS => hM S (Finset.mem_filter.mp hS).2
  · refine le_csInf ⟨_, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), rfl⟩ ?_
    rintro k ⟨G, hK4, rfl⟩
    obtain ⟨S, hS, hcard⟩ := hm G hK4
    exact hcard.trans (card_le_triangleFreeNumber G S hS)

end Erdos620
