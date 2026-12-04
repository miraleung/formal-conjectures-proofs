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

public import Mathlib
public import Erdos1062.Defs
import Erdos1062.Ws43.Erdos1062Grid
import Erdos1062.Ws43.Erdos1062Bridge1
import Erdos1062.Ws43.Erdos1062LowerBridge
import Erdos1062.Ws43.Erdos1062SubspaceProof

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1062

theorem erdos_1062.parts.ii :
    ∃ l, Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 l) ∧ Irrational l := by
  refine ⟨Erdos1062Grid.c, ?_,
    Erdos1062Bridge1.irrational_c_of_subspace Erdos1062.threePlaceSubspaceHypothesis_proof⟩
  refine Erdos1062Grid.theorem_1_2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hEq : Erdos1062Grid.U n = f n :=
    Nat.le_antisymm (Erdos1062LowerBridge.U_le_f n hn) (Erdos1062Grid.proposition_3_3 hn)
  rw [hEq]

end Erdos1062
