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
import Erdos60.Ws45.Ws45HmyStability
import Erdos60.Ws45.Ws45DegEst
import Erdos60.Ws45.Ws45Deficiency
import Erdos60.Ws45.Ws45Packing
import Erdos60.Ws45.Ws45Completion

@[expose] public section

namespace Erdos60

open SimpleGraph Filter
open scoped Real

theorem erdos_60 :
    ¬ (∃ c : ℝ, c > 0 ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (extremalNumber n (cycleGraph 4) < G.edgeFinset.card) →
          (c * Real.sqrt (n : ℝ) ≤
            ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard : ℝ))) :=
  Erdos60Ws45.not_erdos_60_of_no_assumed_seq <|
    Erdos60Ws45.no_assumed_seq_of_completion fun S => by
      obtain ⟨φ1, hφ1, ⟨D⟩⟩ :=
        Erdos60Ws45.exists_degEstData Erdos60Ws45.hmy_stability S
      obtain ⟨φ2, hφ2, ⟨B⟩⟩ :=
        Erdos60Ws45.exists_bounded_structure (S.subseq φ1 hφ1)
          D.hmax_deg D.C_high D.hhigh_card D.hFpos_le D.hmin_deg
      obtain ⟨I0, hM⟩ :=
        Erdos60Ws45.exists_matrix_completion ((S.subseq φ1 hφ1).subseq φ2 hφ2) B
      obtain ⟨M⟩ := hM I0 le_rfl
      exact ⟨φ1 (φ2 I0), M.C, M.symm, M.binary, M.row_sum, M.off_diag_sq, M.trace_eq⟩

end Erdos60
