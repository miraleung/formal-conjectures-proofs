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

public import Erdos1189.Defs
import Erdos1189.Proof

@[expose] public section

open Filter Asymptotics

namespace Erdos1189

noncomputable def erdos_1189.parts.iii.answer : ℕ → ℝ := fun k ↦ Real.log (k : ℝ)

theorem erdos_1189.parts.iii :
    maxReciprocalSum =Θ[atTop] erdos_1189.parts.iii.answer := by
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨2, fun k hk => ?_⟩⟩
    have hlog_nn : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    dsimp only [erdos_1189.parts.iii.answer]
    rw [Real.norm_of_nonneg (maxReciprocalSum_nonneg k),
      Real.norm_of_nonneg hlog_nn]
    exact maxReciprocalSum_le_two_mul_log hk
  · rw [Asymptotics.isBigO_iff]
    refine ⟨64, Filter.eventually_atTop.mpr ⟨262144, fun k hk => ?_⟩⟩
    have hlog_nn : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    dsimp only [erdos_1189.parts.iii.answer]
    rw [Real.norm_of_nonneg hlog_nn,
      Real.norm_of_nonneg (maxReciprocalSum_nonneg k)]
    have h := maxReciprocalSum_ge_const_mul_log hk
    linarith

end Erdos1189
