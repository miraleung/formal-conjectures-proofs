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

public import Erdos1063.Defs
import Erdos1063.Ws49Divisibility
import Erdos1063.Ws49Bounds

@[expose] public section

open Filter

namespace Erdos1063

noncomputable def erdos_1063.better_upper.answer : ℕ → ℝ :=
  fun k => Real.exp (12 * (k : ℝ) * Real.log (Real.log k) / Real.log k)

/--
Estimate $n_k$ by finding a better upper bound than Cambie's
$n_k \leq k \cdot \operatorname{lcm}(1, \dotsc, k-1)$.

The comparator takes its least common multiple in `ℕ` and casts the result. Writing the
ascription as `((… ).lcm (fun n : ℕ => n) : ℝ)` instead puts it on the `Finset.lcm`
application, so the coercion lands on `n` and the `lcm` is taken in `ℝ`, where `lcm` of
non-zero elements is `1` and the whole comparator collapses to `k`. -/
theorem erdos_1063.better_upper :
    (fun k => (n k : ℝ)) =O[atTop] erdos_1063.better_upper.answer ∧
    erdos_1063.better_upper.answer =o[atTop] fun k =>
      (k : ℝ) * (((Finset.Icc 1 (k - 1)).lcm id : ℕ) : ℝ) := by
  refine ⟨?_, answerExpr_isLittleO_cambie⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_params_valid, eventually_witnessBound_le_answer] with k hpar hbound
  rcases hpar with ⟨hk, hΔ1, hΔk, hy⟩
  obtain ⟨m, hm2k, hm_prop, hm_le⟩ := exists_witness_le_witnessBound hk hΔ1 hΔk hy
  have hn_le : n k ≤ m := Nat.sInf_le ⟨hm2k, hm_prop⟩
  have hreal : (n k : ℝ) ≤ erdos_1063.better_upper.answer k := by
    calc
      (n k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn_le
      _ ≤ (witnessBound k (k / Nat.log 2 k) (k / (Nat.log 2 k) ^ 3) : ℝ) := by
            exact_mod_cast hm_le
      _ ≤ erdos_1063.better_upper.answer k := hbound
  have hans : 0 ≤ erdos_1063.better_upper.answer k := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hans, one_mul]
  exact hreal

end Erdos1063
