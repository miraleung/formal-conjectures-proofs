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

public import Erdos36.Defs
import Erdos36.Ws60Prob
import Erdos36.Ws60Bridge
import Erdos36.Ws60Cert

@[expose] public section

open scoped Topology
open Filter

namespace Erdos36

noncomputable def erdos_36.variants.upper.answer : ℝ := (342807127 : ℝ) / 900000000

/--
Find a better upper bound!
-/
theorem erdos_36.variants.upper :
    ∃ (c : ℝ), c < 0.380926853433087 ∧ atTop.limsup MinOverlapQuotient ≤ c ∧ c =
      erdos_36.variants.upper.answer := by
  refine ⟨erdos_36.variants.upper.answer, ?_, ?_, rfl⟩
  · unfold erdos_36.variants.upper.answer
    norm_num
  · refine Erdos36.Ws60Bridge.limsup_le_of_eventually_le_add_eps_add_div
      (fun N => by unfold MinOverlapQuotient; positivity) (fun ε hε => ?_)
    obtain ⟨N₀, hN₀⟩ := Erdos36.Ws60.exists_good_coloring (ε / 4) (by linarith)
    refine ⟨3 * (90 : ℝ), Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN => ?_⟩⟩
    have hN₀N : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hML : 90 * (2 * N / 90) ≤ 2 * N := Nat.mul_div_le (2 * N) 90
    obtain ⟨ω, hcard, hshift⟩ :=
      hN₀ N (90 * (2 * N / 90))
        (Erdos36.Ws60Bridge.blockProb Erdos36.Ws60Cert.stepH (2 * N / 90))
        hN₀N hML
        (Erdos36.Ws60Bridge.blockProb_mem_Icc Erdos36.Ws60Cert.stepH_mem_Icc _)
    obtain ⟨A, B, hdisj, hunion, hsame, hov⟩ :=
      Erdos36.Ws60Bridge.exists_partition_of_good_coloring
        (m := 90) (N := N) (h := Erdos36.Ws60Cert.stepH)
        (C := erdos_36.variants.upper.answer) (ε := ε / 4)
        (by omega)
        Erdos36.Ws60Cert.stepH_mem_Icc
        Erdos36.Ws60Cert.sum_stepH
        Erdos36.Ws60Cert.gridConv_stepH_le
        ω hcard hshift
    have hM_le : M N ≤ MaxOverlap A B :=
      Nat.sInf_le ⟨A, B, hdisj, hunion, hsame, rfl⟩
    have hR_nonneg :
        0 ≤ (erdos_36.variants.upper.answer + 4 * (ε / 4)) * (N : ℝ) + 3 * (90 : ℝ) := by
      unfold erdos_36.variants.upper.answer
      positivity
    have hMax_le : (MaxOverlap A B : ℝ) ≤
        (erdos_36.variants.upper.answer + 4 * (ε / 4)) * (N : ℝ) + 3 * (90 : ℝ) :=
      Erdos36.Ws60Bridge.nat_iSup_le_real hR_nonneg hov
    have hM_real : (M N : ℝ) ≤
        (erdos_36.variants.upper.answer + 4 * (ε / 4)) * (N : ℝ) + 3 * (90 : ℝ) :=
      le_trans (Nat.cast_le.mpr hM_le) hMax_le
    unfold MinOverlapQuotient
    rw [div_le_iff₀ hNpos]
    have hmul : (erdos_36.variants.upper.answer + ε + 3 * (90 : ℝ) / (N : ℝ)) * (N : ℝ) =
        (erdos_36.variants.upper.answer + 4 * (ε / 4)) * (N : ℝ) + 3 * (90 : ℝ) := by
      field_simp
    linarith

end Erdos36
