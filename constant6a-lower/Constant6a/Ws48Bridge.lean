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

public import Constant6a.Ws48Defs
public import Constant6a.Ws48Entropy
public import Constant6a.Ws48LemmaR
public import Constant6a.Ws48Analytic
public import Constant6a.Ws48Interval

/-!
# Final Assembly for WS48 (`0.38272 < C6a`)

Combines the finite entropy coupling (`Ws48Entropy`), Lemma R (`Ws48LemmaR`), analytic calculus
and tail bounds (`Ws48Analytic`), and kernel-verified fixed-point interval certificates
(`Ws48Interval`) to prove `0.38272 < C6a`.
-/

@[expose] public section

open Finset

namespace Ws48

/-- Global bound `(3/2) * G v ≤ W0 v` for all `v > 0`. -/
lemma W0_ge_three_halves_G_all : ∀ v > 0, (3 / 2) * G v ≤ W0 v := by
  intro v hv
  by_cases h1 : v ≤ 1 / 1024
  · exact W0_ge_three_halves_G_small hv h1
  · push Not at h1
    by_cases h2 : 2 ≤ v
    · exact W0_ge_three_halves_G_large h2
    · push Not at h2
      exact cert_w15_mid (@mono_W0) (@mono_G) v ⟨h1.le, h2.le⟩

/-- Global bound `9 * G v ≤ G (32 * v)` for all `v > 0`. -/
lemma G_32_ge_nine_G_all : ∀ v > 0, 9 * G v ≤ G (32 * v) := by
  intro v hv
  by_cases h1 : v ≤ 1 / 128
  · exact G_32_ge_nine_G_small hv h1
  · push Not at h1
    by_cases h2 : 1 / 2 ≤ v
    · exact G_32_ge_nine_G_large h2
    · push Not at h2
      exact cert_g32_mid (@mono_G) v ⟨h1.le, h2.le⟩

/-- Strict positivity `0 < F0 s σ` for all `0 < s ≤ σ`. -/
theorem F0_pos_all : ∀ s σ, 0 < s → s ≤ σ → 0 < F0 s σ := by
  intro s σ hs hsσ
  have hσ : 0 < σ := lt_of_lt_of_le hs hsσ
  by_cases h1 : 32 * s ≤ σ
  · exact F0_pos_case1 W0_ge_three_halves_G_all G_32_ge_nine_G_all hs h1
  · push Not at h1
    by_cases h3 : σ ≤ 1 / 512
    · exact F0_pos_case3 hs hσ (le_trans hsσ h3) h3
    · push Not at h3
      by_cases h2 : 3 / 2 ≤ s
      · exact F0_pos_case2 cert_case2 h2 (le_trans h2 hsσ)
      · push Not at h2
        by_cases h2b : 7 ≤ σ
        · have hs_lo : (7 : ℝ) / 32 ≤ s := by linarith
          exact F0_pos_case2b cert_case2b hs_lo h2b
        · push Not at h2b
          have hs_lo : (1 : ℝ) / 16384 ≤ s := by linarith
          exact cert_compact_box (@G_le_tangent) (@G_ge_secant) (@sqrt_W0_linear_lower)
            s σ hs_lo h2.le h3.le h2b.le hsσ h1.le

/-- Lemma S on `[0, 1]^2`. -/
theorem lemma_S :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (x * H y + y * H x) / m0 ≤
        2 * alpha0 * H (x * y) + 2 * beta0 * Real.sqrt (H (g0 x) * H (g0 y)) :=
  lemma_S_of_F0_pos F0_pos_all

/-- Final lower bound `0.38272 < C6a` matching `Constant6a.C6a`. -/
theorem c6a_lower_bound_improved_proof :
    (0.38272 : ℝ) <
      sSup {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
        (∀ᵉ (X ∈ A) (Y ∈ A), X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}} := by
  set S_uc : Set ℝ :=
    {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
      (∀ᵉ (X ∈ A) (Y ∈ A), X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}}
  have hc0_mem : c0 ∈ S_uc := by
    intro A hA huc
    exact exists_elem_freq_ge_c0 lemma_R lemma_S A hA huc
  have hbdd : BddAbove S_uc := by
    refine ⟨1, ?_⟩
    intro c hc
    let A0 : Finset (Finset ℕ) := {{0}}
    have hA0_ne : A0 ≠ {∅} := by
      intro h
      have hmem : ({0} : Finset ℕ) ∈ A0 := Finset.mem_singleton_self _
      rw [h, Finset.mem_singleton] at hmem
      exact Finset.singleton_ne_empty 0 hmem
    have hA0_uc : ∀ᵉ (X ∈ A0) (Y ∈ A0), X ∪ Y ∈ A0 := by
      intro X hX Y hY
      rw [Finset.mem_singleton] at hX hY ⊢
      subst hX; subst hY
      exact Finset.union_idempotent _
    rcases hc A0 hA0_ne hA0_uc with ⟨i, hi⟩
    have hcard_le : (#{x ∈ A0 | i ∈ x} : ℝ) ≤ (#A0 : ℝ) := by
      exact_mod_cast Finset.card_filter_le A0 (fun x => i ∈ x)
    have hcard_one : (#A0 : ℝ) = 1 := by
      simp [A0]
    rw [hcard_one, mul_one] at hi
    rw [hcard_one] at hcard_le
    linarith
  exact lt_of_lt_of_le c0_gt_target (le_csSup hbdd hc0_mem)

end Ws48
