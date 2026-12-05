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

public import Green31.Defs
import Green31.Ws46Cert

@[expose] public section

open Filter

namespace Green31

noncomputable def green_31.upper.answer : ℕ → ℝ :=
  fun N ↦ Real.sqrt (N : ℝ) + (47141 / 50000 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ)

theorem green_31.upper :
    (∃ᶠ N in atTop, F N ≤ green_31.upper.answer N) ∧
    ∃ c < (0.94349 : ℝ), ∃ C : ℝ, ∀ᶠ N in atTop, green_31.upper.answer N - Real.sqrt (N : ℝ) ≤ c *
      (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  refine ⟨Green31.Ws46Cert.sidon_upper_eventually_bound.frequently,
    (47141 / 50000 : ℝ), by norm_num, 0, Filter.Eventually.of_forall fun N ↦ ?_⟩
  simp [green_31.upper.answer]

noncomputable def green_31.variants.upper_eventually.answer : ℕ → ℝ :=
  fun N ↦ Real.sqrt (N : ℝ) + (47141 / 50000 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ)

theorem green_31.variants.upper_eventually :
    (∀ᶠ N in atTop, F N ≤ green_31.variants.upper_eventually.answer N) ∧
    ∃ c < (0.94349 : ℝ), ∃ C : ℝ, ∀ᶠ N in atTop, green_31.variants.upper_eventually.answer N -
      Real.sqrt (N : ℝ) ≤ c * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  refine ⟨Green31.Ws46Cert.sidon_upper_eventually_bound,
    (47141 / 50000 : ℝ), by norm_num, 0, Filter.Eventually.of_forall fun N ↦ ?_⟩
  simp [green_31.variants.upper_eventually.answer]

end Green31
