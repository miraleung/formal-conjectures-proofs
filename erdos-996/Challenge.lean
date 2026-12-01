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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős Problem 996

Statement-only surface for Palomar Comparator verification, matching
`Erdos996.erdos_996` in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/996.lean`).

*References:*
- [erdosproblems.com/996](https://www.erdosproblems.com/996)
- [Er49d] Erdős, P., *On the strong law of large numbers*, Trans. Amer. Math. Soc. 67.1 (1949),
  51–56.
- [Ma66] Matsuyama, N., *On the strong law of large numbers*, Tohoku Math. J. 18.3 (1966),
  259–269.
-/

@[expose] public section

open MeasureTheory AddCircle Filter Topology Asymptotics Finset Real

/-- Say a sequence is lacunary if there exists some $\lambda > 1$ such that
$a_{n+1}/a_n > \lambda$ for all sufficiently large $n$.
Matches `FormalConjecturesForMathlib.NumberTheory.Lacunary.IsLacunary`. -/
def IsLacunary (n : ℕ → ℕ) : Prop := ∃ c > (1 : ℝ), ∀ᶠ k in atTop, c * n k < n (k + 1)

namespace Erdos996

noncomputable def fourierPartial {T : ℝ} [hT : Fact (0 < T)] (f : Lp ℂ 2 (@haarAddCircle T hT))
    (k : ℕ) : AddCircle T → ℂ :=
  fun x => ∑ i ∈ Icc (-k : ℤ) k, fourierCoeff f i • fourier i x

/-- Does there exist a positive constant `C` such that for all `f ∈ L²[0,1]` and all lacunary
sequences `n`, if `‖f - fₖ‖₂ = O(1 / (log log log k)^C)`, then for almost every `x`,
`lim (∑ k ∈ Finset.range N, f (n k • x)) / N = ∫ t, f t ∂t`?

Disproved: no such constant `C > 0` exists. -/
theorem erdos_996 :
    ¬ (∃ (C : ℝ), 0 < C ∧ ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
    IsLacunary n →
    (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
    (fun k => 1 / (log (log (log k))) ^ C)
    →
    ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
    (𝓝 (∫ t, f t ∂haarAddCircle))) := by
  sorry

end Erdos996
