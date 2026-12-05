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

public import Erdos308.Defs
public import Erdos308.Ws53RegimeI
public import Erdos308.Ws53SmallWitnesses
public import Erdos308.Ws53OlsonBudget
public import Erdos308.Ws53DyadicBudget

/-!
# Erdős Problem 308: Full Assembly for All `N ≥ 1`

Assembles the five regime modules into downward closure for representable positive integers
across every `N ≥ 1`:
- `1 ≤ N < 420`: `Ws53SmallWitnesses.small_N_downward`
- `420 ≤ N`, `H_N - (k + 1) < 7/4`: `Ws53RegimeI.regimeI_downward_step`
- `420 ≤ N ≤ 190000`, `k ≤ H_N - 11/4`: `Ws53SmallWitnesses.medium_N_representable`
- `190000 ≤ N ≤ 2^35`, `k ≤ H_N - 11/4`: `Ws53OlsonBudget.olson_regime_representable`
- `2^35 ≤ N`, `k ≤ H_N - 11/4`: `Ws53DyadicBudget.dyadic_regime_representable`

Downward closure together with nonemptiness (`1` is representable via `{1}`) and upper boundedness
(`k ≤ ⌊H_N⌋₊`) immediately implies that the set of representable positive integers is an initial
interval `Set.Icc 1 m` for every `N ≥ 1`.
-/

@[expose] public section

namespace Erdos308Ws53Bridge

/-- Any subset of `Finset.Icc 1 N` has reciprocal sum at most `harmonic N`. -/
private lemma sum_subset_Icc_le_harmonic {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    ∑ n ∈ A, (1 : ℚ) / n ≤ (harmonic N : ℚ) := by
  have h1 : ∑ n ∈ A, (1 : ℚ) / n ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℚ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => by positivity
  have h2 : ∑ n ∈ Finset.Icc 1 N, (1 : ℚ) / n = (harmonic N : ℚ) := by
    rw [harmonic_eq_sum_Icc]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [one_div]
  linarith

/-- Downward closure for representability of positive integers: for every `N ≥ 1` and `k ≥ 1`,
if `k + 1` is representable as a sum of distinct unit fractions with denominators in `{1, ..., N}`,
then so is `k`. -/
theorem downward_closure (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hrep : ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = ((k + 1 : ℕ) : ℚ)) :
    ∃ B ⊆ Finset.Icc 1 N, ∑ n ∈ B, (1 : ℚ) / n = (k : ℚ) := by
  by_cases hN_small : N < 420
  · exact Erdos308Ws53SmallWitnesses.small_N_downward N k hN hN_small hk hrep
  · have hN420 : 420 ≤ N := not_lt.mp hN_small
    by_cases hgap : (harmonic N : ℚ) - ((k + 1 : ℕ) : ℚ) < (7 : ℚ) / 4
    · rcases hrep with ⟨A, hA, hAsum⟩
      exact Erdos308Ws53RegimeI.regimeI_downward_step N k hN420 A hA hAsum hgap
    · have hk_q : (k : ℚ) ≤ (harmonic N : ℚ) - (11 : ℚ) / 4 := by
        push_cast at hgap
        linarith
      have hk_r : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4 := by
        have hcast : ((k : ℚ) : ℝ) ≤ (((harmonic N : ℚ) - (11 : ℚ) / 4 : ℚ) : ℝ) :=
          Rat.cast_le.mpr hk_q
        simpa using hcast
      by_cases hN_med : N ≤ 190000
      · exact Erdos308Ws53SmallWitnesses.medium_N_representable N k hN420 hN_med hk hk_q
      · by_cases hN_olson : N ≤ 2 ^ 35
        · exact Erdos308Ws53OlsonBudget.olson_regime_representable N k (by omega) hN_olson hk hk_r
        · exact Erdos308Ws53DyadicBudget.dyadic_regime_representable N k (by omega) hk hk_r

/-- For every `N ≥ 1`, the set of representable positive integers is `Set.Icc 1 m` for some `m`. -/
theorem erdos_308_all_N :
    ∀ N : ℕ, N ≥ 1 → ∃ m, {k : ℕ | 0 < k ∧ ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ)} =
      Set.Icc 1 m := by
  intro N hN
  let S : Set ℕ := {k : ℕ | 0 < k ∧ ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ)}
  have h1_mem : 1 ∈ S := by
    refine ⟨Nat.one_pos, {1}, ?_, by simp⟩
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddAbove S := by
    refine ⟨⌊(harmonic N : ℚ)⌋₊, ?_⟩
    intro k hk
    rcases hk with ⟨_, A, hA, hAsum⟩
    have hle : (k : ℚ) ≤ (harmonic N : ℚ) := by
      rw [← hAsum]
      exact sum_subset_Icc_le_harmonic hA
    exact Nat.le_floor hle
  let m : ℕ := sSup S
  have hm_mem : m ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hdown : ∀ d : ℕ, 1 ≤ m - d → m - d ∈ S := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hm_mem
    | succ d ih =>
      intro hpos
      have hsucc_pos : 1 ≤ m - d := by omega
      have hsucc_mem : m - d ∈ S := ih hsucc_pos
      have heq : m - (d + 1) + 1 = m - d := by omega
      have hrep_succ : ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = ((m - (d + 1) + 1 : ℕ) : ℚ) := by
        rw [heq]
        exact hsucc_mem.2
      exact ⟨by omega, downward_closure N (m - (d + 1)) hN hpos hrep_succ⟩
  refine ⟨m, ?_⟩
  ext k
  constructor
  · intro hk
    exact ⟨hk.1, le_csSup hS_bdd hk⟩
  · intro hk
    rcases hk with ⟨hk1, hkm⟩
    have hsub : m - (m - k) = k := Nat.sub_sub_self hkm
    have hmem := hdown (m - k) (by omega)
    rwa [hsub] at hmem

end Erdos308Ws53Bridge
