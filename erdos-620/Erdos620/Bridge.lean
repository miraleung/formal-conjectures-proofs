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
public import Erdos620.UpperAssembly
public import Erdos620.AEKSSplit
public import Erdos620.AEKSIndSet

/-!
# Final Assembly Bridge for Erdős Problem 620

Combines the matching asymptotic bounds for the Erdős–Rogers function $f_{3,4}(n)$:
- Upper bound: `Erdos620.Upper.erdos_620_upper` (Morris–Sahasrabudhe–Verstraëte [MSV26]).
- Lower bound: `Erdos620.AEKS.erdos_620_lower_of_triMass_bound` instantiated with
  `Erdos620.AEKS.triMass_le_of_isMaxPotF` ($r = 4$ case of the Ajtai–Erdős–Komlós–Szemerédi
  independence bound).

Together these yield $f(n) = \Theta(\sqrt{n \log n})$.
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos620.Bridge

/-- Matching lower bound for Erdős Problem 620: every $K_4$-free graph on $n$ vertices
contains an induced triangle-free subgraph on at least $c \sqrt{n \log n}$ vertices. -/
theorem erdos_620_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        ∃ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 ∧
          c * Real.sqrt ((n : ℝ) * Real.log n) ≤ (S.card : ℝ) :=
  Erdos620.AEKS.erdos_620_lower_of_triMass_bound
    (B := Erdos620.AEKS.C_tri (16 * (4 : ℝ) ^ (2 : ℕ)))
    Erdos620.AEKS.C_tri_nonneg
    (fun H _ w hKr hw => Erdos620.AEKS.triMass_le_of_isMaxPotF (by decide) H w hKr hw)

/-- Combines the upper and lower bounds into `(fun n => (f' n : ℝ)) =Θ[atTop] (fun n => √(n log n))`
for any function `f' : ℕ → ℕ` satisfying the defining upper and lower bounds of `Erdos620.f`. -/
theorem erdos_620_isTheta (f' : ℕ → ℕ)
    (h_le : ∀ n (G : SimpleGraph (Fin n)) (M : ℕ), G.CliqueFree 4 →
      (∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 → S.card ≤ M) → f' n ≤ M)
    (h_ge : ∀ n (m : ℕ), (∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 ∧ m ≤ S.card) → m ≤ f' n) :
    (fun n : ℕ => (f' n : ℝ)) =Θ[atTop]
      (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n)) := by
  constructor
  · -- Upper bound: O(√(n log n))
    obtain ⟨C, hCpos, hEv⟩ := Erdos620.Upper.erdos_620_upper
    rw [isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [hEv] with n hn
    obtain ⟨G, hK4, hTri⟩ := hn
    set B : ℝ := C * Real.sqrt ((n : ℝ) * Real.log n)
    have hB_nn : 0 ≤ B := mul_nonneg hCpos.le (Real.sqrt_nonneg _)
    have hM : ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 →
        S.card ≤ Nat.floor B := fun S hS => Nat.le_floor (hTri S hS)
    have hf_le : f' n ≤ Nat.floor B := h_le n G (Nat.floor B) hK4 hM
    have hf_real : (f' n : ℝ) ≤ B :=
      le_trans (Nat.cast_le.mpr hf_le) (Nat.floor_le hB_nn)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hf_real
  · -- Lower bound: Ω(√(n log n))
    obtain ⟨c, hcpos, hEv⟩ := erdos_620_lower
    rw [isBigO_iff]
    refine ⟨c⁻¹, ?_⟩
    filter_upwards [hEv] with n hn
    set B : ℝ := c * Real.sqrt ((n : ℝ) * Real.log n)
    have hm : ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        ∃ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 ∧ Nat.ceil B ≤ S.card := by
      intro G hK4
      obtain ⟨S, hS, hcard⟩ := hn G hK4
      exact ⟨S, hS, Nat.ceil_le.mpr hcard⟩
    have hf_ge : Nat.ceil B ≤ f' n := h_ge n (Nat.ceil B) hm
    have hB_le : B ≤ (f' n : ℝ) :=
      le_trans (Nat.le_ceil B) (Nat.cast_le.mpr hf_ge)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hmul : c⁻¹ * B ≤ c⁻¹ * (f' n : ℝ) :=
      mul_le_mul_of_nonneg_left hB_le (inv_nonneg.mpr hcpos.le)
    have hcancel : c⁻¹ * B = Real.sqrt ((n : ℝ) * Real.log n) := by
      dsimp [B]
      rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    linarith

end Erdos620.Bridge
