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

public import Erdos1183.Defs
import Erdos1183.Upper
import Erdos1183.Lower

@[expose] public section

open Filter

namespace Erdos1183

theorem erdos_1183.parts.iii :
    (∀ c : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c < (F n : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (F n : ℝ) < (1 + ε) ^ n := by
  refine ⟨fun c => ?_, fun ε hε => ?_⟩
  · filter_upwards [Erdos1183Lower.exists_poly_lower_bound c] with n ⟨m, hmc, hm⟩
    have hle : m ≤ F n := by
      unfold F
      refine le_csSup ⟨Fintype.card (Finset (Fin n)), fun k hk => ?_⟩ hm
      obtain ⟨ℱ, h, -⟩ := hk fun _ => true
      exact h.trans (Finset.card_le_univ ℱ)
    exact hmc.trans_le (Nat.cast_le.mpr hle)
  · filter_upwards [Erdos1183Upper.exists_coloring_card_lt ε hε] with n ⟨col, hcol⟩
    unfold F
    have hne : {m : ℕ | ∀ c : Finset (Fin n) → Bool, ∃ ℱ : Finset (Finset (Fin n)),
        m ≤ ℱ.card ∧ IsMonochromatic c ℱ ∧ SupClosed (ℱ : Set (Finset (Fin n)))}.Nonempty :=
      ⟨0, fun _ => ⟨∅, Nat.zero_le _, ⟨true, fun _ h => absurd h (Finset.notMem_empty _)⟩,
        fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
    have hbdd : BddAbove {m : ℕ | ∀ c : Finset (Fin n) → Bool, ∃ ℱ : Finset (Finset (Fin n)),
        m ≤ ℱ.card ∧ IsMonochromatic c ℱ ∧ SupClosed (ℱ : Set (Finset (Fin n)))} :=
      ⟨Fintype.card (Finset (Fin n)), fun m hm => by
        obtain ⟨ℱ, h, -⟩ := hm fun _ => true
        exact h.trans (Finset.card_le_univ ℱ)⟩
    have hmem := Nat.sSup_mem hne hbdd
    obtain ⟨ℱ, hF_le, hmono, hsup⟩ := hmem col
    exact (Nat.cast_le.mpr hF_le).trans_lt (hcol ℱ hmono hsup)

end Erdos1183
