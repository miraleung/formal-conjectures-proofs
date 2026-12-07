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
public import Erdos390.Stage4ShellsCore
public import Erdos390.Stage4ShellsBin

@[expose] public section

/-!
# Stage 4.2 Micro-Shell Bridge (`Peel + Core + Bin + Cert → Stage4ShellsProp`)

Cert-independent and Peel-abstracted glue layer for `Erdos390Stage4Shells`:
1. Verbatim target statement `Stage4ShellsTarget` (matching `Erdos390Stage4PackGlue.Stage4ShellsProp`
   without importing `Erdos390Stage4PackGlue`) and profile band-to-bound helpers (`profile_bounds_of_bands`,
   `peeled_residual_band_bounds`).
2. Additive `Peel + Bin` combination theorem `combine_peel_and_bin` requiring zero disjointness proof
   between `Ω_peel` and `Ω_bin` (`C_peel + C_bin ≤ 20000`).
3. Partial `2 × 2` symmetric-partner block inverse (`partialBlock2x2Linear`,
   `partialBlock2x2InvLinear`), 2-step preconditioned Neumann operator `A₂ = (I + K) B_inv` with
   `I - A₂ M = K²`, approximation-based contraction bound `sq_contraction_of_approx`, and
   `solve_on_U_good`.
4. Sorted strict-max tuple family `sortedStrictTuples` with exact closed-form `finMarginal`,
   `marginal`, diagonal and off-diagonal `tupleGram` identities in terms of
   `Erdos390Stage4ShellsBin.ordConv`, plus pointwise baseline weight bounds.
5. Master cell-certificate structure `ShellCellCert` and assembly theorem
   `stage4_shells_of_peel_and_cert`.
-/

namespace Erdos390Stage4ShellsBridge

open Erdos390Stage4ShellsCore
open Erdos390Stage4ShellsBin

/-! ### Section 1: Verbatim `Stage4ShellsTarget` and Profile Band Bounds -/

/-- Exact combinatorial micro-shell decomposition contract (verbatim copy of
`Erdos390Stage4PackGlue.Stage4ShellsProp`). -/
def Stage4ShellsTarget : Prop :=
  ∃ T_min : ℕ, ∀ (T0 T A B k_split : ℕ) (R : ℕ → ℝ),
    T_min ≤ T0 →
    75 * T0 / 100 ≤ T → T ≤ T0 + 13 →
    6 * T0 / 100 - 2 ≤ A → A ≤ 6 * T0 / 100 + 2 →
    65 * T0 / 100 - 2 ≤ B → B ≤ 65 * T0 / 100 + 2 →
    35 * T0 / 100 - 2 ≤ k_split → k_split ≤ 35 * T0 / 100 + 2 →
    (∀ k, A ≤ k → k < k_split →
      let b : ℝ := (k : ℝ) / (T0 : ℝ)
      |(k : ℝ) * R k - (1 - b / (1 - b))| ≤ (55 / 1000 : ℝ) * (b / (1 - b)) + (6 / 1000 : ℝ)) →
    (∀ k, k_split ≤ k → k ≤ k_split + 7 →
      (24 / 100 : ℝ) ≤ (k : ℝ) * R k ∧ (k : ℝ) * R k ≤ (101 / 100 : ℝ)) →
    (∀ k, k_split + 7 < k → k ≤ B →
      |(k : ℝ) * R k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ)) →
    ∃ (Ω : Finset (List ℕ × ℕ)) (W : (List ℕ × ℕ) → ℝ),
      (∀ t ∈ Ω, 1 ≤ t.1.length ∧ t.1.length ≤ 4 ∧
        (∀ s ∈ t.1, A ≤ s ∧ s < t.2) ∧
        A ≤ t.2 ∧ t.2 ≤ B ∧ 25 * T0 / 100 ≤ t.2 ∧ t.1.sum + t.2 = T) ∧
      (∀ t ∈ Ω, 0 ≤ W t ∧ W t ≤ 20000 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) ∧
      (∀ k ∈ Finset.Icc A B,
        (∑ t ∈ Ω, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W t) = R k) ∧
      (∀ j ∈ Finset.Icc A B, (∃ t ∈ Ω, t.2 = j) →
        (1 / 1000 : ℝ) * R j ≤ ∑ t ∈ Ω.filter (fun t => t.2 = j), W t)

/-- From the three band hypotheses of `Stage4ShellsTarget`, derive uniform positivity, lower bound
`24/100 ≤ k * R k`, and upper bound `k * R k ≤ 102/100` on all of `Finset.Icc A B`. -/
theorem profile_bounds_of_bands {T0 A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hband1 : ∀ k, A ≤ k → k < k_split →
      let b : ℝ := (k : ℝ) / (T0 : ℝ)
      |(k : ℝ) * R k - (1 - b / (1 - b))| ≤ (55 / 1000 : ℝ) * (b / (1 - b)) + (6 / 1000 : ℝ))
    (htrans : ∀ k, k_split ≤ k → k ≤ k_split + 7 →
      (24 / 100 : ℝ) ≤ (k : ℝ) * R k ∧ (k : ℝ) * R k ≤ (101 / 100 : ℝ))
    (hband2 : ∀ k, k_split + 7 < k → k ≤ B →
      |(k : ℝ) * R k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ)) :
    ∀ k ∈ Finset.Icc A B,
      (24 / 100 : ℝ) ≤ (k : ℝ) * R k ∧ 0 ≤ R k ∧ (k : ℝ) * R k ≤ (102 / 100 : ℝ) := by
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hAk, hkB⟩
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo_hi : (24 / 100 : ℝ) ≤ (k : ℝ) * R k ∧ (k : ℝ) * R k ≤ (102 / 100 : ℝ) := by
    by_cases h1 : k < k_split
    · have hb := hband1 k hAk h1
      dsimp only at hb
      set b : ℝ := (k : ℝ) / (T0 : ℝ)
      have hb_nn : 0 ≤ b := div_nonneg (Nat.cast_nonneg k) hT0_pos.le
      have hk_le : 100 * k ≤ 36 * T0 := by omega
      have hb_le : b ≤ 36 / 100 := by
        rw [div_le_iff₀ hT0_pos]
        have : (100 : ℝ) * (k : ℝ) ≤ 36 * (T0 : ℝ) := by exact_mod_cast hk_le
        linarith
      have h1mb_pos : 0 < 1 - b := by linarith
      have hratio_nn : 0 ≤ b / (1 - b) := div_nonneg hb_nn h1mb_pos.le
      have hratio_le : b / (1 - b) ≤ 9 / 16 := by
        rw [div_le_iff₀ h1mb_pos]
        linarith
      have ⟨hlo, hhi⟩ := abs_le.mp hb
      constructor <;> linarith
    · by_cases h2 : k ≤ k_split + 7
      · have ⟨hlo, hhi⟩ := htrans k (by omega) h2
        exact ⟨hlo, by linarith⟩
      · have hb := hband2 k (by omega) hkB
        have ⟨hlo, hhi⟩ := abs_le.mp hb
        constructor <;> linarith
  refine ⟨hlo_hi.1, ?_, hlo_hi.2⟩
  have hprod_nn : 0 ≤ (k : ℝ) * R k := by linarith [hlo_hi.1]
  exact nonneg_of_mul_nonneg_right hprod_nn hk_pos

/-- Propagate band bounds and nonnegativity from `R` to the peeled residual `R'` on `U'`. -/
theorem peeled_residual_band_bounds {T0 A B k_split : ℕ} {U' : Finset ℕ} {R R' : ℕ → ℝ}
    (hT0 : 50000 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hU'_sub : U' ⊆ Finset.Icc A B)
    (hband1 : ∀ k, A ≤ k → k < k_split →
      let b : ℝ := (k : ℝ) / (T0 : ℝ)
      |(k : ℝ) * R k - (1 - b / (1 - b))| ≤ (55 / 1000 : ℝ) * (b / (1 - b)) + (6 / 1000 : ℝ))
    (htrans : ∀ k, k_split ≤ k → k ≤ k_split + 7 →
      (24 / 100 : ℝ) ≤ (k : ℝ) * R k ∧ (k : ℝ) * R k ≤ (101 / 100 : ℝ))
    (hband2 : ∀ k, k_split + 7 < k → k ≤ B →
      |(k : ℝ) * R k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ))
    (hshift : ∀ k ∈ U', 0 ≤ R k - R' k ∧ (k : ℝ) * (R k - R' k) ≤ 250 / (T0 : ℝ)) :
    (∀ k ∈ U', 0 ≤ R' k ∧ R' k ≤ R k) ∧
    (∀ k ∈ U', k < k_split →
      let b : ℝ := (k : ℝ) / (T0 : ℝ)
      |(k : ℝ) * R' k - (1 - b / (1 - b))| ≤
        (55 / 1000 : ℝ) * (b / (1 - b)) + (6 / 1000 : ℝ) + 250 / (T0 : ℝ)) ∧
    (∀ k ∈ U', k_split + 7 < k →
      |(k : ℝ) * R' k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ) + 250 / (T0 : ℝ)) := by
  have hprof := profile_bounds_of_bands hT0 hA_lo hks_hi hband1 htrans hband2
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have h250 : 250 / (T0 : ℝ) ≤ 5 / 1000 := by
    rw [div_le_iff₀ hT0_pos]
    have : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
    linarith
  refine ⟨fun k hk => ?_, fun k hk hlt => ?_, fun k hk hgt => ?_⟩
  · have hk_Icc := hU'_sub hk
    rcases Finset.mem_Icc.mp hk_Icc with ⟨hAk, _⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have ⟨hlo, _, _⟩ := hprof k hk_Icc
    have ⟨hd_nn, hd_le⟩ := hshift k hk
    have hkR'_nn : 0 ≤ (k : ℝ) * R' k := by
      have : (k : ℝ) * R' k = (k : ℝ) * R k - (k : ℝ) * (R k - R' k) := by ring
      linarith
    exact ⟨nonneg_of_mul_nonneg_right hkR'_nn hk_pos, by linarith⟩
  · have hk_Icc := hU'_sub hk
    rcases Finset.mem_Icc.mp hk_Icc with ⟨hAk, _⟩
    have hb := hband1 k hAk hlt
    dsimp only at hb ⊢
    have ⟨hd_nn, hd_le⟩ := hshift k hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiff_abs : |(k : ℝ) * R' k - (k : ℝ) * R k| ≤ 250 / (T0 : ℝ) := by
      have hneg : (k : ℝ) * R' k - (k : ℝ) * R k = -((k : ℝ) * (R k - R' k)) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (mul_nonneg hk_nn hd_nn)]
      exact hd_le
    set c : ℝ := 1 - ((k : ℝ) / (T0 : ℝ)) / (1 - (k : ℝ) / (T0 : ℝ))
    have htri : |(k : ℝ) * R' k - c| ≤
        |(k : ℝ) * R' k - (k : ℝ) * R k| + |(k : ℝ) * R k - c| := by
      have heq : (k : ℝ) * R' k - c =
          ((k : ℝ) * R' k - (k : ℝ) * R k) + ((k : ℝ) * R k - c) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  · have hk_Icc := hU'_sub hk
    rcases Finset.mem_Icc.mp hk_Icc with ⟨_, hkB⟩
    have hb := hband2 k hgt hkB
    have ⟨hd_nn, hd_le⟩ := hshift k hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiff_abs : |(k : ℝ) * R' k - (k : ℝ) * R k| ≤ 250 / (T0 : ℝ) := by
      have hneg : (k : ℝ) * R' k - (k : ℝ) * R k = -((k : ℝ) * (R k - R' k)) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (mul_nonneg hk_nn hd_nn)]
      exact hd_le
    have htri : |(k : ℝ) * R' k - (9875 / 10000 : ℝ)| ≤
        |(k : ℝ) * R' k - (k : ℝ) * R k| + |(k : ℝ) * R k - (9875 / 10000 : ℝ)| := by
      have heq : (k : ℝ) * R' k - (9875 / 10000 : ℝ) =
          ((k : ℝ) * R' k - (k : ℝ) * R k) + ((k : ℝ) * R k - (9875 / 10000 : ℝ)) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith

/-! ### Section 2: Additive `Peel + Bin` Combination Theorem -/

/-- Additive combination of two tuple weight functions on `Ω_peel ∪ Ω_bin`, avoiding any
disjointness requirement between `Ω_peel` and `Ω_bin`. -/
def combinedWeight (Ω_peel Ω_bin : Finset (List ℕ × ℕ))
    (W_peel W_bin : (List ℕ × ℕ) → ℝ) (t : List ℕ × ℕ) : ℝ :=
  (if t ∈ Ω_peel then W_peel t else 0) + (if t ∈ Ω_bin then W_bin t else 0)

lemma marginal_union_combinedWeight (Ω_peel Ω_bin : Finset (List ℕ × ℕ))
    (W_peel W_bin : (List ℕ × ℕ) → ℝ) (k : ℕ) :
    marginal (Ω_peel ∪ Ω_bin) (combinedWeight Ω_peel Ω_bin W_peel W_bin) k =
      marginal Ω_peel W_peel k + marginal Ω_bin W_bin k := by
  unfold marginal combinedWeight
  have hsplit :
      ∑ t ∈ Ω_peel ∪ Ω_bin, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) *
        ((if t ∈ Ω_peel then W_peel t else 0) + (if t ∈ Ω_bin then W_bin t else 0)) =
      (∑ t ∈ Ω_peel ∪ Ω_bin,
        if t ∈ Ω_peel then ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W_peel t
        else 0) +
      (∑ t ∈ Ω_peel ∪ Ω_bin,
        if t ∈ Ω_bin then ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W_bin t
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have h1 :
      ∑ t ∈ Ω_peel ∪ Ω_bin,
        (if t ∈ Ω_peel then ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W_peel t
         else 0) =
      ∑ t ∈ Ω_peel, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W_peel t := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp
  have h2 :
      ∑ t ∈ Ω_peel ∪ Ω_bin,
        (if t ∈ Ω_bin then ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W_bin t
         else 0) =
      ∑ t ∈ Ω_bin, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W_bin t := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp
  rw [h1, h2]

lemma finMarginal_union_combinedWeight (Ω_peel Ω_bin : Finset (List ℕ × ℕ))
    (W_peel W_bin : (List ℕ × ℕ) → ℝ) (j : ℕ) :
    finMarginal (Ω_peel ∪ Ω_bin) (combinedWeight Ω_peel Ω_bin W_peel W_bin) j =
      finMarginal Ω_peel W_peel j + finMarginal Ω_bin W_bin j := by
  unfold finMarginal combinedWeight
  rw [Finset.sum_add_distrib]
  have h1 :
      ∑ t ∈ (Ω_peel ∪ Ω_bin).filter (fun t => t.2 = j), (if t ∈ Ω_peel then W_peel t else 0) =
      ∑ t ∈ Ω_peel.filter (fun t => t.2 = j), W_peel t := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have h2 :
      ∑ t ∈ (Ω_peel ∪ Ω_bin).filter (fun t => t.2 = j), (if t ∈ Ω_bin then W_bin t else 0) =
      ∑ t ∈ Ω_bin.filter (fun t => t.2 = j), W_bin t := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  rw [h1, h2]

/-- Combine a peeling solution `(Ω_peel, W_peel)` on `S_bad` and a bin solution `(Ω_bin, W_bin)` on
`U_good = Icc A B \ S_bad` into a full solution satisfying all four conjuncts of
`Stage4ShellsTarget`. -/
theorem combine_peel_and_bin {T0 T A B fin_cut : ℕ} {R : ℕ → ℝ}
    {S_bad : Finset ℕ} {Ω_peel Ω_bin : Finset (List ℕ × ℕ)}
    {W_peel W_bin : (List ℕ × ℕ) → ℝ} {C_peel C_bin : ℝ}
    (hT0_pos : 0 < T0)
    (_hfin_cut : 25 * T0 / 100 ≤ fin_cut)
    (hC_sum : C_peel + C_bin ≤ 20000)
    (hC_peel_nn : 0 ≤ C_peel) (hC_bin_nn : 0 ≤ C_bin)
    (hpeel_supp : ∀ t ∈ Ω_peel, 1 ≤ t.1.length ∧ t.1.length ≤ 4 ∧
      (∀ s ∈ t.1, A ≤ s ∧ s < t.2) ∧
      A ≤ t.2 ∧ t.2 ≤ B ∧ 25 * T0 / 100 ≤ t.2 ∧ t.1.sum + t.2 = T)
    (hpeel_W : ∀ t ∈ Ω_peel,
      0 ≤ W_peel t ∧ W_peel t ≤ C_peel * (T0 : ℝ) ^ (-(t.1.length : ℤ)))
    (hpeel_bad : ∀ k ∈ S_bad, marginal Ω_peel W_peel k = R k)
    (hpeel_fin_bad : ∀ j ∈ S_bad, (∃ t ∈ Ω_peel, t.2 = j) →
      (1 / 1000 : ℝ) * R j ≤ finMarginal Ω_peel W_peel j)
    (hpeel_fin_good : ∀ t ∈ Ω_peel, t.2 ∈ Finset.Icc A B \ S_bad → fin_cut ≤ t.2)
    (hbin_sub : Ω_bin ⊆ strictTuples T0 T (Finset.Icc A B \ S_bad))
    (hbin_fin_ge : ∀ t ∈ Ω_bin, fin_cut ≤ t.2)
    (hbin_W : ∀ t ∈ Ω_bin,
      0 ≤ W_bin t ∧ W_bin t ≤ C_bin * (T0 : ℝ) ^ (-(t.1.length : ℤ)))
    (hbin_marg : ∀ k ∈ Finset.Icc A B \ S_bad,
      marginal Ω_bin W_bin k = R k - marginal Ω_peel W_peel k)
    (hbin_fin_good : ∀ j ∈ Finset.Icc A B \ S_bad, fin_cut ≤ j →
      (1 / 1000 : ℝ) * R j ≤ finMarginal Ω_bin W_bin j) :
    let Ω := Ω_peel ∪ Ω_bin
    let W := combinedWeight Ω_peel Ω_bin W_peel W_bin
    (∀ t ∈ Ω, 1 ≤ t.1.length ∧ t.1.length ≤ 4 ∧
      (∀ s ∈ t.1, A ≤ s ∧ s < t.2) ∧
      A ≤ t.2 ∧ t.2 ≤ B ∧ 25 * T0 / 100 ≤ t.2 ∧ t.1.sum + t.2 = T) ∧
    (∀ t ∈ Ω, 0 ≤ W t ∧ W t ≤ 20000 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) ∧
    (∀ k ∈ Finset.Icc A B,
      (∑ t ∈ Ω, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W t) = R k) ∧
    (∀ j ∈ Finset.Icc A B, (∃ t ∈ Ω, t.2 = j) →
      (1 / 1000 : ℝ) * R j ≤ ∑ t ∈ Ω.filter (fun t => t.2 = j), W t) := by
  have hT0_rpos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr hT0_pos
  have hpow_nn : ∀ m : ℕ, (0 : ℝ) ≤ (T0 : ℝ) ^ (-(m : ℤ)) := fun m =>
    zpow_nonneg hT0_rpos.le _
  have hbin_zero_bad : ∀ k ∈ S_bad, marginal Ω_bin W_bin k = 0 := by
    intro k hk
    unfold marginal
    refine Finset.sum_eq_zero fun t ht => ?_
    have ⟨_, _, hmid, hfin, _, _⟩ := mem_strictTuples.mp (hbin_sub ht)
    have hnot_mid : k ∉ t.1 := fun hmem => (Finset.mem_sdiff.mp (hmid k hmem).1).2 hk
    have hnot_fin : t.2 ≠ k := fun heq => (Finset.mem_sdiff.mp hfin).2 (heq ▸ hk)
    rw [List.count_eq_zero.mpr hnot_mid, ite_eq_right hnot_fin]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with hp | hb
    · exact hpeel_supp t hp
    · have ⟨h1, h4, hmid, hfin, h25, hsum⟩ := mem_strictTuples.mp (hbin_sub hb)
      have hfin_Icc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hfin).1
      refine ⟨h1, h4, fun s hs => ?_, hfin_Icc.1, hfin_Icc.2, h25, hsum⟩
      exact ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hmid s hs).1).1).1, (hmid s hs).2⟩
  · intro t ht
    dsimp only [combinedWeight]
    have hp_nn : 0 ≤ if t ∈ Ω_peel then W_peel t else 0 := by
      split_ifs with h
      · exact (hpeel_W t h).1
      · exact le_rfl
    have hb_nn : 0 ≤ if t ∈ Ω_bin then W_bin t else 0 := by
      split_ifs with h
      · exact (hbin_W t h).1
      · exact le_rfl
    have hp_le : (if t ∈ Ω_peel then W_peel t else 0) ≤
        C_peel * (T0 : ℝ) ^ (-(t.1.length : ℤ)) := by
      split_ifs with h
      · exact (hpeel_W t h).2
      · exact mul_nonneg hC_peel_nn (hpow_nn t.1.length)
    have hb_le : (if t ∈ Ω_bin then W_bin t else 0) ≤
        C_bin * (T0 : ℝ) ^ (-(t.1.length : ℤ)) := by
      split_ifs with h
      · exact (hbin_W t h).2
      · exact mul_nonneg hC_bin_nn (hpow_nn t.1.length)
    refine ⟨add_nonneg hp_nn hb_nn, ?_⟩
    calc (if t ∈ Ω_peel then W_peel t else 0) + (if t ∈ Ω_bin then W_bin t else 0)
        ≤ C_peel * (T0 : ℝ) ^ (-(t.1.length : ℤ)) +
            C_bin * (T0 : ℝ) ^ (-(t.1.length : ℤ)) := add_le_add hp_le hb_le
      _ = (C_peel + C_bin) * (T0 : ℝ) ^ (-(t.1.length : ℤ)) := by ring
      _ ≤ 20000 * (T0 : ℝ) ^ (-(t.1.length : ℤ)) :=
          mul_le_mul_of_nonneg_right hC_sum (hpow_nn t.1.length)
  · intro k hk
    change marginal (Ω_peel ∪ Ω_bin) (combinedWeight Ω_peel Ω_bin W_peel W_bin) k = R k
    rw [marginal_union_combinedWeight]
    by_cases hbad : k ∈ S_bad
    · rw [hpeel_bad k hbad, hbin_zero_bad k hbad, add_zero]
    · have hgood : k ∈ Finset.Icc A B \ S_bad := Finset.mem_sdiff.mpr ⟨hk, hbad⟩
      rw [hbin_marg k hgood]
      ring
  · intro j hj ⟨t₀, ht₀, ht₀_eq⟩
    change (1 / 1000 : ℝ) * R j ≤
      finMarginal (Ω_peel ∪ Ω_bin) (combinedWeight Ω_peel Ω_bin W_peel W_bin) j
    rw [finMarginal_union_combinedWeight]
    have hpeel_fin_nn : 0 ≤ finMarginal Ω_peel W_peel j :=
      Finset.sum_nonneg fun t ht => (hpeel_W t (Finset.mem_filter.mp ht).1).1
    have hbin_fin_nn : 0 ≤ finMarginal Ω_bin W_bin j :=
      Finset.sum_nonneg fun t ht => (hbin_W t (Finset.mem_filter.mp ht).1).1
    by_cases hbad : j ∈ S_bad
    · have ht₀_peel : t₀ ∈ Ω_peel := by
        rcases Finset.mem_union.mp ht₀ with hp | hb
        · exact hp
        · have hfin := (mem_strictTuples.mp (hbin_sub hb)).2.2.2.1
          rw [ht₀_eq] at hfin
          exact ((Finset.mem_sdiff.mp hfin).2 hbad).elim
      have h1 := hpeel_fin_bad j hbad ⟨t₀, ht₀_peel, ht₀_eq⟩
      linarith
    · have hgood : j ∈ Finset.Icc A B \ S_bad := Finset.mem_sdiff.mpr ⟨hj, hbad⟩
      have hj_ge : fin_cut ≤ j := by
        rcases Finset.mem_union.mp ht₀ with hp | hb
        · rw [← ht₀_eq] at hgood ⊢
          exact hpeel_fin_good t₀ hp hgood
        · rw [← ht₀_eq]
          exact hbin_fin_ge t₀ hb
      have h1 := hbin_fin_good j hgood hj_ge
      linarith

/-! ### Section 3: Partial `2 × 2` Block Inverse, 2-Step Preconditioner, and Good-Set Solver -/

/-- Partial `2 × 2` symmetric-partner block operator on an arbitrary finite set `U'`:
uses `d k * x k + c k * x (T - k)` when `T - k ∈ U'`, and `d k * x k` otherwise. -/
noncomputable def partialBlock2x2Linear (T : ℕ) (U' : Finset ℕ) (d c : ℕ → ℝ) :
    (U' → ℝ) →ₗ[ℝ] (U' → ℝ) where
  toFun x k := d k.1 * x k + (if h : T - k.1 ∈ U' then c k.1 * x ⟨T - k.1, h⟩ else 0)
  map_add' x y := by
    ext k
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Exact closed-form inverse of `partialBlock2x2Linear` on `U'`. -/
noncomputable def partialBlock2x2InvLinear (T : ℕ) (U' : Finset ℕ) (d c : ℕ → ℝ) :
    (U' → ℝ) →ₗ[ℝ] (U' → ℝ) where
  toFun x k :=
    if h : T - k.1 ∈ U' then
      (d (T - k.1) * x k - c k.1 * x ⟨T - k.1, h⟩) /
        (d k.1 * d (T - k.1) - c k.1 * c (T - k.1))
    else
      x k / d k.1
  map_add' x y := by
    ext k
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem partialBlock2x2Linear_comp_inv (T : ℕ) (U' : Finset ℕ)
    (hle : ∀ k ∈ U', k ≤ T) (d c : ℕ → ℝ)
    (hd_ne : ∀ k ∈ U', T - k ∉ U' → d k ≠ 0)
    (hdet : ∀ k ∈ U', T - k ∈ U' → d k * d (T - k) - c k * c (T - k) ≠ 0) :
    (partialBlock2x2Linear T U' d c).comp (partialBlock2x2InvLinear T U' d c) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext ⟨k, hk⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, partialBlock2x2Linear,
    partialBlock2x2InvLinear, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hTk : T - k ∈ U'
  · have hinv : T - (T - k) = k := Nat.sub_sub_self (hle k hk)
    simp only [dite_eq_left hTk, hinv, dite_eq_left hk]
    have hdetk := hdet k hk hTk
    have hdet' : d (T - k) * d k - c (T - k) * c k = d k * d (T - k) - c k * c (T - k) := by ring
    rw [hdet']
    field_simp [hdetk]
    ring
  · simp only [dite_eq_right hTk, add_zero]
    have hdk := hd_ne k hk hTk
    field_simp [hdk]

theorem partialBlock2x2InvLinear_comp (T : ℕ) (U' : Finset ℕ)
    (hle : ∀ k ∈ U', k ≤ T) (d c : ℕ → ℝ)
    (hd_ne : ∀ k ∈ U', T - k ∉ U' → d k ≠ 0)
    (hdet : ∀ k ∈ U', T - k ∈ U' → d k * d (T - k) - c k * c (T - k) ≠ 0) :
    (partialBlock2x2InvLinear T U' d c).comp (partialBlock2x2Linear T U' d c) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext ⟨k, hk⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, partialBlock2x2Linear,
    partialBlock2x2InvLinear, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hTk : T - k ∈ U'
  · have hinv : T - (T - k) = k := Nat.sub_sub_self (hle k hk)
    simp only [dite_eq_left hTk, hinv, dite_eq_left hk]
    rw [div_eq_iff (hdet k hk hTk)]
    ring
  · simp only [dite_eq_right hTk, add_zero]
    have hdk := hd_ne k hk hTk
    field_simp [hdk]

/-- Two-step preconditioned Neumann preconditioner `A₂ = (I + K) ∘ B_inv` where
`K = I - B_inv ∘ M_op`. -/
def twoStepPrecond {ι : Type*} (M_op B_inv : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (LinearMap.id + (LinearMap.id - B_inv.comp M_op)).comp B_inv

lemma id_sub_twoStepPrecond_comp {ι : Type*} (M_op B_inv : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    LinearMap.id - (twoStepPrecond M_op B_inv).comp M_op =
      (LinearMap.id - B_inv.comp M_op).comp (LinearMap.id - B_inv.comp M_op) := by
  apply LinearMap.ext
  intro v
  simp only [twoStepPrecond, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_sub]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Weighted operator-norm square contraction from an approximating operator `K₀`:
if `‖K₀²‖_w ≤ θ₀`, `‖K₀‖_w ≤ M₀`, and `‖K - K₀‖_w ≤ ε`, then
`‖K²‖_w ≤ θ₀ + ε * (2 * M₀ + ε)`. -/
theorem sq_contraction_of_approx {ι : Type*} (w : ι → ℝ)
    (K K₀ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {θ₀ M₀ ε : ℝ}
    (_hθ0 : 0 ≤ θ₀) (hM0 : 0 ≤ M₀) (hε : 0 ≤ ε)
    (hK0_sq : ∀ (v : ι → ℝ) (C : ℝ), 0 ≤ C → (∀ i, |v i| ≤ C * w i) →
      ∀ i, |K₀ (K₀ v) i| ≤ θ₀ * C * w i)
    (hK0 : ∀ (v : ι → ℝ) (C : ℝ), 0 ≤ C → (∀ i, |v i| ≤ C * w i) →
      ∀ i, |K₀ v i| ≤ M₀ * C * w i)
    (hdiff : ∀ (v : ι → ℝ) (C : ℝ), 0 ≤ C → (∀ i, |v i| ≤ C * w i) →
      ∀ i, |(K - K₀) v i| ≤ ε * C * w i)
    (v : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C * w i) (i : ι) :
    |K (K v) i| ≤ (θ₀ + ε * (2 * M₀ + ε)) * C * w i := by
  have hsplit : K (K v) i =
      K₀ (K₀ v) i + K₀ ((K - K₀) v) i + (K - K₀) (K₀ v) i + (K - K₀) ((K - K₀) v) i := by
    have hKv : K v = K₀ v + (K - K₀) v := by
      ext j; simp only [LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply]; ring
    have hK_eq : ∀ u, K u = K₀ u + (K - K₀) u := by
      intro u; ext j; simp only [LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply]; ring
    rw [hK_eq (K v), hKv, map_add, map_add]
    simp only [Pi.add_apply]
    ring
  have h1 := hK0_sq v C hC hv i
  have hdiff_v : ∀ j, |(K - K₀) v j| ≤ (ε * C) * w j := hdiff v C hC hv
  have hK0_v : ∀ j, |K₀ v j| ≤ (M₀ * C) * w j := hK0 v C hC hv
  have h2 := hK0 ((K - K₀) v) (ε * C) (mul_nonneg hε hC) hdiff_v i
  have h3 := hdiff (K₀ v) (M₀ * C) (mul_nonneg hM0 hC) hK0_v i
  have h4 := hdiff ((K - K₀) v) (ε * C) (mul_nonneg hε hC) hdiff_v i
  rw [hsplit]
  have htri : |K₀ (K₀ v) i + K₀ ((K - K₀) v) i + (K - K₀) (K₀ v) i + (K - K₀) ((K - K₀) v) i| ≤
      |K₀ (K₀ v) i| + |K₀ ((K - K₀) v) i| + |(K - K₀) (K₀ v) i| + |(K - K₀) ((K - K₀) v) i| := by
    have t1 := abs_add_le (K₀ (K₀ v) i + K₀ ((K - K₀) v) i + (K - K₀) (K₀ v) i)
      ((K - K₀) ((K - K₀) v) i)
    have t2 := abs_add_le (K₀ (K₀ v) i + K₀ ((K - K₀) v) i) ((K - K₀) (K₀ v) i)
    have t3 := abs_add_le (K₀ (K₀ v) i) (K₀ ((K - K₀) v) i)
    linarith
  have hsum : θ₀ * C * w i + M₀ * (ε * C) * w i + ε * (M₀ * C) * w i + ε * (ε * C) * w i =
      (θ₀ + ε * (2 * M₀ + ε)) * C * w i := by ring
  linarith

/-- Two-step RHS estimate from approximating operator `K₀`:
if `‖(I + K₀) u‖_w ≤ r₁`, `‖u‖_w ≤ r₀`, and `‖K - K₀‖_w ≤ ε`, then
`‖(I + K) u‖_w ≤ r₁ + ε * r₀`. -/
theorem twoStep_rhs_bound {ι : Type*} (w : ι → ℝ)
    (K K₀ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : ι → ℝ) {ε r₀ r₁ : ℝ}
    (hr0_nn : 0 ≤ r₀)
    (hdiff : ∀ (v : ι → ℝ) (C : ℝ), 0 ≤ C → (∀ i, |v i| ≤ C * w i) →
      ∀ i, |(K - K₀) v i| ≤ ε * C * w i)
    (hu : ∀ i, |u i| ≤ r₀ * w i)
    (h1 : ∀ i, |((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + K₀) u i| ≤ r₁ * w i) (i : ι) :
    |((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + K) u i| ≤ (r₁ + ε * r₀) * w i := by
  have hsplit : ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + K) u i =
      ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + K₀) u i + (K - K₀) u i := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, Pi.add_apply,
      Pi.sub_apply]
    ring
  rw [hsplit]
  have ha := h1 i
  have hb := hdiff u r₀ hr0_nn hu i
  calc |((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + K₀) u i + (K - K₀) u i|
      ≤ |((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + K₀) u i| + |(K - K₀) u i| := abs_add_le _ _
    _ ≤ r₁ * w i + ε * r₀ * w i := add_le_add ha hb
    _ = (r₁ + ε * r₀) * w i := by ring

/-- Subset variant of `finMarginal_perturbedWeight_ge` for any `Ω_bin ⊆ strictTuples T0 T U'`. -/
theorem finMarginal_perturbedWeight_ge_of_subset {T0 T : ℕ} {U' : Finset ℕ}
    {Ω_bin : Finset (List ℕ × ℕ)} (hsub : Ω_bin ⊆ strictTuples T0 T U')
    {w₀ : (List ℕ × ℕ) → ℝ} {v : ℕ → ℝ} {η : ℝ}
    (hT : 0 < T) (hη0 : 0 ≤ η)
    (hv : ∀ k ∈ U', |v k| ≤ η * shellWeight T k)
    (hw₀ : ∀ t ∈ Ω_bin, 0 ≤ w₀ t) (j : ℕ) :
    (1 - η) * finMarginal Ω_bin w₀ j ≤
      finMarginal Ω_bin (perturbedWeight w₀ v) j := by
  unfold finMarginal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht_mem := (Finset.mem_filter.mp ht).1
  exact (perturbed_weight_pos_and_le hT hη0 hv (hsub ht_mem) (hw₀ t ht_mem)).1

/-- Abstract preconditioned-Neumann solver on `U'`: produces `W_bin = perturbedWeight w₀ v`
satisfying positivity, `≤ C_bin * T0^(-len)`, exact marginal `R'`, and finishing-shell lower
bound `(1/1000) * R j` for all `j ∈ U'` with `fin_cut ≤ j`. -/
theorem solve_on_U_good {T0 T fin_cut : ℕ} {U' : Finset ℕ} {R R' : ℕ → ℝ}
    {Ω_bin : Finset (List ℕ × ℕ)} {w₀ : (List ℕ × ℕ) → ℝ}
    (A₂ : (U' → ℝ) →ₗ[ℝ] (U' → ℝ)) {θ₂ v0₂ C_w0 C_bin : ℝ}
    (hT : 0 < T) (_hT0 : 0 < T0)
    (hsub : Ω_bin ⊆ strictTuples T0 T U')
    (hw₀ : ∀ t ∈ Ω_bin, 0 ≤ w₀ t ∧ w₀ t ≤ C_w0 * (T0 : ℝ) ^ (-(t.1.length : ℤ)))
    (hθ0 : 0 ≤ θ₂) (hθ1 : θ₂ < 1) (hv0 : 0 ≤ v0₂)
    (hη_lt1 : v0₂ / (1 - θ₂) < 1)
    (hC_cap : (1 + v0₂ / (1 - θ₂)) * C_w0 ≤ C_bin)
    (hcontract : ∀ (v : U' → ℝ) (C : ℝ), 0 ≤ C →
      (∀ i : U', |v i| ≤ C * shellWeight T i.1) →
      ∀ i : U', |(v - A₂ (tupleGramLinear Ω_bin w₀ U' v)) i| ≤ θ₂ * C * shellWeight T i.1)
    (hrhs : ∀ i : U',
      |(A₂ (fun j : U' => R' j.1 - marginal Ω_bin w₀ j.1)) i| ≤ v0₂ * shellWeight T i.1)
    (hfin_margin : ∀ j ∈ U', fin_cut ≤ j →
      (1 / 1000 : ℝ) * R j ≤ (1 - v0₂ / (1 - θ₂)) * finMarginal Ω_bin w₀ j) :
    ∃ W_bin : (List ℕ × ℕ) → ℝ,
      (∀ t ∈ Ω_bin, 0 ≤ W_bin t ∧ W_bin t ≤ C_bin * (T0 : ℝ) ^ (-(t.1.length : ℤ))) ∧
      (∀ k ∈ U', marginal Ω_bin W_bin k = R' k) ∧
      (∀ j ∈ U', fin_cut ≤ j → (1 / 1000 : ℝ) * R j ≤ finMarginal Ω_bin W_bin j) := by
  set η : ℝ := v0₂ / (1 - θ₂)
  have hη0 : 0 ≤ η := div_nonneg hv0 (by linarith)
  have h1mη_nn : 0 ≤ 1 - η := by linarith
  have h1pη_nn : 0 ≤ 1 + η := by linarith
  obtain ⟨v, hv_eq, hv_bd⟩ := preconditioned_neumann_solve
    (fun i : U' => shellWeight T i.1)
    (fun i : U' => shellWeight_pos T i.1)
    (tupleGramLinear Ω_bin w₀ U') A₂
    (fun j : U' => R' j.1 - marginal Ω_bin w₀ j.1)
    hθ0 hθ1 hv0 hcontract hrhs
  refine ⟨perturbedWeight w₀ (extendByZero U' v), ?_, ?_, ?_⟩
  · intro t ht
    have hv_ext : ∀ k ∈ U', |extendByZero U' v k| ≤ η * shellWeight T k := by
      intro k hk
      simp only [extendByZero, dite_eq_left hk]
      exact hv_bd ⟨k, hk⟩
    have ⟨hlo, hhi⟩ := perturbed_weight_pos_and_le hT hη0 hv_ext (hsub ht) (hw₀ t ht).1
    have hpow_nn : (0 : ℝ) ≤ (T0 : ℝ) ^ (-(t.1.length : ℤ)) :=
      zpow_nonneg (Nat.cast_nonneg T0) _
    refine ⟨le_trans (mul_nonneg h1mη_nn (hw₀ t ht).1) hlo, ?_⟩
    calc perturbedWeight w₀ (extendByZero U' v) t
        ≤ (1 + η) * w₀ t := hhi
      _ ≤ (1 + η) * (C_w0 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) :=
          mul_le_mul_of_nonneg_left (hw₀ t ht).2 h1pη_nn
      _ = ((1 + η) * C_w0) * (T0 : ℝ) ^ (-(t.1.length : ℤ)) := by ring
      _ ≤ C_bin * (T0 : ℝ) ^ (-(t.1.length : ℤ)) :=
          mul_le_mul_of_nonneg_right hC_cap hpow_nn
  · intro k hk
    rw [marginal_perturbedWeight]
    have hgram : tupleGram Ω_bin w₀ (extendByZero U' v) k = R' k - marginal Ω_bin w₀ k := by
      have h := congrFun hv_eq ⟨k, hk⟩
      exact h
    rw [hgram]
    ring
  · intro j hj hge
    have hv_ext : ∀ k ∈ U', |extendByZero U' v k| ≤ η * shellWeight T k := by
      intro k hk
      simp only [extendByZero, dite_eq_left hk]
      exact hv_bd ⟨k, hk⟩
    have h1 := hfin_margin j hj hge
    have h2 := finMarginal_perturbedWeight_ge_of_subset hsub hT hη0 hv_ext (fun t ht => (hw₀ t ht).1) j
    exact le_trans h1 h2

/-! ### Section 4: `sortedStrictTuples` and Exact Moment Bridge to `Erdos390Stage4ShellsBin` -/

/-- Sorted strict-max tuples `(l, fin)` with `fin ∈ U'`, `fin_cut ≤ fin ≤ T`,
`l.length ∈ {1, 2, 3, 4}`, `l` sorted in `U'.filter (· < cutoff fin)`, and `l.sum = T - fin`. -/
def sortedStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ) :
    Finset (List ℕ × ℕ) :=
  (U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T)).biUnion fun fin =>
    ((Finset.Icc 1 4).biUnion fun m =>
      sortedLists (U'.filter (· < cutoff fin)) m (T - fin)).map
      ⟨fun l => (l, fin), fun _ _ h => congrArg Prod.fst h⟩

/-- Permutation-weighted product baseline weight on sorted tuples `(l, fin)`. -/
noncomputable def sortedBaselineWeight (a b : ℕ → ℕ → ℝ) (t : List ℕ × ℕ) : ℝ :=
  permWeight t.1 * (t.1.map (a t.1.length)).prod * b t.1.length t.2

lemma mem_sortedStrictTuples {T fin_cut : ℕ} {U' : Finset ℕ} {cutoff : ℕ → ℕ}
    {t : List ℕ × ℕ} :
    t ∈ sortedStrictTuples T fin_cut U' cutoff ↔
      t.2 ∈ U' ∧ fin_cut ≤ t.2 ∧ t.2 ≤ T ∧
      1 ≤ t.1.length ∧ t.1.length ≤ 4 ∧
      t.1 ∈ sortedLists (U'.filter (· < cutoff t.2)) t.1.length (T - t.2) := by
  unfold sortedStrictTuples
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨fin, ⟨hfinU, hge, hle⟩, l, ⟨m, ⟨hm1, hm4⟩, hl⟩, hpair⟩
    have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
    rcases t with ⟨l', fin'⟩
    have hpair' : l = l' ∧ fin = fin' := Prod.mk.inj hpair
    rcases hpair' with ⟨rfl, rfl⟩
    subst hlen
    exact ⟨hfinU, hge, hle, hm1, hm4, hl⟩
  · rintro ⟨hfinU, hge, hle, h1, h4, hl⟩
    exact ⟨t.2, ⟨hfinU, hge, hle⟩, t.1, ⟨t.1.length, ⟨h1, h4⟩, hl⟩, Prod.eta t⟩

lemma sortedStrictTuples_subset_strictTuples {T0 T fin_cut : ℕ} {U' : Finset ℕ}
    {cutoff : ℕ → ℕ} (hfin_cut : 25 * T0 / 100 ≤ fin_cut)
    (hcutoff : ∀ fin ∈ U', cutoff fin ≤ fin) :
    sortedStrictTuples T fin_cut U' cutoff ⊆ strictTuples T0 T U' := by
  intro t ht
  rcases mem_sortedStrictTuples.mp ht with ⟨hfinU, hge, hle, h1, h4, hl⟩
  have hmem := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2
  have hsum := (Finset.mem_filter.mp hl).2.2
  rw [mem_strictTuples]
  refine ⟨h1, h4, fun s hs => ?_, hfinU, le_trans hfin_cut hge, by omega⟩
  have ⟨hsU, hsc⟩ := Finset.mem_filter.mp (hmem s hs)
  exact ⟨hsU, lt_of_lt_of_le hsc (hcutoff t.2 hfinU)⟩

lemma sortedStrictTuples_fin_ge {T fin_cut : ℕ} {U' : Finset ℕ} {cutoff : ℕ → ℕ}
    {t : List ℕ × ℕ} (ht : t ∈ sortedStrictTuples T fin_cut U' cutoff) :
    fin_cut ≤ t.2 :=
  (mem_sortedStrictTuples.mp ht).2.1

lemma sum_sortedStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ)
    (F : (List ℕ × ℕ) → ℝ) :
    ∑ t ∈ sortedStrictTuples T fin_cut U' cutoff, F t =
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
        ∑ m ∈ Finset.Icc 1 4,
          ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin), F (l, fin) := by
  unfold sortedStrictTuples
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun fin _ => ?_
    rw [Finset.sum_map, Finset.sum_biUnion]
    · rfl
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      have h1 : l.length = m₁ := (mem_listsOfLen.mp (Finset.mem_filter.mp hl₁).1).1
      have h2 : l.length = m₂ := (mem_listsOfLen.mp (Finset.mem_filter.mp hl₂).1).1
      exact hne (h1.symm.trans h2)
  · intro fin₁ _ fin₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_map] at ht₁ ht₂
    rcases ht₁ with ⟨l₁, _, rfl⟩
    rcases ht₂ with ⟨l₂, _, hpair⟩
    exact hne (congrArg Prod.snd hpair).symm

/-- Pointwise nonnegativity and `C_w0 * T0^(-len)` upper bound for `sortedBaselineWeight`. -/
theorem sortedBaselineWeight_bounds {T0 T fin_cut : ℕ} {U' : Finset ℕ} {cutoff : ℕ → ℕ}
    {a b : ℕ → ℕ → ℝ} {C_a C_b : ℕ → ℝ} {C_w0 : ℝ}
    (hT0_pos : 0 < T0)
    (ha_nn : ∀ m ∈ Finset.Icc 1 4, ∀ s ∈ U', 0 ≤ a m s)
    (ha_le : ∀ m ∈ Finset.Icc 1 4, ∀ s ∈ U', a m s ≤ C_a m / (T0 : ℝ))
    (hb_nn : ∀ m ∈ Finset.Icc 1 4, ∀ fin ∈ U', fin_cut ≤ fin → 0 ≤ b m fin)
    (hb_le : ∀ m ∈ Finset.Icc 1 4, ∀ fin ∈ U', fin_cut ≤ fin → b m fin ≤ C_b m)
    (hCa_nn : ∀ m ∈ Finset.Icc 1 4, 0 ≤ C_a m)
    (hcap : ∀ m ∈ Finset.Icc 1 4, (C_a m) ^ m * C_b m ≤ C_w0)
    {t : List ℕ × ℕ} (ht : t ∈ sortedStrictTuples T fin_cut U' cutoff) :
    0 ≤ sortedBaselineWeight a b t ∧
      sortedBaselineWeight a b t ≤ C_w0 * (T0 : ℝ) ^ (-(t.1.length : ℤ)) := by
  rcases mem_sortedStrictTuples.mp ht with ⟨hfinU, hge, _, h1, h4, hl⟩
  set m := t.1.length
  have hm : m ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨h1, h4⟩
  have hmem_l : ∀ s ∈ t.1, s ∈ U' := fun s hs =>
    (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 s hs)).1
  have hT0_rpos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr hT0_pos
  have hprod_nn : 0 ≤ (t.1.map (a m)).prod :=
    List.prod_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨s, hs, rfl⟩
      exact ha_nn m hm s (hmem_l s hs)
  have hprod_le : (t.1.map (a m)).prod ≤ (C_a m / (T0 : ℝ)) ^ m := by
    have haux : ∀ l : List ℕ, (∀ s ∈ l, s ∈ U') →
        (l.map (a m)).prod ≤ (C_a m / (T0 : ℝ)) ^ l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x tl ih =>
        intro hl'
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        have hxU : x ∈ U' := hl' x (by simp)
        have htlU : ∀ s ∈ tl, s ∈ U' := fun s hs => hl' s (by simp [hs])
        have htl_nn : 0 ≤ (tl.map (a m)).prod :=
          List.prod_nonneg fun y hy => by
            rcases List.mem_map.mp hy with ⟨s, hs, rfl⟩
            exact ha_nn m hm s (htlU s hs)
        exact mul_le_mul (ha_le m hm x hxU) (ih htlU) htl_nn
          (div_nonneg (hCa_nn m hm) hT0_rpos.le)
    exact haux t.1 hmem_l
  have hpw_pos := permWeight_pos t.1
  have hpw_le := permWeight_le_one t.1
  have hb0 := hb_nn m hm t.2 hfinU hge
  have hb1 := hb_le m hm t.2 hfinU hge
  unfold sortedBaselineWeight
  refine ⟨mul_nonneg (mul_nonneg hpw_pos.le hprod_nn) hb0, ?_⟩
  have hpow_eq : (C_a m / (T0 : ℝ)) ^ m = (C_a m) ^ m * (T0 : ℝ) ^ (-(m : ℤ)) := by
    rw [div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
  have h1_le : permWeight t.1 * (t.1.map (a m)).prod ≤ (C_a m / (T0 : ℝ)) ^ m := by
    calc permWeight t.1 * (t.1.map (a m)).prod
        ≤ 1 * (t.1.map (a m)).prod := mul_le_mul_of_nonneg_right hpw_le hprod_nn
      _ = (t.1.map (a m)).prod := one_mul _
      _ ≤ (C_a m / (T0 : ℝ)) ^ m := hprod_le
  have hpow_nn : (0 : ℝ) ≤ (T0 : ℝ) ^ (-(m : ℤ)) := zpow_nonneg hT0_rpos.le _
  calc permWeight t.1 * (t.1.map (a m)).prod * b m t.2
      ≤ (C_a m / (T0 : ℝ)) ^ m * C_b m :=
        mul_le_mul h1_le hb1 hb0 (pow_nonneg (div_nonneg (hCa_nn m hm) hT0_rpos.le) m)
    _ = ((C_a m) ^ m * C_b m) * (T0 : ℝ) ^ (-(m : ℤ)) := by rw [hpow_eq]; ring
    _ ≤ C_w0 * (T0 : ℝ) ^ (-(m : ℤ)) := mul_le_mul_of_nonneg_right (hcap m hm) hpow_nn

/-- Exact closed-form finishing-shell marginal for `sortedStrictTuples` via `ordConv`. -/
theorem finMarginal_sortedStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ)
    (a b : ℕ → ℕ → ℝ) (j : ℕ) :
    finMarginal (sortedStrictTuples T fin_cut U' cutoff) (sortedBaselineWeight a b) j =
      if j ∈ U' ∧ fin_cut ≤ j ∧ j ≤ T then
        ∑ m ∈ Finset.Icc 1 4,
          (1 / ((m.factorial : ℕ) : ℝ)) * b m j *
            ordConv (U'.filter (· < cutoff j)) m (a m) (T - j)
      else 0 := by
  unfold finMarginal
  rw [Finset.sum_filter, sum_sortedStrictTuples]
  have hrew :
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
        ∑ m ∈ Finset.Icc 1 4,
          ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
            (if fin = j then sortedBaselineWeight a b (l, fin) else 0) =
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
        if fin = j then
          ∑ m ∈ Finset.Icc 1 4,
            ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
              sortedBaselineWeight a b (l, fin)
        else 0 := by
    refine Finset.sum_congr rfl fun fin _ => ?_
    split_ifs with h
    · rfl
    · simp
  rw [hrew, Finset.sum_ite_eq']
  simp only [Finset.mem_filter]
  split_ifs with hj
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hinner :
        ∑ l ∈ sortedLists (U'.filter (· < cutoff j)) m (T - j),
          sortedBaselineWeight a b (l, j) =
        (∑ l ∈ sortedLists (U'.filter (· < cutoff j)) m (T - j),
          permWeight l * (l.map (a m)).prod) * b m j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
      unfold sortedBaselineWeight
      rw [hlen]
    rw [hinner, sum_sortedLists_moment0]
    ring
  · rfl

/-- Exact closed-form shell marginal for `sortedStrictTuples` via `finMarginal` + `ordConv`. -/
theorem marginal_sortedStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ)
    (a b : ℕ → ℕ → ℝ) {k : ℕ} (hk : k ∈ U') :
    marginal (sortedStrictTuples T fin_cut U' cutoff) (sortedBaselineWeight a b) k =
      finMarginal (sortedStrictTuples T fin_cut U' cutoff) (sortedBaselineWeight a b) k +
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T ∧ k < cutoff fin),
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          if k + fin ≤ T then
            ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * a m k * b m fin *
              ordConv (U'.filter (· < cutoff fin)) (m - 1) (a m) (T - fin - k)
          else 0 := by
  have hsplit :
      marginal (sortedStrictTuples T fin_cut U' cutoff) (sortedBaselineWeight a b) k =
      finMarginal (sortedStrictTuples T fin_cut U' cutoff) (sortedBaselineWeight a b) k +
      ∑ t ∈ sortedStrictTuples T fin_cut U' cutoff,
        (t.1.count k : ℝ) * sortedBaselineWeight a b t := by
    unfold marginal finMarginal
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit]
  congr 1
  rw [sum_sortedStrictTuples]
  have hfilter_eq :
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
            (l.count k : ℝ) * sortedBaselineWeight a b (l, fin) =
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
        if k < cutoff fin then
          ∑ m ∈ Finset.Icc (1 : ℕ) 4,
            if k + fin ≤ T then
              ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * a m k * b m fin *
                ordConv (U'.filter (· < cutoff fin)) (m - 1) (a m) (T - fin - k)
            else 0
        else 0 := by
    refine Finset.sum_congr rfl fun fin hfin => ?_
    have ⟨_, _, hfin_le⟩ := Finset.mem_filter.mp hfin
    by_cases hkc : k < cutoff fin
    · rw [ite_eq_left hkc]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hkS : k ∈ U'.filter (· < cutoff fin) := Finset.mem_filter.mpr ⟨hk, hkc⟩
      have hinner :
          ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
            (l.count k : ℝ) * sortedBaselineWeight a b (l, fin) =
          (∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
            (l.count k : ℝ) * permWeight l * (l.map (a m)).prod) * b m fin := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
        unfold sortedBaselineWeight
        rw [hlen]
        ring
      rw [hinner, sum_sortedLists_moment1 (U'.filter (· < cutoff fin)) m (T - fin) hm1 (a m) hkS]
      have hiff : k ≤ T - fin ↔ k + fin ≤ T := by omega
      by_cases hle : k + fin ≤ T
      · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]; ring
      · rw [ite_eq_right (fun h => hle (hiff.mp h)), ite_eq_right hle, zero_mul]
    · rw [ite_eq_right hkc]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l hl => ?_
      have hnot : k ∉ l := fun hmem =>
        hkc (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 k hmem)).2
      rw [List.count_eq_zero.mpr hnot]
      simp
  rw [hfilter_eq, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext fin
  simp only [Finset.mem_filter]
  tauto

/-- Exact diagonal Gram matrix entry `G(k, k) = marginal k + fallingDiag k` on
`sortedStrictTuples`. -/
theorem tupleGram_diag_sortedStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ)
    (hcutoff : ∀ fin ∈ U', cutoff fin ≤ fin)
    (a b : ℕ → ℕ → ℝ) {k : ℕ} (hk : k ∈ U') :
    (∑ t ∈ sortedStrictTuples T fin_cut U' cutoff,
      (tupleCount t k : ℝ) * (tupleCount t k : ℝ) * sortedBaselineWeight a b t) =
      marginal (sortedStrictTuples T fin_cut U' cutoff) (sortedBaselineWeight a b) k +
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T ∧ k < cutoff fin),
        ∑ m ∈ Finset.Icc (2 : ℕ) 4,
          if 2 * k + fin ≤ T then
            (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) * (a m k) ^ 2 * b m fin *
              ordConv (U'.filter (· < cutoff fin)) (m - 2) (a m) (T - fin - 2 * k)
          else 0 := by
  have hpair : ∀ t ∈ sortedStrictTuples T fin_cut U' cutoff,
      (tupleCount t k : ℝ) * (tupleCount t k : ℝ) =
        (tupleCount t k : ℝ) + (t.1.count k : ℝ) * ((t.1.count k : ℝ) - 1) := by
    intro t ht
    unfold tupleCount
    by_cases heq : t.2 = k
    · rcases mem_sortedStrictTuples.mp ht with ⟨hfinU, _, _, _, _, hl⟩
      have hnot : k ∉ t.1 := fun hmem => by
        have hlt := (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 k hmem)).2
        have hle := hcutoff t.2 hfinU
        omega
      rw [ite_eq_left heq, List.count_eq_zero.mpr hnot]
      simp
    · rw [ite_eq_right heq]
      push_cast
      ring
  have hsplit :
      (∑ t ∈ sortedStrictTuples T fin_cut U' cutoff,
        (tupleCount t k : ℝ) * (tupleCount t k : ℝ) * sortedBaselineWeight a b t) =
      marginal (sortedStrictTuples T fin_cut U' cutoff) (sortedBaselineWeight a b) k +
      ∑ t ∈ sortedStrictTuples T fin_cut U' cutoff,
        ((t.1.count k : ℝ) ^ 2 - (t.1.count k : ℝ)) * sortedBaselineWeight a b t := by
    unfold marginal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hp := hpair t ht
    unfold tupleCount at hp
    calc (((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) *
            ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ)) * sortedBaselineWeight a b t
        = (((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) +
            (t.1.count k : ℝ) * ((t.1.count k : ℝ) - 1)) * sortedBaselineWeight a b t := by
          rw [hp]
      _ = ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * sortedBaselineWeight a b t +
            ((t.1.count k : ℝ) ^ 2 - (t.1.count k : ℝ)) * sortedBaselineWeight a b t := by ring
  rw [hsplit]
  congr 1
  rw [sum_sortedStrictTuples]
  have hfilter_eq :
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
            ((l.count k : ℝ) ^ 2 - (l.count k : ℝ)) * sortedBaselineWeight a b (l, fin) =
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
        if k < cutoff fin then
          ∑ m ∈ Finset.Icc (2 : ℕ) 4,
            if 2 * k + fin ≤ T then
              (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) * (a m k) ^ 2 * b m fin *
                ordConv (U'.filter (· < cutoff fin)) (m - 2) (a m) (T - fin - 2 * k)
            else 0
        else 0 := by
    refine Finset.sum_congr rfl fun fin hfin => ?_
    have ⟨_, _, hfin_le⟩ := Finset.mem_filter.mp hfin
    by_cases hkc : k < cutoff fin
    · rw [ite_eq_left hkc]
      have hkS : k ∈ U'.filter (· < cutoff fin) := Finset.mem_filter.mpr ⟨hk, hkc⟩
      have hterm : ∀ m ∈ Finset.Icc (1 : ℕ) 4,
          ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
            ((l.count k : ℝ) ^ 2 - (l.count k : ℝ)) * sortedBaselineWeight a b (l, fin) =
          if 2 ≤ m ∧ 2 * k + fin ≤ T then
            (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) * (a m k) ^ 2 * b m fin *
              ordConv (U'.filter (· < cutoff fin)) (m - 2) (a m) (T - fin - 2 * k)
          else 0 := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hdiff :
            ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
              ((l.count k : ℝ) ^ 2 - (l.count k : ℝ)) * sortedBaselineWeight a b (l, fin) =
            ((∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
                ((l.count k : ℝ) ^ 2) * permWeight l * (l.map (a m)).prod) -
             (∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
                (l.count k : ℝ) * permWeight l * (l.map (a m)).prod)) * b m fin := by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
          unfold sortedBaselineWeight
          rw [hlen]
          ring
        rw [hdiff, sum_sortedLists_moment2_diag (U'.filter (· < cutoff fin)) m (T - fin) hm1 (a m) hkS,
          sum_sortedLists_moment1 (U'.filter (· < cutoff fin)) m (T - fin) hm1 (a m) hkS,
          add_sub_cancel_left]
        have hiff : (2 ≤ m ∧ 2 * k ≤ T - fin) ↔ (2 ≤ m ∧ 2 * k + fin ≤ T) := by omega
        by_cases hc : 2 ≤ m ∧ 2 * k + fin ≤ T
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; ring
        · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc, zero_mul]
      rw [Finset.sum_congr rfl hterm]
      have hIcc : Finset.Icc 1 4 = insert 1 (Finset.Icc 2 4) := by decide
      rw [hIcc, Finset.sum_insert (by decide)]
      simp only [show ¬(2 ≤ (1 : ℕ) ∧ 2 * k + fin ≤ T) by omega, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      simp only [hm2, true_and]
    · rw [ite_eq_right hkc]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l hl => ?_
      have hnot : k ∉ l := fun hmem =>
        hkc (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 k hmem)).2
      rw [List.count_eq_zero.mpr hnot]
      simp
  rw [hfilter_eq, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext fin
  simp only [Finset.mem_filter]
  tauto

/-- Exact off-diagonal Gram matrix entry `G(k, j)` (`k ≠ j`) on `sortedStrictTuples`, decomposed
into `fin = k`, `fin = j`, and `fin ≠ k, j`. -/
theorem tupleGram_offdiag_sortedStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ)
    (hcutoff : ∀ fin ∈ U', cutoff fin ≤ fin)
    (a b : ℕ → ℕ → ℝ) {k j : ℕ} (hk : k ∈ U') (hj : j ∈ U') (hkj : k ≠ j) :
    (∑ t ∈ sortedStrictTuples T fin_cut U' cutoff,
      (tupleCount t k : ℝ) * (tupleCount t j : ℝ) * sortedBaselineWeight a b t) =
      (if fin_cut ≤ k ∧ k ≤ T ∧ j < cutoff k ∧ k + j ≤ T then
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * a m j * b m k *
            ordConv (U'.filter (· < cutoff k)) (m - 1) (a m) (T - k - j)
       else 0) +
      (if fin_cut ≤ j ∧ j ≤ T ∧ k < cutoff j ∧ k + j ≤ T then
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * a m k * b m j *
            ordConv (U'.filter (· < cutoff j)) (m - 1) (a m) (T - j - k)
       else 0) +
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T ∧ k < cutoff fin ∧ j < cutoff fin),
        ∑ m ∈ Finset.Icc (2 : ℕ) 4,
          if k + j + fin ≤ T then
            (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) * a m k * a m j * b m fin *
              ordConv (U'.filter (· < cutoff fin)) (m - 2) (a m) (T - fin - k - j)
          else 0 := by
  have hprod : ∀ t ∈ sortedStrictTuples T fin_cut U' cutoff,
      (tupleCount t k : ℝ) * (tupleCount t j : ℝ) =
        (if t.2 = k then (t.1.count j : ℝ) else 0) +
        (if t.2 = j then (t.1.count k : ℝ) else 0) +
        (t.1.count k : ℝ) * (t.1.count j : ℝ) := by
    intro t ht
    rcases mem_sortedStrictTuples.mp ht with ⟨hfinU, _, _, _, _, hl⟩
    unfold tupleCount
    by_cases htk : t.2 = k
    · have htj : t.2 ≠ j := fun h => hkj (htk.symm.trans h)
      have hnotk : k ∉ t.1 := fun hmem => by
        have hlt := (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 k hmem)).2
        have hle := hcutoff t.2 hfinU
        omega
      rw [ite_eq_left htk, ite_eq_right htj, ite_eq_left htk, ite_eq_right htj, List.count_eq_zero.mpr hnotk]
      simp
    · by_cases htj : t.2 = j
      · have hnotj : j ∉ t.1 := fun hmem => by
          have hlt := (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 j hmem)).2
          have hle := hcutoff t.2 hfinU
          omega
        rw [ite_eq_right htk, ite_eq_left htj, ite_eq_right htk, ite_eq_left htj, List.count_eq_zero.mpr hnotj]
        simp
      · rw [ite_eq_right htk, ite_eq_right htj, ite_eq_right htk, ite_eq_right htj]
        simp
  have hsplit :
      (∑ t ∈ sortedStrictTuples T fin_cut U' cutoff,
        (tupleCount t k : ℝ) * (tupleCount t j : ℝ) * sortedBaselineWeight a b t) =
      (∑ t ∈ sortedStrictTuples T fin_cut U' cutoff,
        (if t.2 = k then (t.1.count j : ℝ) * sortedBaselineWeight a b t else 0)) +
      (∑ t ∈ sortedStrictTuples T fin_cut U' cutoff,
        (if t.2 = j then (t.1.count k : ℝ) * sortedBaselineWeight a b t else 0)) +
      (∑ t ∈ sortedStrictTuples T fin_cut U' cutoff,
        (t.1.count k : ℝ) * (t.1.count j : ℝ) * sortedBaselineWeight a b t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hprod t ht]
    split_ifs <;> ring
  rw [hsplit]
  -- Evaluate Term 1 (`fin = k`) and Term 2 (`fin = j`) via a shared helper.
  have hfin_term : ∀ (p q : ℕ), p ∈ U' → q ∈ U' →
      (∑ t ∈ sortedStrictTuples T fin_cut U' cutoff,
        if t.2 = p then (t.1.count q : ℝ) * sortedBaselineWeight a b t else 0) =
      if fin_cut ≤ p ∧ p ≤ T ∧ q < cutoff p ∧ p + q ≤ T then
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * a m q * b m p *
            ordConv (U'.filter (· < cutoff p)) (m - 1) (a m) (T - p - q)
      else 0 := by
    intro p q hp hq
    rw [sum_sortedStrictTuples]
    have hrew :
        ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
          ∑ m ∈ Finset.Icc 1 4,
            ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
              (if fin = p then (l.count q : ℝ) * sortedBaselineWeight a b (l, fin) else 0) =
        ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
          if fin = p then
            ∑ m ∈ Finset.Icc 1 4,
              ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
                (l.count q : ℝ) * sortedBaselineWeight a b (l, fin)
          else 0 := by
      refine Finset.sum_congr rfl fun fin _ => ?_
      split_ifs with h
      · rfl
      · simp
    rw [hrew, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, hp, true_and]
    by_cases hp_rng : fin_cut ≤ p ∧ p ≤ T
    · rw [ite_eq_left hp_rng]
      by_cases hqc : q < cutoff p
      · have hqS : q ∈ U'.filter (· < cutoff p) := Finset.mem_filter.mpr ⟨hq, hqc⟩
        have hiff : q ≤ T - p ↔ p + q ≤ T := by omega
        by_cases hle : p + q ≤ T
        · rw [ite_eq_left ⟨hp_rng.1, hp_rng.2, hqc, hle⟩]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hinner :
              ∑ l ∈ sortedLists (U'.filter (· < cutoff p)) m (T - p),
                (l.count q : ℝ) * sortedBaselineWeight a b (l, p) =
              (∑ l ∈ sortedLists (U'.filter (· < cutoff p)) m (T - p),
                (l.count q : ℝ) * permWeight l * (l.map (a m)).prod) * b m p := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l hl => ?_
            have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
            unfold sortedBaselineWeight
            rw [hlen]
            ring
          rw [hinner, sum_sortedLists_moment1 (U'.filter (· < cutoff p)) m (T - p) hm1 (a m) hqS,
            ite_eq_left (hiff.mpr hle)]
          ring
        · rw [ite_eq_right (fun h => hle h.2.2.2)]
          refine Finset.sum_eq_zero fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hinner :
              ∑ l ∈ sortedLists (U'.filter (· < cutoff p)) m (T - p),
                (l.count q : ℝ) * sortedBaselineWeight a b (l, p) =
              (∑ l ∈ sortedLists (U'.filter (· < cutoff p)) m (T - p),
                (l.count q : ℝ) * permWeight l * (l.map (a m)).prod) * b m p := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l hl => ?_
            have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
            unfold sortedBaselineWeight
            rw [hlen]
            ring
          rw [hinner, sum_sortedLists_moment1 (U'.filter (· < cutoff p)) m (T - p) hm1 (a m) hqS,
            ite_eq_right (fun h => hle (hiff.mp h)), zero_mul]
      · rw [ite_eq_right (fun h => hqc h.2.2.1)]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l hl => ?_
        have hnot : q ∉ l := fun hmem =>
          hqc (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 q hmem)).2
        rw [List.count_eq_zero.mpr hnot]
        simp
    · rw [ite_eq_right hp_rng, ite_eq_right (fun h => hp_rng ⟨h.1, h.2.1⟩)]
  have ht1 := hfin_term k j hk hj
  have ht2 := hfin_term j k hj hk
  have hcomm_cond : (fin_cut ≤ j ∧ j ≤ T ∧ k < cutoff j ∧ j + k ≤ T) ↔
      (fin_cut ≤ j ∧ j ≤ T ∧ k < cutoff j ∧ k + j ≤ T) := by omega
  rw [ht1, ht2]
  simp only [hcomm_cond]
  congr 1
  -- Evaluate Term 3 (`fin ≠ k, j`).
  rw [sum_sortedStrictTuples]
  have hfilter_eq :
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
            (l.count k : ℝ) * (l.count j : ℝ) * sortedBaselineWeight a b (l, fin) =
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
        if k < cutoff fin ∧ j < cutoff fin then
          ∑ m ∈ Finset.Icc (2 : ℕ) 4,
            if k + j + fin ≤ T then
              (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) * a m k * a m j * b m fin *
                ordConv (U'.filter (· < cutoff fin)) (m - 2) (a m) (T - fin - k - j)
            else 0
        else 0 := by
    refine Finset.sum_congr rfl fun fin hfin => ?_
    have ⟨_, _, hfin_le⟩ := Finset.mem_filter.mp hfin
    by_cases hkj_c : k < cutoff fin ∧ j < cutoff fin
    · rw [ite_eq_left hkj_c]
      have hkS : k ∈ U'.filter (· < cutoff fin) := Finset.mem_filter.mpr ⟨hk, hkj_c.1⟩
      have hjS : j ∈ U'.filter (· < cutoff fin) := Finset.mem_filter.mpr ⟨hj, hkj_c.2⟩
      have hIcc : Finset.Icc 1 4 = insert 1 (Finset.Icc 2 4) := by decide
      rw [hIcc, Finset.sum_insert (by decide)]
      have hm1_zero :
          ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) 1 (T - fin),
            (l.count k : ℝ) * (l.count j : ℝ) * sortedBaselineWeight a b (l, fin) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hlen : l.length = 1 := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
        rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
        by_cases hxk : x = k
        · subst hxk
          have hne : x ≠ j := hkj
          have hcj : ([x] : List ℕ).count j = 0 := by simp [hne]
          rw [hcj]; simp
        · have hck : ([x] : List ℕ).count k = 0 := by simp [hxk]
          rw [hck]; simp
      rw [hm1_zero, zero_add]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hinner :
          ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
            (l.count k : ℝ) * (l.count j : ℝ) * sortedBaselineWeight a b (l, fin) =
          (∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
            (l.count k : ℝ) * (l.count j : ℝ) * permWeight l * (l.map (a m)).prod) * b m fin := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
        unfold sortedBaselineWeight
        rw [hlen]
        ring
      rw [hinner, sum_sortedLists_moment2_offdiag (U'.filter (· < cutoff fin)) m (T - fin) hm2
        (a m) hkS hjS hkj]
      have hiff : k + j ≤ T - fin ↔ k + j + fin ≤ T := by omega
      by_cases hle : k + j + fin ≤ T
      · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]; ring
      · rw [ite_eq_right (fun h => hle (hiff.mp h)), ite_eq_right hle, zero_mul]
    · rw [ite_eq_right hkj_c]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l hl => ?_
      have hmem_l := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2
      by_cases hkc : k < cutoff fin
      · have hjc : ¬ j < cutoff fin := fun h => hkj_c ⟨hkc, h⟩
        have hnotj : j ∉ l := fun hmem => hjc (Finset.mem_filter.mp (hmem_l j hmem)).2
        rw [List.count_eq_zero.mpr hnotj]; simp
      · have hnotk : k ∉ l := fun hmem => hkc (Finset.mem_filter.mp (hmem_l k hmem)).2
        rw [List.count_eq_zero.mpr hnotk]; simp
  rw [hfilter_eq, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext fin
  simp only [Finset.mem_filter]
  tauto

/-! ### Section 5: Master Cell-Certificate Interface (`ShellCellCert`) and Assembly -/

/-- Exact cert-to-bridge contract for a single `(T0, T, U', R, R')` instance on `U' = Icc A B \ S_bad`.
Each finite cell certificate in `Erdos390Stage4ShellsCert*.lean` (covering `τ = T / T0 ∈ [0.75, 1.005]`)
instantiates this record to close `Stage4ShellsTarget` via `stage4_shells_of_peel_and_cert`. -/
structure ShellCellCert (T0 T fin_cut : ℕ) (U' : Finset ℕ) (R R' : ℕ → ℝ) where
  /-- Baseline tuple family inside `strictTuples T0 T U'` (typically `sortedStrictTuples`). -/
  Ω_bin : Finset (List ℕ × ℕ)
  /-- Baseline tuple weights (typically `sortedBaselineWeight a b`). -/
  w₀ : (List ℕ × ℕ) → ℝ
  /-- First-stage block preconditioner (typically `partialBlock2x2InvLinear T U' d c`). -/
  B_inv : (U' → ℝ) →ₗ[ℝ] (U' → ℝ)
  /-- Finite-rank / bin-averaged approximation of `K = I - B_inv ∘ M`. -/
  K₀ : (U' → ℝ) →ₗ[ℝ] (U' → ℝ)
  /-- Baseline weight constant (`w₀ t ≤ C_w0 * T0^(-t.1.length)`). -/
  C_w0 : ℝ
  /-- Weighted operator-norm upper bound on `K₀²`. -/
  θ₀ : ℝ
  /-- Weighted operator-norm upper bound on `K₀`. -/
  M₀ : ℝ
  /-- Weighted operator-norm approximation error `‖K - K₀‖_w ≤ ε`. -/
  ε : ℝ
  /-- Weighted norm upper bound on `B_inv (R' - R₀)`. -/
  r₀ : ℝ
  /-- Weighted norm upper bound on `(I + K₀) (B_inv (R' - R₀))`. -/
  r₁ : ℝ
  hsub : Ω_bin ⊆ strictTuples T0 T U'
  hfin_ge : ∀ t ∈ Ω_bin, fin_cut ≤ t.2
  hw₀ : ∀ t ∈ Ω_bin, 0 ≤ w₀ t ∧ w₀ t ≤ C_w0 * (T0 : ℝ) ^ (-(t.1.length : ℤ))
  hθ₀_nn : 0 ≤ θ₀
  hM₀_nn : 0 ≤ M₀
  hε_nn : 0 ≤ ε
  hr₀_nn : 0 ≤ r₀
  hr₁_nn : 0 ≤ r₁
  hθ₂_lt1 : θ₀ + ε * (2 * M₀ + ε) < 1
  hη_lt1 : (r₁ + ε * r₀) / (1 - (θ₀ + ε * (2 * M₀ + ε))) < 1
  hC_cap : (1 + (r₁ + ε * r₀) / (1 - (θ₀ + ε * (2 * M₀ + ε)))) * C_w0 ≤ 19400
  hK0_sq : ∀ (v : U' → ℝ) (C : ℝ), 0 ≤ C →
    (∀ i : U', |v i| ≤ C * shellWeight T i.1) →
    ∀ i : U', |K₀ (K₀ v) i| ≤ θ₀ * C * shellWeight T i.1
  hK0 : ∀ (v : U' → ℝ) (C : ℝ), 0 ≤ C →
    (∀ i : U', |v i| ≤ C * shellWeight T i.1) →
    ∀ i : U', |K₀ v i| ≤ M₀ * C * shellWeight T i.1
  hK_diff : ∀ (v : U' → ℝ) (C : ℝ), 0 ≤ C →
    (∀ i : U', |v i| ≤ C * shellWeight T i.1) →
    ∀ i : U',
      |(((LinearMap.id : (U' → ℝ) →ₗ[ℝ] (U' → ℝ)) -
        B_inv.comp (tupleGramLinear Ω_bin w₀ U')) - K₀) v i| ≤
        ε * C * shellWeight T i.1
  hr0 : ∀ i : U',
    |(B_inv (fun j : U' => R' j.1 - marginal Ω_bin w₀ j.1)) i| ≤ r₀ * shellWeight T i.1
  hr1 : ∀ i : U',
    |(((LinearMap.id : (U' → ℝ) →ₗ[ℝ] (U' → ℝ)) + K₀)
      (B_inv (fun j : U' => R' j.1 - marginal Ω_bin w₀ j.1))) i| ≤
      r₁ * shellWeight T i.1
  hfin_margin : ∀ j ∈ U', fin_cut ≤ j →
    (1 / 1000 : ℝ) * R j ≤
      (1 - (r₁ + ε * r₀) / (1 - (θ₀ + ε * (2 * M₀ + ε)))) * finMarginal Ω_bin w₀ j

/-- Convert any `ShellCellCert` into a solved bin weight function `W_bin` on `Ω_bin` with
constant cap `19400` (leaving `600` headroom for `Peel`). -/
theorem solve_of_cell_cert {T0 T fin_cut : ℕ} {U' : Finset ℕ} {R R' : ℕ → ℝ}
    (hT : 0 < T) (hT0 : 0 < T0)
    (cert : ShellCellCert T0 T fin_cut U' R R') :
    ∃ W_bin : (List ℕ × ℕ) → ℝ,
      (∀ t ∈ cert.Ω_bin, 0 ≤ W_bin t ∧ W_bin t ≤ 19400 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) ∧
      (∀ k ∈ U', marginal cert.Ω_bin W_bin k = R' k) ∧
      (∀ j ∈ U', fin_cut ≤ j → (1 / 1000 : ℝ) * R j ≤ finMarginal cert.Ω_bin W_bin j) := by
  let M_op := tupleGramLinear cert.Ω_bin cert.w₀ U'
  let K_op := LinearMap.id - cert.B_inv.comp M_op
  let A₂ := twoStepPrecond M_op cert.B_inv
  have hθ₂_nn : 0 ≤ cert.θ₀ + cert.ε * (2 * cert.M₀ + cert.ε) := by
    nlinarith [cert.hθ₀_nn, cert.hM₀_nn, cert.hε_nn]
  have hv0_nn : 0 ≤ cert.r₁ + cert.ε * cert.r₀ := by
    nlinarith [cert.hr₁_nn, cert.hr₀_nn, cert.hε_nn]
  refine solve_on_U_good A₂ hT hT0 cert.hsub cert.hw₀ hθ₂_nn cert.hθ₂_lt1 hv0_nn
    cert.hη_lt1 cert.hC_cap ?_ ?_ cert.hfin_margin
  · intro v C hC hv i
    have hEq : (v - A₂ (M_op v)) i = K_op (K_op v) i := by
      have hcomp := id_sub_twoStepPrecond_comp M_op cert.B_inv
      have hfun := congrFun (congrArg (fun f => f v) hcomp) i
      simpa only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, K_op, A₂] using hfun
    rw [hEq]
    exact sq_contraction_of_approx (fun j : U' => shellWeight T j.1) K_op cert.K₀
      cert.hθ₀_nn cert.hM₀_nn cert.hε_nn cert.hK0_sq cert.hK0 cert.hK_diff v hC hv i
  · intro i
    have hEq : (A₂ (fun j : U' => R' j.1 - marginal cert.Ω_bin cert.w₀ j.1)) i =
        (((LinearMap.id : (U' → ℝ) →ₗ[ℝ] (U' → ℝ)) + K_op)
          (cert.B_inv (fun j : U' => R' j.1 - marginal cert.Ω_bin cert.w₀ j.1))) i := by
      rfl
    rw [hEq]
    exact twoStep_rhs_bound (fun j : U' => shellWeight T j.1) K_op cert.K₀
      (cert.B_inv (fun j : U' => R' j.1 - marginal cert.Ω_bin cert.w₀ j.1))
      cert.hr₀_nn cert.hK_diff cert.hr0 cert.hr1 i

/-- Master assembly theorem: given `T_min ≥ 50000`, a Peel provider on `S_bad`, and a
`ShellCellCert` provider on `U_good = Icc A B \ S_bad`, `Stage4ShellsTarget` holds verbatim. -/
theorem stage4_shells_of_peel_and_cert
    (T_min : ℕ) (hT_min : 50000 ≤ T_min)
    (hpeel : ∀ (T0 T A B k_split : ℕ) (R : ℕ → ℝ),
      T_min ≤ T0 →
      75 * T0 / 100 ≤ T → T ≤ T0 + 13 →
      6 * T0 / 100 - 2 ≤ A → A ≤ 6 * T0 / 100 + 2 →
      65 * T0 / 100 - 2 ≤ B → B ≤ 65 * T0 / 100 + 2 →
      35 * T0 / 100 - 2 ≤ k_split → k_split ≤ 35 * T0 / 100 + 2 →
      (∀ k, A ≤ k → k < k_split →
        let b : ℝ := (k : ℝ) / (T0 : ℝ)
        |(k : ℝ) * R k - (1 - b / (1 - b))| ≤ (55 / 1000 : ℝ) * (b / (1 - b)) + (6 / 1000 : ℝ)) →
      (∀ k, k_split ≤ k → k ≤ k_split + 7 →
        (24 / 100 : ℝ) ≤ (k : ℝ) * R k ∧ (k : ℝ) * R k ≤ (101 / 100 : ℝ)) →
      (∀ k, k_split + 7 < k → k ≤ B →
        |(k : ℝ) * R k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ)) →
      ∃ (S_bad : Finset ℕ) (fin_cut : ℕ)
        (Ω_peel : Finset (List ℕ × ℕ)) (W_peel : (List ℕ × ℕ) → ℝ),
        25 * T0 / 100 ≤ fin_cut ∧
        (∀ t ∈ Ω_peel, 1 ≤ t.1.length ∧ t.1.length ≤ 4 ∧
          (∀ s ∈ t.1, A ≤ s ∧ s < t.2) ∧
          A ≤ t.2 ∧ t.2 ≤ B ∧ 25 * T0 / 100 ≤ t.2 ∧ t.1.sum + t.2 = T) ∧
        (∀ t ∈ Ω_peel, 0 ≤ W_peel t ∧ W_peel t ≤ 600 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) ∧
        (∀ k ∈ S_bad, marginal Ω_peel W_peel k = R k) ∧
        (∀ j ∈ S_bad, (∃ t ∈ Ω_peel, t.2 = j) →
          (1 / 1000 : ℝ) * R j ≤ finMarginal Ω_peel W_peel j) ∧
        (∀ t ∈ Ω_peel, t.2 ∈ Finset.Icc A B \ S_bad → fin_cut ≤ t.2) ∧
        Nonempty (ShellCellCert T0 T fin_cut (Finset.Icc A B \ S_bad) R
          (fun k => R k - marginal Ω_peel W_peel k))) :
    Stage4ShellsTarget := by
  refine ⟨T_min, fun T0 T A B k_split R hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi
    hks_lo hks_hi hband1 htrans hband2 => ?_⟩
  obtain ⟨S_bad, fin_cut, Ω_peel, W_peel, hfin_cut, hpeel_supp, hpeel_W, hpeel_bad,
    hpeel_fin_bad, hpeel_fin_good, ⟨cert⟩⟩ :=
    hpeel T0 T A B k_split R hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi
      hks_lo hks_hi hband1 htrans hband2
  have hT0_pos : 0 < T0 := by omega
  have hT_pos : 0 < T := by omega
  obtain ⟨W_bin, hbin_W, hbin_marg, hbin_fin_good⟩ := solve_of_cell_cert hT_pos hT0_pos cert
  exact ⟨Ω_peel ∪ cert.Ω_bin, combinedWeight Ω_peel cert.Ω_bin W_peel W_bin,
    combine_peel_and_bin hT0_pos hfin_cut (by norm_num) (by norm_num) (by norm_num)
      hpeel_supp hpeel_W hpeel_bad hpeel_fin_bad hpeel_fin_good
      cert.hsub cert.hfin_ge hbin_W hbin_marg hbin_fin_good⟩

end Erdos390Stage4ShellsBridge
