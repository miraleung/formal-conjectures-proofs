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

public import Erdos1201.Defs
public import Erdos1201.Ws54Primes
public import Erdos1201.Ws54ExpSums
public import Erdos1201.Ws54MVT
public import Erdos1201.Ws54HalaszMont
public import Erdos1201.Ws54Parseval
public import Erdos1201.Ws54CofactorSetup

/-!
# WS54 Top-Scale `U` Mean-Square Integral Bound

This module proves `integral_U_small`, bounding `∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2`
over any sparse frequency set `U ⊆ [T₁, Tmax]` whose 1-well-spaced subsets have size at most
`X ^ (3 * αTop)`.
-/

@[expose] public section

open Finset

namespace Erdos1201.Ws54

/-
## Section 1: Continuity and Unit-Interval Discretization
-/

private lemma continuous_dirPolyReal_local (c : ℕ → ℝ) (X : ℕ) :
    Continuous (dirPolyReal c X) := by
  unfold dirPolyReal
  fun_prop

private lemma dirPolyReal_eq_sum_nit (c : ℕ → ℝ) (X : ℕ) (t : ℝ) :
    dirPolyReal c X t =
      ∑ n ∈ Finset.Icc X (4 * X), ((c n / (n : ℝ) : ℝ) : ℂ) * nit t n :=
  rfl

private lemma dirPolyReal_gGood_eq_sub {X : ℕ} {ε αTop : ℝ}
    (L : ScaleLadder X ε αTop) (t : ℝ) :
    dirPolyReal (gGood L) X t = dirPolyReal (gAll X ε) X t - dirPolyReal (gBad L) X t := by
  simp only [dirPolyReal_eq_sum_nit, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsub : gGood L n = gAll X ε n - gBad L n := by
    unfold gBad
    ring
  rw [hsub, sub_div]
  push_cast
  ring

private lemma norm_sub_sq_le_two_mul (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have htri : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
  have hsq : ‖z - w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

open scoped Classical in
/-- Unit-interval discretization: bounds `∫ t in S, ‖F t‖ ^ 2` for continuous `F` on a
measurable set `S ⊆ [T₁, Tmax] ⊆ [1, X]` by the sum over two 1-well-spaced finite subsets
`W_even, W_odd ⊆ S` plus an error `4 / X`. -/
private lemma integral_le_wellSpaced_sum {F : ℝ → ℂ} (hF : Continuous F)
    {X : ℕ} (hX : 1 ≤ X) {T₁ Tmax : ℝ} (hT₁ : 1 ≤ T₁) (hTmax : Tmax ≤ (X : ℝ))
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc T₁ Tmax) :
    ∃ W_even W_odd : Finset ℝ,
      WellSpaced W_even ∧ WellSpaced W_odd ∧
      (∀ t ∈ W_even, t ∈ S) ∧ (∀ t ∈ W_odd, t ∈ S) ∧
      ∫ t in S, ‖F t‖ ^ 2 ≤
        (∑ t ∈ W_even, ‖F t‖ ^ 2) + (∑ t ∈ W_odd, ‖F t‖ ^ 2) + 4 / (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  let I : Finset ℤ := Finset.Icc ⌊T₁⌋ ⌊Tmax⌋
  let Sm : ℤ → Set ℝ := fun m ↦ S ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1)
  have hSm_meas : ∀ m : ℤ, MeasurableSet (Sm m) :=
    fun m ↦ hS_meas.inter measurableSet_Ico
  have hSm_disj : Set.PairwiseDisjoint (I : Set ℤ) Sm := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    have h1 : ⌊t⌋ = m₁ := Int.floor_eq_iff.mpr ⟨ht₁.2.1, ht₁.2.2⟩
    have h2 : ⌊t⌋ = m₂ := Int.floor_eq_iff.mpr ⟨ht₂.2.1, ht₂.2.2⟩
    exact hne (h1.symm.trans h2)
  have hS_eq : S = ⋃ m ∈ I, Sm m := by
    ext t
    simp only [Set.mem_iUnion, Sm, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · intro ht
      have ht_Icc := hS_sub ht
      refine ⟨⌊t⌋, ?_, ht, Int.floor_le t, Int.lt_floor_add_one t⟩
      rw [Finset.mem_Icc]
      exact ⟨Int.floor_mono ht_Icc.1, Int.floor_mono ht_Icc.2⟩
    · rintro ⟨_, _, ht, _, _⟩
      exact ht
  have hcont_sq : Continuous (fun t : ℝ ↦ ‖F t‖ ^ 2) := (hF.norm).pow 2
  have hint_Sm : ∀ m ∈ I, MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖F t‖ ^ 2) (Sm m) :=
    fun m _ ↦ hcont_sq.integrableOn_Icc.mono_set (Set.inter_subset_left.trans hS_sub)
  have hint_split : ∫ t in S, ‖F t‖ ^ 2 = ∑ m ∈ I, ∫ t in Sm m, ‖F t‖ ^ 2 := by
    conv_lhs => rw [hS_eq]
    exact MeasureTheory.integral_biUnion_finset I (fun m _ ↦ hSm_meas m) hSm_disj hint_Sm
  let I_ne : Finset ℤ := I.filter fun m ↦ (Sm m).Nonempty
  have hint_ne : ∑ m ∈ I, ∫ t in Sm m, ‖F t‖ ^ 2 = ∑ m ∈ I_ne, ∫ t in Sm m, ‖F t‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ I) fun m hm hnot ↦ ?_
    have hemp : Sm m = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro t ht
      exact hnot (Finset.mem_filter.mpr ⟨hm, ⟨t, ht⟩⟩)
    simp [hemp]
  have hI_card : I.card ≤ X := by
    have hsub : I ⊆ Finset.Icc (1 : ℤ) (X : ℤ) := by
      intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      have h1 : (1 : ℤ) ≤ ⌊T₁⌋ := Int.le_floor.mpr (by exact_mod_cast hT₁)
      have h2 : ⌊Tmax⌋ ≤ (X : ℤ) := by
        have := Int.floor_mono hTmax
        rwa [Int.floor_natCast] at this
      omega
    have hle := Finset.card_le_card hsub
    have hcard_Icc : (Finset.Icc (1 : ℤ) (X : ℤ)).card = X := by
      rw [Int.card_Icc]
      omega
    omega
  -- Choose an almost-maximizer `pt m ∈ Sm m` on each nonempty slice
  have hbdd_Icc : BddAbove ((fun t : ℝ ↦ ‖F t‖ ^ 2) '' Set.Icc T₁ Tmax) :=
    (isCompact_Icc.image hcont_sq).bddAbove
  have hex_pt : ∀ m : ℤ, m ∈ I_ne →
      ∃ t ∈ Sm m, sSup ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m) - 1 / (X : ℝ) ^ 2 ≤ ‖F t‖ ^ 2 := by
    intro m hm
    have hne : (Sm m).Nonempty := (Finset.mem_filter.mp hm).2
    have himg_ne : ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m).Nonempty := hne.image _
    have hlt : sSup ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m) - 1 / (X : ℝ) ^ 2 <
        sSup ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m) := by
      have : (0 : ℝ) < 1 / (X : ℝ) ^ 2 := by positivity
      linarith
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_lt_csSup himg_ne hlt
    rcases hy with ⟨t, ht, rfl⟩
    exact ⟨t, ht, le_of_lt hylt⟩
  let pt : ℤ → ℝ := fun m ↦ if hm : m ∈ I_ne then (hex_pt m hm).choose else 0
  have hpt : ∀ m (hm : m ∈ I_ne), pt m ∈ Sm m ∧
      sSup ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m) - 1 / (X : ℝ) ^ 2 ≤ ‖F (pt m)‖ ^ 2 := by
    intro m hm
    simp only [pt, dite_eq_left hm]
    exact (hex_pt m hm).choose_spec
  -- Bound each slice integral by `‖F (pt m)‖ ^ 2 + 1 / X ^ 2`
  have hslice_bd : ∀ m ∈ I_ne,
      ∫ t in Sm m, ‖F t‖ ^ 2 ≤ ‖F (pt m)‖ ^ 2 + 1 / (X : ℝ) ^ 2 := by
    intro m hm
    have hm_I : m ∈ I := (Finset.mem_filter.mp hm).1
    have ⟨ht_mem, ht_ge⟩ := hpt m hm
    let M : ℝ := sSup ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m)
    have hbdd_m : BddAbove ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m) :=
      hbdd_Icc.mono (Set.image_mono (Set.inter_subset_left.trans hS_sub))
    have hM_ge : ∀ t ∈ Sm m, ‖F t‖ ^ 2 ≤ M :=
      fun t ht ↦ le_csSup hbdd_m ⟨t, ht, rfl⟩
    have hM_nn : 0 ≤ M := le_trans (sq_nonneg _) (hM_ge (pt m) ht_mem)
    have hvol_le : MeasureTheory.volume (Sm m) ≤ 1 := by
      calc MeasureTheory.volume (Sm m)
          ≤ MeasureTheory.volume (Set.Ico (m : ℝ) ((m : ℝ) + 1)) :=
            MeasureTheory.measure_mono Set.inter_subset_right
        _ = ENNReal.ofReal (((m : ℝ) + 1) - (m : ℝ)) := Real.volume_Ico
        _ = 1 := by simp
    have hvol_fin : MeasureTheory.volume (Sm m) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hvol_le ENNReal.one_lt_top)
    have hvol_real : (MeasureTheory.volume (Sm m)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hvol_le
    have hint_le : ∫ t in Sm m, ‖F t‖ ^ 2 ≤ ∫ _ in Sm m, M := by
      refine MeasureTheory.setIntegral_mono_on (hint_Sm m hm_I)
        (MeasureTheory.integrableOn_const (hs := hvol_fin)) (hSm_meas m) hM_ge
    rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, smul_eq_mul] at hint_le
    have hM_le : (MeasureTheory.volume (Sm m)).toReal * M ≤ M := by
      nlinarith
    have hM_pt : M ≤ ‖F (pt m)‖ ^ 2 + 1 / (X : ℝ) ^ 2 := by
      dsimp only [M]
      linarith
    linarith
  -- Split `I_ne` by parity of `m` to get two 1-well-spaced sets
  let I_even : Finset ℤ := I_ne.filter Even
  let I_odd : Finset ℤ := I_ne.filter (fun m ↦ ¬ Even m)
  have hpt_inj : Set.InjOn pt (I_ne : Set ℤ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := (hpt m₁ hm₁).1.2
    have h2 := (hpt m₂ hm₂).1.2
    rw [heq] at h1
    have hf1 : ⌊pt m₂⌋ = m₁ := Int.floor_eq_iff.mpr ⟨h1.1, h1.2⟩
    have hf2 : ⌊pt m₂⌋ = m₂ := Int.floor_eq_iff.mpr ⟨h2.1, h2.2⟩
    exact hf1.symm.trans hf2
  let W_even : Finset ℝ := I_even.image pt
  let W_odd : Finset ℝ := I_odd.image pt
  have hws_of_sep : ∀ (J : Finset ℤ), J ⊆ I_ne →
      (∀ m₁ ∈ J, ∀ m₂ ∈ J, m₁ ≠ m₂ → m₁ + 2 ≤ m₂ ∨ m₂ + 2 ≤ m₁) →
      WellSpaced (J.image pt) := by
    intro J hJ hsep t₁ ht₁ t₂ ht₂ hne
    rcases Finset.mem_image.mp ht₁ with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨m₂, hm₂, rfl⟩
    have hmne : m₁ ≠ m₂ := fun h ↦ hne (congrArg pt h)
    have h1 := (hpt m₁ (hJ hm₁)).1.2
    have h2 := (hpt m₂ (hJ hm₂)).1.2
    rcases hsep m₁ hm₁ m₂ hm₂ hmne with hle | hle
    · have hleR : (m₁ : ℝ) + 2 ≤ (m₂ : ℝ) := by exact_mod_cast hle
      have hdiff : 1 ≤ pt m₂ - pt m₁ := by linarith [h1.2, h2.1]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hdiff
    · have hleR : (m₂ : ℝ) + 2 ≤ (m₁ : ℝ) := by exact_mod_cast hle
      have hdiff : 1 ≤ pt m₁ - pt m₂ := by linarith [h1.1, h2.2]
      rw [abs_of_nonneg (by linarith)]
      exact hdiff
  have hW_even : WellSpaced W_even := by
    refine hws_of_sep I_even (Finset.filter_subset _ _) fun m₁ hm₁ m₂ hm₂ hne ↦ ?_
    obtain ⟨k₁, hk₁⟩ := (Finset.mem_filter.mp hm₁).2
    obtain ⟨k₂, hk₂⟩ := (Finset.mem_filter.mp hm₂).2
    omega
  have hW_odd : WellSpaced W_odd := by
    refine hws_of_sep I_odd (Finset.filter_subset _ _) fun m₁ hm₁ m₂ hm₂ hne ↦ ?_
    obtain ⟨k₁, hk₁⟩ := Int.not_even_iff_odd.mp (Finset.mem_filter.mp hm₁).2
    obtain ⟨k₂, hk₂⟩ := Int.not_even_iff_odd.mp (Finset.mem_filter.mp hm₂).2
    omega
  have hWe_sub : ∀ t ∈ W_even, t ∈ S := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
    exact (hpt m (Finset.filter_subset _ _ hm)).1.1
  have hWo_sub : ∀ t ∈ W_odd, t ∈ S := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
    exact (hpt m (Finset.filter_subset _ _ hm)).1.1
  refine ⟨W_even, W_odd, hW_even, hW_odd, hWe_sub, hWo_sub, ?_⟩
  have hsum_We : ∑ t ∈ W_even, ‖F t‖ ^ 2 = ∑ m ∈ I_even, ‖F (pt m)‖ ^ 2 :=
    Finset.sum_image fun m₁ hm₁ m₂ hm₂ h ↦
      hpt_inj (Finset.filter_subset _ _ hm₁) (Finset.filter_subset _ _ hm₂) h
  have hsum_Wo : ∑ t ∈ W_odd, ‖F t‖ ^ 2 = ∑ m ∈ I_odd, ‖F (pt m)‖ ^ 2 :=
    Finset.sum_image fun m₁ hm₁ m₂ hm₂ h ↦
      hpt_inj (Finset.filter_subset _ _ hm₁) (Finset.filter_subset _ _ hm₂) h
  have hI_split : ∑ m ∈ I_ne, ‖F (pt m)‖ ^ 2 =
      (∑ m ∈ I_even, ‖F (pt m)‖ ^ 2) + (∑ m ∈ I_odd, ‖F (pt m)‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not I_ne Even (fun m ↦ ‖F (pt m)‖ ^ 2)).symm
  have hcard_ne : (I_ne.card : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ I)) hI_card
  have herr_le : (I_ne.card : ℝ) * (1 / (X : ℝ) ^ 2) ≤ 4 / (X : ℝ) := by
    calc (I_ne.card : ℝ) * (1 / (X : ℝ) ^ 2)
        ≤ (X : ℝ) * (1 / (X : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_ne (by positivity)
      _ = 1 / (X : ℝ) := by field_simp [hX_pos.ne']
      _ ≤ 4 / (X : ℝ) := by gcongr; norm_num
  calc ∫ t in S, ‖F t‖ ^ 2
      = ∑ m ∈ I_ne, ∫ t in Sm m, ‖F t‖ ^ 2 := hint_split.trans hint_ne
    _ ≤ ∑ m ∈ I_ne, (‖F (pt m)‖ ^ 2 + 1 / (X : ℝ) ^ 2) := Finset.sum_le_sum hslice_bd
    _ = (∑ m ∈ I_ne, ‖F (pt m)‖ ^ 2) + (I_ne.card : ℝ) * (1 / (X : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = (∑ t ∈ W_even, ‖F t‖ ^ 2) + (∑ t ∈ W_odd, ‖F t‖ ^ 2) +
          (I_ne.card : ℝ) * (1 / (X : ℝ) ^ 2) := by
        rw [hI_split, hsum_We, hsum_Wo]
    _ ≤ (∑ t ∈ W_even, ‖F t‖ ^ 2) + (∑ t ∈ W_odd, ‖F t‖ ^ 2) + 4 / (X : ℝ) := by
        linarith

/-
## Section 2: Mean-Square Bound for `gBad` on Sparse Sets `U`
-/

private lemma integral_gBad_le {C_HM C_bad ε αTop ρ T₁ Tmax : ℝ}
    {X : ℕ} (L : ScaleLadder X ε αTop) (U : Set ℝ)
    (hC_HM : 0 < C_HM) (hC_bad : 0 < C_bad)
    (hHM : ∀ (W : Finset ℝ) (a : ℕ → ℂ),
      WellSpaced W → (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (X : ℝ)) →
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2 ≤
        C_HM * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) *
          ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2)
    (hBad_sum : (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n ≤ C_bad * ρ)
    (hX4 : 4 ≤ X) (hα_le : 3 * αTop ≤ 1 / 3) (hρ : 0 < ρ)
    (hX_ρ : 4 / ρ ≤ (X : ℝ))
    (hT₁ : 1 ≤ T₁) (hTmax : Tmax ≤ (X : ℝ))
    (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Set.Icc T₁ Tmax)
    (hU_card : ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U) →
      (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop)) :
    ∫ t in U, ‖dirPolyReal (gBad L) X t‖ ^ 2 ≤ (4 * C_HM * C_bad + 1) * ρ := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  obtain ⟨W_even, W_odd, hWe_ws, hWo_ws, hWe_sub, hWo_sub, hdisc⟩ :=
    integral_le_wellSpaced_sum (continuous_dirPolyReal_local (gBad L) X)
      hX1 hT₁ hTmax hU_meas hU_sub
  let a : ℕ → ℂ := fun n ↦ ((gBad L n / (n : ℝ) : ℝ) : ℂ)
  have hcoeff_sq : ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2 ≤ C_bad * ρ / (X : ℝ) := by
    have hstep1 : ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2 ≤
        (1 / (X : ℝ) ^ 2) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnX : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
      have hgb0 : 0 ≤ gBad L n := gBad_nonneg L n
      have hgb1 : gBad L n ≤ 1 := gBad_le_one L n
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hX_pos hnX
      simp only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      have hsq_le : (gBad L n) ^ 2 ≤ gBad L n := by nlinarith
      have hden_le : (X : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ hX_pos.le hnX 2
      calc (gBad L n) ^ 2 / (n : ℝ) ^ 2
          ≤ gBad L n / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hsq_le (sq_nonneg _)
        _ ≤ gBad L n / (X : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left hgb0 (pow_pos hX_pos 2) hden_le
        _ = 1 / (X : ℝ) ^ 2 * gBad L n := by ring
    calc ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2
        ≤ (1 / (X : ℝ) ^ 2) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n := hstep1
      _ = (1 / (X : ℝ)) * ((1 / (X : ℝ)) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n) := by ring
      _ ≤ (1 / (X : ℝ)) * (C_bad * ρ) :=
          mul_le_mul_of_nonneg_left hBad_sum (by positivity)
      _ = C_bad * ρ / (X : ℝ) := by ring
  have hW_bd : ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U) →
      ∑ t ∈ W, ‖dirPolyReal (gBad L) X t‖ ^ 2 ≤ 2 * C_HM * C_bad * ρ := by
    intro W hW_ws hW_sub
    have hdist : ∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (X : ℝ) := by
      intro t₁ ht₁ t₂ ht₂
      have h1 := hU_sub (hW_sub t₁ ht₁)
      have h2 := hU_sub (hW_sub t₂ ht₂)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hcard_term : (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3) ≤ (X : ℝ) := by
      calc (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)
          ≤ (X : ℝ) ^ (3 * αTop) * (X : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (hU_card W hW_ws hW_sub) (by positivity)
        _ = (X : ℝ) ^ (3 * αTop + (2 : ℝ) / 3) := (Real.rpow_add hX_pos _ _).symm
        _ ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
        _ = (X : ℝ) := Real.rpow_one _
    have hhm := hHM W a hW_ws hdist
    have hsum_eq : ∑ t ∈ W, ‖dirPolyReal (gBad L) X t‖ ^ 2 =
        ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2 := rfl
    rw [hsum_eq]
    calc ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2
        ≤ C_HM * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) *
            ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2 := hhm
      _ ≤ C_HM * (2 * (X : ℝ)) * (C_bad * ρ / (X : ℝ)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (by linarith) hC_HM.le
          · exact hcoeff_sq
          · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          · positivity
      _ = 2 * C_HM * C_bad * ρ := by field_simp [hX_pos.ne']
  have hWe_bd := hW_bd W_even hWe_ws hWe_sub
  have hWo_bd := hW_bd W_odd hWo_ws hWo_sub
  have herr : 4 / (X : ℝ) ≤ ρ := by
    rw [div_le_iff₀ hX_pos]
    have := (div_le_iff₀ hρ).mp hX_ρ
    linarith
  linarith

/-
## Section 3: Exact Prime–Cofactor Factorization of `dirPolyReal (gAll X ε) X`
-/

/-- Prime range `Ioc ⌊X^(1 - ε/2) / 2⌋ ⌊8 * X^(1 - ε/4)⌋` filtered to primes. -/
private noncomputable def topPrimeRange (X : ℕ) (ε : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊(X : ℝ) ^ (1 - ε / 2) / 2⌋₊ ⌊8 * (X : ℝ) ^ (1 - ε / 4)⌋₊).filter Nat.Prime

/-- Lower cofactor cutoff for a fixed prime `p`. -/
private noncomputable def cofLo (X : ℕ) (ε : ℝ) (p : ℕ) : ℕ :=
  max ⌊(X : ℝ) ^ (ε / 4)⌋₊ ((X - 1) / p)

/-- Upper cofactor cutoff for a fixed prime `p`. -/
private noncomputable def cofHi (X : ℕ) (ε : ℝ) (p : ℕ) : ℕ :=
  min ⌊(X : ℝ) ^ (ε / 2)⌋₊ (4 * X / p)

private lemma mem_Ioc_cof_iff {X p a : ℕ} {ε : ℝ} (hX : 1 ≤ X) (hp : 0 < p) :
    a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p) ↔
      a ∈ allCofactors X ε ∧ a * p ∈ Finset.Icc X (4 * X) := by
  simp only [Finset.mem_Ioc, Finset.mem_Icc, allCofactors, cofLo, cofHi, max_lt_iff, le_min_iff]
  have hlo : (X - 1) / p < a ↔ X ≤ a * p := by
    rw [Nat.div_lt_iff_lt_mul hp]
    omega
  have hhi : a ≤ 4 * X / p ↔ a * p ≤ 4 * X := Nat.le_div_iff_mul_le hp
  tauto

private lemma prime_quot_mem_topPrimeRange {X n a : ℕ} {ε : ℝ}
    (hX_pos : (0 : ℝ) < (X : ℝ))
    (hn : n ∈ Finset.Icc X (4 * X)) (ha : a ∈ allCofactors X ε)
    (hdvd : a ∣ n) (hp : (n / a).Prime) :
    n / a ∈ topPrimeRange X ε := by
  have ha_mem := Finset.mem_Ioc.mp ha
  have ha_pos_nat : 0 < a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos_nat
  have ha_gt : (X : ℝ) ^ (ε / 4) < (a : ℝ) := by
    have h1 : (X : ℝ) ^ (ε / 4) < (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊(X : ℝ) ^ (ε / 4)⌋₊ + 1 ≤ a := ha_mem.1
    have h2R : (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h2
    linarith
  have ha_le : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
    (Nat.cast_le.mpr ha_mem.2).trans (Nat.floor_le (by positivity))
  have hn_lo : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
  have hn_hi : (n : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hcast : ((n / a : ℕ) : ℝ) = (n : ℝ) / (a : ℝ) := by
    exact_mod_cast Nat.cast_div hdvd ha_pos.ne'
  simp only [topPrimeRange, Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨?_, ?_⟩, hp⟩
  · have hge : (X : ℝ) ^ (1 - ε / 2) ≤ ((n / a : ℕ) : ℝ) := by
      rw [hcast]
      calc (X : ℝ) ^ (1 - ε / 2) = (X : ℝ) / (X : ℝ) ^ (ε / 2) := by
            rw [Real.rpow_sub hX_pos, Real.rpow_one]
        _ ≤ (n : ℝ) / (a : ℝ) := div_le_div₀ (by linarith) hn_lo ha_pos ha_le
    have hfl : (⌊(X : ℝ) ^ (1 - ε / 2) / 2⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 - ε / 2) / 2 :=
      Nat.floor_le (by positivity)
    have hpos_pow : 0 < (X : ℝ) ^ (1 - ε / 2) := Real.rpow_pos_of_pos hX_pos _
    exact_mod_cast (show (⌊(X : ℝ) ^ (1 - ε / 2) / 2⌋₊ : ℝ) < ((n / a : ℕ) : ℝ) by linarith)
  · refine Nat.le_floor ?_
    rw [hcast]
    calc (n : ℝ) / (a : ℝ)
        ≤ 4 * (X : ℝ) / (X : ℝ) ^ (ε / 4) :=
          div_le_div₀ (by positivity) hn_hi (Real.rpow_pos_of_pos hX_pos _) ha_gt.le
      _ = 4 * (X : ℝ) ^ (1 - ε / 4) := by
          rw [Real.rpow_sub hX_pos, Real.rpow_one, mul_div_assoc]
      _ ≤ 8 * (X : ℝ) ^ (1 - ε / 4) := by
          have : 0 ≤ (X : ℝ) ^ (1 - ε / 4) := by positivity
          linarith

open scoped Classical in
private lemma dirPolyReal_gAll_factor {X : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX4 : 4 ≤ (X : ℝ) ^ (ε / 2)) (hX1 : 1 ≤ X) (t : ℝ) :
    dirPolyReal (gAll X ε) X t =
      ∑ p ∈ topPrimeRange X ε,
        ((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
          ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
            ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  let Sn : Finset ℕ := (Finset.Icc X (4 * X)).filter fun n ↦
    ∃ a ∈ allCofactors X ε, a ∣ n ∧ (n / a).Prime
  have hLHS : dirPolyReal (gAll X ε) X t =
      ∑ n ∈ Sn, ((1 / (n : ℝ) : ℝ) : ℂ) * nit t n := by
    rw [dirPolyReal_eq_sum_nit, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    unfold gAll
    by_cases h : ∃ a ∈ allCofactors X ε, a ∣ n ∧ (n / a).Prime
    · rw [ite_eq_left ⟨hn, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h h'.2), ite_eq_right h]
      simp
  let Spa : Finset (Σ _p : ℕ, ℕ) :=
    (topPrimeRange X ε).sigma fun p ↦ Finset.Ioc (cofLo X ε p) (cofHi X ε p)
  have hRHS :
      ∑ p ∈ topPrimeRange X ε,
        ((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
          ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
            ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a =
      ∑ x ∈ Spa, ((1 / ((x.2 * x.1 : ℕ) : ℝ) : ℝ) : ℂ) * nit t (x.2 * x.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_all : a ∈ allCofactors X ε := ((mem_Ioc_cof_iff hX1 hp_prime.pos).mp ha).1
    have ha_ne : a ≠ 0 := by
      have := (Finset.mem_Ioc.mp ha_all).1
      omega
    rw [nit_mul t ha_ne hp_prime.ne_zero, Nat.cast_mul]
    push_cast
    ring
  rw [hLHS, hRHS]
  symm
  refine Finset.sum_nbij (fun x : Σ _p : ℕ, ℕ ↦ x.2 * x.1) ?_ ?_ ?_ ?_
  · intro ⟨p, a⟩ hx
    simp only [Spa, Finset.mem_sigma] at hx
    have hp_prime : p.Prime := (Finset.mem_filter.mp hx.1).2
    have ⟨ha_all, hap_Icc⟩ := (mem_Ioc_cof_iff hX1 hp_prime.pos).mp hx.2
    have ha_pos : 0 < a := by
      have := (Finset.mem_Ioc.mp ha_all).1
      omega
    refine Finset.mem_filter.mpr ⟨hap_Icc, a, ha_all, dvd_mul_right a p, ?_⟩
    rwa [Nat.mul_div_cancel_left p ha_pos]
  · intro ⟨p₁, a₁⟩ hx₁ ⟨p₂, a₂⟩ hx₂ heq
    simp only [Spa, Finset.mem_coe, Finset.mem_sigma] at hx₁ hx₂
    dsimp only at heq
    have hp₁ : p₁.Prime := (Finset.mem_filter.mp hx₁.1).2
    have hp₂ : p₂.Prime := (Finset.mem_filter.mp hx₂.1).2
    have ⟨ha₁, hn₁⟩ := (mem_Ioc_cof_iff hX1 hp₁.pos).mp hx₁.2
    have ⟨ha₂, _⟩ := (mem_Ioc_cof_iff hX1 hp₂.pos).mp hx₂.2
    have ha₁_pos : 0 < a₁ := by have := (Finset.mem_Ioc.mp ha₁).1; omega
    have ha₂_pos : 0 < a₂ := by have := (Finset.mem_Ioc.mp ha₂).1; omega
    have huniq := (unique_large_prime_factor hε0 hε1 hX4 hn₁).2 a₁ ha₁ a₂ ha₂
      (dvd_mul_right a₁ p₁)
      (by rw [heq]; exact dvd_mul_right a₂ p₂)
      (by rwa [Nat.mul_div_cancel_left p₁ ha₁_pos])
      (by rw [heq, Nat.mul_div_cancel_left p₂ ha₂_pos]; exact hp₂)
    subst huniq
    have hp_eq : p₁ = p₂ := Nat.eq_of_mul_eq_mul_left ha₁_pos heq
    subst hp_eq
    rfl
  · intro n hn
    simp only [Sn, Finset.mem_coe, Finset.mem_filter] at hn
    obtain ⟨hn_Icc, a, ha_all, hdvd, hp⟩ := hn
    have hp_mem : n / a ∈ topPrimeRange X ε :=
      prime_quot_mem_topPrimeRange hX_pos hn_Icc ha_all hdvd hp
    have hap : a * (n / a) = n := Nat.mul_div_cancel' hdvd
    have ha_mem : a ∈ Finset.Ioc (cofLo X ε (n / a)) (cofHi X ε (n / a)) :=
      (mem_Ioc_cof_iff hX1 hp.pos).mpr ⟨ha_all, by rwa [hap]⟩
    exact ⟨⟨n / a, a⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hp_mem, ha_mem⟩), hap⟩
  · intro _ _
    rfl

private lemma topPrimeRange_recip_sum_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ X_mert : ℕ, ∀ X ≥ X_mert,
      ∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ) ≤ 3 := by
  obtain ⟨C_M, hC_M, hMert⟩ := mertens_prime_recip_Ioc
  have h1 : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (1 - ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - ε / 2)).comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      1 ≤ X ∧
      4 ≤ (X : ℝ) ^ (1 - ε / 2) ∧
      max (4 * Real.log 2) (max (Real.log 8) (2 * C_M)) ≤ Real.log (X : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1, h1.eventually_ge_atTop 4,
      h2.eventually_ge_atTop (max (4 * Real.log 2) (max (Real.log 8) (2 * C_M)))]
      with X hX1 hX4 hlog
    exact ⟨hX1, hX4, hlog⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X_mert, hX_mert⟩ := hev
  refine ⟨X_mert, fun X hX ↦ ?_⟩
  obtain ⟨hX1, hXpow, hlogX⟩ := hX_mert X hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  let y : ℝ := (X : ℝ) ^ (1 - ε / 2) / 2
  let x : ℝ := 8 * (X : ℝ) ^ (1 - ε / 4)
  have hy2 : 2 ≤ y := by dsimp only [y]; linarith
  have hyx : y ≤ x := by
    have hpow : (X : ℝ) ^ (1 - ε / 2) ≤ (X : ℝ) ^ (1 - ε / 4) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    dsimp only [y, x]
    linarith [Real.rpow_pos_of_pos hX_pos (1 - ε / 4)]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hlogX_ge_4log2 : 4 * Real.log 2 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX
  have hlogX_ge_log8 : Real.log 8 ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX
  have hlogX_ge_2CM : 2 * C_M ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogX
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlogy_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log y := by
    have hy_eq : Real.log y = (1 - ε / 2) * Real.log (X : ℝ) - Real.log 2 := by
      dsimp only [y]
      rw [Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num),
        Real.log_rpow hX_pos]
    rw [hy_eq]
    nlinarith
  have hlogx_le : Real.log x ≤ 2 * Real.log (X : ℝ) := by
    have hx_eq : Real.log x = Real.log 8 + (1 - ε / 4) * Real.log (X : ℝ) := by
      dsimp only [x]
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX_pos _).ne',
        Real.log_rpow hX_pos]
    rw [hx_eq]
    nlinarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hratio_le : Real.log x / Real.log y ≤ 4 := by
    rw [div_le_iff₀ hlogy_pos]
    nlinarith
  have hlog_ratio_le : Real.log (Real.log x / Real.log y) ≤ 2 := by
    calc Real.log (Real.log x / Real.log y)
        ≤ Real.log 4 := Real.log_le_log (div_pos hlogx_pos hlogy_pos) hratio_le
      _ = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (2 - 1) := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      _ = 2 := by norm_num
  have herr_le : C_M / Real.log y ≤ 1 := by
    rw [div_le_one hlogy_pos]
    linarith
  have hm := (abs_le.mp (hMert y x hy2 hyx)).2
  change ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 3
  linarith

/-
## Section 4: Mid-Range (`U_mid`) and High-Range (`U_hi`) Bounds for `gAll`
-/

private lemma integral_inv_sq_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / t ^ 2 = 1 / a - 1 / b := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -(1 / u)) (1 / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u⁻¹)) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hx0).neg
    have hfn : (fun u : ℝ ↦ -(1 / u)) = (fun u : ℝ ↦ -(u⁻¹)) := by ext u; simp [one_div]
    rw [hfn]
    refine h1.congr_deriv ?_
    simp [one_div]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / t ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    refine continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ ?_
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hx.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_sq_Icc (a b : ℝ) :
    ∫ t in a..b, t ^ 2 = b ^ 3 / 3 - a ^ 3 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    refine (h1.div_const 3).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) MeasureTheory.volume a b :=
    (continuous_id.pow 2).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_gAll_mid_le {C_em ε T₁ Tmax : ℝ} {X : ℕ} (U : Set ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hC_em : 0 < C_em)
    (hem1 : ∀ (M N : ℕ) (t : ℝ), 1 ≤ M → M ≤ N → t ≠ 0 →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤
        C_em * (1 / |t| + (1 + |t|) / (M : ℝ)))
    (hX_eps4 : 4 ≤ (X : ℝ) ^ (ε / 4))
    (hX_T₁ : T₁ ≤ (X : ℝ) ^ (ε / 8))
    (hprime_sum : ∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ) ≤ 3)
    (hT₁ : 1 ≤ T₁) (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Set.Icc T₁ Tmax) :
    ∫ t in U ∩ Set.Iic ((X : ℝ) ^ (ε / 8)), ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
      114 * C_em ^ 2 * (1 / T₁) := by
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hX0 : X = 0 := by
      have : (X : ℝ) < 1 := hlt
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
    subst hX0
    simp [Real.zero_rpow (by linarith only [hε0] : ε / 4 ≠ 0)] at hX_eps4
    linarith only [hX_eps4]
  have hX1 : 1 ≤ X := by exact_mod_cast hX_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX_ge1]
  have hX_eps2 : 4 ≤ (X : ℝ) ^ (ε / 2) :=
    le_trans hX_eps4 (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith))
  set T_cut : ℝ := (X : ℝ) ^ (ε / 8)
  have hT_cut_pos : 0 < T_cut := Real.rpow_pos_of_pos hX_pos _
  have hT₁_pos : 0 < T₁ := by linarith
  have hpt : ∀ t ∈ Set.Icc T₁ T_cut,
      ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
        18 * C_em ^ 2 * (1 / t ^ 2) + 288 * C_em ^ 2 * (t ^ 2 / (X : ℝ) ^ (ε / 2)) := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans hT₁ ht.1
    have ht_pos : 0 < t := by linarith
    have hinner : ∀ p ∈ topPrimeRange X ε,
        ‖∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
          ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤
        C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) := by
      intro p _
      by_cases hMN : cofLo X ε p ≤ cofHi X ε p
      · have hfl_ge4 : 4 ≤ ⌊(X : ℝ) ^ (ε / 4)⌋₊ := Nat.le_floor hX_eps4
        have hM_ge4 : 4 ≤ cofLo X ε p := le_trans hfl_ge4 (le_max_left _ _)
        have hM_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4) ≤ (cofLo X ε p : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (ε / 4))
          have hle : (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) ≤ (cofLo X ε p : ℝ) :=
            Nat.cast_le.mpr (le_max_left _ _)
          linarith
        have hbd := hem1 (cofLo X ε p) (cofHi X ε p) t (by omega) hMN ht_pos.ne'
        rw [abs_of_pos ht_pos] at hbd
        refine le_trans hbd ?_
        apply mul_le_mul_of_nonneg_left _ hC_em.le
        have hterm2 : (1 + t) / (cofLo X ε p : ℝ) ≤ 4 * t / (X : ℝ) ^ (ε / 4) := by
          calc (1 + t) / (cofLo X ε p : ℝ)
              ≤ (2 * t) / ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) :=
                div_le_div₀ (by linarith) (by linarith) (by positivity) hM_ge_half
            _ = 4 * t / (X : ℝ) ^ (ε / 4) := by ring
        linarith
      · push Not at hMN
        rw [Finset.Ioc_eq_empty_of_le hMN.le, Finset.sum_empty, norm_zero]
        positivity
    have hD_le : ‖dirPolyReal (gAll X ε) X t‖ ≤
        3 * C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) := by
      rw [dirPolyReal_gAll_factor hε0 hε1 hX_eps2 hX1 t]
      calc ‖∑ p ∈ topPrimeRange X ε,
              ((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
                ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
                  ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖
          ≤ ∑ p ∈ topPrimeRange X ε,
              ‖((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
                ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
                  ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ topPrimeRange X ε,
              ((1 : ℝ) / (p : ℝ)) * (C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4))) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)), norm_nit, mul_one]
            exact mul_le_mul_of_nonneg_left (hinner p hp) (by positivity)
        _ = (∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ)) *
              (C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4))) := (Finset.sum_mul ..).symm
        _ ≤ 3 * (C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4))) :=
            mul_le_mul_of_nonneg_right hprime_sum (by positivity)
        _ = 3 * C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) := by ring
    have hsq : ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
        (3 * C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hD_le 2
    have hpow2 : ((X : ℝ) ^ (ε / 4)) ^ 2 = (X : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      congr 1; ring
    have hsplit_sq : (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) ^ 2 ≤
        2 * (1 / t ^ 2) + 32 * (t ^ 2 / (X : ℝ) ^ (ε / 2)) := by
      have h1 : (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) ^ 2 ≤
          2 * (1 / t) ^ 2 + 2 * (4 * t / (X : ℝ) ^ (ε / 4)) ^ 2 := by
        nlinarith [sq_nonneg (1 / t - 4 * t / (X : ℝ) ^ (ε / 4))]
      have h2 : (1 / t) ^ 2 = 1 / t ^ 2 := by ring
      have h3 : (4 * t / (X : ℝ) ^ (ε / 4)) ^ 2 = 16 * (t ^ 2 / (X : ℝ) ^ (ε / 2)) := by
        rw [div_pow, hpow2]; ring
      linarith
    have h9 : (3 * C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4))) ^ 2 =
        9 * C_em ^ 2 * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) ^ 2 := by ring
    nlinarith [sq_nonneg C_em]
  have hsub_mid : U ∩ Set.Iic T_cut ⊆ Set.Icc T₁ T_cut :=
    fun t ht ↦ ⟨(hU_sub ht.1).1, ht.2⟩
  let g : ℝ → ℝ := fun t ↦
    18 * C_em ^ 2 * (1 / t ^ 2) + 288 * C_em ^ 2 * (t ^ 2 / (X : ℝ) ^ (ε / 2))
  have hg_cont : ContinuousOn g (Set.Icc T₁ T_cut) := by
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ ?_)
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hT₁_pos hx.1))
    · exact continuousOn_const.mul ((continuousOn_id.pow 2).div_const _)
  have hD_int_mid : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖dirPolyReal (gAll X ε) X t‖ ^ 2)
      (U ∩ Set.Iic T_cut) :=
    (((continuous_dirPolyReal_local (gAll X ε) X).norm).pow 2).integrableOn_Icc.mono_set hsub_mid
  have hg_int_Icc : MeasureTheory.IntegrableOn g (Set.Icc T₁ T_cut) :=
    hg_cont.integrableOn_Icc
  have hstep1 : ∫ t in U ∩ Set.Iic T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
      ∫ t in Set.Icc T₁ T_cut, g t := by
    calc ∫ t in U ∩ Set.Iic T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2
        ≤ ∫ t in U ∩ Set.Iic T_cut, g t :=
          MeasureTheory.setIntegral_mono_on hD_int_mid (hg_int_Icc.mono_set hsub_mid)
            (hU_meas.inter measurableSet_Iic) (fun t ht ↦ hpt t (hsub_mid ht))
      _ ≤ ∫ t in Set.Icc T₁ T_cut, g t :=
          MeasureTheory.setIntegral_mono_set hg_int_Icc
            (Filter.Eventually.of_forall fun t ↦ by dsimp only [g]; positivity)
            (Filter.Eventually.of_forall hsub_mid)
  have hint_g : ∫ t in Set.Icc T₁ T_cut, g t ≤ 114 * C_em ^ 2 * (1 / T₁) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hX_T₁]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ 18 * C_em ^ 2 * (1 / t ^ 2))
        MeasureTheory.volume T₁ T_cut := by
      apply ContinuousOn.intervalIntegrable_of_Icc hX_T₁
      refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ ?_)
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hT₁_pos hx.1))
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ 288 * C_em ^ 2 * (t ^ 2 / (X : ℝ) ^ (ε / 2)))
        MeasureTheory.volume T₁ T_cut :=
      (continuous_const.mul ((continuous_id.pow 2).div_const _)).intervalIntegrable T₁ T_cut
    change ∫ t in T₁..T_cut, (18 * C_em ^ 2 * (1 / t ^ 2) +
        288 * C_em ^ 2 * (t ^ 2 / (X : ℝ) ^ (ε / 2))) ≤ _
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul,
      show (fun t : ℝ ↦ 288 * C_em ^ 2 * (t ^ 2 / (X : ℝ) ^ (ε / 2))) =
        fun t : ℝ ↦ (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * t ^ 2 by ext t; ring,
      intervalIntegral.integral_const_mul,
      integral_inv_sq_Icc hT₁_pos hX_T₁, integral_sq_Icc T₁ T_cut]
    have hterm1 : 1 / T₁ - 1 / T_cut ≤ 1 / T₁ := by
      have : 0 ≤ 1 / T_cut := by positivity
      linarith
    have hT_cut3 : T_cut ^ 3 / (X : ℝ) ^ (ε / 2) = 1 / T_cut := by
      dsimp only [T_cut]
      have h1 : ((X : ℝ) ^ (ε / 8)) ^ 3 = (X : ℝ) ^ (3 * ε / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
      rw [h1, ← Real.rpow_sub hX_pos, show 3 * ε / 8 - ε / 2 = -(ε / 8) by ring,
        Real.rpow_neg hX_pos.le, one_div]
    have hterm2 : (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * (T_cut ^ 3 / 3 - T₁ ^ 3 / 3) ≤
        96 * C_em ^ 2 * (1 / T₁) := by
      have hsub_le : T_cut ^ 3 / 3 - T₁ ^ 3 / 3 ≤ T_cut ^ 3 / 3 := by
        linarith [show (0 : ℝ) ≤ T₁ ^ 3 / 3 by positivity]
      have h1 : (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * (T_cut ^ 3 / 3 - T₁ ^ 3 / 3) ≤
          (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * (T_cut ^ 3 / 3) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
      have h2 : (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * (T_cut ^ 3 / 3) =
          96 * C_em ^ 2 * (1 / T_cut) := by
        calc (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * (T_cut ^ 3 / 3)
            = 96 * C_em ^ 2 * (T_cut ^ 3 / (X : ℝ) ^ (ε / 2)) := by ring
          _ = 96 * C_em ^ 2 * (1 / T_cut) := by rw [hT_cut3]
      have h3 : 1 / T_cut ≤ 1 / T₁ := one_div_le_one_div_of_le hT₁_pos hX_T₁
      nlinarith [sq_nonneg C_em]
    nlinarith [sq_nonneg C_em]
  exact hstep1.trans hint_g

private lemma cofHi_le_eight_mul_cofLo {X p : ℕ} {ε : ℝ}
    (hp : 2 ≤ p) (hfl : 16 ≤ ⌊(X : ℝ) ^ (ε / 4)⌋₊) (hMN : cofLo X ε p < cofHi X ε p) :
    cofHi X ε p ≤ 8 * cofLo X ε p := by
  have hp_pos : 0 < p := by omega
  have hM_ge16 : 16 ≤ cofLo X ε p := le_trans hfl (le_max_left _ _)
  have hdiv_gt : 16 < 4 * X / p := lt_of_le_of_lt hM_ge16 (lt_of_lt_of_le hMN (min_le_right _ _))
  have h17p : 17 * p ≤ 4 * X := (Nat.le_div_iff_mul_le hp_pos).mp (by omega)
  have hp_le_Xm1 : p ≤ X - 1 := by omega
  set q : ℕ := (X - 1) / p
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le hp_pos).mpr (by simpa using hp_le_Xm1)
  have hX_le : X ≤ (q + 1) * p := by
    have hmod : p * q + (X - 1) % p = X - 1 := Nat.div_add_mod (X - 1) p
    have hlt := Nat.mod_lt (X - 1) hp_pos
    have : X - 1 < (q + 1) * p := by nlinarith
    omega
  have h4X_le : 4 * X ≤ 8 * q * p := by nlinarith
  have hdiv_le : 4 * X / p ≤ 8 * q := Nat.div_le_of_le_mul (by rw [mul_comm p]; exact h4X_le)
  exact le_trans (min_le_right _ _) (le_trans hdiv_le (Nat.mul_le_mul_left 8 (le_max_right _ _)))

private lemma sum_Ioc_dyadic_split {M N : ℕ} (hN8 : N ≤ 8 * M) (f : ℕ → ℂ) :
    ∑ a ∈ Finset.Ioc M N, f a =
      (∑ a ∈ Finset.Ioc M (min N (2 * M)), f a) +
      (∑ a ∈ Finset.Ioc (2 * M) (min N (4 * M)), f a) +
      (∑ a ∈ Finset.Ioc (4 * M) (min N (8 * M)), f a) := by
  have hunion : Finset.Ioc M N =
      (Finset.Ioc M (min N (2 * M)) ∪ Finset.Ioc (2 * M) (min N (4 * M))) ∪
      Finset.Ioc (4 * M) (min N (8 * M)) := by
    ext a
    simp only [Finset.mem_Ioc, Finset.mem_union, le_min_iff]
    omega
  have hd1 : Disjoint (Finset.Ioc M (min N (2 * M))) (Finset.Ioc (2 * M) (min N (4 * M))) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_Ioc, le_min_iff] at h1 h2
    omega
  have hd2 : Disjoint (Finset.Ioc M (min N (2 * M)) ∪ Finset.Ioc (2 * M) (min N (4 * M)))
      (Finset.Ioc (4 * M) (min N (8 * M))) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_union, Finset.mem_Ioc, le_min_iff] at h1 h2
    omega
  rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]

private lemma dyadic_piece_hi_bound {ε δ_zeta C_em C_zeta : ℝ} {K X A N' : ℕ} {t : ℝ}
    (hε0 : 0 < ε) (hC_em : 0 < C_em) (hC_zeta : 0 < C_zeta) (hδz : 0 < δ_zeta)
    (hK_ge : 4 / ε + 2 ≤ (K : ℝ))
    (hem1 : ∀ (M N : ℕ) (s : ℝ), 1 ≤ M → M ≤ N → s ≠ 0 →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤
        C_em * (1 / |s| + (1 + |s|) / (M : ℝ)))
    (hzeta : ∀ (A₀ M N : ℕ) (s : ℝ),
      4 ≤ A₀ → A₀ ≤ M → M ≤ N → N ≤ 2 * A₀ →
      (A₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ |s| → |s| ≤ (A₀ : ℝ) ^ K →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤ C_zeta * (A₀ : ℝ) ^ (-δ_zeta))
    (hX_ge1 : (1 : ℝ) ≤ (X : ℝ))
    (hX_2K : (2 : ℝ) ^ K ≤ (X : ℝ) ^ (ε / 2))
    (hA4 : 4 ≤ A) (hAN' : A ≤ N') (hN'2A : N' ≤ 2 * A)
    (hA_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4) ≤ (A : ℝ))
    (ht_lo : (X : ℝ) ^ (ε / 8) ≤ t) (ht_hi : t ≤ (X : ℝ)) :
    ‖∑ a ∈ Finset.Ioc A N', ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤
      max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta) *
        (X : ℝ) ^ (-(min (ε / 8) (ε * δ_zeta / 4))) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) ht_lo
  have ht_ge1 : 1 ≤ t := le_trans (Real.one_le_rpow hX_ge1 (by linarith)) ht_lo
  set η₀ : ℝ := min (ε / 8) (ε * δ_zeta / 4)
  set C_piece : ℝ := max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta)
  by_cases htsqrt : t < (A : ℝ) ^ ((1 : ℝ) / 2)
  · have hbd := hem1 A N' t (by omega) hAN' ht_pos.ne'
    rw [abs_of_pos ht_pos] at hbd
    have h1 : 1 / t ≤ (X : ℝ) ^ (-η₀) := by
      calc 1 / t ≤ 1 / (X : ℝ) ^ (ε / 8) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hX_pos _) ht_lo
        _ = (X : ℝ) ^ (-(ε / 8)) := by rw [Real.rpow_neg hX_pos.le, one_div]
        _ ≤ (X : ℝ) ^ (-η₀) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (neg_le_neg (min_le_left _ _))
    have h2 : (1 + t) / (A : ℝ) ≤ 4 * (X : ℝ) ^ (-η₀) := by
      have hnum : 1 + t ≤ 2 * (A : ℝ) ^ ((1 : ℝ) / 2) := by linarith
      have hA_inv : (A : ℝ) ^ ((1 : ℝ) / 2) / (A : ℝ) = (A : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hA_pos]
        congr 1; norm_num
      have hA_pow : (A : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (X : ℝ) ^ (-(ε / 8)) := by
        have hstep1 : (A : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hA_lo (by norm_num)
        have hstep2 : ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) ^ (-(1 / 2 : ℝ)) =
            (2 : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-(ε / 8)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_mul hX_pos.le, show (ε / 4) * (-(1 / 2 : ℝ)) = -(ε / 8) by ring,
            one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
        have h2sqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
          conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        calc (A : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-(ε / 8)) := by linarith
          _ ≤ 2 * (X : ℝ) ^ (-(ε / 8)) :=
              mul_le_mul_of_nonneg_right h2sqrt (by positivity)
      have hX_η : (X : ℝ) ^ (-(ε / 8)) ≤ (X : ℝ) ^ (-η₀) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (neg_le_neg (min_le_left _ _))
      calc (1 + t) / (A : ℝ)
          ≤ (2 * (A : ℝ) ^ ((1 : ℝ) / 2)) / (A : ℝ) :=
            div_le_div_of_nonneg_right hnum hA_pos.le
        _ = 2 * ((A : ℝ) ^ ((1 : ℝ) / 2) / (A : ℝ)) := by ring
        _ = 2 * (A : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hA_inv]
        _ ≤ 2 * (2 * (X : ℝ) ^ (-(ε / 8))) := by linarith
        _ ≤ 4 * (X : ℝ) ^ (-η₀) := by linarith
    calc ‖∑ a ∈ Finset.Ioc A N', ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖
        ≤ C_em * (1 / t + (1 + t) / (A : ℝ)) := hbd
      _ ≤ C_em * ((X : ℝ) ^ (-η₀) + 4 * (X : ℝ) ^ (-η₀)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_em.le
      _ = 5 * C_em * (X : ℝ) ^ (-η₀) := by ring
      _ ≤ C_piece * (X : ℝ) ^ (-η₀) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at htsqrt
    have ht_lo' : (A : ℝ) ^ ((1 : ℝ) / 2) ≤ |t| := by rwa [abs_of_pos ht_pos]
    have ht_hi' : |t| ≤ (A : ℝ) ^ K := by
      rw [abs_of_pos ht_pos]
      have hK_exp : 1 + ε / 2 ≤ (K : ℝ) * (ε / 4) := by
        have := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ ε / 4 by linarith)
        have hcalc : (4 / ε + 2) * (ε / 4) = 1 + ε / 2 := by field_simp [hε0.ne']; ring
        linarith
      have hpow_ge : (2 : ℝ) ^ K * (X : ℝ) ≤ ((X : ℝ) ^ (ε / 4)) ^ K := by
        calc (2 : ℝ) ^ K * (X : ℝ)
            ≤ (X : ℝ) ^ (ε / 2) * (X : ℝ) :=
              mul_le_mul_of_nonneg_right hX_2K hX_pos.le
          _ = (X : ℝ) ^ (1 + ε / 2) := by
              rw [add_comm, Real.rpow_add hX_pos, Real.rpow_one]
          _ ≤ (X : ℝ) ^ ((K : ℝ) * (ε / 4)) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 hK_exp
          _ = ((X : ℝ) ^ (ε / 4)) ^ K := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, mul_comm]
      have hX_le_halfK : (X : ℝ) ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) ^ K := by
        rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      exact le_trans ht_hi (le_trans hX_le_halfK (pow_le_pow_left₀ (by positivity) hA_lo K))
    have hbd := hzeta A A N' t hA4 le_rfl hAN' hN'2A ht_lo' ht_hi'
    have hA_pow : (A : ℝ) ^ (-δ_zeta) ≤ (2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-η₀) := by
      have h1 : (A : ℝ) ^ (-δ_zeta) ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) ^ (-δ_zeta) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hA_lo (by linarith)
      have h2 : ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) ^ (-δ_zeta) =
          (2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-(ε * δ_zeta / 4)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul hX_pos.le, show (ε / 4) * (-δ_zeta) = -(ε * δ_zeta / 4) by ring,
          one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
      have h3 : (X : ℝ) ^ (-(ε * δ_zeta / 4)) ≤ (X : ℝ) ^ (-η₀) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (neg_le_neg (min_le_right _ _))
      calc (A : ℝ) ^ (-δ_zeta)
          ≤ (2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-(ε * δ_zeta / 4)) := by linarith
        _ ≤ (2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-η₀) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    calc ‖∑ a ∈ Finset.Ioc A N', ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖
        ≤ C_zeta * (A : ℝ) ^ (-δ_zeta) := hbd
      _ ≤ C_zeta * ((2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-η₀)) :=
          mul_le_mul_of_nonneg_left hA_pow hC_zeta.le
      _ = C_zeta * (2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-η₀) := by ring
      _ ≤ C_piece * (X : ℝ) ^ (-η₀) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma norm_dirPolyReal_gAll_hi_le {ε δ_zeta C_em C_zeta : ℝ} {K X : ℕ} {t : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hC_em : 0 < C_em) (hC_zeta : 0 < C_zeta) (hδz : 0 < δ_zeta)
    (hK_ge : 4 / ε + 2 ≤ (K : ℝ))
    (hem1 : ∀ (M N : ℕ) (s : ℝ), 1 ≤ M → M ≤ N → s ≠ 0 →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤
        C_em * (1 / |s| + (1 + |s|) / (M : ℝ)))
    (hzeta : ∀ (A₀ M N : ℕ) (s : ℝ),
      4 ≤ A₀ → A₀ ≤ M → M ≤ N → N ≤ 2 * A₀ →
      (A₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ |s| → |s| ≤ (A₀ : ℝ) ^ K →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤ C_zeta * (A₀ : ℝ) ^ (-δ_zeta))
    (hX_eps4 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hX_2K : (2 : ℝ) ^ K ≤ (X : ℝ) ^ (ε / 2))
    (hprime_sum : ∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ) ≤ 3)
    (ht_lo : (X : ℝ) ^ (ε / 8) ≤ t) (ht_hi : t ≤ (X : ℝ)) :
    ‖dirPolyReal (gAll X ε) X t‖ ≤
      9 * max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta) *
        (X : ℝ) ^ (-(min (ε / 8) (ε * δ_zeta / 4))) := by
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hX0 : X = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hlt)
    subst hX0
    simp [Real.zero_rpow (by linarith : ε / 4 ≠ 0)] at hX_eps4
    linarith
  have hX1 : 1 ≤ X := by exact_mod_cast hX_ge1
  have hX_eps2 : 4 ≤ (X : ℝ) ^ (ε / 2) :=
    le_trans (by linarith : (4 : ℝ) ≤ (X : ℝ) ^ (ε / 4))
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith))
  set C_piece : ℝ := max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta)
  set η₀ : ℝ := min (ε / 8) (ε * δ_zeta / 4)
  have hC_piece_nn : 0 ≤ C_piece := le_trans (by positivity) (le_max_left _ _)
  have hinner : ∀ p ∈ topPrimeRange X ε,
      ‖∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
        ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤ 3 * C_piece * (X : ℝ) ^ (-η₀) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    set M := cofLo X ε p
    set N := cofHi X ε p
    by_cases hMN : M < N
    · have hfl16 : 16 ≤ ⌊(X : ℝ) ^ (ε / 4)⌋₊ := Nat.le_floor hX_eps4
      have hM16 : 16 ≤ M := le_trans hfl16 (le_max_left _ _)
      have hM_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4) ≤ (M : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (ε / 4))
        have hle : (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
        linarith
      have hN8 : N ≤ 8 * M := cofHi_le_eight_mul_cofLo hp2 hfl16 hMN
      rw [sum_Ioc_dyadic_split hN8]
      have hpiece : ∀ A : ℕ, M ≤ A →
          ‖∑ a ∈ Finset.Ioc A (min N (2 * A)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤
            C_piece * (X : ℝ) ^ (-η₀) := by
        intro A hMA
        by_cases hle : A ≤ min N (2 * A)
        · exact dyadic_piece_hi_bound hε0 hC_em hC_zeta hδz hK_ge hem1 hzeta hX_ge1 hX_2K
            (by omega) hle (min_le_right _ _)
            (le_trans hM_lo (Nat.cast_le.mpr hMA)) ht_lo ht_hi
        · push Not at hle
          rw [Finset.Ioc_eq_empty_of_le hle.le, Finset.sum_empty, norm_zero]
          positivity
      have hp1 := hpiece M le_rfl
      have hp2' : ‖∑ a ∈ Finset.Ioc (2 * M) (min N (4 * M)),
          ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤ C_piece * (X : ℝ) ^ (-η₀) := by
        simpa [show 2 * (2 * M) = 4 * M by ring] using hpiece (2 * M) (by omega)
      have hp3 : ‖∑ a ∈ Finset.Ioc (4 * M) (min N (8 * M)),
          ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤ C_piece * (X : ℝ) ^ (-η₀) := by
        simpa [show 2 * (4 * M) = 8 * M by ring] using hpiece (4 * M) (by omega)
      have htri1 := norm_add_le
        ((∑ a ∈ Finset.Ioc M (min N (2 * M)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a) +
         ∑ a ∈ Finset.Ioc (2 * M) (min N (4 * M)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a)
        (∑ a ∈ Finset.Ioc (4 * M) (min N (8 * M)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a)
      have htri2 := norm_add_le
        (∑ a ∈ Finset.Ioc M (min N (2 * M)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a)
        (∑ a ∈ Finset.Ioc (2 * M) (min N (4 * M)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a)
      linarith
    · push Not at hMN
      rw [Finset.Ioc_eq_empty_of_le hMN, Finset.sum_empty, norm_zero]
      positivity
  rw [dirPolyReal_gAll_factor hε0 hε1 hX_eps2 hX1 t]
  calc ‖∑ p ∈ topPrimeRange X ε,
          ((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
            ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
              ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖
      ≤ ∑ p ∈ topPrimeRange X ε,
          ‖((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
            ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
              ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ topPrimeRange X ε,
          ((1 : ℝ) / (p : ℝ)) * (3 * C_piece * (X : ℝ) ^ (-η₀)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)), norm_nit, mul_one]
        exact mul_le_mul_of_nonneg_left (hinner p hp) (by positivity)
    _ = (∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ)) * (3 * C_piece * (X : ℝ) ^ (-η₀)) :=
        (Finset.sum_mul ..).symm
    _ ≤ 3 * (3 * C_piece * (X : ℝ) ^ (-η₀)) :=
        mul_le_mul_of_nonneg_right hprime_sum (by positivity)
    _ = 9 * C_piece * (X : ℝ) ^ (-η₀) := by ring

private lemma integral_gAll_hi_le {ε αTop δ_zeta C_em C_zeta ρ T₁ Tmax : ℝ} {K X : ℕ}
    (U : Set ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hC_em : 0 < C_em) (hC_zeta : 0 < C_zeta) (hδz : 0 < δ_zeta) (hρ : 0 < ρ)
    (hK_ge : 4 / ε + 2 ≤ (K : ℝ))
    (hα_le : αTop ≤ min (ε / 8) (ε * δ_zeta / 4) / 2)
    (hem1 : ∀ (M N : ℕ) (s : ℝ), 1 ≤ M → M ≤ N → s ≠ 0 →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤
        C_em * (1 / |s| + (1 + |s|) / (M : ℝ)))
    (hzeta : ∀ (A₀ M N : ℕ) (s : ℝ),
      4 ≤ A₀ → A₀ ≤ M → M ≤ N → N ≤ 2 * A₀ →
      (A₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ |s| → |s| ≤ (A₀ : ℝ) ^ K →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤ C_zeta * (A₀ : ℝ) ^ (-δ_zeta))
    (hX_eps4 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hX_2K : (2 : ℝ) ^ K ≤ (X : ℝ) ^ (ε / 2))
    (hX_hi : 4 * (9 * max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta)) ^ 2 / ρ ≤
      (X : ℝ) ^ (min (ε / 8) (ε * δ_zeta / 4) / 2))
    (hX_ρ : 8 / ρ ≤ (X : ℝ))
    (hprime_sum : ∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ) ≤ 3)
    (hT₁ : 1 ≤ T₁) (hTmax : Tmax ≤ (X : ℝ))
    (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Set.Icc T₁ Tmax)
    (hU_card : ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U) →
      (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop)) :
    ∫ t in U ∩ Set.Ioi ((X : ℝ) ^ (ε / 8)), ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤ ρ := by
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hX0 : X = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hlt)
    subst hX0
    simp [Real.zero_rpow (by linarith only [hε0] : ε / 4 ≠ 0)] at hX_eps4
    linarith only [hX_eps4]
  have hX1 : 1 ≤ X := by exact_mod_cast hX_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX_ge1]
  set T_cut : ℝ := (X : ℝ) ^ (ε / 8)
  set η₀ : ℝ := min (ε / 8) (ε * δ_zeta / 4)
  set C_piece : ℝ := max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta)
  have hC_piece_nn : 0 ≤ C_piece := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨W_even, W_odd, hWe_ws, hWo_ws, hWe_sub, hWo_sub, hdisc⟩ :=
    integral_le_wellSpaced_sum (continuous_dirPolyReal_local (gAll X ε) X)
      hX1 hT₁ hTmax (hU_meas.inter measurableSet_Ioi)
      (Set.inter_subset_left.trans hU_sub)
  have hW_bd : ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U ∩ Set.Ioi T_cut) →
      ∑ t ∈ W, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
        (9 * C_piece) ^ 2 * (X : ℝ) ^ (-(η₀ / 2)) := by
    intro W hW_ws hW_sub
    have hpt : ∀ t ∈ W, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
        (9 * C_piece) ^ 2 * (X : ℝ) ^ (-(2 * η₀)) := by
      intro t ht
      have ht_mem := hW_sub t ht
      have ht_lo : (X : ℝ) ^ (ε / 8) ≤ t := le_of_lt ht_mem.2
      have ht_hi : t ≤ (X : ℝ) := le_trans (hU_sub ht_mem.1).2 hTmax
      have h1 := norm_dirPolyReal_gAll_hi_le hε0 hε1 hC_em hC_zeta hδz hK_ge hem1 hzeta
        hX_eps4 hX_2K hprime_sum ht_lo ht_hi
      have hsq : ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
          (9 * C_piece * (X : ℝ) ^ (-η₀)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hpow : ((X : ℝ) ^ (-η₀)) ^ 2 = (X : ℝ) ^ (-(2 * η₀)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
        congr 1; ring
      calc ‖dirPolyReal (gAll X ε) X t‖ ^ 2
          ≤ (9 * C_piece * (X : ℝ) ^ (-η₀)) ^ 2 := hsq
        _ = (9 * C_piece) ^ 2 * ((X : ℝ) ^ (-η₀)) ^ 2 := by ring
        _ = (9 * C_piece) ^ 2 * (X : ℝ) ^ (-(2 * η₀)) := by rw [hpow]
    have hcard : (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop) :=
      hU_card W hW_ws fun t ht ↦ (hW_sub t ht).1
    calc ∑ t ∈ W, ‖dirPolyReal (gAll X ε) X t‖ ^ 2
        ≤ ∑ _t ∈ W, ((9 * C_piece) ^ 2 * (X : ℝ) ^ (-(2 * η₀))) := Finset.sum_le_sum hpt
      _ = (W.card : ℝ) * ((9 * C_piece) ^ 2 * (X : ℝ) ^ (-(2 * η₀))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X : ℝ) ^ (3 * αTop) * ((9 * C_piece) ^ 2 * (X : ℝ) ^ (-(2 * η₀))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (9 * C_piece) ^ 2 * ((X : ℝ) ^ (3 * αTop) * (X : ℝ) ^ (-(2 * η₀))) := by ring
      _ = (9 * C_piece) ^ 2 * (X : ℝ) ^ (3 * αTop - 2 * η₀) := by
          rw [← Real.rpow_add hX_pos, sub_eq_add_neg]
      _ ≤ (9 * C_piece) ^ 2 * (X : ℝ) ^ (-(η₀ / 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hα_le])) (by positivity)
  have hWe_bd := hW_bd W_even hWe_ws hWe_sub
  have hWo_bd := hW_bd W_odd hWo_ws hWo_sub
  have hterm_main : 2 * ((9 * C_piece) ^ 2 * (X : ℝ) ^ (-(η₀ / 2))) ≤ ρ / 2 := by
    have hXη_pos : 0 < (X : ℝ) ^ (η₀ / 2) := Real.rpow_pos_of_pos hX_pos _
    have hmul : 4 * (9 * C_piece) ^ 2 ≤ ρ * (X : ℝ) ^ (η₀ / 2) := by
      simpa [mul_comm] using (div_le_iff₀ hρ).mp hX_hi
    rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv]
    have hrew : 2 * ((9 * C_piece) ^ 2 / (X : ℝ) ^ (η₀ / 2)) =
        (2 * (9 * C_piece) ^ 2) / (X : ℝ) ^ (η₀ / 2) := by ring
    rw [hrew, div_le_iff₀ hXη_pos]
    linarith only [hmul]
  have hterm_err : 4 / (X : ℝ) ≤ ρ / 2 := by
    rw [div_le_iff₀ hX_pos]
    have h8 : 8 ≤ (X : ℝ) * ρ := (div_le_iff₀ hρ).mp hX_ρ
    linarith only [h8]
  linarith only [hdisc, hWe_bd, hWo_bd, hterm_main, hterm_err]

/-
## Section 5: Main Public Theorem (`integral_U_small`)
-/

/-- Mean-square upper bound on `∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2` over any sparse
frequency set `U ⊆ [T₁, Tmax]` whose 1-well-spaced subsets have size at most `X ^ (3 * αTop)`. -/
theorem integral_U_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (αTop C_U : ℝ), 0 < αTop ∧ αTop < 1 / 20 ∧ 0 < C_U ∧
      ∀ {ρ K_cut T₁ : ℝ}, 0 < ρ → ρ < 1 / 4 → 1 ≤ K_cut → 1 ≤ T₁ →
        ∃ X₀ : ℕ, ∀ {X h : ℕ} {Tmax : ℝ} (L : ScaleLadder X ε αTop) (U : Set ℝ),
          X₀ ≤ X → T₁ ≤ Tmax → Tmax ≤ (X : ℝ) →
          L.Bounds h ρ K_cut →
          MeasurableSet U → U ⊆ Set.Icc T₁ Tmax →
          (∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U) →
            (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop)) →
          ∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤ C_U * (ρ + 1 / T₁) := by
  let K : ℕ := ⌈4 / ε⌉₊ + 2
  have hK2 : 2 ≤ K := by omega
  have hK_ge : 4 / ε + 2 ≤ (K : ℝ) := by
    have hceil : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil (4 / ε)
    simp only [K, Nat.cast_add, Nat.cast_ofNat]
    linarith
  obtain ⟨δ_zeta, C_zeta, hδz, hCz, hzeta⟩ := zeta_poly_power_saving K hK2
  obtain ⟨C_em, hC_em, hem1⟩ := dirichlet_zeta_em1
  obtain ⟨C_HM, hC_HM, hHM⟩ := halasz_montgomery_short_Icc4
  obtain ⟨C_bad, hC_bad, hgBad_sum⟩ := gBad_sum_le
  obtain ⟨X_mert, hX_mert⟩ := topPrimeRange_recip_sum_le hε0 hε1
  let η₀ : ℝ := min (ε / 8) (ε * δ_zeta / 4)
  have hη₀_pos : 0 < η₀ := lt_min (by linarith) (by positivity)
  let αTop : ℝ := min (1 / 30) (η₀ / 2)
  have hα_pos : 0 < αTop := lt_min (by norm_num) (by linarith)
  have hα_lt : αTop < 1 / 20 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h3α_le : 3 * αTop ≤ 1 / 3 := by
    have : αTop ≤ 1 / 30 := min_le_left _ _
    linarith
  have hα_le_η : αTop ≤ η₀ / 2 := min_le_right _ _
  let C_U : ℝ := max (8 * C_HM * C_bad + 4) (228 * C_em ^ 2)
  have hC_U_pos : 0 < C_U := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨αTop, C_U, hα_pos, hα_lt, hC_U_pos, ?_⟩
  intro ρ K_cut T₁ hρ0 hρ1 _hK_cut hT₁
  let C_piece : ℝ := max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta)
  have htend_eps4 : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (ε / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 4)).comp tendsto_natCast_atTop_atTop
  have htend_eps8 : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (ε / 8)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 8)).comp tendsto_natCast_atTop_atTop
  have htend_eps2 : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp tendsto_natCast_atTop_atTop
  have htend_η : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (η₀ / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < η₀ / 2)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      4 ≤ X ∧
      X_mert ≤ X ∧
      8 / ρ ≤ (X : ℝ) ∧
      16 ≤ (X : ℝ) ^ (ε / 4) ∧
      T₁ ≤ (X : ℝ) ^ (ε / 8) ∧
      (2 : ℝ) ^ K ≤ (X : ℝ) ^ (ε / 2) ∧
      4 * (9 * C_piece) ^ 2 / ρ ≤ (X : ℝ) ^ (η₀ / 2) := by
    filter_upwards [Filter.eventually_ge_atTop 4,
      Filter.eventually_ge_atTop X_mert,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 / ρ),
      htend_eps4.eventually_ge_atTop 16,
      htend_eps8.eventually_ge_atTop T₁,
      htend_eps2.eventually_ge_atTop ((2 : ℝ) ^ K),
      htend_η.eventually_ge_atTop (4 * (9 * C_piece) ^ 2 / ρ)]
      with X h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun {X h Tmax} L U hX _hT hTmax hB hU_meas hU_sub hU_card ↦ ?_⟩
  obtain ⟨hX4, hXmert, hX_ρ8, hX_eps4, hX_T₁, hX_2K, hX_hi⟩ := hX₀ X hX
  have hprime_sum : ∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ) ≤ 3 := hX_mert X hXmert
  -- Step 1: Split `gGood = gAll - gBad`
  have hint_good : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖dirPolyReal (gGood L) X t‖ ^ 2) U :=
    (((continuous_dirPolyReal_local (gGood L) X).norm).pow 2).integrableOn_Icc.mono_set hU_sub
  have hint_all : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖dirPolyReal (gAll X ε) X t‖ ^ 2) U :=
    (((continuous_dirPolyReal_local (gAll X ε) X).norm).pow 2).integrableOn_Icc.mono_set hU_sub
  have hint_bad : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖dirPolyReal (gBad L) X t‖ ^ 2) U :=
    (((continuous_dirPolyReal_local (gBad L) X).norm).pow 2).integrableOn_Icc.mono_set hU_sub
  have hsplit_good :
      ∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
        2 * (∫ t in U, ‖dirPolyReal (gAll X ε) X t‖ ^ 2) +
        2 * (∫ t in U, ‖dirPolyReal (gBad L) X t‖ ^ 2) := by
    have hmono : ∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
        ∫ t in U, (2 * ‖dirPolyReal (gAll X ε) X t‖ ^ 2 +
          2 * ‖dirPolyReal (gBad L) X t‖ ^ 2) := by
      refine MeasureTheory.setIntegral_mono_on hint_good
        ((hint_all.const_mul 2).add (hint_bad.const_mul 2)) hU_meas fun t _ ↦ ?_
      rw [dirPolyReal_gGood_eq_sub L t]
      exact norm_sub_sq_le_two_mul _ _
    rw [MeasureTheory.integral_add (hint_all.const_mul 2) (hint_bad.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    exact hmono
  -- Step 2: Bound `gBad` integral
  have hBad_sum_inst : (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n ≤ C_bad * ρ :=
    hgBad_sum L hε0 hε1 hρ0 (by linarith) (by linarith) hB.hS_pos hB.hS_inv_sum hB.hP0_inv
  have hBad_int : ∫ t in U, ‖dirPolyReal (gBad L) X t‖ ^ 2 ≤ (4 * C_HM * C_bad + 1) * ρ :=
    integral_gBad_le L U hC_HM hC_bad
      (fun W a hW hdist ↦ hHM X W a hX4 hW hdist)
      hBad_sum_inst hX4 h3α_le hρ0
      (le_trans (div_le_div_of_nonneg_right (by norm_num) hρ0.le) hX_ρ8)
      hT₁ hTmax hU_meas hU_sub hU_card
  -- Step 3: Split `U` at `T_cut = X ^ (ε / 8)` for `gAll`
  set T_cut : ℝ := (X : ℝ) ^ (ε / 8)
  have hU_union : U = (U ∩ Set.Iic T_cut) ∪ (U ∩ Set.Ioi T_cut) := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro ht
      rcases le_or_gt t T_cut with hle | hgt
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr ⟨ht, hgt⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hU_disj : Disjoint (U ∩ Set.Iic T_cut) (U ∩ Set.Ioi T_cut) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt.mpr (Set.mem_Iic.mp ht1.2) (Set.mem_Ioi.mp ht2.2)
  have hAll_split :
      ∫ t in U, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 =
        (∫ t in U ∩ Set.Iic T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2) +
        (∫ t in U ∩ Set.Ioi T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2) := by
    conv_lhs => rw [hU_union]
    exact MeasureTheory.setIntegral_union hU_disj (hU_meas.inter measurableSet_Ioi)
      (hint_all.mono_set Set.inter_subset_left) (hint_all.mono_set Set.inter_subset_left)
  have hAll_mid :
      ∫ t in U ∩ Set.Iic T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤ 114 * C_em ^ 2 * (1 / T₁) :=
    integral_gAll_mid_le U hε0 hε1 hC_em hem1 (by linarith) hX_T₁ hprime_sum hT₁ hU_meas hU_sub
  have hAll_hi :
      ∫ t in U ∩ Set.Ioi T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤ ρ :=
    integral_gAll_hi_le U hε0 hε1 hC_em hCz hδz hρ0 hK_ge hα_le_η hem1 hzeta
      hX_eps4 hX_2K hX_hi hX_ρ8 hprime_sum hT₁ hTmax hU_meas hU_sub hU_card
  -- Step 4: Combine all estimates
  have hC1 : 8 * C_HM * C_bad + 4 ≤ C_U := le_max_left _ _
  have hC2 : 228 * C_em ^ 2 ≤ C_U := le_max_right _ _
  have hinvT₁_nn : 0 ≤ 1 / T₁ := by positivity
  calc ∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2
      ≤ 2 * (∫ t in U, ‖dirPolyReal (gAll X ε) X t‖ ^ 2) +
          2 * (∫ t in U, ‖dirPolyReal (gBad L) X t‖ ^ 2) := hsplit_good
    _ ≤ 2 * (114 * C_em ^ 2 * (1 / T₁) + ρ) + 2 * ((4 * C_HM * C_bad + 1) * ρ) := by
        linarith
    _ = (8 * C_HM * C_bad + 4) * ρ + (228 * C_em ^ 2) * (1 / T₁) := by ring
    _ ≤ C_U * ρ + C_U * (1 / T₁) :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 hρ0.le)
          (mul_le_mul_of_nonneg_right hC2 hinvT₁_nn)
    _ = C_U * (ρ + 1 / T₁) := by ring

end Erdos1201.Ws54
