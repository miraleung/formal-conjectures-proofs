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
public import Erdos1201.Ws54Reduction
public import Erdos1201.Ws54MVT
public import Erdos1201.Ws54Parseval
public import Erdos1201.Ws54CofactorSetup
public import Erdos1201.Ws54RamareLadder
public import Erdos1201.Ws54TopScaleU

/-! # WS54 Final Assembly for Erdős Problem 1201 -/

@[expose] public section

open Finset

namespace Erdos1201.Ws54

private lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hpos : 0 < 1 - t := by linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hprod : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t
        ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = Real.exp (-t + t) := (Real.exp_add (-t) t).symm
      _ = 1 := by simp
  have hquad : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hle : (1 - t) * Real.exp t ≤ (1 - t) * (1 + 2 * t) := hprod.trans hquad
  exact le_of_mul_le_mul_left hle hpos

open scoped Classical in
private lemma multAvg_gGood_eq_zero_of_mem_BadDyadic {X h : ℕ} {ε αTop : ℝ}
    (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hh : 1 ≤ h)
    (hX_2h : 2 * h ≤ X) (hX_pow : 4 ≤ (X : ℝ) ^ (ε / 2))
    {n : ℕ} (hn : n ∈ BadDyadic X (4 * h) ε)
    {u : ℝ} (hu : u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) :
    multAvg (gGood L) X ((h : ℝ) / (2 * (X : ℝ))) (Real.exp u) = 0 := by
  have hn_mem := Finset.mem_filter.mp hn
  have hn_Ico := Finset.mem_Ico.mp hn_mem.1
  have hn_bad := hn_mem.2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hx_ge : (n : ℝ) ≤ Real.exp u := by
    have := Real.exp_le_exp.mpr hu.1
    rwa [Real.exp_log hn_pos] at this
  have hx_lt : Real.exp u < (n : ℝ) + 1 := by
    have := Real.exp_lt_exp.mpr hu.2
    rwa [Real.exp_log (by linarith)] at this
  set δ₁ : ℝ := (h : ℝ) / (2 * (X : ℝ))
  have hδ₁_nonneg : 0 ≤ δ₁ := by positivity
  have hδ₁_le : δ₁ ≤ 1 / 2 := by
    dsimp only [δ₁]
    rw [div_le_iff₀ (by positivity)]
    have h2h : (2 * h : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_2h
    linarith
  unfold multAvg
  suffices hsum :
      ∑ m ∈ (Finset.Icc X (4 * X)).filter
        (fun (m : ℕ) ↦ Real.exp u < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp u * Real.exp δ₁),
        gGood L m / (m : ℝ) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_f := Finset.mem_filter.mp hm
  have hm_gt : Real.exp u < (m : ℝ) := hm_f.2.1
  have hm_le : (m : ℝ) ≤ Real.exp u * Real.exp δ₁ := hm_f.2.2
  have hn_lt_m : n < m := by
    have : (n : ℝ) < (m : ℝ) := lt_of_le_of_lt hx_ge hm_gt
    exact_mod_cast this
  have hm_le_nk : m ≤ n + 4 * h := by
    have hexp := exp_le_one_add_two_mul hδ₁_nonneg hδ₁_le
    have h1 : Real.exp u * Real.exp δ₁ ≤ ((n : ℝ) + 1) * (1 + 2 * δ₁) := by
      exact mul_le_mul hx_lt.le hexp (Real.exp_pos _).le (by linarith)
    have h2 : 2 * δ₁ = (h : ℝ) / (X : ℝ) := by
      dsimp only [δ₁]; field_simp
    have h3 : ((n : ℝ) + 1) * (1 + 2 * δ₁) ≤ (n : ℝ) + 1 + 2 * (h : ℝ) := by
      rw [h2]
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (X : ℝ) := by
        have : n + 1 ≤ 2 * X := by omega
        exact_mod_cast this
      have hdiv : ((n : ℝ) + 1) * ((h : ℝ) / (X : ℝ)) ≤ 2 * (h : ℝ) := by
        calc ((n : ℝ) + 1) * ((h : ℝ) / (X : ℝ))
            ≤ (2 * (X : ℝ)) * ((h : ℝ) / (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hn1_le (by positivity)
          _ = 2 * (h : ℝ) := by field_simp
      linarith
    have h4 : (m : ℝ) ≤ (n : ℝ) + 4 * (h : ℝ) := by
      have hh_real : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have h5 : (m : ℝ) ≤ ((n + 4 * h : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h5
  have hg_zero : gGood L m = 0 := by
    by_contra hne
    have hg1 : gGood L m = 1 := by
      unfold gGood at hne ⊢
      split_ifs at hne ⊢
      · rfl
      · exact False.elim (hne rfl)
    obtain ⟨p, hp_prime, hp_dvd, hp_gt⟩ := gGood_eq_one_imp_large_prime L hε0 hε1 hX_pow hg1
    have hi_le : m - n ≤ 4 * h := by omega
    have hadd : n + (m - n) = m := by omega
    have hp_le := hn_bad (m - n) hi_le p hp_prime (by rwa [hadd])
    linarith
  rw [hg_zero, zero_div]

open scoped Classical in
private lemma multAvg_gGood_eq_sub {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (δ x : ℝ) :
    multAvg (gGood L) X δ x = multAvg (gAll X ε) X δ x - multAvg (gBad L) X δ x := by
  unfold multAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  unfold gBad
  ring

open scoped Classical in
private lemma card_S_bad_le {X k : ℕ} {ε αTop δ₂ μ B_bad : ℝ}
    (L : ScaleLadder X ε αTop)
    (hX : 1 ≤ X) (hδ0 : 0 < δ₂) (hμ : 0 < μ)
    (hX_δ : (2 : ℝ) / δ₂ ≤ (X : ℝ))
    (hsum_bad : ∑ m ∈ Finset.Icc X (4 * X), gBad L m ≤ B_bad) :
    let S_bad : Finset ℕ := (BadDyadic X k ε).filter fun n ↦
      ∃ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
        μ < multAvg (gBad L) X δ₂ (Real.exp u)
    (S_bad.card : ℝ) ≤ (5 / μ) * B_bad := by
  intro S_bad
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hstep1 : ∀ n ∈ S_bad,
      μ * δ₂ * (X : ℝ) ≤
        ∑ m ∈ Finset.Icc X (4 * X),
          if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
          then gBad L m else 0 := by
    intro n hn
    have hn_f := Finset.mem_filter.mp hn
    have hn_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn_f.1).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    obtain ⟨u, hu, hμ_lt⟩ := hn_f.2
    have hx_ge : (n : ℝ) ≤ Real.exp u := by
      have := Real.exp_le_exp.mpr hu.1
      rwa [Real.exp_log hn_pos] at this
    have hx_lt : Real.exp u < (n : ℝ) + 1 := by
      have := Real.exp_lt_exp.mpr hu.2
      rwa [Real.exp_log (by linarith)] at this
    unfold multAvg at hμ_lt
    have hmul : μ * δ₂ < ∑ m ∈ (Finset.Icc X (4 * X)).filter
        (fun (m : ℕ) ↦ Real.exp u < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp u * Real.exp δ₂),
        gBad L m / (m : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hμ_lt hδ0
      rwa [one_div, inv_mul_eq_div, div_mul_cancel₀ _ hδ0.ne'] at h1
    have hle_X : ∑ m ∈ (Finset.Icc X (4 * X)).filter
        (fun (m : ℕ) ↦ Real.exp u < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp u * Real.exp δ₂),
        gBad L m / (m : ℝ) ≤
      (1 / (X : ℝ)) * ∑ m ∈ Finset.Icc X (4 * X),
        if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
        then gBad L m else 0 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_ge : (X : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      split_ifs with h1 h2 h2
      · rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (gBad_nonneg L m) hX_pos hm_ge
      · exfalso
        apply h2
        exact ⟨lt_of_le_of_lt hx_ge h1.1,
          h1.2.trans (mul_le_mul_of_nonneg_right hx_lt.le (Real.exp_pos _).le)⟩
      · exact mul_nonneg (by positivity) (gBad_nonneg L m)
      · simp
    have hcomb := mul_le_mul_of_nonneg_right (hmul.le.trans hle_X) hX_pos.le
    have hcancel : (1 / (X : ℝ)) * (∑ m ∈ Finset.Icc X (4 * X),
        if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
        then gBad L m else 0) * (X : ℝ) =
      ∑ m ∈ Finset.Icc X (4 * X),
        if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
        then gBad L m else 0 := by
      field_simp
    linarith
  have hsum_all :
      (S_bad.card : ℝ) * (μ * δ₂ * (X : ℝ)) ≤
        ∑ m ∈ Finset.Icc X (4 * X),
          (∑ n ∈ S_bad,
            if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
            then gBad L m else 0) := by
    calc (S_bad.card : ℝ) * (μ * δ₂ * (X : ℝ))
        = ∑ _n ∈ S_bad, (μ * δ₂ * (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S_bad, ∑ m ∈ Finset.Icc X (4 * X),
            if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
            then gBad L m else 0 := Finset.sum_le_sum hstep1
      _ = ∑ m ∈ Finset.Icc X (4 * X), ∑ n ∈ S_bad,
            if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
            then gBad L m else 0 := Finset.sum_comm
  have hinner : ∀ m ∈ Finset.Icc X (4 * X),
      (∑ n ∈ S_bad,
        if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
        then gBad L m else 0) ≤
      (5 * (X : ℝ) * δ₂) * gBad L m := by
    intro m hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (gBad_nonneg L m)
    set K : ℕ := ⌊(m : ℝ) * δ₂⌋₊ + 2
    have hsub : S_bad.filter (fun (n : ℕ) ↦ (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂) ⊆
        Finset.Ico (m - K) m := by
      intro n hn
      have hcond := (Finset.mem_filter.mp hn).2
      have hnm : n < m := by exact_mod_cast hcond.1
      have hexp_neg : 1 - δ₂ ≤ Real.exp (-δ₂) := by
        have := Real.add_one_le_exp (-δ₂)
        linarith
      have hm_le_n1 : (m : ℝ) * Real.exp (-δ₂) ≤ (n : ℝ) + 1 := by
        have h1 := mul_le_mul_of_nonneg_right hcond.2 (Real.exp_pos (-δ₂)).le
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
        exact h1
      have hm_sub : (m : ℝ) - (m : ℝ) * δ₂ ≤ (n : ℝ) + 1 := by
        have h1 : (m : ℝ) * (1 - δ₂) ≤ (m : ℝ) * Real.exp (-δ₂) :=
          mul_le_mul_of_nonneg_left hexp_neg (Nat.cast_nonneg m)
        linarith
      have hK_gt : (m : ℝ) * δ₂ + 1 < (K : ℝ) := by
        dsimp only [K]
        have hfl := Nat.lt_floor_add_one ((m : ℝ) * δ₂)
        push_cast
        linarith
      have hmn_lt : (m : ℝ) - (n : ℝ) < (K : ℝ) := by linarith
      have hmn_nat : m - n < K := by
        have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm.le
        exact_mod_cast (hcast.symm ▸ hmn_lt)
      exact Finset.mem_Ico.mpr ⟨by omega, hnm⟩
    have hcard_le : (S_bad.filter (fun (n : ℕ) ↦
        (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂)).card ≤ K := by
      calc _ ≤ (Finset.Ico (m - K) m).card := Finset.card_le_card hsub
        _ = m - (m - K) := Nat.card_Ico _ _
        _ ≤ K := by omega
    have hK_le : (K : ℝ) ≤ 5 * (X : ℝ) * δ₂ := by
      dsimp only [K]
      have hfl : (⌊(m : ℝ) * δ₂⌋₊ : ℝ) ≤ (m : ℝ) * δ₂ := Nat.floor_le (by positivity)
      have hm_le : (m : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h2_le : 2 ≤ (X : ℝ) * δ₂ := by
        have := (div_le_iff₀ hδ0).mp hX_δ
        linarith
      have hmd : (m : ℝ) * δ₂ ≤ 4 * (X : ℝ) * δ₂ := by
        nlinarith [hm_le, hδ0]
      push_cast
      linarith
    exact (Nat.cast_le.mpr hcard_le).trans hK_le
  have htot : (S_bad.card : ℝ) * (μ * δ₂ * (X : ℝ)) ≤ (5 * (X : ℝ) * δ₂) * B_bad := by
    calc (S_bad.card : ℝ) * (μ * δ₂ * (X : ℝ))
        ≤ ∑ m ∈ Finset.Icc X (4 * X), (5 * (X : ℝ) * δ₂) * gBad L m :=
          hsum_all.trans (Finset.sum_le_sum hinner)
      _ = (5 * (X : ℝ) * δ₂) * ∑ m ∈ Finset.Icc X (4 * X), gBad L m :=
          (Finset.mul_sum ..).symm
      _ ≤ (5 * (X : ℝ) * δ₂) * B_bad :=
          mul_le_mul_of_nonneg_left hsum_bad (by positivity)
  have hden_pos : 0 < μ * δ₂ * (X : ℝ) := by positivity
  rw [← le_div_iff₀ hden_pos] at htot
  have hrhs : (5 * (X : ℝ) * δ₂) * B_bad / (μ * δ₂ * (X : ℝ)) = (5 / μ) * B_bad := by
    field_simp
  linarith

open scoped Classical in
private lemma dyadic_bad_bound_step
    {ε αTop η C_mvt C_bad C_R C_U μ B_var ρ T₁ δ₂ K_cut : ℝ} {h X : ℕ}
    (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hCmvt : 0 < C_mvt)
    (hMVT : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2 ≤ C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hμ_eq : μ = ε / 32) (hμ : 0 < μ)
    (hBvar_eq : B_var = (η / 8) * μ ^ 2)
    (hρ_var : 4 * (C_R + C_U) * ρ ≤ B_var / 4)
    (hρ_bad : (5 * C_bad * ρ) / μ ≤ η / 4)
    (hT₁_pos : 0 < T₁)
    (hT₁_var : 4 * C_U * (1 / T₁) ≤ B_var / 4)
    (hδ₂_pos : 0 < δ₂) (hδ₂_le : δ₂ ≤ 1 / 2)
    (hδ₂_var : 4 * (T₁ ^ 3 * δ₂ ^ 2) ≤ B_var / 4)
    (hK_pos : 0 < K_cut)
    (hK_var : 256 * C_mvt * (4 / K_cut + 4 / K_cut ^ 2) ≤ B_var / 4)
    (hh_ge1 : 1 ≤ h)
    (hX_ge16 : 16 ≤ X) (hX_2h : 2 * h ≤ X)
    (hX_δ₁₂ : (h : ℝ) / (2 * δ₂) ≤ (X : ℝ))
    (hX_Tmax : T₁ * (h : ℝ) / K_cut ≤ (X : ℝ))
    (hX_δ₂ : (2 : ℝ) / δ₂ ≤ (X : ℝ))
    (hX_pow2 : 4 ≤ (X : ℝ) ^ (ε / 2))
    (hInt_Tmax :
      ∫ t in T₁..(K_cut * (X : ℝ) / (h : ℝ)), ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
        C_R * ρ + C_U * (ρ + 1 / T₁))
    (hgAll_ge : ∀ x : ℝ, (X : ℝ) ≤ x → x ≤ 2 * (X : ℝ) →
      multAvg (gAll X ε) X δ₂ x ≥ ε / 16)
    (hsum_bad : ∑ m ∈ Finset.Icc X (4 * X), gBad L m ≤ C_bad * ρ * (X : ℝ)) :
    (#(BadDyadic X (4 * h) ε) : ℝ) ≤ (η / 2) * (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  let δ₁ : ℝ := (h : ℝ) / (2 * (X : ℝ))
  let Tmax : ℝ := K_cut * (X : ℝ) / (h : ℝ)
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_le_δ₂ : δ₁ ≤ δ₂ := by
    show (h : ℝ) / (2 * (X : ℝ)) ≤ δ₂
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (show (0 : ℝ) < 2 * δ₂ by positivity)).mp hX_δ₁₂
    linarith [h1]
  have hT₁_le_Tmax : T₁ ≤ Tmax := by
    show T₁ ≤ K_cut * (X : ℝ) / (h : ℝ)
    rw [le_div_iff₀ hh_pos]
    have h1 := (div_le_iff₀ hK_pos).mp hX_Tmax
    linarith [h1]
  have hParseval :
      ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
        (multAvg (gGood L) X δ₁ (Real.exp u) - multAvg (gGood L) X δ₂ (Real.exp u)) ^ 2 ≤ B_var := by
    have hP := short_interval_parseval_bound hCmvt
      (fun T N a hT hN ↦ by simpa [dirPoly] using hMVT T N a hT hN)
      (gGood L) X δ₁ δ₂ T₁ Tmax (by omega) hδ₁_pos hδ₁_le_δ₂ hδ₂_le hT₁_pos hT₁_le_Tmax
      (gGood_nonneg L) (gGood_le_one L)
    have htail1 : 1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) ≤ 4 / K_cut := by
      have heq : Tmax * δ₁ ^ 2 * (X : ℝ) = K_cut * (h : ℝ) / 4 := by
        dsimp only [Tmax, δ₁]; field_simp; ring
      rw [heq]
      have h1 : K_cut / 4 ≤ K_cut * (h : ℝ) / 4 := by
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge1
        nlinarith [hK_pos, hh1]
      calc 1 / (K_cut * (h : ℝ) / 4)
          ≤ 1 / (K_cut / 4) := one_div_le_one_div_of_le (by positivity) h1
        _ = 4 / K_cut := by field_simp
    have htail2 : 1 / (Tmax * δ₁) ^ 2 = 4 / K_cut ^ 2 := by
      have heq : Tmax * δ₁ = K_cut / 2 := by
        dsimp only [Tmax, δ₁]; field_simp
      rw [heq]; field_simp; ring
    have htail :
        256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2) ≤ B_var / 4 := by
      calc 256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2)
          ≤ 256 * C_mvt * (4 / K_cut + 4 / K_cut ^ 2) := by
            rw [htail2]
            exact mul_le_mul_of_nonneg_left (add_le_add htail1 le_rfl) (by positivity)
        _ ≤ B_var / 4 := hK_var
    have hmid : 4 * (∫ t in T₁..Tmax, ‖dirPolyReal (gGood L) X t‖ ^ 2) ≤ B_var / 2 := by
      have h1 : 4 * (∫ t in T₁..Tmax, ‖dirPolyReal (gGood L) X t‖ ^ 2) ≤
          4 * (C_R + C_U) * ρ + 4 * C_U * (1 / T₁) := by
        have h2 : 4 * (C_R * ρ + C_U * (ρ + 1 / T₁)) =
            4 * (C_R + C_U) * ρ + 4 * C_U * (1 / T₁) := by ring
        linarith [hInt_Tmax, h2]
      linarith [h1, hρ_var, hT₁_var]
    linarith [hP, hδ₂_var, hmid, htail]
  set S_bad : Finset ℕ := (BadDyadic X (4 * h) ε).filter fun n ↦
    ∃ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
      μ < multAvg (gBad L) X δ₂ (Real.exp u)
  set S_good : Finset ℕ := (BadDyadic X (4 * h) ε).filter fun n ↦
    ∀ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
      multAvg (gBad L) X δ₂ (Real.exp u) ≤ μ
  have hBad_sub : BadDyadic X (4 * h) ε ⊆ S_good ∪ S_bad := by
    intro n hn
    rw [Finset.mem_union]
    by_cases hcond : ∃ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
        μ < multAvg (gBad L) X δ₂ (Real.exp u)
    · right; exact Finset.mem_filter.mpr ⟨hn, hcond⟩
    · left
      refine Finset.mem_filter.mpr ⟨hn, fun u hu ↦ ?_⟩
      by_contra hgt
      exact hcond ⟨u, hu, lt_of_not_ge hgt⟩
  have hS_good_le : (S_good.card : ℝ) ≤ (η / 4) * (X : ℝ) := by
    have hsub_Ico : S_good ⊆ Finset.Ico X (2 * X) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hgood_cond : ∀ n ∈ S_good, ∀ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
        multAvg (gGood L) X δ₁ (Real.exp u) = 0 ∧ μ ≤ multAvg (gGood L) X δ₂ (Real.exp u) := by
      intro n hn u hu
      have hn_f := Finset.mem_filter.mp hn
      have hn_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn_f.1).1
      have hzero := multAvg_gGood_eq_zero_of_mem_BadDyadic L hε0 hε1 hh_ge1 hX_2h hX_pow2 hn_f.1 hu
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hx_ge_X : (X : ℝ) ≤ Real.exp u := by
        have h1 : (n : ℝ) ≤ Real.exp u := by
          have := Real.exp_le_exp.mpr hu.1; rwa [Real.exp_log hn_pos] at this
        have h2 : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_Ico.1
        linarith [h1, h2]
      have hx_le_2X : Real.exp u ≤ 2 * (X : ℝ) := by
        have h1 : Real.exp u < (n : ℝ) + 1 := by
          have := Real.exp_lt_exp.mpr hu.2; rwa [Real.exp_log (by linarith [hn_pos])] at this
        have h2 : (n : ℝ) + 1 ≤ 2 * (X : ℝ) := by
          have : n + 1 ≤ 2 * X := by omega
          exact_mod_cast this
        linarith [h1, h2]
      have hgAll := hgAll_ge (Real.exp u) hx_ge_X hx_le_2X
      have hgBad_le : multAvg (gBad L) X δ₂ (Real.exp u) ≤ μ := hn_f.2 u hu
      refine ⟨hzero, ?_⟩
      rw [multAvg_gGood_eq_sub]
      linarith [hgAll, hgBad_le, hμ_eq]
    have hcard := card_bad_of_multAvg_l2 (gGood L) X δ₁ δ₂ B_var μ S_good (by omega) hμ
      hsub_Ico hParseval hgood_cond
    have hrhs : (2 * (X : ℝ)) * B_var / μ ^ 2 = (η / 4) * (X : ℝ) := by
      rw [hBvar_eq]; field_simp; ring
    linarith [hcard, hrhs]
  have hS_bad_le : (S_bad.card : ℝ) ≤ (η / 4) * (X : ℝ) := by
    have h1 := card_S_bad_le (k := 4 * h) L (by omega) hδ₂_pos hμ hX_δ₂ hsum_bad
    calc (S_bad.card : ℝ)
        ≤ (5 / μ) * (C_bad * ρ * (X : ℝ)) := h1
      _ = ((5 * C_bad * ρ) / μ) * (X : ℝ) := by ring
      _ ≤ (η / 4) * (X : ℝ) := mul_le_mul_of_nonneg_right hρ_bad hX_pos.le
  have hcard_union : #(BadDyadic X (4 * h) ε) ≤ S_good.card + S_bad.card :=
    (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
  have hcard_real : (#(BadDyadic X (4 * h) ε) : ℝ) ≤ (S_good.card : ℝ) + (S_bad.card : ℝ) := by
    exact_mod_cast hcard_union
  linarith [hcard_real, hS_good_le, hS_bad_le]

open scoped Classical in
/-- Core dyadic bad-set density bound for every `ε ∈ (0, 1/4)` and `η > 0`: there exist `k, X₀`
such that for all `X ≥ X₀`, `|BadDyadic X k ε| ≤ (η / 2) * X`. -/
theorem dyadic_bad_bound :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ η : ℝ, 0 < η →
      ∃ k : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, (#(BadDyadic X k ε) : ℝ) ≤ (η / 2) * (X : ℝ) := by
  intro ε hε0 hε1 η hη
  -- Step 1: Collect all universal / ε-dependent constants
  obtain ⟨C_mvt, hCmvt, hMVT⟩ := dirichlet_mvt
  obtain ⟨C_bad, hCbad, hgBad⟩ := gBad_sum_le
  obtain ⟨C_R, hCR, hRamare⟩ := integral_T_and_U_split
  obtain ⟨αTop, C_U, hα0, hα1, hCU, hU_small⟩ := integral_U_small hε0 hε1
  -- Step 2: Fix non-circular parameter chain
  set μ : ℝ := ε / 32
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  set B_var : ℝ := (η / 8) * μ ^ 2
  have hBvar : 0 < B_var := by dsimp only [B_var]; positivity
  set ρ : ℝ := min (1 / 8) (min (B_var / (16 * (C_R + C_U))) (η * μ / (20 * C_bad)))
  have hρ0 : 0 < ρ := by
    dsimp only [ρ]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ1 : ρ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hρ_var : 4 * (C_R + C_U) * ρ ≤ B_var / 4 := by
    have h1 : ρ ≤ B_var / (16 * (C_R + C_U)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hden : 0 < 16 * (C_R + C_U) := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  have hρ_bad : (5 * C_bad * ρ) / μ ≤ η / 4 := by
    have h1 : ρ ≤ η * μ / (20 * C_bad) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < 20 * C_bad := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    rw [div_le_iff₀ hμ]
    linarith
  set T₁ : ℝ := max 1 (16 * C_U / B_var)
  have hT₁_ge1 : 1 ≤ T₁ := le_max_left _ _
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₁_var : 4 * C_U * (1 / T₁) ≤ B_var / 4 := by
    have h1 : 16 * C_U / B_var ≤ T₁ := le_max_right _ _
    have h2 : 16 * C_U ≤ T₁ * B_var := (div_le_iff₀ hBvar).mp h1
    rw [mul_one_div, div_le_iff₀ hT₁_pos]
    linarith
  set δ₂ : ℝ := min (1 / 2) (Real.sqrt (B_var / (16 * T₁ ^ 3)))
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hδ₂_le : δ₂ ≤ 1 / 2 := min_le_left _ _
  have hδ₂_var : 4 * (T₁ ^ 3 * δ₂ ^ 2) ≤ B_var / 4 := by
    have h1 : δ₂ ≤ Real.sqrt (B_var / (16 * T₁ ^ 3)) := min_le_right _ _
    have hsq : δ₂ ^ 2 ≤ B_var / (16 * T₁ ^ 3) := by
      calc δ₂ ^ 2 ≤ (Real.sqrt (B_var / (16 * T₁ ^ 3))) ^ 2 :=
            pow_le_pow_left₀ hδ₂_pos.le h1 2
        _ = B_var / (16 * T₁ ^ 3) := Real.sq_sqrt (by positivity)
    have h2 : 16 * T₁ ^ 3 * δ₂ ^ 2 ≤ B_var := by
      have := (le_div_iff₀ (show (0 : ℝ) < 16 * T₁ ^ 3 by positivity)).mp hsq
      linarith
    linarith
  set K_cut : ℝ := max 1 (8192 * C_mvt / B_var)
  have hK_ge1 : 1 ≤ K_cut := le_max_left _ _
  have hK_pos : 0 < K_cut := by linarith
  have hK_var : 256 * C_mvt * (4 / K_cut + 4 / K_cut ^ 2) ≤ B_var / 4 := by
    have h1 : 8192 * C_mvt / B_var ≤ K_cut := le_max_right _ _
    have h2 : 8192 * C_mvt ≤ K_cut * B_var := (div_le_iff₀ hBvar).mp h1
    have hsq_le : 1 / K_cut ^ 2 ≤ 1 / K_cut := by
      have hK_le_sq : K_cut ≤ K_cut ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le hK_pos hK_le_sq
    have hsum : 4 / K_cut + 4 / K_cut ^ 2 ≤ 8 / K_cut := by
      have : 4 / K_cut ^ 2 ≤ 4 / K_cut := by
        calc 4 / K_cut ^ 2 = 4 * (1 / K_cut ^ 2) := by ring
          _ ≤ 4 * (1 / K_cut) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
          _ = 4 / K_cut := by ring
      have h8 : 4 / K_cut + 4 / K_cut = 8 / K_cut := by ring
      linarith
    calc 256 * C_mvt * (4 / K_cut + 4 / K_cut ^ 2)
        ≤ 256 * C_mvt * (8 / K_cut) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2048 * C_mvt) / K_cut := by ring
      _ ≤ B_var / 4 := by
          rw [div_le_iff₀ hK_pos]
          linarith
  -- Step 3: Obtain `h` and `k = 4 * h`, then unify all `X₀` thresholds
  obtain ⟨h₀, hh₀, hladder⟩ := exists_scaleLadder hε0 hε1 hα0 hα1 hρ0 hρ1 hK_ge1
  set h : ℕ := max h₀ (max 100 ⌈K_cut⌉₊)
  have hh_ge_h₀ : h₀ ≤ h := le_max_left _ _
  have hh_ge100 : 100 ≤ h := (le_max_left 100 _).trans (le_max_right _ _)
  have hh_ge1 : 1 ≤ h := by omega
  have hK_le_h : K_cut ≤ (h : ℝ) :=
    (Nat.le_ceil K_cut).trans (by exact_mod_cast (le_max_right 100 _).trans (le_max_right _ _))
  obtain ⟨X₀_lad, hX₀_lad⟩ := hladder h hh_ge_h₀
  obtain ⟨X₀_gAll, hX₀_gAll⟩ := multAvg_gAll_ge hε0 hε1 hδ₂_pos hδ₂_le
  obtain ⟨X₀_Ucard, hX₀_Ucard⟩ := exceptional_set_U_card_bound hε0 hε1 hα0 hα1
  obtain ⟨X₀_Usmall, hX₀_Usmall⟩ := hU_small hρ0 hρ1 hK_ge1 hT₁_ge1
  have hpow_ev : ∀ᶠ X : ℕ in Filter.atTop, 16 ≤ (X : ℝ) ^ (ε / 4) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 16
  obtain ⟨X₀_pow, hX₀_pow⟩ := Filter.eventually_atTop.mp hpow_ev
  set X₀_aux : ℕ :=
    max (max 16 (2 * h))
      (max ⌈(h : ℝ) / (2 * δ₂)⌉₊ (max ⌈T₁ * (h : ℝ) / K_cut⌉₊ ⌈(2 : ℝ) / δ₂⌉₊))
  set X₀ : ℕ := max (max X₀_lad X₀_gAll) (max (max X₀_Ucard X₀_Usmall) (max X₀_pow X₀_aux))
  refine ⟨4 * h, X₀, fun X hX ↦ ?_⟩
  -- Unpack all thresholds for `X ≥ X₀`
  have hX_lad : X₀_lad ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX_gAll : X₀_gAll ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX_Ucard : X₀_Ucard ≤ X :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hX_Usmall : X₀_Usmall ≤ X :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hX_pow16 : 16 ≤ (X : ℝ) ^ (ε / 4) :=
    hX₀_pow X ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX)))
  have hX_aux : X₀_aux ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hX_ge16 : 16 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX_aux)
  have hX_2h : 2 * h ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX_aux)
  have hX_δ₁₂ : (h : ℝ) / (2 * δ₂) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hX_aux))
  have hX_Tmax : T₁ * (h : ℝ) / K_cut ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX_aux))))
  have hX_δ₂ : (2 : ℝ) / δ₂ ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX_aux))))
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hX_pow4 : 4 ≤ (X : ℝ) ^ (ε / 4) := by linarith
  have hX_pow2 : 4 ≤ (X : ℝ) ^ (ε / 2) := by
    have h1 : (X : ℝ) ^ (ε / 4) ≤ (X : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    linarith
  -- Step 4: Obtain the scale ladder `L` and set `Tmax`
  obtain ⟨L, hB⟩ := hX₀_lad X hX_lad
  set Tmax : ℝ := K_cut * (X : ℝ) / (h : ℝ)
  have hT₁_le_Tmax : T₁ ≤ Tmax := by
    dsimp only [Tmax]
    rw [le_div_iff₀ hh_pos]
    have h1 := (div_le_iff₀ hK_pos).mp hX_Tmax
    linarith [h1]
  have hTmax_le_X : Tmax ≤ (X : ℝ) := by
    dsimp only [Tmax]
    rw [div_le_iff₀ hh_pos]
    nlinarith [hK_le_h, hX_pos]
  have hTmax_Q0 : Tmax * (L.Q L.jZero : ℝ) ≤ (X : ℝ) := by
    dsimp only [Tmax]
    have hQ := hB.hQ0_le
    calc K_cut * (X : ℝ) / (h : ℝ) * (L.Q L.jZero : ℝ)
        ≤ K_cut * (X : ℝ) / (h : ℝ) * ((h : ℝ) / K_cut) :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = (X : ℝ) := by field_simp
  -- Step 5: Bound the L² integral on `[T₁, Tmax]` and the bad-cofactor sum, then finish
  have hInt_Tmax :
      ∫ t in T₁..Tmax, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤ C_R * ρ + C_U * (ρ + 1 / T₁) := by
    have h1 := hRamare L hε0 hε1 hα0 hα1 hρ0 hρ1 hK_ge1 hT₁_ge1 hT₁_le_Tmax hTmax_le_X
      hTmax_Q0 hX_pow16 hB
    have hUcard : ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U_set L T₁ Tmax) →
        (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop) :=
      hX₀_Ucard X h ρ K_cut T₁ Tmax L hX_Ucard hρ0 hρ1 hK_ge1 hT₁_ge1 hT₁_le_Tmax hTmax_le_X hB
    have h2 := hX₀_Usmall L (U_set L T₁ Tmax) hX_Usmall hT₁_le_Tmax hTmax_le_X hB
      (U_set_measurable L T₁ Tmax) (U_set_subset L T₁ Tmax) hUcard
    linarith [h1, h2]
  have hsum_bad : ∑ m ∈ Finset.Icc X (4 * X), gBad L m ≤ C_bad * ρ * (X : ℝ) := by
    have h1 := hgBad L hε0 hε1 hρ0 (by linarith [hρ1]) hX_pow4 hB.hS_pos hB.hS_inv_sum hB.hP0_inv
    have h2 := mul_le_mul_of_nonneg_right h1 hX_pos.le
    have hcancel : (1 / (X : ℝ)) * (∑ m ∈ Finset.Icc X (4 * X), gBad L m) * (X : ℝ) =
        ∑ m ∈ Finset.Icc X (4 * X), gBad L m := by field_simp
    linarith [h2, hcancel]
  exact dyadic_bad_bound_step L hε0 hε1 hCmvt hMVT rfl hμ rfl hρ_var hρ_bad hT₁_pos hT₁_var
    hδ₂_pos hδ₂_le hδ₂_var hK_pos hK_var hh_ge1 hX_ge16 hX_2h hX_δ₁₂ hX_Tmax hX_δ₂ hX_pow2
    hInt_Tmax (hX₀_gAll X hX_gAll) hsum_bad

open scoped Classical in
/-- Unconditional lower-density proof of Erdős Problem 1201 (`Ws54Set` is defeq to
`Erdos1201Set`). -/
theorem erdos_1201_proof :
    ∀ (ε : ℝ), ε > 0 → ∀ (η : EReal), η > 0 → ∃ k : ℕ,
      Filter.atTop.liminf (fun x : ℕ ↦
        (((Nat.count (· ∈ Ws54Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) :=
  erdos_1201_of_dyadic_bound dyadic_bad_bound

end Erdos1201.Ws54
