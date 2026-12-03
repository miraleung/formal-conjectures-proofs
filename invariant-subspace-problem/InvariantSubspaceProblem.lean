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

public import Mathlib

/-!
# Disproof of the Hilbert-Space Invariant Subspace Problem

Complete sorry-free construction of a bounded linear contraction on
`lp (fun _ : ℕ => ℂ) 2` whose only closed invariant subspaces are `⊥` and `⊤`.
-/

section InvariantSubspaceHelpers


namespace IspPartA

open Polynomial

/-- Sequence `h_k` of Taylor coefficients of `(1 - w)^(-1/ν)`. -/
noncomputable def hSeq (ν : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => hSeq ν k * ((k : ℝ) + 1 / (ν : ℝ)) / ((k : ℝ) + 1)

lemma hSeq_pos (ν : ℕ) (hν : 1 ≤ ν) (k : ℕ) : 0 < hSeq ν k := by
  induction k with
  | zero => simp [hSeq]
  | succ k ih =>
    rw [hSeq]
    have hν' : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
    positivity

lemma hSeq_le (ν : ℕ) (hν : 1 ≤ ν) (k : ℕ) (hk : 1 ≤ k) :
    hSeq ν k ≤ 1 / (ν : ℝ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [hSeq]
    have hν' : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
    have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    by_cases hk0 : k = 0
    · subst hk0
      simp [hSeq]
    · have hk1 : 1 ≤ k := by omega
      have ih' := ih hk1
      have hpos := hSeq_pos ν hν k
      have hfrac : ((k : ℝ) + 1 / (ν : ℝ)) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : 1 / (ν : ℝ) ≤ 1 := div_le_one_of_le₀ hν1 (by positivity)
        linarith
      calc hSeq ν k * ((k : ℝ) + 1 / (ν : ℝ)) / ((k : ℝ) + 1)
          = hSeq ν k * (((k : ℝ) + 1 / (ν : ℝ)) / ((k : ℝ) + 1)) := mul_div_assoc _ _ _
        _ ≤ hSeq ν k * 1 := mul_le_mul_of_nonneg_left hfrac hpos.le
        _ ≤ 1 / (ν : ℝ) := by linarith

lemma hSeq_rec (ν : ℕ) (k : ℕ) :
    ((k : ℝ) + 1) * hSeq ν (k + 1) = ((k : ℝ) + 1 / (ν : ℝ)) * hSeq ν k := by
  rw [hSeq]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk]

lemma g0_pow_identity (d ν : ℕ) (hd : 1 ≤ d) (hν : 1 ≤ ν) :
    let g₀ : Polynomial ℝ := ∑ k ∈ Finset.range d, C (hSeq ν k) * X ^ k
    ∀ k < d, ((1 - X) * g₀ ^ ν).coeff k = if k = 0 then 1 else 0 := by
  intro g₀ k hk
  have hg₀_coeff : ∀ m, g₀.coeff m = if m < d then hSeq ν m else 0 := by
    intro m
    simp [g₀, finsetSum_coeff]
  have hP0 : ((1 - X) * g₀ ^ ν).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_one, eval_X, sub_zero, one_mul,
      eval_pow, ← coeff_zero_eq_eval_zero, hg₀_coeff 0, ite_eq_left (by omega), hSeq, one_pow]
  by_cases hk0 : k = 0
  · subst hk0; exact hP0
  · rw [ite_eq_right hk0]
    have hν_pos : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let R : Polynomial ℝ := -g₀ + C (ν : ℝ) * ((1 - X) * g₀.derivative)
    have hR_coeff : ∀ m < d - 1, R.coeff m = 0 := by
      intro m hm
      have hm1 : m + 1 < d := by omega
      have hmd : m < d := by omega
      have hderiv_m : g₀.derivative.coeff m = ((m : ℝ) + 1 / (ν : ℝ)) * hSeq ν m := by
        rw [coeff_derivative, hg₀_coeff (m + 1), ite_eq_left hm1]
        rw [mul_comm]
        exact hSeq_rec ν m
      have hXderiv_m : (X * g₀.derivative).coeff m = (m : ℝ) * hSeq ν m := by
        cases m with
        | zero => simp
        | succ m' =>
          rw [coeff_X_mul, coeff_derivative, hg₀_coeff (m' + 1), ite_eq_left hmd]
          push_cast
          ring
      have hsub_m : ((1 - X) * g₀.derivative).coeff m = (1 / (ν : ℝ)) * hSeq ν m := by
        rw [sub_mul, one_mul, coeff_sub, hderiv_m, hXderiv_m]
        ring
      simp only [R, coeff_add, coeff_neg, coeff_C_mul, hg₀_coeff m, ite_eq_left hmd, hsub_m]
      field_simp [hν_pos]
      ring
    have hPderiv : ((1 - X) * g₀ ^ ν).derivative = g₀ ^ (ν - 1) * R := by
      have hpow : g₀ ^ ν = g₀ ^ (ν - 1) * g₀ := by
        cases ν with
        | zero => omega
        | succ ν' => simp [pow_succ]
      rw [derivative_mul, derivative_sub, derivative_one, derivative_X, zero_sub,
        derivative_pow, hpow]
      simp only [R]
      ring
    have hderiv_zero : ∀ m < d - 1, ((1 - X) * g₀ ^ ν).derivative.coeff m = 0 := by
      intro m hm
      rw [hPderiv, coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      simp at hx
      have hx2 : x.2 < d - 1 := by omega
      rw [hR_coeff x.2 hx2, mul_zero]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : m < d - 1 := by omega
    have h1 := hderiv_zero m hm
    rw [coeff_derivative] at h1
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h1).resolve_right (by exact_mod_cast hm_ne)

lemma multipliers_exist (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ (D : ℕ) (hD : 2 * d + 1 ≤ D) (u : Fin D → ℂ),
      u ⟨0, by omega⟩ = -1 ∧
      u ⟨D - 1, by omega⟩ = 1 ∧
      (∀ j : Fin D, j.val ≠ 0 → j.val ≠ D - 1 → ‖u j‖ ≤ τ) ∧
      (∀ k : ℕ, k < d →
        (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)).coeff k =
          if k = 0 then 1 else 0) := by
  let ν : ℕ := Nat.ceil ((2 * (d : ℝ)) / τ ^ (2 * d)) + 1
  have hν : 1 ≤ ν := by omega
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hτpow : 0 < τ ^ (2 * d) := pow_pos hτ0 (2 * d)
  have hν_gt : (2 * (d : ℝ)) / τ ^ (2 * d) < (ν : ℝ) := by
    have hceil :
        (2 * (d : ℝ)) / τ ^ (2 * d) ≤ (Nat.ceil ((2 * (d : ℝ)) / τ ^ (2 * d)) : ℝ) :=
      Nat.le_ceil _
    have hcast : (ν : ℝ) = (Nat.ceil ((2 * (d : ℝ)) / τ ^ (2 * d)) : ℝ) + 1 := by
      simp [ν]
    linarith
  let g₀ : Polynomial ℝ := ∑ k ∈ Finset.range d, C (hSeq ν k) * X ^ k
  let g : Polynomial ℝ := g₀.comp (X ^ 2)
  have hg_eq : g = ∑ k ∈ Finset.range d, C (hSeq ν k) * X ^ (2 * k) := by
    simp only [g, g₀, comp, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul]
  have hg_coeff : ∀ m, g.coeff m =
      ∑ k ∈ Finset.range d, if 2 * k = m then hSeq ν k else 0 := by
    intro m
    rw [hg_eq, finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl
  have hg_zero : g.coeff 0 = 1 := by
    rw [hg_coeff 0, Finset.sum_eq_single 0]
    · simp [hSeq]
    · intro k _ hk
      simp [show 2 * k ≠ 0 by omega]
    · intro h
      simp at h
      omega
  have hg_coeff_bound : ∀ m, 1 ≤ m → |g.coeff m| ≤ 1 / (ν : ℝ) := by
    intro m hm
    rw [hg_coeff m]
    by_cases he : ∃ k ∈ Finset.range d, 2 * k = m
    · obtain ⟨k, hk_mem, hk_eq⟩ := he
      have hk1 : 1 ≤ k := by omega
      have hsum : (∑ j ∈ Finset.range d, if 2 * j = m then hSeq ν j else 0) = hSeq ν k := by
        rw [Finset.sum_eq_single k]
        · simp [hk_eq]
        · intro j _ hj
          simp [show 2 * j ≠ m by omega]
        · intro h
          exact absurd hk_mem h
      rw [hsum, abs_of_pos (hSeq_pos ν hν k)]
      exact hSeq_le ν hν k hk1
    · have hsum : (∑ j ∈ Finset.range d, if 2 * j = m then hSeq ν j else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hne : 2 * j ≠ m := fun h => he ⟨j, hj, h⟩
        simp [hne]
      rw [hsum, abs_zero]
      positivity
  have hg_coeff_hi : ∀ m, 2 * d ≤ m → g.coeff m = 0 := by
    intro m hm
    rw [hg_coeff m]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    simp [show 2 * k ≠ m by omega]
  let Q : Polynomial ℝ := (1 - X) * g₀ ^ ν
  have hQ_id : ∀ k < d, Q.coeff k = if k = 0 then 1 else 0 := g0_pow_identity d ν hd hν
  have hQ_comp : (1 - X ^ 2) * g ^ ν = Q.comp (X ^ 2) := by
    simp only [Q, g, comp, eval₂_mul, eval₂_sub, eval₂_one, eval₂_X, eval₂_pow]
  have hQ_comp_coeff : ∀ m < d, ((1 - X ^ 2) * g ^ ν).coeff m = if m = 0 then 1 else 0 := by
    intro m hm
    rw [hQ_comp]
    have hcomp_sum : Q.comp (X ^ 2) = ∑ k ∈ Q.support, C (Q.coeff k) * X ^ (2 * k) := by
      rw [comp_eq_sum_left, sum_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul]
    rw [hcomp_sum, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hm0 : m = 0
    · subst hm0
      have h0mem : 0 ∈ Q.support := by
        rw [mem_support_iff, hQ_id 0 hd]
        norm_num
      rw [Finset.sum_eq_single 0]
      · simp [hQ_id 0 hd]
      · intro k _ hk
        split_ifs with h
        · omega
        · rfl
      · intro h; exact absurd h0mem h
    · rw [ite_eq_right hm0]
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with hk
      · have hkd : k < d := by omega
        rw [hQ_id k hkd, ite_eq_right (by omega)]
      · rfl
  let gC : Polynomial ℂ := g.map Complex.ofRealHom
  have hgC_zero : gC.coeff 0 = 1 := by
    simp [gC, hg_zero]
  have hgC_eval0 : gC.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, hgC_zero]
  have hgC_ne0 : gC ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hgC_zero
    norm_num at hgC_zero
  have h0_not_root : (0 : ℂ) ∉ gC.roots := by
    intro h
    rw [mem_roots hgC_ne0, IsRoot.def, hgC_eval0] at h
    norm_num at h
  have hsplits : gC.Splits := IsAlgClosed.splits gC
  have hprod_roots : gC = (gC.roots.map (fun r => 1 - C r⁻¹ * X)).prod := by
    have h1 := hsplits.eq_prod_roots
    have hcongr : gC.roots.map (fun r => X - C r) =
        gC.roots.map (fun r => C (-r) * (1 - C r⁻¹ * X)) := by
      refine Multiset.map_congr rfl fun r hr => ?_
      have hr0 : r ≠ 0 := fun h => h0_not_root (h ▸ hr)
      calc X - C r
          = -C r + C (r * r⁻¹) * X := by
            rw [mul_inv_cancel₀ hr0, map_one, one_mul, add_comm, sub_eq_add_neg]
        _ = C (-r) * (1 - C r⁻¹ * X) := by
            simp only [map_neg, map_mul]
            ring
    rw [hcongr, Multiset.prod_map_mul] at h1
    have hconst : (gC.roots.map (fun r => C (-r))).prod =
        C (gC.roots.map (fun r => -r)).prod := by
      rw [map_multiset_prod C, Multiset.map_map]
      rfl
    rw [hconst, ← mul_assoc, ← map_mul] at h1
    have heval0 := congr_arg (eval 0) h1
    rw [hgC_eval0, eval_mul, eval_C] at heval0
    have hprod_eval0 : (gC.roots.map (fun r => 1 - C r⁻¹ * X)).prod.eval 0 = 1 := by
      rw [eval_multiset_prod, Multiset.map_map]
      apply Multiset.prod_eq_one
      intro q hq
      rw [Multiset.mem_map] at hq
      obtain ⟨r, _, rfl⟩ := hq
      simp
    rw [hprod_eval0, mul_one] at heval0
    rw [← heval0, map_one, one_mul] at h1
    exact h1
  let lams : List ℂ := gC.roots.toList.map (fun r => r⁻¹)
  have hlams_prod : (lams.map (fun lam => 1 - C lam * X)).prod = gC := by
    simp only [lams, List.map_map, Function.comp_def]
    rw [← Multiset.prod_coe]
    nth_rw 2 [hprod_roots]
    congr 1
    rw [← Multiset.map_coe, Multiset.coe_toList]
  have hlams_bound : ∀ lam ∈ lams, ‖lam‖ ≤ τ := by
    intro lam hlam
    rw [List.mem_map] at hlam
    obtain ⟨r, hr, rfl⟩ := hlam
    rw [Multiset.mem_toList, mem_roots hgC_ne0, IsRoot.def] at hr
    by_contra hlt
    push Not at hlt
    have hr0 : r ≠ 0 := by
      intro h
      rw [h, hgC_eval0] at hr
      norm_num at hr
    have hlam0 : ‖r⁻¹‖ > 0 := lt_trans hτ0 hlt
    have heval_sum : gC.eval r = ∑ m ∈ Finset.range (2 * d), (g.coeff m : ℂ) * r ^ m := by
      rw [eval_eq_sum_range' (n := 2 * d)]
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp [gC]
      · by_cases hdeg : gC = 0
        · exact absurd hdeg hgC_ne0
        · rw [natDegree_lt_iff_degree_lt hdeg, degree_lt_iff_coeff_zero]
          intro m hm
          simp [gC, hg_coeff_hi m hm]
    rw [heval_sum] at hr
    have hsplit : ∑ m ∈ Finset.range (2 * d), (g.coeff m : ℂ) * r ^ m =
        1 + ∑ m ∈ Finset.Ico 1 (2 * d), (g.coeff m : ℂ) * r ^ m := by
      have h0d : 0 < 2 * d := by omega
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h0d]
      simp [hg_zero]
    rw [hsplit] at hr
    have hneg1 : (-1 : ℂ) = ∑ m ∈ Finset.Ico 1 (2 * d), (g.coeff m : ℂ) * r ^ m := by
      linear_combination -hr
    have hnorm1 : (1 : ℝ) = ‖∑ m ∈ Finset.Ico 1 (2 * d), (g.coeff m : ℂ) * r ^ m‖ := by
      rw [← hneg1, norm_neg, norm_one]
    have htri : ‖∑ m ∈ Finset.Ico 1 (2 * d), (g.coeff m : ℂ) * r ^ m‖ ≤
        ∑ m ∈ Finset.Ico 1 (2 * d), |g.coeff m| * ‖r‖ ^ m := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun m _ => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hr_norm_lt : ‖r‖ < τ⁻¹ := by
      rw [norm_inv] at hlt
      exact (lt_inv_comm₀ hτ0 (norm_pos_iff.mpr hr0)).mp hlt
    have hτ_inv_ge1 : 1 ≤ τ⁻¹ := one_le_inv₀ hτ0 |>.mpr hτ1
    have hterm_le : ∀ m ∈ Finset.Ico 1 (2 * d),
        |g.coeff m| * ‖r‖ ^ m ≤ (1 / (ν : ℝ)) * (τ⁻¹) ^ (2 * d) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hc : |g.coeff m| ≤ 1 / (ν : ℝ) := hg_coeff_bound m hm.1
      have hp1 : ‖r‖ ^ m ≤ (τ⁻¹) ^ m := pow_le_pow_left₀ (norm_nonneg r) hr_norm_lt.le m
      have hp2 : (τ⁻¹) ^ m ≤ (τ⁻¹) ^ (2 * d) := pow_le_pow_right₀ hτ_inv_ge1 hm.2.le
      exact mul_le_mul hc (hp1.trans hp2) (by positivity) (by positivity)
    have hsum_le : ∑ m ∈ Finset.Ico 1 (2 * d), |g.coeff m| * ‖r‖ ^ m ≤
        ((2 * d - 1 : ℕ) : ℝ) * ((1 / (ν : ℝ)) * (τ⁻¹) ^ (2 * d)) := by
      calc ∑ m ∈ Finset.Ico 1 (2 * d), |g.coeff m| * ‖r‖ ^ m
          ≤ ∑ _m ∈ Finset.Ico 1 (2 * d), (1 / (ν : ℝ)) * (τ⁻¹) ^ (2 * d) :=
            Finset.sum_le_sum hterm_le
        _ = ((2 * d - 1 : ℕ) : ℝ) * ((1 / (ν : ℝ)) * (τ⁻¹) ^ (2 * d)) := by
            simp [Nat.card_Ico]
    have hlt1 : ((2 * d - 1 : ℕ) : ℝ) * ((1 / (ν : ℝ)) * (τ⁻¹) ^ (2 * d)) < 1 := by
      have hpos_rhs : 0 < (1 / (ν : ℝ)) * (τ⁻¹) ^ (2 * d) := by positivity
      have hdm : ((2 * d - 1 : ℕ) : ℝ) < (2 * d : ℝ) := by
        exact_mod_cast (show 2 * d - 1 < 2 * d by omega)
      have hν_gt' : 2 * (d : ℝ) < (ν : ℝ) * τ ^ (2 * d) := (div_lt_iff₀ hτpow).mp hν_gt
      have hle1 : (2 * (d : ℝ)) * ((1 / (ν : ℝ)) * (τ⁻¹) ^ (2 * d)) < 1 := by
        rw [inv_pow, one_div]
        calc (2 * (d : ℝ)) * ((ν : ℝ)⁻¹ * (τ ^ (2 * d))⁻¹)
            = (2 * (d : ℝ)) / ((ν : ℝ) * τ ^ (2 * d)) := by ring
          _ < 1 := (div_lt_one (by positivity)).mpr hν_gt'
      calc ((2 * d - 1 : ℕ) : ℝ) * ((1 / (ν : ℝ)) * (τ⁻¹) ^ (2 * d))
          < (2 * (d : ℝ)) * ((1 / (ν : ℝ)) * (τ⁻¹) ^ (2 * d)) :=
            mul_lt_mul_of_pos_right hdm hpos_rhs
        _ < 1 := hle1
    linarith
  let mid : List ℂ := (List.replicate ν lams).flatten ++ List.replicate (2 * d - 1) 0
  let uList : List ℂ := [-1] ++ mid ++ [1]
  refine ⟨uList.length, ?_, fun j => uList[j], ?_, ?_, ?_, ?_⟩
  · simp [uList, mid]
    omega
  · simp [uList]
  · change uList[uList.length - 1]'(by simp [uList]) = 1
    simp only [uList]
    rw [List.getElem_append_right (by simp)]
    simp
  · intro j hj0 hjlast
    have hj_mem : uList[j] ∈ mid := by
      have hlen : uList.length = ([-1] ++ mid).length + 1 := by simp [uList]
      have hj_lt : j.val < ([-1] ++ mid).length := by
        have := j.isLt
        omega
      have h1 : uList[j.val] = ([-1] ++ mid)[j.val] :=
        List.getElem_append_left hj_lt
      have h2 : ([-1] ++ mid)[j.val] = mid[j.val - 1]'(by simp at hj_lt; omega) :=
        List.getElem_append_right (by simp; omega)
      rw [Fin.getElem_fin, h1, h2]
      exact List.getElem_mem _
    simp only [mid, List.mem_append, List.mem_flatten, List.mem_replicate] at hj_mem
    rcases hj_mem with ⟨l, ⟨_, rfl⟩, hl⟩ | ⟨_, h0⟩
    · exact hlams_bound _ hl
    · simp [h0, hτ0.le]
  · intro k hk
    have hprod_eq : (∏ j : Fin uList.length, (1 - C uList[j] * X)) =
        (uList.map (fun c => 1 - C c * X)).prod := by
      rw [← List.prod_ofFn (f := fun j : Fin uList.length => 1 - C uList[j] * X)]
      congr 1
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_map]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_map, Fin.getElem_fin]
    rw [hprod_eq]
    have hmap : (uList.map (fun c => 1 - C c * X)).prod =
        (1 - X ^ 2) * gC ^ ν := by
      simp only [uList, mid, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, map_neg, map_one, List.map_flatten,
        List.map_replicate]
      have hrep_flat : ((List.replicate ν (lams.map (fun c => 1 - C c * X))).flatten).prod =
          gC ^ ν := by
        rw [List.prod_flatten, List.map_replicate, List.prod_replicate, hlams_prod]
      have hzeros : (List.replicate (2 * d - 1) ((1 : Polynomial ℂ) - C 0 * X)).prod = 1 := by
        rw [List.prod_replicate]
        simp
      rw [hrep_flat, hzeros, mul_one]
      ring
    rw [hmap]
    have hmap_real : (1 - X ^ 2) * gC ^ ν = ((1 - X ^ 2) * g ^ ν).map Complex.ofRealHom := by
      simp [gC]
    rw [hmap_real, coeff_map, hQ_comp_coeff k hk]
    split_ifs <;> simp

end IspPartA

namespace IspPartB

open scoped ComplexInnerProductSpace

/-- A block `(K, t)` is a finite-dimensional complex Hilbert space `K` of dimension `d ≥ 1`
equipped with a nilpotent operator `t` (`t ^ d = 0`) and a cyclic vector `e`. -/
structure Block where
  K : Type
  [instNormed : NormedAddCommGroup K]
  [instInner : InnerProductSpace ℂ K]
  [instComplete : CompleteSpace K]
  [instFinDim : FiniteDimensional ℂ K]
  d : ℕ
  hd : 1 ≤ d
  hdim : Module.finrank ℂ K = d
  t : K →L[ℂ] K
  ht_nil : t ^ d = 0
  e : K
  he_cyc : LinearIndependent ℂ (fun i : Fin d => (t ^ (i : ℕ)) e)

attribute [local instance] Block.instNormed Block.instInner Block.instComplete Block.instFinDim

/-- The set `I₁(t)` of contractions of the form `p(t) * t ^ 2`. -/
def I1 {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] (t : K →L[ℂ] K) :
    Set (K →L[ℂ] K) :=
  { A | ‖A‖ ≤ 1 ∧ ∃ p : Polynomial ℂ, A = Polynomial.aeval t p * t ^ 2 }

/-- The cyclic basis `(t ^ i) e` of a `Block`. -/
noncomputable def Block.basis (B : Block) : Module.Basis (Fin B.d) ℂ B.K :=
  haveI : Nonempty (Fin B.d) := ⟨⟨0, B.hd⟩⟩
  Module.Basis.mk B.he_cyc (by
    have hfin : Module.finrank ℂ B.K = Fintype.card (Fin B.d) := by
      simp [B.hdim]
    exact (B.he_cyc.span_eq_top_of_card_eq_finrank hfin.symm).ge)

@[local simp]
lemma Block.basis_apply (B : Block) (i : Fin B.d) :
    B.basis i = (B.t ^ (i : ℕ)) B.e := by
  simp [Block.basis]

/-- Continuous coordinate functional for the cyclic basis of `B`. -/
noncomputable def Block.coordCLM (B : Block) (j : Fin B.d) : B.K →L[ℂ] ℂ :=
  haveI : Nonempty (Fin B.d) := ⟨⟨0, B.hd⟩⟩
  (B.basis.coord j).toContinuousLinearMap

lemma Block.coordCLM_apply (B : Block) (j : Fin B.d) (v : B.K) :
    B.coordCLM j v = B.basis.repr v j := by
  simp [Block.coordCLM]

/-- The constant `L(t)` bounding polynomial coefficients of elements of `I₁(t)`. -/
noncomputable def L_const (B : Block) : ℝ :=
  max 1 (∑ i : Fin (B.d - 2),
    ((i : ℕ) + 1 : ℝ) * ‖B.coordCLM ⟨(i : ℕ) + 2, by omega⟩‖ * ‖B.e‖)

lemma one_le_L_const (B : Block) : 1 ≤ L_const B :=
  le_max_left _ _

/-- Truncated polynomial `p_A` of degree `< B.d - 2` representing `A ∈ I₁(B.t)`. -/
noncomputable def poly_of (B : Block) (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t) :
    Polynomial ℂ :=
  ∑ i : Fin (B.d - 2),
    Polynomial.C ((Classical.choose hA.2).coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ)

private lemma pow_ge_nil (B : Block) {m : ℕ} (hm : B.d ≤ m) : B.t ^ m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, B.ht_nil, zero_mul]

lemma poly_of_spec (B : Block) (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t) :
    A = Polynomial.aeval B.t (poly_of B A hA) * B.t ^ 2 := by
  have hp := Classical.choose_spec hA.2
  conv_lhs => rw [hp]
  let p := Classical.choose hA.2
  have hdecomp : Polynomial.aeval B.t p * B.t ^ 2 =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i • (B.t ^ (i + 2)) := by
    nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow p]
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← pow_add]
    ext v
    simp [Algebra.algebraMap_eq_smul_one]
  have htrunc : Polynomial.aeval B.t (poly_of B A hA) * B.t ^ 2 =
      ∑ i : Fin (B.d - 2), p.coeff (i : ℕ) • (B.t ^ ((i : ℕ) + 2)) := by
    simp only [poly_of, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← pow_add]
    ext v
    simp only [Algebra.algebraMap_eq_smul_one, smul_apply]
    rfl
  have hrange : ∑ i : Fin (B.d - 2), p.coeff (i : ℕ) • B.t ^ ((i : ℕ) + 2) =
      ∑ i ∈ Finset.range (B.d - 2), p.coeff i • B.t ^ (i + 2) :=
    Fin.sum_univ_eq_sum_range (fun i => p.coeff i • B.t ^ (i + 2)) (B.d - 2)
  rw [hdecomp, htrunc, hrange]
  have h1 : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • B.t ^ (i + 2) =
      ∑ i ∈ Finset.range (max (p.natDegree + 1) (B.d - 2)),
        p.coeff i • B.t ^ (i + 2) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => ?_
    simp only [Finset.mem_range, not_lt] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_smul]
  have h2 : ∑ i ∈ Finset.range (B.d - 2), p.coeff i • B.t ^ (i + 2) =
      ∑ i ∈ Finset.range (max (p.natDegree + 1) (B.d - 2)),
        p.coeff i • B.t ^ (i + 2) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => ?_
    simp only [Finset.mem_range, not_lt] at hi
    rw [pow_ge_nil B (by omega), smul_zero]
  rw [h1, h2]

private lemma poly_of_coeff_eq_zero (B : Block) (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t)
    {n : ℕ} (hn : B.d - 2 ≤ n) : (poly_of B A hA).coeff n = 0 := by
  simp only [poly_of, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h
  · omega
  · rfl

private lemma poly_of_coeff (B : Block) (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t)
    (i : Fin (B.d - 2)) :
    (poly_of B A hA).coeff (i : ℕ) = (Classical.choose hA.2).coeff (i : ℕ) := by
  simp only [poly_of, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Fin.ext_iff.ne.mp hj.symm]
  · simp

private lemma poly_of_coeff_eq (B : Block) (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t)
    (i : Fin (B.d - 2)) :
    (poly_of B A hA).coeff (i : ℕ) = B.coordCLM ⟨(i : ℕ) + 2, by omega⟩ (A B.e) := by
  have hspec := poly_of_spec B A hA
  have hAe : A B.e = ∑ j : Fin (B.d - 2),
      (poly_of B A hA).coeff (j : ℕ) • B.basis ⟨(j : ℕ) + 2, by omega⟩ := by
    conv_lhs => rw [hspec]
    simp only [poly_of, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Finset.sum_mul, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← poly_of_coeff B A hA j]
    have hpow : (algebraMap ℂ (B.K →L[ℂ] B.K)) ((poly_of B A hA).coeff (j : ℕ)) *
        B.t ^ (j : ℕ) * B.t ^ 2 =
        (poly_of B A hA).coeff (j : ℕ) • B.t ^ ((j : ℕ) + 2) := by
      rw [mul_assoc, ← pow_add]
      ext v
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hpow]
    simp only [smul_apply, Block.basis_apply]
    rfl
  rw [hAe, map_sum, Finset.sum_eq_single i]
  · simp only [Block.coordCLM_apply, map_smul, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_eq_same, mul_one]
  · intro j _ hj
    have hne : (⟨(j : ℕ) + 2, by omega⟩ : Fin B.d) ≠ ⟨(i : ℕ) + 2, by omega⟩ := by
      intro heq
      apply hj
      ext
      have := congrArg Fin.val heq
      dsimp at this
      omega
    simp only [Block.coordCLM_apply, map_smul, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_eq_of_ne hne.symm, mul_zero]
  · simp

private lemma poly_of_coeff_sum_le (B : Block) (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t) :
    ∑ i : Fin (B.d - 2), ((i : ℕ) + 1 : ℝ) * ‖(poly_of B A hA).coeff (i : ℕ)‖ ≤
      L_const B := by
  refine le_trans ?_ (le_max_right _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [poly_of_coeff_eq B A hA i]
  have h1 : ‖B.coordCLM ⟨(i : ℕ) + 2, by omega⟩ (A B.e)‖ ≤
      ‖B.coordCLM ⟨(i : ℕ) + 2, by omega⟩‖ * ‖B.e‖ := by
    calc ‖B.coordCLM ⟨(i : ℕ) + 2, by omega⟩ (A B.e)‖
        ≤ ‖B.coordCLM ⟨(i : ℕ) + 2, by omega⟩‖ * ‖A B.e‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖B.coordCLM ⟨(i : ℕ) + 2, by omega⟩‖ * (‖A‖ * ‖B.e‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖B.coordCLM ⟨(i : ℕ) + 2, by omega⟩‖ * (1 * ‖B.e‖) := by
          gcongr
          exact hA.1
      _ = ‖B.coordCLM ⟨(i : ℕ) + 2, by omega⟩‖ * ‖B.e‖ := by ring
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma norm_pow_le_one {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    {X : H' →L[ℂ] H'} (hX : ‖X‖ ≤ 1) : ∀ k : ℕ, ‖X ^ k‖ ≤ 1
  | 0 => by
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | k + 1 => by
    rw [pow_succ]
    calc ‖X ^ k * X‖ ≤ ‖X ^ k‖ * ‖X‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_pow_le_one hX k) hX (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma norm_pow_sub_pow_le {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    {X Y : H' →L[ℂ] H'} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ∀ k : ℕ, ‖X ^ k - Y ^ k‖ ≤ (k : ℝ) * ‖X - Y‖
  | 0 => by simp
  | k + 1 => by
    have ih := norm_pow_sub_pow_le hX hY k
    have hsplit : X ^ (k + 1) - Y ^ (k + 1) = X ^ k * (X - Y) + (X ^ k - Y ^ k) * Y := by
      simp only [pow_succ, mul_sub, sub_mul]
      abel
    rw [hsplit]
    have hXk : ‖X ^ k‖ ≤ 1 := norm_pow_le_one hX k
    calc ‖X ^ k * (X - Y) + (X ^ k - Y ^ k) * Y‖
        ≤ ‖X ^ k * (X - Y)‖ + ‖(X ^ k - Y ^ k) * Y‖ := norm_add_le _ _
      _ ≤ ‖X ^ k‖ * ‖X - Y‖ + ‖X ^ k - Y ^ k‖ * ‖Y‖ := by
          gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖X - Y‖ + ((k : ℝ) * ‖X - Y‖) * 1 := by
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * ‖X - Y‖ := by push_cast; ring

private lemma aeval_poly_of_eq_sum (B : Block) (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t)
    {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H'] (X : H' →L[ℂ] H') :
    Polynomial.aeval X (poly_of B A hA) =
      ∑ i : Fin (B.d - 2), (poly_of B A hA).coeff (i : ℕ) • X ^ (i : ℕ) := by
  nth_rw 1 [poly_of]
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [poly_of_coeff B A hA i]
  ext v
  simp [Algebra.algebraMap_eq_smul_one]

lemma norm_aeval_poly_of_le (B : Block) (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t)
    {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    {X : H' →L[ℂ] H'} (hX : ‖X‖ ≤ 1) :
    ‖Polynomial.aeval X (poly_of B A hA)‖ ≤ L_const B := by
  rw [aeval_poly_of_eq_sum]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (poly_of_coeff_sum_le B A hA)
  rw [norm_smul]
  have hXi : ‖X ^ (i : ℕ)‖ ≤ 1 := norm_pow_le_one hX (i : ℕ)
  calc ‖(poly_of B A hA).coeff (i : ℕ)‖ * ‖X ^ (i : ℕ)‖
      ≤ ‖(poly_of B A hA).coeff (i : ℕ)‖ * 1 := by gcongr
    _ ≤ ((i : ℕ) + 1 : ℝ) * ‖(poly_of B A hA).coeff (i : ℕ)‖ := by
        rw [mul_one]
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])

lemma norm_aeval_poly_of_sub_le (B : Block) (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t)
    {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    {X Y : H' →L[ℂ] H'} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖Polynomial.aeval X (poly_of B A hA) - Polynomial.aeval Y (poly_of B A hA)‖ ≤
      L_const B * ‖X - Y‖ := by
  rw [aeval_poly_of_eq_sum, aeval_poly_of_eq_sum, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ i : Fin (B.d - 2),
        ‖(poly_of B A hA).coeff (i : ℕ) • X ^ (i : ℕ) -
          (poly_of B A hA).coeff (i : ℕ) • Y ^ (i : ℕ)‖
      ≤ ∑ i : Fin (B.d - 2),
          ((i : ℕ) + 1 : ℝ) * ‖(poly_of B A hA).coeff (i : ℕ)‖ * ‖X - Y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← smul_sub, norm_smul]
        have hpow := norm_pow_sub_pow_le hX hY (i : ℕ)
        calc ‖(poly_of B A hA).coeff (i : ℕ)‖ * ‖X ^ (i : ℕ) - Y ^ (i : ℕ)‖
            ≤ ‖(poly_of B A hA).coeff (i : ℕ)‖ * ((i : ℝ) * ‖X - Y‖) := by gcongr
          _ ≤ ‖(poly_of B A hA).coeff (i : ℕ)‖ * (((i : ℕ) + 1 : ℝ) * ‖X - Y‖) := by
              gcongr; linarith
          _ = ((i : ℕ) + 1 : ℝ) * ‖(poly_of B A hA).coeff (i : ℕ)‖ * ‖X - Y‖ := by ring
    _ = (∑ i : Fin (B.d - 2), ((i : ℕ) + 1 : ℝ) * ‖(poly_of B A hA).coeff (i : ℕ)‖) *
          ‖X - Y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ L_const B * ‖X - Y‖ := by
        gcongr
        exact poly_of_coeff_sum_le B A hA

lemma norm_aeval_poly_of_mul_sq_sub_le (B : Block) (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t)
    {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    {X Y : H' →L[ℂ] H'} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖Polynomial.aeval X (poly_of B A hA) * X ^ 2 -
        Polynomial.aeval Y (poly_of B A hA) * Y ^ 2‖ ≤
      2 * L_const B * ‖X - Y‖ := by
  have hmul : ∀ Z : H' →L[ℂ] H', Polynomial.aeval Z (poly_of B A hA) * Z ^ 2 =
      ∑ i : Fin (B.d - 2), (poly_of B A hA).coeff (i : ℕ) • Z ^ ((i : ℕ) + 2) := by
    intro Z
    rw [aeval_poly_of_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, ← pow_add]
  rw [hmul X, hmul Y, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ i : Fin (B.d - 2),
        ‖(poly_of B A hA).coeff (i : ℕ) • X ^ ((i : ℕ) + 2) -
          (poly_of B A hA).coeff (i : ℕ) • Y ^ ((i : ℕ) + 2)‖
      ≤ ∑ i : Fin (B.d - 2),
          2 * (((i : ℕ) + 1 : ℝ) * ‖(poly_of B A hA).coeff (i : ℕ)‖) * ‖X - Y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← smul_sub, norm_smul]
        have hpow := norm_pow_sub_pow_le hX hY ((i : ℕ) + 2)
        calc ‖(poly_of B A hA).coeff (i : ℕ)‖ * ‖X ^ ((i : ℕ) + 2) - Y ^ ((i : ℕ) + 2)‖
            ≤ ‖(poly_of B A hA).coeff (i : ℕ)‖ * ((((i : ℕ) + 2 : ℕ) : ℝ) * ‖X - Y‖) := by
              gcongr
          _ ≤ ‖(poly_of B A hA).coeff (i : ℕ)‖ * (2 * ((i : ℕ) + 1 : ℝ) * ‖X - Y‖) := by
              gcongr
              push_cast
              linarith
          _ = 2 * (((i : ℕ) + 1 : ℝ) * ‖(poly_of B A hA).coeff (i : ℕ)‖) * ‖X - Y‖ := by ring
    _ = 2 * (∑ i : Fin (B.d - 2), ((i : ℕ) + 1 : ℝ) * ‖(poly_of B A hA).coeff (i : ℕ)‖) *
          ‖X - Y‖ := by
        rw [← Finset.sum_mul, Finset.mul_sum]
    _ ≤ 2 * L_const B * ‖X - Y‖ := by
        gcongr
        exact poly_of_coeff_sum_le B A hA

/-! ### Operators on `K ^ D` -/

/-- The `ℓ²`-sum of `D` copies of `B.K`. -/
abbrev KD (B : Block) (D : ℕ) : Type := PiLp 2 (fun _ : Fin D => B.K)

/-- Isometric embedding of `B.K` into slot `j` of `KD B D`. -/
noncomputable def slotEmbed {B : Block} {D : ℕ} (j : Fin D) : B.K →L[ℂ] KD B D :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun b => (WithLp.equiv 2 (Fin D → B.K)).symm (Function.update 0 j b)
      map_add' := fun a b => by
        ext k
        by_cases hk : k = j <;> simp [hk]
      map_smul' := fun c a => by
        ext k
        by_cases hk : k = j <;> simp [hk]
      norm_map' := fun b => by
        rw [PiLp.norm_eq_of_L2]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hsum : ∑ k : Fin D, ‖((WithLp.equiv 2 (Fin D → B.K)).symm
            (Function.update 0 j b)) k‖ ^ 2 = ‖b‖ ^ 2 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk]
          · simp
        rw [hsum, Real.sqrt_sq (norm_nonneg b)] }

@[local simp]
lemma slotEmbed_apply_self {B : Block} {D : ℕ} (j : Fin D) (b : B.K) :
    (slotEmbed j b) j = b := by
  simp [slotEmbed]

@[local simp]
lemma slotEmbed_apply_ne {B : Block} {D : ℕ} {j k : Fin D} (h : k ≠ j) (b : B.K) :
    (slotEmbed j b) k = 0 := by
  simp [slotEmbed, h]

lemma norm_slotEmbed {B : Block} {D : ℕ} (j : Fin D) (b : B.K) :
    ‖slotEmbed j b‖ = ‖b‖ := by
  simp only [slotEmbed, LinearIsometry.coe_toContinuousLinearMap]
  exact LinearIsometry.norm_map _ b

lemma inner_slotEmbed_left {B : Block} {D : ℕ} (j : Fin D) (b : B.K) (v : KD B D) :
    inner ℂ (slotEmbed j b) v = inner ℂ b (v j) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- Projection onto slot `j` of `KD B D`. -/
noncomputable def slotProj {B : Block} {D : ℕ} (j : Fin D) : KD B D →L[ℂ] B.K :=
  LinearMap.mkContinuous
    { toFun := fun v => v j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun v => by
      rw [one_mul]
      exact PiLp.norm_apply_le v j)

@[local simp]
lemma slotProj_apply {B : Block} {D : ℕ} (j : Fin D) (v : KD B D) :
    slotProj j v = v j := rfl

lemma norm_slotProj_le {B : Block} {D : ℕ} (j : Fin D) :
    ‖(slotProj j : KD B D →L[ℂ] B.K)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `V⁻ v = √2 • v 0`. -/
noncomputable def Vminus {B : Block} {D : ℕ} (hD : 0 < D) : KD B D →L[ℂ] B.K :=
  (Real.sqrt 2 : ℂ) • slotProj ⟨0, hD⟩

/-- `V⁺ v = √2 • v (D - 1)`. -/
noncomputable def Vplus {B : Block} {D : ℕ} (hD : 0 < D) : KD B D →L[ℂ] B.K :=
  (Real.sqrt 2 : ℂ) • slotProj ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩

/-- `A ⊗ 1` acting slotwise on `KD B D`. -/
noncomputable def tensorOp {B : Block} {D : ℕ} (A : B.K →L[ℂ] B.K) :
    KD B D →L[ℂ] KD B D :=
  LinearMap.mkContinuous
    { toFun := fun v => (WithLp.equiv 2 (Fin D → B.K)).symm (fun j => A (v j))
      map_add' := fun u v => by ext j; simp
      map_smul' := fun c v => by ext j; simp }
    ‖A‖
    (fun v => by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      have hsq : ∑ j : Fin D, ‖A (v j)‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j : Fin D, ‖v j‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : ‖A (v j)‖ ≤ ‖A‖ * ‖v j‖ := ContinuousLinearMap.le_opNorm A (v j)
        nlinarith [norm_nonneg (A (v j)), norm_nonneg A, norm_nonneg (v j)]
      calc √(∑ j : Fin D, ‖A (v j)‖ ^ 2)
          ≤ √(‖A‖ ^ 2 * ∑ j : Fin D, ‖v j‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖A‖ * √(∑ j : Fin D, ‖v j‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])

@[local simp]
lemma tensorOp_apply {B : Block} {D : ℕ} (A : B.K →L[ℂ] B.K) (v : KD B D) (j : Fin D) :
    tensorOp A v j = A (v j) := rfl

lemma norm_tensorOp_le {B : Block} {D : ℕ} (A : B.K →L[ℂ] B.K) :
    ‖tensorOp (D := D) A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

/-- `A₋ ⊕ 0 ⊕ ... ⊕ 0 ⊕ A₊` on `KD B D`. -/
noncomputable def diagEnds {B : Block} {D : ℕ} (hD : 2 ≤ D)
    (Aminus Aplus : B.K →L[ℂ] B.K) : KD B D →L[ℂ] KD B D :=
  (slotEmbed ⟨0, by omega⟩).comp (Aminus.comp (slotProj ⟨0, by omega⟩)) +
    (slotEmbed ⟨D - 1, by omega⟩).comp (Aplus.comp (slotProj ⟨D - 1, by omega⟩))

/-! ### General `Block` Cyclic and Nilpotent Lemmas -/

private lemma aeval_mul_pow_apply (B : Block) (p : Polynomial ℂ) (v : B.K) :
    (Polynomial.aeval B.t p) v =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • (B.t ^ i) v := by
  nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow p]
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    FunLike.coe_sum, Finset.sum_apply, Algebra.algebraMap_eq_smul_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (p.coeff i • (1 : B.K →L[ℂ] B.K)) ((B.t ^ i) v) = _
  simp

private lemma Block.eq_aeval_e (B : Block) (v : B.K) :
    ∃ r : Polynomial ℂ, v = Polynomial.aeval B.t r B.e := by
  refine ⟨∑ i : Fin B.d, Polynomial.C (B.basis.repr v i) * Polynomial.X ^ (i : ℕ), ?_⟩
  conv_lhs => rw [← B.basis.sum_repr v]
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    FunLike.coe_sum, Finset.sum_apply, Algebra.algebraMap_eq_smul_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ((B.basis.repr v i • (1 : B.K →L[ℂ] B.K)) ((B.t ^ (i : ℕ)) B.e))
  simp [Block.basis_apply]

private lemma Block.ker_pow_le_range_pow (B : Block) {m : ℕ} (hm : m ≤ B.d) {z : B.K}
    (hz : (B.t ^ m) z = 0) : z ∈ Set.range (B.t ^ (B.d - m)) := by
  let c := B.basis.repr z
  have hz_exp : z = ∑ i : Fin B.d, c i • (B.t ^ (i : ℕ)) B.e := by
    conv_lhs => rw [← B.basis.sum_repr z]
    simp [c, Block.basis_apply]
  have htm : (B.t ^ m) z = ∑ i : Fin B.d, c i • (B.t ^ ((i : ℕ) + m)) B.e := by
    conv_lhs => rw [hz_exp]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c i • ((B.t ^ m * B.t ^ (i : ℕ)) B.e) = _
    rw [← pow_add, add_comm m (i : ℕ)]
  rw [hz] at htm
  have hzero : ∀ i : Fin B.d, (i : ℕ) < B.d - m → c i = 0 := by
    intro i hi
    have hsum_zero : ∑ j : Fin B.d, c j • (B.t ^ ((j : ℕ) + m)) B.e = 0 := htm.symm
    have happ := congrArg (B.coordCLM ⟨(i : ℕ) + m, by omega⟩) hsum_zero
    rw [map_zero, map_sum] at happ
    rw [Finset.sum_eq_single i] at happ
    · have hbi : (B.t ^ ((i : ℕ) + m)) B.e = B.basis ⟨(i : ℕ) + m, by omega⟩ := by
        simp [Block.basis_apply]
      rw [hbi, map_smul, Block.coordCLM_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at happ
      exact happ
    · intro j _ hj
      by_cases hjm : (j : ℕ) + m < B.d
      · have hbj : (B.t ^ ((j : ℕ) + m)) B.e = B.basis ⟨(j : ℕ) + m, hjm⟩ := by
          simp [Block.basis_apply]
        have hne : (⟨(j : ℕ) + m, hjm⟩ : Fin B.d) ≠ ⟨(i : ℕ) + m, by omega⟩ := by
          intro heq
          apply hj
          ext
          have := congrArg Fin.val heq
          dsimp at this
          omega
        rw [hbj, map_smul, Block.coordCLM_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
      · rw [not_lt] at hjm
        rw [pow_ge_nil B hjm]
        simp
    · simp
  refine ⟨∑ i : Fin B.d, if B.d - m ≤ (i : ℕ) then
      c i • (B.t ^ ((i : ℕ) - (B.d - m))) B.e else 0, ?_⟩
  rw [map_sum]
  conv_rhs => rw [hz_exp]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hle
  · rw [map_smul]
    change c i • ((B.t ^ (B.d - m) * B.t ^ ((i : ℕ) - (B.d - m))) B.e) = _
    rw [← pow_add, Nat.add_sub_of_le hle]
  · rw [map_zero, hzero i (by omega), zero_smul]

private lemma Block.poly_unit_of_coeff_zero_ne (B : Block) (p : Polynomial ℂ)
    (hp0 : p.coeff 0 ≠ 0) :
    ∃ q : Polynomial ℂ, Polynomial.aeval B.t q * Polynomial.aeval B.t p = 1 := by
  let a := p.coeff 0
  let Y : Polynomial ℂ := -Polynomial.C a⁻¹ * (p - Polynomial.C a)
  have hY0 : Y.coeff 0 = 0 := by simp [Y, a]
  obtain ⟨Z, hZ⟩ : Polynomial.X ∣ Y := Polynomial.X_dvd_iff.mpr hY0
  have hY_nil : (Polynomial.aeval B.t Y) ^ B.d = 0 := by
    rw [hZ, map_mul, Polynomial.aeval_X]
    have hcomm : Commute B.t (Polynomial.aeval B.t Z) := by
      have hc : Commute (Polynomial.aeval B.t (Polynomial.X : Polynomial ℂ))
          (Polynomial.aeval B.t Z) := by
        rw [Commute, SemiconjBy, ← Polynomial.aeval_mul, ← Polynomial.aeval_mul, mul_comm]
      rwa [Polynomial.aeval_X] at hc
    rw [hcomm.mul_pow, B.ht_nil, zero_mul]
  have hp_eq : p = Polynomial.C a * (1 - Y) := by
    simp only [Y]
    rw [mul_sub, mul_one, ← mul_assoc, mul_neg, neg_mul, sub_neg_eq_add,
      ← map_mul, mul_inv_cancel₀ hp0, map_one, one_mul]
    abel
  let q : Polynomial ℂ := Polynomial.C a⁻¹ * ∑ m ∈ Finset.range B.d, Y ^ m
  refine ⟨q, ?_⟩
  rw [hp_eq]
  simp only [q, map_mul, map_sub, map_one, map_sum, map_pow, Polynomial.aeval_C]
  have hgeom : (∑ m ∈ Finset.range B.d, (Polynomial.aeval B.t Y) ^ m) *
      (1 - Polynomial.aeval B.t Y) = 1 - (Polynomial.aeval B.t Y) ^ B.d := by
    rw [mul_sub, mul_one, Finset.sum_mul]
    have : ∑ x ∈ Finset.range B.d, (Polynomial.aeval B.t Y) ^ x * Polynomial.aeval B.t Y =
        ∑ x ∈ Finset.range B.d, (Polynomial.aeval B.t Y) ^ (x + 1) := by
      refine Finset.sum_congr rfl fun x _ => (pow_succ _ _).symm
    rw [this, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun m => (Polynomial.aeval B.t Y) ^ m) B.d]
    simp
  have hca : (algebraMap ℂ (B.K →L[ℂ] B.K)) a⁻¹ * (algebraMap ℂ (B.K →L[ℂ] B.K)) a = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hp0, map_one]
  have hcomm2 : Commute (∑ m ∈ Finset.range B.d, (Polynomial.aeval B.t Y) ^ m)
      ((algebraMap ℂ (B.K →L[ℂ] B.K)) a) := by
    rw [Commute, SemiconjBy, Algebra.commutes]
  calc (algebraMap ℂ (B.K →L[ℂ] B.K)) a⁻¹ *
        (∑ m ∈ Finset.range B.d, (Polynomial.aeval B.t Y) ^ m) *
        ((algebraMap ℂ (B.K →L[ℂ] B.K)) a * (1 - Polynomial.aeval B.t Y))
      = (algebraMap ℂ (B.K →L[ℂ] B.K)) a⁻¹ *
          ((∑ m ∈ Finset.range B.d, (Polynomial.aeval B.t Y) ^ m) *
            (algebraMap ℂ (B.K →L[ℂ] B.K)) a) * (1 - Polynomial.aeval B.t Y) := by
          simp only [mul_assoc]
    _ = (algebraMap ℂ (B.K →L[ℂ] B.K)) a⁻¹ *
          ((algebraMap ℂ (B.K →L[ℂ] B.K)) a *
            (∑ m ∈ Finset.range B.d, (Polynomial.aeval B.t Y) ^ m)) *
          (1 - Polynomial.aeval B.t Y) := by
          rw [hcomm2.eq]
    _ = ((algebraMap ℂ (B.K →L[ℂ] B.K)) a⁻¹ * (algebraMap ℂ (B.K →L[ℂ] B.K)) a) *
          ((∑ m ∈ Finset.range B.d, (Polynomial.aeval B.t Y) ^ m) *
            (1 - Polynomial.aeval B.t Y)) := by
          simp only [mul_assoc]
    _ = 1 * (1 - (Polynomial.aeval B.t Y) ^ B.d) := by
          rw [hca, hgeom]
    _ = 1 := by rw [one_mul, hY_nil, sub_zero]

private lemma Block.reach_of_not_mem_range (B : Block) {M : ℕ} {v : B.K} (hv0 : v ≠ 0)
    (hv : v ∉ Set.range (B.t ^ M)) {w : B.K} (hw : w ∈ Set.range (B.t ^ (M + 1))) :
    ∃ A : B.K →L[ℂ] B.K,
      (∃ p : Polynomial ℂ, A = Polynomial.aeval B.t p * B.t ^ 2) ∧ A v = w := by
  let c := B.basis.repr v
  have hv_exp : v = ∑ i : Fin B.d, c i • (B.t ^ (i : ℕ)) B.e := by
    conv_lhs => rw [← B.basis.sum_repr v]
    simp [c, Block.basis_apply]
  have hne_set : (Finset.univ.filter (fun i : Fin B.d => c i ≠ 0)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv0
    rw [hv_exp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : c i = 0 := by
      by_contra hci
      have : i ∈ Finset.univ.filter (fun i : Fin B.d => c i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    rw [hi, zero_smul]
  let k := (Finset.univ.filter (fun i : Fin B.d => c i ≠ 0)).min' hne_set
  have hk_mem := Finset.min'_mem _ hne_set
  have hk_ne : c k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hk_min : ∀ i : Fin B.d, i < k → c i = 0 := by
    intro i hi
    by_contra hci
    have hmem : i ∈ Finset.univ.filter (fun i : Fin B.d => c i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
    have := Finset.min'_le _ _ hmem
    omega
  have hk_lt_M : (k : ℕ) < M := by
    by_contra hge
    rw [not_lt] at hge
    apply hv
    refine ⟨∑ i : Fin B.d, if k ≤ i then
        c i • (B.t ^ ((i : ℕ) - M)) B.e else 0, ?_⟩
    rw [map_sum]
    conv_rhs => rw [hv_exp]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hle
    · rw [map_smul]
      change c i • ((B.t ^ M * B.t ^ ((i : ℕ) - M)) B.e) = _
      rw [← pow_add]
      have : M + ((i : ℕ) - M) = (i : ℕ) := by
        have : (k : ℕ) ≤ (i : ℕ) := hle
        omega
      rw [this]
    · rw [map_zero, hk_min i (lt_of_not_ge hle), zero_smul]
  let p : Polynomial ℂ := ∑ j ∈ Finset.range (B.d - (k : ℕ)),
    Polynomial.C (if h : (k : ℕ) + j < B.d then c ⟨(k : ℕ) + j, h⟩ else 0) *
      Polynomial.X ^ j
  have hp0 : p.coeff 0 ≠ 0 := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    have h0mem : 0 ∈ Finset.range (B.d - (k : ℕ)) := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single 0]
    · simp [hk_ne]
    · intro j _ hj
      simp [hj.symm]
    · intro habs
      exact absurd h0mem habs
  have hv_fac : v = (B.t ^ (k : ℕ)) (Polynomial.aeval B.t p B.e) := by
    rw [hv_exp]
    simp only [p, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      FunLike.coe_sum, Finset.sum_apply, map_sum]
    have h1 : ∑ j ∈ Finset.range (B.d - (k : ℕ)),
        (B.t ^ (k : ℕ)) (((algebraMap ℂ (B.K →L[ℂ] B.K))
          (if h : (k : ℕ) + j < B.d then c ⟨(k : ℕ) + j, h⟩ else 0) *
            B.t ^ j) B.e) =
        ∑ j ∈ Finset.range (B.d - (k : ℕ)),
          (if h : (k : ℕ) + j < B.d then c ⟨(k : ℕ) + j, h⟩ else 0) •
            (B.t ^ ((k : ℕ) + j)) B.e := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.algebraMap_eq_smul_one]
      change (B.t ^ (k : ℕ))
        (((if h : (k : ℕ) + j < B.d then c ⟨(k : ℕ) + j, h⟩ else 0) • (1 : B.K →L[ℂ] B.K))
          ((B.t ^ j) B.e)) = _
      simp only [smul_apply, one_apply_eq_self]
      rw [map_smul]
      change (if h : (k : ℕ) + j < B.d then c ⟨(k : ℕ) + j, h⟩ else 0) •
        ((B.t ^ (k : ℕ) * B.t ^ j) B.e) = _
      rw [← pow_add]
    rw [h1]
    have h2 : ∑ i : Fin B.d, c i • (B.t ^ (i : ℕ)) B.e =
        ∑ i ∈ Finset.range B.d,
          (if h : i < B.d then c ⟨i, h⟩ else 0) • (B.t ^ i) B.e := by
      rw [← Fin.sum_univ_eq_sum_range (fun i =>
        (if h : i < B.d then c ⟨i, h⟩ else 0) • (B.t ^ i) B.e) B.d]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [h2]
    nth_rw 1 [show B.d = (k : ℕ) + (B.d - (k : ℕ)) from by omega]
    rw [Finset.sum_range_add]
    have hzero : ∑ i ∈ Finset.range (k : ℕ),
        (if h : i < B.d then c ⟨i, h⟩ else 0) • (B.t ^ i) B.e = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hlt : i < B.d := by omega
      rw [dite_eq_left hlt, hk_min ⟨i, hlt⟩ (Fin.mk_lt_mk.mpr hi), zero_smul]
    rw [hzero, zero_add]
  obtain ⟨q, hq⟩ := B.poly_unit_of_coeff_zero_ne p hp0
  have hqv : (Polynomial.aeval B.t q) v = (B.t ^ (k : ℕ)) B.e := by
    calc (Polynomial.aeval B.t q) v
        = (Polynomial.aeval B.t q) ((B.t ^ (k : ℕ)) (Polynomial.aeval B.t p B.e)) := by
            rw [hv_fac]
      _ = (Polynomial.aeval B.t q * B.t ^ (k : ℕ)) (Polynomial.aeval B.t p B.e) := rfl
      _ = (B.t ^ (k : ℕ) * Polynomial.aeval B.t q) (Polynomial.aeval B.t p B.e) := by
            have hcomm : Commute (Polynomial.aeval B.t q) (B.t ^ (k : ℕ)) := by
              rw [Commute, SemiconjBy, ← Polynomial.aeval_X_pow (R := ℂ) B.t,
                ← map_mul, ← map_mul, mul_comm]
            rw [hcomm.eq]
      _ = (B.t ^ (k : ℕ)) ((Polynomial.aeval B.t q * Polynomial.aeval B.t p) B.e) := rfl
      _ = (B.t ^ (k : ℕ)) B.e := by rw [hq]; rfl
  obtain ⟨u, rfl⟩ := hw
  obtain ⟨r, hr⟩ := B.eq_aeval_e ((B.t ^ (M + 1 - ((k : ℕ) + 2))) u)
  refine ⟨Polynomial.aeval B.t (r * q) * B.t ^ 2, ⟨r * q, rfl⟩, ?_⟩
  have hcomm_r : Commute (Polynomial.aeval B.t r) (B.t ^ ((k : ℕ) + 2)) := by
    rw [Commute, SemiconjBy, ← Polynomial.aeval_X_pow (R := ℂ) B.t,
      ← map_mul, ← map_mul, mul_comm]
  calc (Polynomial.aeval B.t (r * q) * B.t ^ 2) v
      = (Polynomial.aeval B.t r * (Polynomial.aeval B.t q * B.t ^ 2)) v := by
          rw [map_mul, mul_assoc]
    _ = (Polynomial.aeval B.t r) ((Polynomial.aeval B.t q * B.t ^ 2) v) := rfl
    _ = (Polynomial.aeval B.t r) ((B.t ^ 2 * Polynomial.aeval B.t q) v) := by
          have hcomm_q : Commute (Polynomial.aeval B.t q) (B.t ^ 2) := by
            rw [Commute, SemiconjBy, ← Polynomial.aeval_X_pow (R := ℂ) B.t,
              ← map_mul, ← map_mul, mul_comm]
          rw [hcomm_q.eq]
    _ = (Polynomial.aeval B.t r) ((B.t ^ 2) ((Polynomial.aeval B.t q) v)) := rfl
    _ = (Polynomial.aeval B.t r) ((B.t ^ 2) ((B.t ^ (k : ℕ)) B.e)) := by rw [hqv]
    _ = (Polynomial.aeval B.t r * B.t ^ ((k : ℕ) + 2)) B.e := by
          rw [add_comm (k : ℕ) 2, pow_add]; rfl
    _ = (B.t ^ ((k : ℕ) + 2) * Polynomial.aeval B.t r) B.e := by rw [hcomm_r.eq]
    _ = (B.t ^ ((k : ℕ) + 2)) ((Polynomial.aeval B.t r) B.e) := rfl
    _ = (B.t ^ ((k : ℕ) + 2)) ((B.t ^ (M + 1 - ((k : ℕ) + 2))) u) := by rw [← hr]
    _ = (B.t ^ (M + 1)) u := by
          have hpow : B.t ^ ((k : ℕ) + 2) * B.t ^ (M + 1 - ((k : ℕ) + 2)) =
              B.t ^ (M + 1) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : (k : ℕ) + 2 ≤ M + 1)]
          rw [← hpow]
          rfl

/-! ### Step Construction (Lemma 3.2) -/

/-- The auxiliary operator `y` on `KD B D` in Lemma 3.2. -/
noncomputable def stepY (B : Block) (D : ℕ) (u : Fin D → ℂ) (τ : ℝ) :
    KD B D →L[ℂ] KD B D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.equiv 2 (Fin D → B.K)).symm fun j =>
        u j • B.t (v j) +
          if h : 0 < (j : ℕ) then (τ : ℂ) • v ⟨(j : ℕ) - 1, by omega⟩ else 0
      map_add' := fun v w => by
        ext j
        by_cases h : 0 < (j : ℕ) <;> simp [h, smul_add, add_add_add_comm]
      map_smul' := fun c v => by
        ext j
        by_cases h : 0 < (j : ℕ) <;> simp [h, smul_add, smul_comm c] }

@[local simp]
lemma stepY_apply (B : Block) (D : ℕ) (u : Fin D → ℂ) (τ : ℝ) (v : KD B D) (j : Fin D) :
    stepY B D u τ v j =
      u j • B.t (v j) +
        if h : 0 < (j : ℕ) then (τ : ℂ) • v ⟨(j : ℕ) - 1, by omega⟩ else 0 :=
  rfl

private lemma comm_tensorOp_stepY (B : Block) (D : ℕ) (u : Fin D → ℂ) (τ : ℝ) :
    Commute (tensorOp (D := D) B.t) (stepY B D u τ) := by
  rw [Commute, SemiconjBy]
  ext v j
  change B.t (stepY B D u τ v j) = stepY B D u τ (tensorOp (D := D) B.t v) j
  by_cases h : 0 < (j : ℕ) <;> simp [h, map_add, map_smul]

private lemma norm_stepY_le (B : Block) (D : ℕ) (u : Fin D → ℂ) (τ : ℝ)
    (hτ : 0 ≤ τ) (hu : ∀ j : Fin D, ‖u j‖ ≤ 1) :
    ‖stepY B D u τ‖ ≤ ‖B.t‖ + τ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) hτ) fun v => ?_
  let dVec : KD B D := (WithLp.equiv 2 (Fin D → B.K)).symm fun j => u j • B.t (v j)
  let sVec : KD B D := (WithLp.equiv 2 (Fin D → B.K)).symm fun j =>
    if h : 0 < (j : ℕ) then (τ : ℂ) • v ⟨(j : ℕ) - 1, by omega⟩ else 0
  have hsplit : stepY B D u τ v = dVec + sVec := by
    ext j; rfl
  have hd : ‖dVec‖ ≤ ‖B.t‖ * ‖v‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    have hsq : ∑ j : Fin D, ‖dVec j‖ ^ 2 ≤ ‖B.t‖ ^ 2 * ∑ j : Fin D, ‖v j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : ‖dVec j‖ ≤ ‖B.t‖ * ‖v j‖ := by
        change ‖u j • B.t (v j)‖ ≤ ‖B.t‖ * ‖v j‖
        rw [norm_smul]
        calc ‖u j‖ * ‖B.t (v j)‖ ≤ 1 * (‖B.t‖ * ‖v j‖) :=
              mul_le_mul (hu j) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
          _ = ‖B.t‖ * ‖v j‖ := one_mul _
      nlinarith [norm_nonneg (dVec j), norm_nonneg B.t, norm_nonneg (v j)]
    calc √(∑ j : Fin D, ‖dVec j‖ ^ 2)
        ≤ √(‖B.t‖ ^ 2 * ∑ j : Fin D, ‖v j‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖B.t‖ * √(∑ j : Fin D, ‖v j‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hs : ‖sVec‖ ≤ τ * ‖v‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    have hsq : ∑ j : Fin D, ‖sVec j‖ ^ 2 ≤ τ ^ 2 * ∑ j : Fin D, ‖v j‖ ^ 2 := by
      have hterm : ∑ j : Fin D, ‖sVec j‖ ^ 2 ≤
          ∑ j : Fin D, if h : 0 < (j : ℕ) then τ ^ 2 * ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2
            else 0 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : 0 < (j : ℕ)
        · simp only [sVec, WithLp.equiv_symm_apply, h, ↓reduceDIte, norm_smul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ, mul_pow, le_refl]
        · simp [sVec, h]
      refine le_trans hterm ?_
      rw [Finset.mul_sum]
      have hshift : ∑ j : Fin D,
            (if h : 0 < (j : ℕ) then τ ^ 2 * ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0) ≤
          ∑ k : Fin D, τ ^ 2 * ‖v k‖ ^ 2 := by
        cases D with
        | zero => simp
        | succ D' =>
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_succ,
            Nat.zero_lt_succ, Nat.add_sub_cancel, zero_add]
          exact le_add_of_nonneg_right (by positivity)
      exact hshift
    calc √(∑ j : Fin D, ‖sVec j‖ ^ 2)
        ≤ √(τ ^ 2 * ∑ j : Fin D, ‖v j‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = τ * √(∑ j : Fin D, ‖v j‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ]
  calc ‖stepY B D u τ v‖ = ‖dVec + sVec‖ := by rw [hsplit]
    _ ≤ ‖dVec‖ + ‖sVec‖ := norm_add_le _ _
    _ ≤ ‖B.t‖ * ‖v‖ + τ * ‖v‖ := add_le_add hd hs
    _ = (‖B.t‖ + τ) * ‖v‖ := by ring

private noncomputable def prodRange {A : Type*} [Ring A] (F : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => prodRange F n * F n

private lemma prodRange_sub_smul_eq_sum {A : Type*} [Ring A] [Algebra ℂ A]
    (x y : A) (hcomm : Commute x y) (u : ℕ → ℂ) :
    ∀ n : ℕ,
      prodRange (fun i => y - u i • x) n =
        ∑ k ∈ Finset.range (n + 1),
          (prodRange (fun i => 1 - Polynomial.C (u i) * Polynomial.X) n).coeff k •
            (x ^ k * y ^ (n - k))
  | 0 => by simp [prodRange]
  | n + 1 => by
    have ih := prodRange_sub_smul_eq_sum x y hcomm u n
    simp only [prodRange]
    rw [ih]
    set P := prodRange (fun i => 1 - Polynomial.C (u i) * Polynomial.X) n
    have hmul : (∑ k ∈ Finset.range (n + 1), P.coeff k • (x ^ k * y ^ (n - k))) *
          (y - u n • x) =
        (∑ k ∈ Finset.range (n + 1), P.coeff k • (x ^ k * y ^ (n + 1 - k))) -
        (∑ k ∈ Finset.range (n + 1), (u n * P.coeff k) • (x ^ (k + 1) * y ^ (n - k))) := by
      rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [smul_mul_assoc]
        congr 1
        rw [mul_assoc, ← pow_succ, show n - k + 1 = n + 1 - k from by omega]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (P.coeff k)]
        congr 1
        have hcx : Commute (y ^ (n - k)) x := hcomm.symm.pow_left (n - k)
        calc (x ^ k * y ^ (n - k)) * x = x ^ k * (y ^ (n - k) * x) := by rw [mul_assoc]
          _ = x ^ k * (x * y ^ (n - k)) := by rw [hcx.eq]
          _ = x ^ (k + 1) * y ^ (n - k) := by rw [← mul_assoc, ← pow_succ]
    rw [hmul]
    have hcoeff : ∀ k, (P * (1 - Polynomial.C (u n) * Polynomial.X)).coeff k =
        P.coeff k - (if k = 0 then 0 else u n * P.coeff (k - 1)) := by
      intro k
      rw [mul_sub, mul_one, Polynomial.coeff_sub, ← mul_assoc, mul_comm P, mul_assoc,
        Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k' => simp
    have hP_deg : ∀ k, n < k → P.coeff k = 0 := by
      intro k hk
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg : ∀ m, (prodRange (fun i => 1 - Polynomial.C (u i) * Polynomial.X) m).natDegree ≤
          m := by
        intro m
        induction m with
        | zero => simp [prodRange]
        | succ m ihm =>
          simp only [prodRange]
          refine le_trans (Polynomial.natDegree_mul_le) ?_
          have h1 : (1 - Polynomial.C (u m) * Polynomial.X).natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
            simp only [Polynomial.natDegree_one]
            exact max_le (by omega)
              (le_trans Polynomial.natDegree_mul_le (by simp))
          omega
      have hd := hdeg n
      change P.natDegree ≤ n at hd
      omega
    have h1 : ∑ k ∈ Finset.range (n + 1), P.coeff k • (x ^ k * y ^ (n + 1 - k)) =
        ∑ k ∈ Finset.range (n + 2), P.coeff k • (x ^ k * y ^ (n + 1 - k)) := by
      symm
      rw [Finset.sum_range_succ, hP_deg (n + 1) (by omega), zero_smul, add_zero]
    have h2 : ∑ k ∈ Finset.range (n + 1), (u n * P.coeff k) • (x ^ (k + 1) * y ^ (n - k)) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then 0 else u n * P.coeff (k - 1)) • (x ^ k * y ^ (n + 1 - k)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoeff k, sub_smul]

private lemma stepY_pow_nil (B : Block) {D : ℕ} (_hD : 0 < D) (u : Fin D → ℂ) (τ : ℝ)
    (hprod : Polynomial.X ^ B.d ∣
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) - 1) :
    (stepY B D u τ) ^ D = 0 := by
  let x := tensorOp (D := D) B.t
  let y := stepY B D u τ
  have hcomm := comm_tensorOp_stepY B D u τ
  let uNat : ℕ → ℂ := fun i => if h : i < D then u ⟨i, h⟩ else 0
  have hvan : ∀ m ≤ D, ∀ v : KD B D, ∀ j : Fin D, (j : ℕ) < m →
      ((prodRange (fun i => y - uNat i • x) m) v) j = 0 := by
    intro m hm
    induction m with
    | zero => intro v j hj; omega
    | succ m ih =>
      intro v j hj
      simp only [prodRange]
      have hcomm_m : Commute
          (prodRange (fun i => y - uNat i • x) m)
          (y - uNat m • x) := by
        have hcomm_gen : ∀ (n : ℕ) (z : ℂ),
            Commute (prodRange (fun i => y - uNat i • x) n) (y - z • x) := by
          intro n z
          induction n with
          | zero => simp [prodRange]
          | succ k ihk =>
            simp only [prodRange]
            refine Commute.mul_left ihk ?_
            exact ((Commute.refl y).sub_right (Commute.smul_right hcomm.symm _)).sub_left
              ((Commute.smul_left hcomm _).sub_right
                (Commute.smul_left (Commute.smul_right (Commute.refl x) _) _))
        exact hcomm_gen m (uNat m)
      rw [hcomm_m.eq]
      change ((y - uNat m • x)
        ((prodRange (fun i => y - uNat i • x) m) v)) j = 0
      set w := (prodRange (fun i => y - uNat i • x) m) v
      have hw : ∀ k : Fin D, (k : ℕ) < m → w k = 0 := ih (by omega) v
      have hdiff : ((y - uNat m • x) w) j =
          (u j - uNat m) • B.t (w j) +
            if h : 0 < (j : ℕ) then (τ : ℂ) • w ⟨(j : ℕ) - 1, by omega⟩ else 0 := by
        change (y w) j - (uNat m • x) w j = _
        change u j • B.t (w j) +
            (if h : 0 < (j : ℕ) then (τ : ℂ) • w ⟨(j : ℕ) - 1, by omega⟩ else 0) -
            uNat m • B.t (w j) = _
        rw [sub_smul, add_sub_right_comm]
      rw [hdiff]
      have hshift0 : (if h : 0 < (j : ℕ) then (τ : ℂ) • w ⟨(j : ℕ) - 1, by omega⟩ else 0) =
          0 := by
        split_ifs with hpos
        · rw [hw ⟨(j : ℕ) - 1, by omega⟩ (by dsimp; omega), smul_zero]
        · rfl
      rw [hshift0, add_zero]
      by_cases hjm : (j : ℕ) < m
      · rw [hw j hjm, map_zero, smul_zero]
      · have hjeq : j = ⟨m, hm⟩ := by ext; dsimp; omega
        have huNat : uNat m = u ⟨m, hm⟩ := dite_eq_left hm
        rw [hjeq, huNat, sub_self, zero_smul]
  have hprod0 : prodRange (fun i => y - uNat i • x) D = 0 := by
    ext v j
    exact hvan D le_rfl v j j.isLt
  rw [prodRange_sub_smul_eq_sum x y hcomm uNat D] at hprod0
  have hP_eq : prodRange (fun i => 1 - Polynomial.C (uNat i) * Polynomial.X) D =
      ∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X) := by
    have hgen : ∀ m : ℕ,
        prodRange (fun i => 1 - Polynomial.C (uNat i) * Polynomial.X) m =
          ∏ i ∈ Finset.range m, (1 - Polynomial.C (uNat i) * Polynomial.X) := by
      intro m
      induction m with
      | zero => simp [prodRange]
      | succ m ihm => simp only [prodRange, Finset.prod_range_succ, ihm]
    rw [hgen D, ← Fin.prod_univ_eq_prod_range
      (fun i => 1 - Polynomial.C (uNat i) * Polynomial.X) D]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [uNat, j.isLt]
  rw [hP_eq] at hprod0
  set P := ∏ i : Fin D, (1 - Polynomial.C (u i) * Polynomial.X)
  have hP0 : P.coeff 0 = 1 := by
    obtain ⟨q, hq⟩ := hprod
    have hq0 := congrArg (fun f : Polynomial ℂ => f.coeff 0) hq
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one_zero] at hq0
    have hmul0 : (Polynomial.X ^ B.d * q).coeff 0 = 0 := by
      rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      have hne0 : (0 : ℕ) ≠ B.d := by have := B.hd; omega
      simp [hne0]
    rw [hmul0] at hq0
    exact sub_eq_zero.mp hq0
  have hPk : ∀ k : ℕ, 1 ≤ k → k < B.d → P.coeff k = 0 := by
    intro k _ hk
    obtain ⟨q, hq⟩ := hprod
    have hqk := congrArg (fun f : Polynomial ℂ => f.coeff k) hq
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one,
      show k ≠ 0 by omega, ↓reduceIte, sub_zero] at hqk
    rw [hqk, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hij_eq : ij.1 + ij.2 = k := by simpa using hij
    have hij_le : ij.1 ≤ k := by omega
    simp [Polynomial.coeff_X_pow, show ij.1 ≠ B.d by omega]
  have hx_nil : ∀ k : ℕ, B.d ≤ k → x ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add]
    have hxd : x ^ B.d = 0 := by
      ext v j
      have hpow : ∀ n : ℕ, ∀ v : KD B D, ∀ j : Fin D,
          (x ^ n) v j = (B.t ^ n) (v j) := by
        intro n
        induction n with
        | zero => intro v j; simp
        | succ n ihn =>
          intro v j
          rw [pow_succ', pow_succ']
          change B.t ((x ^ n) v j) = B.t ((B.t ^ n) (v j))
          rw [ihn]
      rw [hpow, B.ht_nil]
      rfl
    rw [hxd, zero_mul]
  have hsum : ∑ k ∈ Finset.range (D + 1), P.coeff k • (x ^ k * y ^ (D - k)) = y ^ D := by
    rw [Finset.sum_eq_single 0]
    · simp [hP0]
    · intro k _ hk0
      by_cases hk : k < B.d
      · rw [hPk k (by omega) hk]
        exact zero_smul ℂ (x ^ k * y ^ (D - k))
      · rw [not_lt] at hk
        rw [hx_nil k hk, zero_mul, smul_zero]
    · simp
  rw [← hsum, hprod0]

/-- The basis vectors `g_{i, j} = x^i y^j [e]_0` in Lemma 3.2. -/
noncomputable def stepG (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (τ : ℝ)
    (i : Fin B.d) (j : Fin D) : KD B D :=
  ((tensorOp (D := D) B.t) ^ (i : ℕ) * (stepY B D u τ) ^ (j : ℕ))
    (slotEmbed ⟨0, hD⟩ B.e)

private lemma tensorOp_pow_apply (B : Block) {D : ℕ} (n : ℕ) (v : KD B D) (k : Fin D) :
    ((tensorOp (D := D) B.t) ^ n) v k = (B.t ^ n) (v k) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change B.t (((tensorOp (D := D) B.t) ^ n) v k) = (B.t ^ (n + 1)) (v k)
    rw [ih, pow_succ']
    rfl

private lemma stepY_pow_slotEmbed_gt (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    (τ : ℝ) (b : B.K) :
    ∀ j : ℕ, ∀ k : Fin D, j < (k : ℕ) →
      ((stepY B D u τ ^ j) (slotEmbed ⟨0, hD⟩ b)) k = 0 := by
  intro j
  induction j with
  | zero =>
    intro k hk
    simp only [pow_zero]
    exact slotEmbed_apply_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega) b
  | succ j ih =>
    intro k hk
    rw [pow_succ']
    change stepY B D u τ ((stepY B D u τ ^ j) (slotEmbed ⟨0, hD⟩ b)) k = 0
    rw [stepY_apply, ih k (by omega), map_zero, smul_zero, zero_add]
    split_ifs with hpos
    · rw [ih ⟨(k : ℕ) - 1, by omega⟩ (by dsimp; omega), smul_zero]
    · rfl

private lemma stepY_pow_slotEmbed_self (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    (τ : ℝ) (b : B.K) :
    ∀ (j : ℕ) (hj : j < D),
      ((stepY B D u τ ^ j) (slotEmbed ⟨0, hD⟩ b)) ⟨j, hj⟩ = (τ ^ j : ℂ) • b := by
  intro j
  induction j with
  | zero =>
    intro hj
    simp [slotEmbed_apply_self]
  | succ j ih =>
    intro hj
    rw [pow_succ']
    change stepY B D u τ ((stepY B D u τ ^ j) (slotEmbed ⟨0, hD⟩ b)) ⟨j + 1, hj⟩ = _
    rw [stepY_apply, stepY_pow_slotEmbed_gt B hD u τ b j ⟨j + 1, hj⟩ (by simp),
      map_zero, smul_zero, zero_add]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
    rw [ih (by omega), smul_smul, pow_succ', mul_comm (τ : ℂ)]

private lemma stepG_apply_gt (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (τ : ℝ)
    (i : Fin B.d) (j k : Fin D) (hjk : (j : ℕ) < (k : ℕ)) :
    stepG B hD u τ i j k = 0 := by
  rw [stepG]
  change ((tensorOp (D := D) B.t ^ (i : ℕ))
    ((stepY B D u τ ^ (j : ℕ)) (slotEmbed ⟨0, hD⟩ B.e))) k = 0
  rw [tensorOp_pow_apply, stepY_pow_slotEmbed_gt B hD u τ B.e (j : ℕ) k hjk, map_zero]

private lemma stepG_apply_self (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (τ : ℝ)
    (i : Fin B.d) (j : Fin D) :
    stepG B hD u τ i j j = (τ ^ (j : ℕ) : ℂ) • (B.t ^ (i : ℕ)) B.e := by
  rw [stepG]
  change ((tensorOp (D := D) B.t ^ (i : ℕ))
    ((stepY B D u τ ^ (j : ℕ)) (slotEmbed ⟨0, hD⟩ B.e))) j = _
  rw [tensorOp_pow_apply]
  have hself := stepY_pow_slotEmbed_self B hD u τ B.e (j : ℕ) j.isLt
  have hj_eta : (⟨(j : ℕ), j.isLt⟩ : Fin D) = j := Fin.eta j j.isLt
  rw [hj_eta] at hself
  rw [hself, map_smul]

lemma stepG_linearIndependent (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℂ (fun p : Fin B.d × Fin D => stepG B hD u τ p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  by_contra hcp
  have hne : (Finset.univ.filter (fun j : Fin D => ∃ i : Fin B.d, c (i, j) ≠ 0)).Nonempty :=
    ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, hcp⟩⟩
  let jmax := (Finset.univ.filter (fun j : Fin D => ∃ i : Fin B.d, c (i, j) ≠ 0)).max' hne
  have hjmax_mem := Finset.max'_mem _ hne
  obtain ⟨i0, hi0⟩ := (Finset.mem_filter.mp hjmax_mem).2
  have hjmax_max : ∀ j : Fin D, jmax < j → ∀ i : Fin B.d, c (i, j) = 0 := by
    intro j hj i
    by_contra hcij
    have hmem : j ∈ Finset.univ.filter (fun j : Fin D => ∃ i : Fin B.d, c (i, j) ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hcij⟩
    have := Finset.le_max' _ _ hmem
    omega
  have hslot' : ∑ q : Fin B.d × Fin D, c q • stepG B hD u τ q.1 q.2 jmax = 0 := by
    have := congrArg (slotProj jmax) hc
    simpa only [map_sum, map_smul, map_zero, slotProj_apply] using this
  rw [Fintype.sum_prod_type] at hslot'
  have hsum_i : ∑ i : Fin B.d,
      (c (i, jmax) * (τ ^ (jmax : ℕ) : ℂ)) • (B.t ^ (i : ℕ)) B.e = 0 := by
    rw [← hslot']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single jmax]
    · rw [stepG_apply_self, smul_smul]
    · intro j _ hj
      rcases lt_trichotomy j jmax with hlt | heq | hgt
      · rw [stepG_apply_gt B hD u τ i j jmax hlt, smul_zero]
      · exact absurd heq hj
      · rw [hjmax_max j hgt i, zero_smul]
    · simp
  have hlin := (Fintype.linearIndependent_iff.mp B.he_cyc)
    (fun i => c (i, jmax) * (τ ^ (jmax : ℕ) : ℂ)) hsum_i i0
  have hτpow : (τ ^ (jmax : ℕ) : ℂ) ≠ 0 := by
    norm_cast
    exact pow_ne_zero _ hτ.ne'
  exact hi0 (mul_eq_zero.mp hlin |>.resolve_right hτpow)

lemma finrank_KD (B : Block) (D : ℕ) : Module.finrank ℂ (KD B D) = B.d * D := by
  have heq : Module.finrank ℂ (KD B D) = Module.finrank ℂ (Fin D → B.K) :=
    (WithLp.linearEquiv 2 ℂ (Fin D → B.K)).finrank_eq
  rw [heq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, B.hdim, mul_comm]

/-- The basis `(g_{i, j})` of `KD B D` in Lemma 3.2. -/
noncomputable def stepBasis (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) : Module.Basis (Fin B.d × Fin D) ℂ (KD B D) :=
  haveI : Nonempty (Fin B.d × Fin D) := ⟨(⟨0, B.hd⟩, ⟨0, hD⟩)⟩
  Module.Basis.mk (stepG_linearIndependent B hD u hτ) (by
    have hfin : Module.finrank ℂ (KD B D) = Fintype.card (Fin B.d × Fin D) := by
      simp [finrank_KD]
    exact ((stepG_linearIndependent B hD u hτ).span_eq_top_of_card_eq_finrank hfin.symm).ge)

/-- The perturbation operator `R` in Lemma 3.2. -/
noncomputable def stepR (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) : KD B D →L[ℂ] KD B D :=
  ((stepBasis B hD u hτ).constr ℂ fun p : Fin B.d × Fin D =>
    if h : (p.1 : ℕ) + 1 = B.d ∧ (p.2 : ℕ) + 1 < D then
      stepG B hD u τ ⟨0, B.hd⟩ ⟨(p.2 : ℕ) + 1, h.2⟩
    else 0).toContinuousLinearMap

private lemma stepR_apply_stepG (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) (i : Fin B.d) (j : Fin D) :
    stepR B hD u hτ (stepG B hD u τ i j) =
      if h : (i : ℕ) + 1 = B.d ∧ (j : ℕ) + 1 < D then
        stepG B hD u τ ⟨0, B.hd⟩ ⟨(j : ℕ) + 1, h.2⟩
      else 0 := by
  have hb : stepG B hD u τ i j = stepBasis B hD u hτ (i, j) := by
    simp [stepBasis, Module.Basis.mk_apply]
  rw [hb]
  dsimp only [stepR, LinearMap.coe_toContinuousLinearMap']
  rw [Module.Basis.constr_basis]

/-- The scalar `ε = τ / (‖R‖ + 1)` in Lemma 3.2. -/
noncomputable def stepEps (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) : ℝ :=
  τ / (‖stepR B hD u hτ‖ + 1)

private lemma stepEps_pos (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) : 0 < stepEps B hD u hτ := by
  rw [stepEps]
  positivity

private lemma stepEps_mul_norm_le (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) : stepEps B hD u hτ * ‖stepR B hD u hτ‖ ≤ τ := by
  rw [stepEps, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (stepR B hD u hτ)]

/-- The operator `S = x + ε R` in Lemma 3.2. -/
noncomputable def stepS (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) : KD B D →L[ℂ] KD B D :=
  tensorOp (D := D) B.t + (stepEps B hD u hτ : ℂ) • stepR B hD u hτ

private lemma tensorOp_stepG_succ (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    (τ : ℝ) (i : Fin B.d) (hi : (i : ℕ) + 1 < B.d) (j : Fin D) :
    tensorOp (D := D) B.t (stepG B hD u τ i j) =
      stepG B hD u τ ⟨(i : ℕ) + 1, hi⟩ j := by
  rw [stepG, stepG]
  change (tensorOp (D := D) B.t *
    (tensorOp (D := D) B.t ^ (i : ℕ) * stepY B D u τ ^ (j : ℕ))) _ = _
  rw [← mul_assoc, ← pow_succ']

private lemma tensorOp_stepG_last (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    (τ : ℝ) (i : Fin B.d) (hi : (i : ℕ) + 1 = B.d) (j : Fin D) :
    tensorOp (D := D) B.t (stepG B hD u τ i j) = 0 := by
  rw [stepG]
  change (tensorOp (D := D) B.t *
    (tensorOp (D := D) B.t ^ (i : ℕ) * stepY B D u τ ^ (j : ℕ))) _ = 0
  rw [← mul_assoc, ← pow_succ', hi]
  have hxd : (tensorOp (D := D) B.t) ^ B.d = 0 := by
    ext v k
    rw [tensorOp_pow_apply, B.ht_nil]
    rfl
  rw [hxd, zero_mul]
  rfl

private lemma stepS_apply_stepG_lt (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) (i : Fin B.d) (hi : (i : ℕ) + 1 < B.d) (j : Fin D) :
    stepS B hD u hτ (stepG B hD u τ i j) = stepG B hD u τ ⟨(i : ℕ) + 1, hi⟩ j := by
  change tensorOp (D := D) B.t (stepG B hD u τ i j) +
    ((stepEps B hD u hτ : ℂ) • stepR B hD u hτ) (stepG B hD u τ i j) = _
  rw [smul_apply, tensorOp_stepG_succ B hD u τ i hi j, stepR_apply_stepG]
  simp [show (i : ℕ) + 1 ≠ B.d by omega]

private lemma stepS_apply_stepG_last (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) (i : Fin B.d) (hi : (i : ℕ) + 1 = B.d) (j : Fin D) :
    stepS B hD u hτ (stepG B hD u τ i j) =
      if h : (j : ℕ) + 1 < D then
        (stepEps B hD u hτ : ℂ) • stepG B hD u τ ⟨0, B.hd⟩ ⟨(j : ℕ) + 1, h⟩
      else 0 := by
  change tensorOp (D := D) B.t (stepG B hD u τ i j) +
    ((stepEps B hD u hτ : ℂ) • stepR B hD u hτ) (stepG B hD u τ i j) = _
  rw [smul_apply, tensorOp_stepG_last B hD u τ i hi j, zero_add, stepR_apply_stepG]
  by_cases h : (j : ℕ) + 1 < D
  · simp [hi, h]
  · simp [h]

private lemma stepS_pow_stepG_le (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ) (i : Fin B.d) (j : Fin D) :
    ∀ (r : ℕ) (hr : (i : ℕ) + r < B.d),
      (stepS B hD u hτ ^ r) (stepG B hD u τ i j) =
        stepG B hD u τ ⟨(i : ℕ) + r, hr⟩ j := by
  intro r
  induction r with
  | zero =>
    intro hr
    simp
  | succ r ih =>
    intro hr
    rw [pow_succ']
    change stepS B hD u hτ ((stepS B hD u hτ ^ r) (stepG B hD u τ i j)) = _
    rw [ih (by omega), stepS_apply_stepG_lt B hD u hτ _ (by dsimp; omega)]
    rfl

private lemma stepS_pow_d_eq (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ)
    (hprod : Polynomial.X ^ B.d ∣
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) - 1) :
    stepS B hD u hτ ^ B.d = (stepEps B hD u hτ : ℂ) • stepY B D u τ := by
  ext v
  have hlin : (stepS B hD u hτ ^ B.d).toLinearMap =
      ((stepEps B hD u hτ : ℂ) • stepY B D u τ).toLinearMap := by
    apply (stepBasis B hD u hτ).ext
    intro ⟨i, j⟩
    have hb : stepBasis B hD u hτ (i, j) = stepG B hD u τ i j := by
      simp [stepBasis, Module.Basis.mk_apply]
    change (stepS B hD u hτ ^ B.d) (stepBasis B hD u hτ (i, j)) =
      ((stepEps B hD u hτ : ℂ) • stepY B D u τ) (stepBasis B hD u hτ (i, j))
    rw [hb]
    have hsplit : B.d = (i : ℕ) + (1 + (B.d - 1 - (i : ℕ))) := by omega
    rw [hsplit, pow_add, pow_add, pow_one]
    change (stepS B hD u hτ ^ (i : ℕ))
      (stepS B hD u hτ ((stepS B hD u hτ ^ (B.d - 1 - (i : ℕ))) (stepG B hD u τ i j))) =
      (stepEps B hD u hτ : ℂ) • stepY B D u τ (stepG B hD u τ i j)
    rw [stepS_pow_stepG_le B hD u hτ i j (B.d - 1 - (i : ℕ)) (by omega)]
    rw [stepS_apply_stepG_last B hD u hτ _ (by dsimp; omega) j]
    have hy_stepG : stepY B D u τ (stepG B hD u τ i j) =
        if h : (j : ℕ) + 1 < D then stepG B hD u τ i ⟨(j : ℕ) + 1, h⟩ else 0 := by
      rw [stepG]
      change (stepY B D u τ * (tensorOp (D := D) B.t ^ (i : ℕ) * stepY B D u τ ^ (j : ℕ)))
        (slotEmbed ⟨0, hD⟩ B.e) = _
      have hcomm_i : Commute (stepY B D u τ) (tensorOp (D := D) B.t ^ (i : ℕ)) :=
        (comm_tensorOp_stepY B D u τ).symm.pow_right (i : ℕ)
      calc (stepY B D u τ * (tensorOp (D := D) B.t ^ (i : ℕ) * stepY B D u τ ^ (j : ℕ)))
            (slotEmbed ⟨0, hD⟩ B.e)
          = (tensorOp (D := D) B.t ^ (i : ℕ) * stepY B D u τ ^ ((j : ℕ) + 1))
              (slotEmbed ⟨0, hD⟩ B.e) := by
            rw [← mul_assoc, hcomm_i.eq, mul_assoc, ← pow_succ']
        _ = _ := by
            split_ifs with h
            · rfl
            · have hjD : (j : ℕ) + 1 = D := by omega
              rw [hjD, stepY_pow_nil B hD u τ hprod, mul_zero]
              rfl
    rw [hy_stepG]
    split_ifs with h
    · rw [map_smul, stepS_pow_stepG_le B hD u hτ ⟨0, B.hd⟩ ⟨(j : ℕ) + 1, h⟩ (i : ℕ)
        (by dsimp; omega)]
      simp [stepG]
    · simp
  exact congrArg (fun f : KD B D →ₗ[ℂ] KD B D => (f v) _) hlin

lemma stepS_pow_Q_eq_zero (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ)
    (hprod : Polynomial.X ^ B.d ∣
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) - 1) :
    stepS B hD u hτ ^ (B.d * D) = 0 := by
  rw [pow_mul, stepS_pow_d_eq B hD u hτ hprod, smul_pow,
    stepY_pow_nil B hD u τ hprod]
  exact @smul_zero ℂ (KD B D →L[ℂ] KD B D) _ _ ((stepEps B hD u hτ : ℂ) ^ D)

private lemma stepS_pow_e (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ)
    (hprod : Polynomial.X ^ B.d ∣
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) - 1) :
    ∀ (i : Fin B.d) (j : Fin D),
      (stepS B hD u hτ ^ ((i : ℕ) + B.d * (j : ℕ))) (slotEmbed ⟨0, hD⟩ B.e) =
        (stepEps B hD u hτ ^ (j : ℕ) : ℂ) • stepG B hD u τ i j := by
  intro i j
  rw [pow_add, pow_mul, stepS_pow_d_eq B hD u hτ hprod, smul_pow]
  change (stepS B hD u hτ ^ (i : ℕ))
    (((stepEps B hD u hτ : ℂ) ^ (j : ℕ) • stepY B D u τ ^ (j : ℕ))
      (slotEmbed ⟨0, hD⟩ B.e)) = _
  rw [smul_apply, map_smul]
  congr 1
  have h00 : (stepY B D u τ ^ (j : ℕ)) (slotEmbed ⟨0, hD⟩ B.e) =
      stepG B hD u τ ⟨0, B.hd⟩ j := by
    simp [stepG]
  rw [h00, stepS_pow_stepG_le B hD u hτ ⟨0, B.hd⟩ j (i : ℕ) (by dsimp; omega)]
  simp [stepG]

lemma stepS_cyc (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ)
    {τ : ℝ} (hτ : 0 < τ)
    (hprod : Polynomial.X ^ B.d ∣
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) - 1) :
    LinearIndependent ℂ (fun m : Fin (B.d * D) =>
      (stepS B hD u hτ ^ (m : ℕ)) (slotEmbed ⟨0, hD⟩ B.e)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have hsum : ∑ p : Fin B.d × Fin D,
      (c ⟨(p.1 : ℕ) + B.d * (p.2 : ℕ), by nlinarith [p.1.isLt, p.2.isLt]⟩ *
        (stepEps B hD u hτ ^ (p.2 : ℕ) : ℂ)) • stepG B hD u τ p.1 p.2 = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    have hbij : ∑ m : Fin (B.d * D),
          c m • (stepS B hD u hτ ^ (m : ℕ)) (slotEmbed ⟨0, hD⟩ B.e) =
        ∑ i : Fin B.d, ∑ j : Fin D,
          c ⟨(i : ℕ) + B.d * (j : ℕ), by nlinarith [i.isLt, j.isLt]⟩ •
            (stepS B hD u hτ ^ ((i : ℕ) + B.d * (j : ℕ))) (slotEmbed ⟨0, hD⟩ B.e) := by
      let e : Fin B.d × Fin D ≃ Fin (B.d * D) :=
        { toFun := fun p => ⟨(p.1 : ℕ) + B.d * (p.2 : ℕ), by nlinarith [p.1.isLt, p.2.isLt]⟩
          invFun := fun k => (⟨(k : ℕ) % B.d, Nat.mod_lt _ B.hd⟩,
            ⟨(k : ℕ) / B.d, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩)
          left_inv := fun p => by
            ext
            · dsimp
              rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt]
            · dsimp
              rw [add_comm, Nat.mul_add_div B.hd, Nat.div_eq_of_lt p.1.isLt, add_zero]
          right_inv := fun k => by
            ext; dsimp
            exact Nat.mod_add_div _ _ }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      rfl
    rw [hbij]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [stepS_pow_e B hD u hτ hprod i j, smul_smul]
  have hlin := Fintype.linearIndependent_iff.mp (stepG_linearIndependent B hD u hτ) _ hsum
  have heps : (stepEps B hD u hτ ^ ((m : ℕ) / B.d) : ℂ) ≠ 0 := by
    norm_cast
    exact pow_ne_zero _ (stepEps_pos B hD u hτ).ne'
  have hm_eq : m = ⟨(m : ℕ) % B.d + B.d * ((m : ℕ) / B.d),
      by nlinarith [Nat.mod_lt (m : ℕ) B.hd, Nat.div_add_mod (m : ℕ) B.d, m.isLt]⟩ := by
    ext; dsimp; exact (Nat.mod_add_div (m : ℕ) B.d).symm
  have hpair := hlin (⟨(m : ℕ) % B.d, Nat.mod_lt _ B.hd⟩,
    ⟨(m : ℕ) / B.d, Nat.div_lt_of_lt_mul (by linarith [m.isLt])⟩)
  dsimp at hpair
  have hzero := mul_eq_zero.mp hpair |>.resolve_right heps
  rw [hm_eq]
  exact hzero

/-- The new `Block` constructed in Lemma 3.2. -/
noncomputable def stepBlock (B : Block) (τ : ℝ) (hτ : 0 < τ) (D : ℕ) (hD : 0 < D)
    (u : Fin D → ℂ)
    (hprod : Polynomial.X ^ B.d ∣
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) - 1) : Block where
  K := KD B D
  d := B.d * D
  hd := Nat.mul_pos B.hd hD
  hdim := finrank_KD B D
  t := stepS B hD u hτ
  ht_nil := stepS_pow_Q_eq_zero B hD u hτ hprod
  e := slotEmbed ⟨0, hD⟩ B.e
  he_cyc := stepS_cyc B hD u hτ hprod

private lemma stepY_pow_slot0 (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (τ : ℝ)
    (hu0 : u ⟨0, hD⟩ = -1) :
    ∀ (n : ℕ) (η : KD B D),
      ((stepY B D u τ ^ n) η) ⟨0, hD⟩ = ((-1 : ℂ) ^ n) • (B.t ^ n) (η ⟨0, hD⟩) := by
  intro n
  induction n with
  | zero => intro η; simp
  | succ n ih =>
    intro η
    rw [pow_succ']
    change stepY B D u τ ((stepY B D u τ ^ n) η) ⟨0, hD⟩ = _
    rw [stepY_apply, hu0]
    simp only [lt_self_iff_false, ↓reduceDIte, add_zero, ih η, map_smul]
    rw [smul_smul, ← pow_succ']
    congr 1
    change (B.t * B.t ^ n) (η ⟨0, hD⟩) = (B.t ^ (n + 1)) (η ⟨0, hD⟩)
    rw [← pow_succ']

private lemma stepY_pow_slotLast (B : Block) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (τ : ℝ)
    (huLast : u ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ = 1) (b : B.K) :
    ∀ n : ℕ,
      (stepY B D u τ ^ n) (slotEmbed ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ b) =
        slotEmbed ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ ((B.t ^ n) b) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change stepY B D u τ
      ((stepY B D u τ ^ n) (slotEmbed ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ b)) = _
    rw [ih]
    ext j
    change stepY B D u τ (slotEmbed ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ ((B.t ^ n) b)) j = _
    rw [stepY_apply]
    by_cases hj : j = ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
    · subst hj
      rw [huLast, one_smul, slotEmbed_apply_self, slotEmbed_apply_self]
      have h0 : (if h : 0 < (⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ : Fin D).val then
          (τ : ℂ) • (slotEmbed ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ ((B.t ^ n) b))
            ⟨(⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ : Fin D).val - 1, by omega⟩ else 0) = 0 := by
        split_ifs with hpos
        · rw [slotEmbed_apply_ne (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
            smul_zero]
        · rfl
      rw [h0, add_zero, pow_succ']
      rfl
    · rw [slotEmbed_apply_ne hj, slotEmbed_apply_ne hj, map_zero, smul_zero, zero_add]
      split_ifs with hpos
      · rw [slotEmbed_apply_ne (by
            intro heq; apply hj; ext; have := congrArg Fin.val heq; dsimp at this; omega),
          smul_zero]
      · rfl

private lemma step_reach_pointwise (B : Block) (τ : ℝ) (hτ : 0 < τ)
    (D : ℕ) (hD : 2 * B.d + 1 ≤ D) (u : Fin D → ℂ)
    (hu0 : u ⟨0, by omega⟩ = -1)
    (huLast : u ⟨D - 1, by omega⟩ = 1)
    (hprod : Polynomial.X ^ B.d ∣
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) - 1)
    (v w : KD B D)
    (hv : 1 / 2 ≤ ‖Vminus (by omega : 0 < D) v‖)
    (hw : 1 / 2 ≤ ‖Vplus (by omega : 0 < D) w‖) :
    ∃ A ∈ I1 (stepS B (by omega : 0 < D) u hτ),
      0 < (inner ℂ (A v) w).re := by
  have hDpos : 0 < D := by omega
  let B' := stepBlock B τ hτ D hDpos u hprod
  let S := stepS B hDpos u hτ
  have hB't : ∀ n : ℕ, ∀ z : KD B D, (B'.t ^ n) z = (S ^ n) z := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [pow_succ', pow_succ']
      change (B'.t * B'.t ^ n) z = (S * S ^ n) z
      exact congrArg S (ih z)
  have hSd2 : S ^ (B.d ^ 2) = (stepEps B hDpos u hτ ^ B.d : ℂ) • stepY B D u τ ^ B.d := by
    rw [sq, pow_mul, stepS_pow_d_eq B hDpos u hτ hprod, smul_pow]
  have hv0_ne : v ⟨0, hDpos⟩ ≠ 0 := by
    intro h0
    have : ‖Vminus hDpos v‖ = 0 := by simp [Vminus, h0]
    linarith
  have hwLast_ne : w ⟨D - 1, by omega⟩ ≠ 0 := by
    intro h0
    have : ‖Vplus hDpos w‖ = 0 := by simp [Vplus, h0]
    linarith
  have hv_not_mem : v ∉ Set.range (B'.t ^ (B.d ^ 2)) := by
    rintro ⟨η, hη⟩
    apply hv0_ne
    have hη' : (S ^ (B.d ^ 2)) η = v := (hB't (B.d ^ 2) η).symm.trans hη
    rw [← hη', hSd2]
    change ((stepEps B hDpos u hτ ^ B.d : ℂ) •
      ((stepY B D u τ ^ B.d) η)) ⟨0, hDpos⟩ = 0
    rw [PiLp.smul_apply, stepY_pow_slot0 B hDpos u τ hu0 B.d η, B.ht_nil]
    simp
  let wLast : KD B D := slotEmbed ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩
    (w ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩)
  have hw_mem : wLast ∈ Set.range ⇑(B'.t ^ (B.d ^ 2 + 1)) := by
    have hker : (B'.t ^ (B.d ^ 2)) wLast = 0 := by
      rw [hB't (B.d ^ 2) wLast, hSd2, smul_apply]
      change ((stepEps B hDpos u hτ ^ B.d : ℂ) •
        (stepY B D u τ ^ B.d) (slotEmbed ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩
          (w ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩))) = 0
      rw [stepY_pow_slotLast B hDpos u τ huLast, B.ht_nil]
      simp
    have hm_le : B.d ^ 2 ≤ B'.d := by
      show B.d ^ 2 ≤ B.d * D
      rw [sq]
      exact Nat.mul_le_mul_left B.d (by omega)
    obtain ⟨z, hz⟩ := B'.ker_pow_le_range_pow hm_le hker
    have hge : B.d ^ 2 + 1 ≤ B'.d - B.d ^ 2 := by
      show B.d ^ 2 + 1 ≤ B.d * D - B.d ^ 2
      have h1 : B.d * (2 * B.d + 1) ≤ B.d * D := Nat.mul_le_mul_left B.d hD
      have h2 : B.d ^ 2 = B.d * B.d := sq B.d
      have h3 : 1 ≤ B.d := B.hd
      rw [Nat.le_sub_iff_add_le (by nlinarith)]
      nlinarith
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
    refine ⟨(B'.t ^ r) z, ?_⟩
    change (B'.t ^ (B.d ^ 2 + 1) * B'.t ^ r) z = wLast
    rw [← pow_add, ← hr, hz]
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hv0_ne
    rw [h0]
    rfl
  obtain ⟨A0, ⟨p, rfl⟩, hA0v⟩ := B'.reach_of_not_mem_range hv_ne hv_not_mem hw_mem
  have haeval_eq : ∀ (q : Polynomial ℂ) (x : KD B D),
      Polynomial.aeval B'.t q x = Polynomial.aeval S q x := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q1 q2 ih1 ih2 =>
      intro x
      rw [map_add, map_add]
      let x' : B'.K := x
      change (Polynomial.aeval B'.t q1 + Polynomial.aeval B'.t q2) x' =
        (Polynomial.aeval S q1 + Polynomial.aeval S q2) x
      rw [add_apply, add_apply, ih1, ih2]
      rfl
    | monomial n a =>
      intro x
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_apply]
      rfl
  have hA0v' : (Polynomial.aeval S p * S ^ 2) v =
      slotEmbed ⟨D - 1, by omega⟩ (w ⟨D - 1, by omega⟩) := by
    change (Polynomial.aeval S p * S ^ 2) v = wLast
    rw [← hA0v]
    change (Polynomial.aeval S p) ((S ^ 2) v) = (Polynomial.aeval B'.t p) ((B'.t ^ 2) v)
    rw [← haeval_eq p ((S ^ 2) v)]
    exact congrArg (Polynomial.aeval B'.t p) (hB't 2 v).symm
  have hinn : inner ℂ ((Polynomial.aeval S p * S ^ 2) v) w =
      (‖w ⟨D - 1, by omega⟩‖ ^ 2 : ℂ) := by
    rw [hA0v', inner_slotEmbed_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hA0_ne : Polynomial.aeval S p * S ^ 2 ≠ 0 := by
    intro h0
    apply hwLast_ne
    have h1 := congrArg (fun f : KD B D →L[ℂ] KD B D => (f v) ⟨D - 1, by omega⟩) h0
    rw [hA0v', slotEmbed_apply_self] at h1
    simpa using h1
  have hnorm_pos : 0 < ‖Polynomial.aeval S p * S ^ 2‖ := norm_pos_iff.mpr hA0_ne
  refine ⟨(‖Polynomial.aeval S p * S ^ 2‖⁻¹ : ℂ) • (Polynomial.aeval S p * S ^ 2), ?_, ?_⟩
  · refine ⟨?_, Polynomial.C (‖Polynomial.aeval S p * S ^ 2‖⁻¹ : ℂ) * p, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
    · simp only [map_mul, Polynomial.aeval_C, mul_assoc]
      ext x
      simp only [smul_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rfl
  · rw [smul_apply, inner_smul_left, hinn]
    have hconj : starRingEnd ℂ (‖Polynomial.aeval S p * S ^ 2‖⁻¹ : ℂ) =
        (‖Polynomial.aeval S p * S ^ 2‖⁻¹ : ℂ) := by
      norm_cast
      simp
    rw [hconj]
    have hre : ((‖Polynomial.aeval S p * S ^ 2‖⁻¹ : ℂ) *
        (‖w ⟨D - 1, by omega⟩‖ ^ 2 : ℂ)).re =
        ‖Polynomial.aeval S p * S ^ 2‖⁻¹ * ‖w ⟨D - 1, by omega⟩‖ ^ 2 := by
      norm_cast
    rw [hre]
    have hw_pos : 0 < ‖w ⟨D - 1, by omega⟩‖ := norm_pos_iff.mpr hwLast_ne
    positivity

private lemma aeval_tensorOp (B : Block) {D : ℕ} (A : B.K →L[ℂ] B.K) (hA : A ∈ I1 B.t) :
    Polynomial.aeval (tensorOp (D := D) B.t) (poly_of B A hA) * (tensorOp (D := D) B.t) ^ 2 =
      tensorOp (D := D) A := by
  have hspec := poly_of_spec B A hA
  ext v j
  have h1 : ∀ r : Polynomial ℂ, ∀ w : KD B D, ∀ k : Fin D,
      (Polynomial.aeval (tensorOp (D := D) B.t) r w) k = Polynomial.aeval B.t r (w k) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r1 r2 ih1 ih2 =>
      intro w k
      simp only [map_add, add_apply, PiLp.add_apply, ih1, ih2]
    | monomial n a =>
      intro w k
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_apply, PiLp.smul_apply, tensorOp_pow_apply]
  change (Polynomial.aeval (tensorOp (D := D) B.t) (poly_of B A hA))
    (((tensorOp (D := D) B.t) ^ 2) v) j = A (v j)
  rw [h1, tensorOp_pow_apply]
  conv_rhs => rw [hspec]
  rfl

private lemma W_poly_of_eq {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S y : H →L[ℂ] H) (d : ℕ) (hd : 1 ≤ d) (c : ℂ) (hy : y = c • S ^ d) :
    ∃ qminus qplus : Polynomial ℂ,
      (1 / 2 : ℂ) • (y ^ 2 - S * y) = Polynomial.aeval S qminus * S ^ 2 ∧
      (1 / 2 : ℂ) • (y ^ 2 + S * y) = Polynomial.aeval S qplus * S ^ 2 := by
  have hd1 : 2 ≤ 2 * d := by omega
  have hd2 : 2 ≤ d + 1 := by omega
  let qm : Polynomial ℂ := Polynomial.C (1 / 2 : ℂ) *
    (Polynomial.C (c ^ 2) * Polynomial.X ^ (2 * d - 2) -
     Polynomial.C c * Polynomial.X ^ (d + 1 - 2))
  let qp : Polynomial ℂ := Polynomial.C (1 / 2 : ℂ) *
    (Polynomial.C (c ^ 2) * Polynomial.X ^ (2 * d - 2) +
     Polynomial.C c * Polynomial.X ^ (d + 1 - 2))
  have hy2 : y ^ 2 = c ^ 2 • S ^ (2 * d) := by
    rw [hy, smul_pow, ← pow_mul, mul_comm d 2]
  have hSy : S * y = c • S ^ (d + 1) := by
    rw [hy, mul_smul_comm, ← pow_succ']
  refine ⟨qm, qp, ?_, ?_⟩
  · simp only [qm, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      mul_sub, sub_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hd1, Nat.sub_add_cancel hd2]
    simp only [hy2, hSy, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_sub, smul_smul, mul_comm (1 / 2 : ℂ)]
  · simp only [qp, map_mul, map_add, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      mul_add, add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hd1, Nat.sub_add_cancel hd2]
    simp only [hy2, hSy, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_add, smul_smul, mul_comm (1 / 2 : ℂ)]

private lemma diagEnds_eq_tensorOp_mul (B : Block) {D : ℕ} (hD2 : 2 ≤ D)
    (Aminus Aplus : B.K →L[ℂ] B.K) :
    diagEnds hD2 Aminus Aplus =
      tensorOp (D := D) Aminus * ((slotEmbed ⟨0, by omega⟩).comp (slotProj ⟨0, by omega⟩)) +
      tensorOp (D := D) Aplus *
        ((slotEmbed ⟨D - 1, by omega⟩).comp (slotProj ⟨D - 1, by omega⟩)) := by
  have h0ne : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  ext v j
  change (diagEnds hD2 Aminus Aplus v) j =
    (tensorOp (D := D) Aminus (slotEmbed ⟨0, by omega⟩ (v ⟨0, by omega⟩))) j +
    (tensorOp (D := D) Aplus (slotEmbed ⟨D - 1, by omega⟩ (v ⟨D - 1, by omega⟩))) j
  simp only [diagEnds, add_apply, PiLp.add_apply, ContinuousLinearMap.comp_apply,
    tensorOp_apply]
  by_cases h0 : j = ⟨0, by omega⟩
  · subst h0; simp [h0ne, slotEmbed_apply_self, slotEmbed_apply_ne, map_zero]
  · by_cases hL : j = ⟨D - 1, by omega⟩
    · subst hL; simp [h0, slotEmbed_apply_self, slotEmbed_apply_ne, map_zero]
    · simp [h0, hL, slotEmbed_apply_ne, map_zero]

private lemma norm_diagEnds_le_one (B : Block) {D : ℕ} (hD2 : 2 ≤ D)
    {Aminus Aplus : B.K →L[ℂ] B.K} (hAm : ‖Aminus‖ ≤ 1) (hAp : ‖Aplus‖ ≤ 1) :
    ‖diagEnds (B := B) hD2 Aminus Aplus‖ ≤ 1 := by
  have h0ne : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  have hsq : ∑ j : Fin D, ‖diagEnds hD2 Aminus Aplus v j‖ ^ 2 ≤ ∑ j : Fin D, ‖v j‖ ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hCj : diagEnds hD2 Aminus Aplus v j =
        (if j = ⟨0, by omega⟩ then Aminus (v j) else 0) +
        (if j = ⟨D - 1, by omega⟩ then Aplus (v j) else 0) := by
      simp only [diagEnds, add_apply, PiLp.add_apply, ContinuousLinearMap.comp_apply]
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp [h0ne, slotEmbed_apply_self, slotEmbed_apply_ne]
      · by_cases hL : j = ⟨D - 1, by omega⟩
        · subst hL; simp [h0, slotEmbed_apply_self, slotEmbed_apply_ne]
        · simp [h0, hL, slotEmbed_apply_ne]
    rw [hCj]
    by_cases h0 : j = ⟨0, by omega⟩
    · subst h0
      simp only [↓reduceIte, h0ne, add_zero]
      have h1 : ‖Aminus (v ⟨0, by omega⟩)‖ ≤ ‖v ⟨0, by omega⟩‖ := by
        calc ‖Aminus (v ⟨0, by omega⟩)‖ ≤ ‖Aminus‖ * ‖v ⟨0, by omega⟩‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖v ⟨0, by omega⟩‖ := by gcongr
          _ = ‖v ⟨0, by omega⟩‖ := one_mul _
      nlinarith [norm_nonneg (Aminus (v ⟨0, by omega⟩)), norm_nonneg (v ⟨0, by omega⟩)]
    · by_cases hL : j = ⟨D - 1, by omega⟩
      · subst hL
        simp only [h0, ↓reduceIte, zero_add]
        have h1 : ‖Aplus (v ⟨D - 1, by omega⟩)‖ ≤ ‖v ⟨D - 1, by omega⟩‖ := by
          calc ‖Aplus (v ⟨D - 1, by omega⟩)‖ ≤ ‖Aplus‖ * ‖v ⟨D - 1, by omega⟩‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * ‖v ⟨D - 1, by omega⟩‖ := by gcongr
            _ = ‖v ⟨D - 1, by omega⟩‖ := one_mul _
        nlinarith [norm_nonneg (Aplus (v ⟨D - 1, by omega⟩)), norm_nonneg (v ⟨D - 1, by omega⟩)]
      · simp [h0, hL]
  exact Real.sqrt_le_sqrt hsq

private lemma diagEnds_eq_aeval (B : Block) {D : ℕ} (hD2 : 2 ≤ D)
    (Aminus Aplus : B.K →L[ℂ] B.K) (hAminus : Aminus ∈ I1 B.t) (hAplus : Aplus ∈ I1 B.t) :
    diagEnds (B := B) hD2 Aminus Aplus =
      Polynomial.aeval (tensorOp (D := D) B.t) (poly_of B Aminus hAminus) *
        ((tensorOp (D := D) B.t) ^ 2 *
          ((slotEmbed ⟨0, by omega⟩).comp (slotProj ⟨0, by omega⟩))) +
      Polynomial.aeval (tensorOp (D := D) B.t) (poly_of B Aplus hAplus) *
        ((tensorOp (D := D) B.t) ^ 2 *
          ((slotEmbed ⟨D - 1, by omega⟩).comp (slotProj ⟨D - 1, by omega⟩))) := by
  rw [← mul_assoc, ← mul_assoc, aeval_tensorOp B Aminus hAminus, aeval_tensorOp B Aplus hAplus]
  exact diagEnds_eq_tensorOp_mul B hD2 Aminus Aplus

private lemma step_split_W_err (B : Block) (τ : ℝ) (hτ : 0 < τ) (hnorm : ‖B.t‖ + τ ≤ 1)
    (D : ℕ) (hD : 2 * B.d + 1 ≤ D) (hDpos : 0 < D) (hDLast : D - 1 < D) (u : Fin D → ℂ)
    (hu0 : u ⟨0, hDpos⟩ = -1)
    (huLast : u ⟨D - 1, hDLast⟩ = 1)
    (huInt : ∀ j : Fin D, j ≠ ⟨0, hDpos⟩ → j ≠ ⟨D - 1, hDLast⟩ → ‖u j‖ ≤ τ) :
    ‖(1 / 2 : ℂ) • (stepY B D u τ ^ 2 + stepS B hDpos u hτ * stepY B D u τ) -
        tensorOp (D := D) B.t ^ 2 *
          ((slotEmbed ⟨D - 1, hDLast⟩).comp (slotProj ⟨D - 1, hDLast⟩))‖ ≤ 9 / 2 * τ ∧
      ‖(1 / 2 : ℂ) • (stepY B D u τ ^ 2 - stepS B hDpos u hτ * stepY B D u τ) -
        tensorOp (D := D) B.t ^ 2 *
          ((slotEmbed ⟨0, hDpos⟩).comp (slotProj ⟨0, hDpos⟩))‖ ≤ 9 / 2 * τ := by
  have hD2 : 2 ≤ D := by have := B.hd; omega
  let S := stepS B hDpos u hτ
  let x := tensorOp (D := D) B.t
  let y := stepY B D u τ
  have hu_le : ∀ j : Fin D, ‖u j‖ ≤ 1 := by
    intro j
    by_cases hj0 : j = ⟨0, hDpos⟩
    · simp [hj0, hu0]
    · by_cases hjL : j = ⟨D - 1, hDLast⟩
      · simp [hjL, huLast]
      · exact le_trans (huInt j hj0 hjL) (by linarith [norm_nonneg B.t])
  have hy_norm : ‖y‖ ≤ 1 :=
    le_trans (norm_stepY_le B D u τ hτ.le hu_le) hnorm
  have hS_sub_x : ‖S - x‖ ≤ τ := by
    have hdiff : S - x = (stepEps B hDpos u hτ : ℂ) • stepR B hDpos u hτ := by
      simp [S, stepS, x]
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (stepEps_pos B hDpos u hτ).le]
    exact stepEps_mul_norm_le B hDpos u hτ
  have hS_norm : ‖S‖ ≤ 1 := by
    calc ‖S‖ = ‖x + (S - x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x‖ + ‖S - x‖ := norm_add_le _ _
      _ ≤ ‖B.t‖ + τ := add_le_add (norm_tensorOp_le B.t) hS_sub_x
      _ ≤ 1 := hnorm
  let Eminus : KD B D →L[ℂ] KD B D := (slotEmbed ⟨0, hDpos⟩).comp (slotProj ⟨0, hDpos⟩)
  let Eplus : KD B D →L[ℂ] KD B D :=
    (slotEmbed ⟨D - 1, hDLast⟩).comp (slotProj ⟨D - 1, hDLast⟩)
  let σ : KD B D →L[ℂ] KD B D := Eplus - Eminus
  let Z : KD B D →L[ℂ] KD B D := x * σ
  have h0ne : (⟨0, hDpos⟩ : Fin D) ≠ ⟨D - 1, hDLast⟩ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    have := B.hd
    omega
  have hσj : ∀ (w : KD B D) (j : Fin D),
      σ w j = (if j = ⟨D - 1, hDLast⟩ then w j else 0) -
        (if j = ⟨0, hDpos⟩ then w j else 0) := by
    intro w j
    change (Eplus w - Eminus w) j = _
    simp only [PiLp.sub_apply, Eplus, Eminus, ContinuousLinearMap.comp_apply, slotProj_apply]
    by_cases hL : j = ⟨D - 1, hDLast⟩
    · subst hL; simp [h0ne.symm, slotEmbed_apply_self, slotEmbed_apply_ne]
    · by_cases h0 : j = ⟨0, hDpos⟩
      · subst h0; simp [hL, slotEmbed_apply_self, slotEmbed_apply_ne]
      · simp [hL, h0, slotEmbed_apply_ne]
  have hσ_norm : ‖σ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    have hsq : ∑ j : Fin D, ‖σ v j‖ ^ 2 ≤ ∑ j : Fin D, ‖v j‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hσj v j]
      by_cases hL : j = ⟨D - 1, hDLast⟩
      · subst hL; simp [h0ne.symm]
      · by_cases h0 : j = ⟨0, hDpos⟩
        · subst h0; simp [hL]
        · simp [hL, h0]
    exact Real.sqrt_le_sqrt hsq
  have hcomm_xσ : Commute x σ := by
    rw [Commute, SemiconjBy]
    ext v j
    change B.t (σ v j) = σ (x v) j
    rw [hσj v j, hσj (x v) j, map_sub]
    by_cases hL : j = ⟨D - 1, hDLast⟩
    · subst hL; simp [h0ne.symm, x]
    · by_cases h0 : j = ⟨0, hDpos⟩
      · subst h0; simp [hL, x]
      · simp [hL, h0]
  have hZ_norm : ‖Z‖ ≤ 1 := by
    calc ‖Z‖ ≤ ‖x‖ * ‖σ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (le_trans (norm_tensorOp_le B.t) (by linarith))
          hσ_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hσ_sq_add : σ ^ 2 + σ = (2 : ℂ) • Eplus := by
    have hEm : Eminus * Eminus = Eminus := by
      ext w k
      change (Eminus (Eminus w)) k = Eminus w k
      by_cases hk : k = ⟨0, hDpos⟩
      · subst hk; simp [Eminus, slotEmbed_apply_self]
      · simp [Eminus, hk, slotEmbed_apply_ne]
    have hEp : Eplus * Eplus = Eplus := by
      ext w k
      change (Eplus (Eplus w)) k = Eplus w k
      by_cases hk : k = ⟨D - 1, hDLast⟩
      · subst hk; simp [Eplus, slotEmbed_apply_self]
      · simp [Eplus, hk, slotEmbed_apply_ne]
    have hEmp : Eminus * Eplus = 0 := by
      ext w k
      change (Eminus (Eplus w)) k = 0
      by_cases hk : k = ⟨0, hDpos⟩
      · subst hk; simp [Eminus, Eplus, slotEmbed_apply_ne h0ne]
      · simp [Eminus, hk, slotEmbed_apply_ne]
    have hEpm : Eplus * Eminus = 0 := by
      ext w k
      change (Eplus (Eminus w)) k = 0
      by_cases hk : k = ⟨D - 1, hDLast⟩
      · subst hk; simp [Eminus, Eplus, slotEmbed_apply_ne h0ne.symm]
      · simp [Eplus, hk, slotEmbed_apply_ne]
    have hσ2 : σ ^ 2 = Eplus + Eminus := by
      rw [sq]
      simp only [σ, mul_sub, sub_mul, hEp, hEm, hEmp, hEpm, sub_zero, zero_sub, sub_neg_eq_add]
    ext v j
    change (σ ^ 2) v j + σ v j = ((2 : ℂ) • Eplus) v j
    rw [hσ2]
    simp only [σ, add_apply, sub_apply, PiLp.add_apply, PiLp.sub_apply,
      smul_apply, PiLp.smul_apply]
    rw [show (2 : ℂ) • (Eplus v j) = Eplus v j + Eplus v j from by
      rw [show (2 : ℂ) = 1 + 1 from one_add_one_eq_two.symm, add_smul, one_smul]]
    abel
  have hσ_sq_sub : σ ^ 2 - σ = (2 : ℂ) • Eminus := by
    have h1 : σ ^ 2 + σ = (2 : ℂ) • Eplus := hσ_sq_add
    have h2 : σ = Eplus - Eminus := rfl
    have : σ ^ 2 - σ = (σ ^ 2 + σ) - (2 : ℂ) • σ := by
      have h2σ : (2 : ℂ) • σ = σ + σ := by
        ext v j
        change (2 : ℂ) • σ v j = σ v j + σ v j
        rw [← one_add_one_eq_two, add_smul, one_smul]
      rw [h2σ]
      abel
    rw [this, h1, h2, smul_sub, sub_sub_cancel]
  have hy_sub_Z : ‖y - Z‖ ≤ 2 * τ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    let dInt : KD B D := (WithLp.equiv 2 (Fin D → B.K)).symm fun j =>
      if j ≠ ⟨0, hDpos⟩ ∧ j ≠ ⟨D - 1, hDLast⟩ then u j • B.t (v j) else 0
    let sVec : KD B D := (WithLp.equiv 2 (Fin D → B.K)).symm fun j =>
      if h : 0 < (j : ℕ) then (τ : ℂ) • v ⟨(j : ℕ) - 1, by omega⟩ else 0
    have hsplit : (y - Z) v = dInt + sVec := by
      ext j
      change y v j - (x (σ v)) j = dInt j + sVec j
      rw [stepY_apply]
      change u j • B.t (v j) +
          (if h : 0 < (j : ℕ) then (τ : ℂ) • v ⟨(j : ℕ) - 1, by omega⟩ else 0) -
          B.t (σ v j) = dInt j + sVec j
      rw [hσj v j, map_sub]
      by_cases h0 : j = ⟨0, hDpos⟩
      · subst h0; simp [dInt, sVec, hu0, h0ne]
      · by_cases hL : j = ⟨D - 1, hDLast⟩
        · subst hL; simp [dInt, sVec, huLast, h0ne.symm]
        · simp [dInt, sVec, h0, hL]
    have hdInt : ‖dInt‖ ≤ τ * ‖v‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      have hsq : ∑ j : Fin D, ‖dInt j‖ ^ 2 ≤ τ ^ 2 * ∑ j : Fin D, ‖v j‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j ≠ ⟨0, hDpos⟩ ∧ j ≠ ⟨D - 1, hDLast⟩
        · have h1 : ‖dInt j‖ ≤ τ * ‖v j‖ := by
            change ‖if j ≠ ⟨0, hDpos⟩ ∧ j ≠ ⟨D - 1, hDLast⟩ then u j • B.t (v j) else 0‖ ≤
              τ * ‖v j‖
            rw [ite_eq_left hj, norm_smul]
            calc ‖u j‖ * ‖B.t (v j)‖
                ≤ τ * (‖B.t‖ * ‖v j‖) :=
                  mul_le_mul (huInt j hj.1 hj.2) (ContinuousLinearMap.le_opNorm _ _)
                    (norm_nonneg _) hτ.le
              _ ≤ τ * (1 * ‖v j‖) := by gcongr; linarith
              _ = τ * ‖v j‖ := by ring
          nlinarith [norm_nonneg (dInt j), hτ.le, norm_nonneg (v j)]
        · simp only [dInt, WithLp.equiv_symm_apply, hj, ↓reduceIte, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          positivity
      calc √(∑ j : Fin D, ‖dInt j‖ ^ 2)
          ≤ √(τ ^ 2 * ∑ j : Fin D, ‖v j‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = τ * √(∑ j : Fin D, ‖v j‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.le]
    have hsVec : ‖sVec‖ ≤ τ * ‖v‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      have hsq : ∑ j : Fin D, ‖sVec j‖ ^ 2 ≤ τ ^ 2 * ∑ j : Fin D, ‖v j‖ ^ 2 := by
        have hterm : ∑ j : Fin D, ‖sVec j‖ ^ 2 ≤
            ∑ j : Fin D, if h : 0 < (j : ℕ) then τ ^ 2 * ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2
              else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases h : 0 < (j : ℕ)
          · simp only [sVec, WithLp.equiv_symm_apply, h, ↓reduceDIte, norm_smul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.le, mul_pow, le_refl]
          · simp [sVec, h]
        refine le_trans hterm ?_
        rw [Finset.mul_sum]
        cases D with
        | zero => simp at hDpos
        | succ D' =>
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_succ,
            Nat.zero_lt_succ, Nat.add_sub_cancel, zero_add]
          exact le_add_of_nonneg_right (by positivity)
      calc √(∑ j : Fin D, ‖sVec j‖ ^ 2)
          ≤ √(τ ^ 2 * ∑ j : Fin D, ‖v j‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = τ * √(∑ j : Fin D, ‖v j‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.le]
    calc ‖(y - Z) v‖ = ‖dInt + sVec‖ := by rw [hsplit]
      _ ≤ ‖dInt‖ + ‖sVec‖ := norm_add_le _ _
      _ ≤ τ * ‖v‖ + τ * ‖v‖ := add_le_add hdInt hsVec
      _ = 2 * τ * ‖v‖ := by ring
  have hy2_sub_Z2 : ‖y ^ 2 - Z ^ 2‖ ≤ 6 * τ := by
    have hsp : y ^ 2 - Z ^ 2 = y * (y - Z) + (y - Z) * Z := by
      simp only [sq, mul_sub, sub_mul]; abel
    rw [hsp]
    calc ‖y * (y - Z) + (y - Z) * Z‖
        ≤ ‖y * (y - Z)‖ + ‖(y - Z) * Z‖ := norm_add_le _ _
      _ ≤ ‖y‖ * ‖y - Z‖ + ‖y - Z‖ * ‖Z‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 * (2 * τ) + (2 * τ) * 1 := by gcongr
      _ ≤ 6 * τ := by linarith
  have hSy_sub_xZ : ‖S * y - x * Z‖ ≤ 3 * τ := by
    have hsp : S * y - x * Z = S * (y - Z) + (S - x) * Z := by
      simp only [mul_sub, sub_mul]; abel
    rw [hsp]
    calc ‖S * (y - Z) + (S - x) * Z‖
        ≤ ‖S * (y - Z)‖ + ‖(S - x) * Z‖ := norm_add_le _ _
      _ ≤ ‖S‖ * ‖y - Z‖ + ‖S - x‖ * ‖Z‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 * (2 * τ) + τ * 1 := by gcongr
      _ = 3 * τ := by ring
  let Wplus : KD B D →L[ℂ] KD B D := (1 / 2 : ℂ) • (y ^ 2 + S * y)
  let Wminus : KD B D →L[ℂ] KD B D := (1 / 2 : ℂ) • (y ^ 2 - S * y)
  have hZ2_add : Z ^ 2 + x * Z = (2 : ℂ) • (x ^ 2 * Eplus) := by
    have hZ2 : Z ^ 2 = x ^ 2 * σ ^ 2 := by
      simp only [Z, sq, mul_assoc]
      congr 1
      rw [← mul_assoc σ x σ, ← hcomm_xσ.eq, mul_assoc]
    have hxZ : x * Z = x ^ 2 * σ := by simp [Z, sq, mul_assoc]
    rw [hZ2, hxZ, ← mul_add, hσ_sq_add, mul_smul_comm]
  have hZ2_sub : Z ^ 2 - x * Z = (2 : ℂ) • (x ^ 2 * Eminus) := by
    have hZ2 : Z ^ 2 = x ^ 2 * σ ^ 2 := by
      simp only [Z, sq, mul_assoc]
      congr 1
      rw [← mul_assoc σ x σ, ← hcomm_xσ.eq, mul_assoc]
    have hxZ : x * Z = x ^ 2 * σ := by simp [Z, sq, mul_assoc]
    rw [hZ2, hxZ, ← mul_sub, hσ_sq_sub, mul_smul_comm]
  have hWplus_err : ‖Wplus - x ^ 2 * Eplus‖ ≤ 9 / 2 * τ := by
    have hsp : Wplus - x ^ 2 * Eplus =
        (1 / 2 : ℂ) • ((y ^ 2 - Z ^ 2) + (S * y - x * Z)) := by
      have h2 : x ^ 2 * Eplus = (1 / 2 : ℂ) • (Z ^ 2 + x * Z) := by
        rw [hZ2_add, smul_smul]; norm_num
      have h1 : y ^ 2 + S * y - (Z ^ 2 + x * Z) = (y ^ 2 - Z ^ 2) + (S * y - x * Z) := by abel
      rw [h2, ← h1]
      ext v
      simp [Wplus, smul_sub]
    rw [hsp, norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    calc (1 / 2 : ℝ) * ‖(y ^ 2 - Z ^ 2) + (S * y - x * Z)‖
        ≤ (1 / 2 : ℝ) * (‖y ^ 2 - Z ^ 2‖ + ‖S * y - x * Z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (6 * τ + 3 * τ) :=
          mul_le_mul_of_nonneg_left (add_le_add hy2_sub_Z2 hSy_sub_xZ) (by norm_num)
      _ = 9 / 2 * τ := by ring
  have hWminus_err : ‖Wminus - x ^ 2 * Eminus‖ ≤ 9 / 2 * τ := by
    have hsp : Wminus - x ^ 2 * Eminus =
        (1 / 2 : ℂ) • ((y ^ 2 - Z ^ 2) - (S * y - x * Z)) := by
      have h2 : x ^ 2 * Eminus = (1 / 2 : ℂ) • (Z ^ 2 - x * Z) := by
        rw [hZ2_sub, smul_smul]; norm_num
      have h1 : y ^ 2 - S * y - (Z ^ 2 - x * Z) = (y ^ 2 - Z ^ 2) - (S * y - x * Z) := by abel
      rw [h2, ← h1]
      ext v
      simp [Wminus, smul_sub]
    rw [hsp, norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    calc (1 / 2 : ℝ) * ‖(y ^ 2 - Z ^ 2) - (S * y - x * Z)‖
        ≤ (1 / 2 : ℝ) * (‖y ^ 2 - Z ^ 2‖ + ‖S * y - x * Z‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (6 * τ + 3 * τ) :=
          mul_le_mul_of_nonneg_left (add_le_add hy2_sub_Z2 hSy_sub_xZ) (by norm_num)
      _ = 9 / 2 * τ := by ring
  exact ⟨hWplus_err, hWminus_err⟩

private lemma step_split_G0_err (B : Block) {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (τ : ℝ) (hτ : 0 < τ)
    (Aminus Aplus : B.K →L[ℂ] B.K) (hAminus : Aminus ∈ I1 B.t) (hAplus : Aplus ∈ I1 B.t)
    (S x Eminus Eplus Wminus Wplus : H →L[ℂ] H)
    (hS_norm : ‖S‖ ≤ 1) (hx_norm : ‖x‖ ≤ 1) (hS_sub_x : ‖S - x‖ ≤ τ)
    (hEm_norm : ‖Eminus‖ ≤ 1) (hEp_norm : ‖Eplus‖ ≤ 1)
    (hWminus_err : ‖Wminus - x ^ 2 * Eminus‖ ≤ 9 / 2 * τ)
    (hWplus_err : ‖Wplus - x ^ 2 * Eplus‖ ≤ 9 / 2 * τ) :
    let pminus := poly_of B Aminus hAminus
    let pplus := poly_of B Aplus hAplus
    let G0 := Polynomial.aeval S pminus * Wminus + Polynomial.aeval S pplus * Wplus
    let C := Polynomial.aeval x pminus * (x ^ 2 * Eminus) +
      Polynomial.aeval x pplus * (x ^ 2 * Eplus)
    ‖G0 - C‖ ≤ 12 * L_const B * τ := by
  let pminus := poly_of B Aminus hAminus
  let pplus := poly_of B Aplus hAplus
  let G0 := Polynomial.aeval S pminus * Wminus + Polynomial.aeval S pplus * Wplus
  let C := Polynomial.aeval x pminus * (x ^ 2 * Eminus) +
    Polynomial.aeval x pplus * (x ^ 2 * Eplus)
  have hsp : G0 - C =
      (Polynomial.aeval S pminus * (Wminus - x ^ 2 * Eminus) +
       (Polynomial.aeval S pminus - Polynomial.aeval x pminus) * (x ^ 2 * Eminus)) +
      (Polynomial.aeval S pplus * (Wplus - x ^ 2 * Eplus) +
       (Polynomial.aeval S pplus - Polynomial.aeval x pplus) * (x ^ 2 * Eplus)) := by
    simp only [G0, C, mul_sub, sub_mul]
    abel
  change ‖G0 - C‖ ≤ 12 * L_const B * τ
  rw [hsp]
  have hx2Em : ‖x ^ 2 * Eminus‖ ≤ 1 := by
    calc ‖x ^ 2 * Eminus‖ ≤ ‖x ^ 2‖ * ‖Eminus‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_pow_le_one hx_norm 2) hEm_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hx2Ep : ‖x ^ 2 * Eplus‖ ≤ 1 := by
    calc ‖x ^ 2 * Eplus‖ ≤ ‖x ^ 2‖ * ‖Eplus‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_pow_le_one hx_norm 2) hEp_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hm1 : ‖Polynomial.aeval S pminus * (Wminus - x ^ 2 * Eminus)‖ ≤
      L_const B * (9 / 2 * τ) := by
    calc ‖Polynomial.aeval S pminus * (Wminus - x ^ 2 * Eminus)‖
        ≤ ‖Polynomial.aeval S pminus‖ * ‖Wminus - x ^ 2 * Eminus‖ := norm_mul_le _ _
      _ ≤ L_const B * (9 / 2 * τ) :=
          mul_le_mul (norm_aeval_poly_of_le B Aminus hAminus hS_norm) hWminus_err
            (norm_nonneg _) (by linarith [one_le_L_const B])
  have hm2 : ‖(Polynomial.aeval S pminus - Polynomial.aeval x pminus) * (x ^ 2 * Eminus)‖ ≤
      L_const B * τ := by
    calc ‖(Polynomial.aeval S pminus - Polynomial.aeval x pminus) * (x ^ 2 * Eminus)‖
        ≤ ‖Polynomial.aeval S pminus - Polynomial.aeval x pminus‖ * ‖x ^ 2 * Eminus‖ :=
          norm_mul_le _ _
      _ ≤ (L_const B * ‖S - x‖) * 1 :=
          mul_le_mul (norm_aeval_poly_of_sub_le B Aminus hAminus hS_norm hx_norm) hx2Em
            (norm_nonneg _) (mul_nonneg (by linarith [one_le_L_const B]) (norm_nonneg _))
      _ ≤ L_const B * τ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hS_sub_x (by linarith [one_le_L_const B])
  have hp1 : ‖Polynomial.aeval S pplus * (Wplus - x ^ 2 * Eplus)‖ ≤
      L_const B * (9 / 2 * τ) := by
    calc ‖Polynomial.aeval S pplus * (Wplus - x ^ 2 * Eplus)‖
        ≤ ‖Polynomial.aeval S pplus‖ * ‖Wplus - x ^ 2 * Eplus‖ := norm_mul_le _ _
      _ ≤ L_const B * (9 / 2 * τ) :=
          mul_le_mul (norm_aeval_poly_of_le B Aplus hAplus hS_norm) hWplus_err
            (norm_nonneg _) (by linarith [one_le_L_const B])
  have hp2 : ‖(Polynomial.aeval S pplus - Polynomial.aeval x pplus) * (x ^ 2 * Eplus)‖ ≤
      L_const B * τ := by
    calc ‖(Polynomial.aeval S pplus - Polynomial.aeval x pplus) * (x ^ 2 * Eplus)‖
        ≤ ‖Polynomial.aeval S pplus - Polynomial.aeval x pplus‖ * ‖x ^ 2 * Eplus‖ :=
          norm_mul_le _ _
      _ ≤ (L_const B * ‖S - x‖) * 1 :=
          mul_le_mul (norm_aeval_poly_of_sub_le B Aplus hAplus hS_norm hx_norm) hx2Ep
            (norm_nonneg _) (mul_nonneg (by linarith [one_le_L_const B]) (norm_nonneg _))
      _ ≤ L_const B * τ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hS_sub_x (by linarith [one_le_L_const B])
  calc ‖(Polynomial.aeval S pminus * (Wminus - x ^ 2 * Eminus) +
          (Polynomial.aeval S pminus - Polynomial.aeval x pminus) * (x ^ 2 * Eminus)) +
        (Polynomial.aeval S pplus * (Wplus - x ^ 2 * Eplus) +
          (Polynomial.aeval S pplus - Polynomial.aeval x pplus) * (x ^ 2 * Eplus))‖
      ≤ ‖Polynomial.aeval S pminus * (Wminus - x ^ 2 * Eminus) +
          (Polynomial.aeval S pminus - Polynomial.aeval x pminus) * (x ^ 2 * Eminus)‖ +
        ‖Polynomial.aeval S pplus * (Wplus - x ^ 2 * Eplus) +
          (Polynomial.aeval S pplus - Polynomial.aeval x pplus) * (x ^ 2 * Eplus)‖ :=
        norm_add_le _ _
    _ ≤ (‖Polynomial.aeval S pminus * (Wminus - x ^ 2 * Eminus)‖ +
          ‖(Polynomial.aeval S pminus - Polynomial.aeval x pminus) * (x ^ 2 * Eminus)‖) +
        (‖Polynomial.aeval S pplus * (Wplus - x ^ 2 * Eplus)‖ +
          ‖(Polynomial.aeval S pplus - Polynomial.aeval x pplus) * (x ^ 2 * Eplus)‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ (L_const B * (9 / 2 * τ) + L_const B * τ) +
        (L_const B * (9 / 2 * τ) + L_const B * τ) := by linarith
    _ = 11 * L_const B * τ := by ring
    _ ≤ 12 * L_const B * τ := by
        have hL0 : 0 ≤ L_const B * τ := mul_nonneg (by linarith [one_le_L_const B]) hτ.le
        linarith

private lemma step_split (B : Block) (τ : ℝ) (hτ : 0 < τ) (hnorm : ‖B.t‖ + τ ≤ 1)
    (D : ℕ) (hD : 2 * B.d + 1 ≤ D) (u : Fin D → ℂ)
    (hu0 : u ⟨0, by omega⟩ = -1)
    (huLast : u ⟨D - 1, by omega⟩ = 1)
    (huInt : ∀ j : Fin D, j ≠ ⟨0, by omega⟩ → j ≠ ⟨D - 1, by omega⟩ → ‖u j‖ ≤ τ)
    (hprod : Polynomial.X ^ B.d ∣
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) - 1)
    (Aminus Aplus : B.K →L[ℂ] B.K) (hAminus : Aminus ∈ I1 B.t) (hAplus : Aplus ∈ I1 B.t) :
    let hDpos : 0 < D := by omega
    let hD2 : 2 ≤ D := by have := B.hd; omega
    let S := stepS B hDpos u hτ
    ∃ G ∈ I1 S, ‖G - diagEnds hD2 Aminus Aplus‖ ≤ 24 * L_const B * τ := by
  have hDpos : 0 < D := by omega
  have hDLast : D - 1 < D := by omega
  have hD2 : 2 ≤ D := by have := B.hd; omega
  let S := stepS B hDpos u hτ
  let x := tensorOp (D := D) B.t
  let y := stepY B D u τ
  have hS_sub_x : ‖S - x‖ ≤ τ := by
    have hdiff : S - x = (stepEps B hDpos u hτ : ℂ) • stepR B hDpos u hτ := by
      simp [S, stepS, x]
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (stepEps_pos B hDpos u hτ).le]
    exact stepEps_mul_norm_le B hDpos u hτ
  have hS_norm : ‖S‖ ≤ 1 := by
    calc ‖S‖ = ‖x + (S - x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x‖ + ‖S - x‖ := norm_add_le _ _
      _ ≤ ‖B.t‖ + τ := add_le_add (norm_tensorOp_le B.t) hS_sub_x
      _ ≤ 1 := hnorm
  let Eminus : KD B D →L[ℂ] KD B D := (slotEmbed ⟨0, hDpos⟩).comp (slotProj ⟨0, hDpos⟩)
  let Eplus : KD B D →L[ℂ] KD B D :=
    (slotEmbed ⟨D - 1, hDLast⟩).comp (slotProj ⟨D - 1, hDLast⟩)
  have hE_norm : ‖Eminus‖ ≤ 1 ∧ ‖Eplus‖ ≤ 1 := by
    constructor <;> refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    · rw [one_mul]
      change ‖slotEmbed ⟨0, hDpos⟩ (v ⟨0, hDpos⟩)‖ ≤ ‖v‖
      rw [norm_slotEmbed]
      exact PiLp.norm_apply_le v _
    · rw [one_mul]
      change ‖slotEmbed ⟨D - 1, hDLast⟩ (v ⟨D - 1, hDLast⟩)‖ ≤ ‖v‖
      rw [norm_slotEmbed]
      exact PiLp.norm_apply_le v _
  let Wplus : KD B D →L[ℂ] KD B D := (1 / 2 : ℂ) • (y ^ 2 + S * y)
  let Wminus : KD B D →L[ℂ] KD B D := (1 / 2 : ℂ) • (y ^ 2 - S * y)
  obtain ⟨hWplus_err, hWminus_err⟩ :=
    step_split_W_err B τ hτ hnorm D hD hDpos hDLast u hu0 huLast huInt
  let ε := stepEps B hDpos u hτ
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (stepEps_pos B hDpos u hτ).ne'
  have hy_eq_S : y = (ε⁻¹ : ℂ) • S ^ B.d := by
    have hSd := stepS_pow_d_eq B hDpos u hτ hprod
    change S ^ B.d = (ε : ℂ) • y at hSd
    rw [hSd, smul_smul, inv_mul_cancel₀ hε_ne, one_smul]
  have hW_poly : ∃ qminus qplus : Polynomial ℂ,
      Wminus = Polynomial.aeval S qminus * S ^ 2 ∧
      Wplus = Polynomial.aeval S qplus * S ^ 2 :=
    W_poly_of_eq S y B.d B.hd (ε⁻¹ : ℂ) hy_eq_S
  obtain ⟨qm, qp, hqm, hqp⟩ := hW_poly
  let pminus := poly_of B Aminus hAminus
  let pplus := poly_of B Aplus hAplus
  let G0 : KD B D →L[ℂ] KD B D :=
    Polynomial.aeval S pminus * Wminus + Polynomial.aeval S pplus * Wplus
  let C : KD B D →L[ℂ] KD B D := diagEnds hD2 Aminus Aplus
  have hC_eq : C = Polynomial.aeval x pminus * (x ^ 2 * Eminus) +
      Polynomial.aeval x pplus * (x ^ 2 * Eplus) :=
    diagEnds_eq_aeval B hD2 Aminus Aplus hAminus hAplus
  have hC_norm : ‖C‖ ≤ 1 := norm_diagEnds_le_one B hD2 hAminus.1 hAplus.1
  have hx_norm : ‖x‖ ≤ 1 := le_trans (norm_tensorOp_le B.t) (by linarith)
  have hG0_err : ‖G0 - C‖ ≤ 12 * L_const B * τ := by
    rw [hC_eq]
    exact step_split_G0_err B τ hτ Aminus Aplus hAminus hAplus S x Eminus Eplus Wminus Wplus
      hS_norm hx_norm hS_sub_x hE_norm.1 hE_norm.2 hWminus_err hWplus_err
  let β := 12 * L_const B * τ
  have hβ_nonneg : 0 ≤ β := by
    have := one_le_L_const B
    positivity
  let G : KD B D →L[ℂ] KD B D := ((1 + β : ℝ)⁻¹ : ℂ) • G0
  have hG_norm : ‖G‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    have hG0_norm : ‖G0‖ ≤ 1 + β := by
      calc ‖G0‖ = ‖C + (G0 - C)‖ := by rw [add_sub_cancel]
        _ ≤ ‖C‖ + ‖G0 - C‖ := norm_add_le _ _
        _ ≤ 1 + β := add_le_add hC_norm hG0_err
    calc (1 + β)⁻¹ * ‖G0‖ ≤ (1 + β)⁻¹ * (1 + β) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by linarith)
  refine ⟨G, ⟨hG_norm, ?_⟩, ?_⟩
  · refine ⟨Polynomial.C ((1 + β : ℝ)⁻¹ : ℂ) * (pminus * qm + pplus * qp), ?_⟩
    simp only [G, G0, hqm, hqp, map_mul, map_add, Polynomial.aeval_C]
    have hthis : (Polynomial.aeval S pminus * (Polynomial.aeval S qm * S ^ 2) +
        Polynomial.aeval S pplus * (Polynomial.aeval S qp * S ^ 2)) =
        (Polynomial.aeval S pminus * Polynomial.aeval S qm +
          Polynomial.aeval S pplus * Polynomial.aeval S qp) * S ^ 2 := by
      rw [add_mul, mul_assoc, mul_assoc]
    change ((1 + β : ℝ) : ℂ)⁻¹ •
        (Polynomial.aeval S pminus * (Polynomial.aeval S qm * S ^ 2) +
          Polynomial.aeval S pplus * (Polynomial.aeval S qp * S ^ 2)) =
      algebraMap ℂ (KD B D →L[ℂ] KD B D) ((1 + β : ℝ) : ℂ)⁻¹ *
        (Polynomial.aeval S pminus * Polynomial.aeval S qm +
          Polynomial.aeval S pplus * Polynomial.aeval S qp) * S ^ 2
    rw [hthis, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
  · have hG_sub : G - C = -((β : ℂ) • G) + (G0 - C) := by
      have h1 : ((1 + β : ℝ) : ℂ) • G = G0 := by
        simp only [G, smul_smul]
        norm_cast
        rw [mul_inv_cancel₀ (by linarith), Complex.ofReal_one, one_smul]
      have h2 : (G0 - C) - (β : ℂ) • G = G - C := by
        have : (β : ℂ) • G = G0 - G := by
          rw [← h1]
          ext v
          simp [add_smul]
        rw [this]
        abel
      rw [← h2, sub_eq_add_neg, add_comm]
    rw [hG_sub]
    calc ‖-((β : ℂ) • G) + (G0 - C)‖
        ≤ ‖-((β : ℂ) • G)‖ + ‖G0 - C‖ := norm_add_le _ _
      _ = β * ‖G‖ + ‖G0 - C‖ := by
          rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hβ_nonneg]
      _ ≤ β * 1 + β := add_le_add (mul_le_mul_of_nonneg_left hG_norm hβ_nonneg) hG0_err
      _ = 24 * L_const B * τ := by simp only [β]; ring

/-- Lemma 3.2 (step). -/
theorem step_lemma (B : Block) (τ : ℝ) (hτ : 0 < τ) (hnorm : ‖B.t‖ + τ ≤ 1)
    (D : ℕ) (hD : 2 * B.d + 1 ≤ D) (u : Fin D → ℂ)
    (hu0 : u ⟨0, by omega⟩ = -1)
    (huLast : u ⟨D - 1, by omega⟩ = 1)
    (huInt : ∀ j : Fin D, j ≠ ⟨0, by omega⟩ → j ≠ ⟨D - 1, by omega⟩ → ‖u j‖ ≤ τ)
    (hprod : Polynomial.X ^ B.d ∣
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) - 1) :
    let S := stepS B (by omega : 0 < D) u hτ
    ∃ μ : ℝ, 0 < μ ∧
      (‖S - tensorOp B.t‖ ≤ τ ∧ ‖S‖ ≤ 1) ∧
      (∀ v w : KD B D, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
        1 / 2 ≤ ‖Vminus (by omega : 0 < D) v‖ →
        1 / 2 ≤ ‖Vplus (by omega : 0 < D) w‖ →
        ∃ A ∈ I1 S, μ ≤ (inner ℂ (A v) w).re) ∧
      (∀ Aminus Aplus : B.K →L[ℂ] B.K, Aminus ∈ I1 B.t → Aplus ∈ I1 B.t →
        ∃ G ∈ I1 S, ‖G - diagEnds (by have := B.hd; omega : 2 ≤ D) Aminus Aplus‖ ≤
          24 * L_const B * τ) := by
  have hDpos : 0 < D := by omega
  have hD2 : 2 ≤ D := by have := B.hd; omega
  let S := stepS B hDpos u hτ
  let x := tensorOp (D := D) B.t
  let y := stepY B D u τ
  have hu_le : ∀ j : Fin D, ‖u j‖ ≤ 1 := by
    intro j
    by_cases hj0 : j = ⟨0, hDpos⟩
    · simp [hj0, hu0]
    · by_cases hjL : j = ⟨D - 1, by omega⟩
      · simp [hjL, huLast]
      · exact le_trans (huInt j hj0 hjL) (by linarith [norm_nonneg B.t])
  have hy_norm : ‖y‖ ≤ 1 :=
    le_trans (norm_stepY_le B D u τ hτ.le hu_le) hnorm
  have hS_sub_x : ‖S - x‖ ≤ τ := by
    have hdiff : S - x = (stepEps B hDpos u hτ : ℂ) • stepR B hDpos u hτ := by
      simp [S, stepS, x]
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (stepEps_pos B hDpos u hτ).le]
    exact stepEps_mul_norm_le B hDpos u hτ
  have hS_norm : ‖S‖ ≤ 1 := by
    calc ‖S‖ = ‖x + (S - x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x‖ + ‖S - x‖ := norm_add_le _ _
      _ ≤ ‖B.t‖ + τ := add_le_add (norm_tensorOp_le B.t) hS_sub_x
      _ ≤ 1 := hnorm
  -- Part (b): uniform μ > 0 via compactness
  let C_set : Set (KD B D × KD B D) :=
    { p | ‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2 ∧ 1 / 2 ≤ ‖Vminus hDpos p.1‖ ∧ 1 / 2 ≤ ‖Vplus hDpos p.2‖ }
  have hC_closed : IsClosed C_set := by
    refine IsClosed.inter (isClosed_le (continuous_norm.comp continuous_fst) continuous_const) ?_
    refine IsClosed.inter (isClosed_le (continuous_norm.comp continuous_snd) continuous_const) ?_
    refine IsClosed.inter
      (isClosed_le continuous_const ((Vminus hDpos).continuous.norm.comp continuous_fst)) ?_
    exact isClosed_le continuous_const ((Vplus hDpos).continuous.norm.comp continuous_snd)
  have hC_bdd : Bornology.IsBounded C_set := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : KD B D × KD B D)]
    refine ⟨2, fun p hp => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hp.1 hp.2.1
  have hC_compact : IsCompact C_set :=
    Metric.isCompact_of_isClosed_isBounded hC_closed hC_bdd
  have hC_ne : C_set.Nonempty := by
    have he_ne : B.e ≠ 0 := by
      have h0 : (B.t ^ 0) B.e = B.e := by simp
      rw [← h0]
      exact B.he_cyc.ne_zero ⟨0, B.hd⟩
    let b : B.K := (‖B.e‖ : ℂ)⁻¹ • B.e
    have hb : ‖b‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr he_ne)]
    let v0 : KD B D := ((Real.sqrt 2 : ℂ)⁻¹) •
      (slotEmbed ⟨0, hDpos⟩ b + slotEmbed ⟨D - 1, by omega⟩ b)
    have h0ne : (⟨0, hDpos⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := by
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      have := B.hd
      omega
    have hv0_norm : ‖v0‖ = 1 := by
      have hsq : ‖slotEmbed ⟨0, hDpos⟩ b + slotEmbed ⟨D - 1, by omega⟩ b‖ ^ 2 = 2 := by
        rw [norm_add_sq (𝕜 := ℂ), norm_slotEmbed, norm_slotEmbed, hb, one_pow]
        have hinn0 : inner ℂ (slotEmbed ⟨0, hDpos⟩ b) (slotEmbed ⟨D - 1, by omega⟩ b) = 0 := by
          rw [inner_slotEmbed_left, slotEmbed_apply_ne h0ne, inner_zero_right]
        rw [hinn0]
        simp
        norm_num
      have hsum_norm : ‖slotEmbed ⟨0, hDpos⟩ b + slotEmbed ⟨D - 1, by omega⟩ b‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), hsum_norm,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]
    have hVm : ‖Vminus hDpos v0‖ = 1 := by
      have hv0_0 : v0 ⟨0, hDpos⟩ = ((Real.sqrt 2)⁻¹ : ℂ) • b := by
        simp [v0, slotEmbed_apply_self, slotEmbed_apply_ne h0ne]
      rw [Vminus, smul_apply, slotProj_apply, hv0_0, smul_smul,
        show (Real.sqrt 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 from by
          norm_cast; exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos),
        one_smul, hb]
    have hVp : ‖Vplus hDpos v0‖ = 1 := by
      have hv0_L : v0 ⟨D - 1, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℂ) • b := by
        simp [v0, slotEmbed_apply_self, slotEmbed_apply_ne h0ne.symm]
      rw [Vplus, smul_apply, slotProj_apply, hv0_L, smul_smul,
        show (Real.sqrt 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 from by
          norm_cast; exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos),
        one_smul, hb]
    refine ⟨(v0, v0), ?_, ?_, ?_, ?_⟩ <;> linarith [hv0_norm, hVm, hVp]
  have hpt : ∀ p ∈ C_set, ∃ A ∈ I1 S, 0 < (inner ℂ (A p.1) p.2).re :=
    fun p hp => step_reach_pointwise B τ hτ D hD u hu0 huLast hprod p.1 p.2 hp.2.2.1 hp.2.2.2
  choose A_fn hA_mem hA_pos using fun p : C_set => hpt p.1 p.2
  let r_fn : C_set → ℝ := fun p => (inner ℂ (A_fn p p.1.1) p.1.2).re / 2
  have hr_pos : ∀ p : C_set, 0 < r_fn p := fun p => half_pos (hA_pos p)
  let U : C_set → Set (KD B D × KD B D) :=
    fun p => { q | r_fn p < (inner ℂ (A_fn p q.1) q.2).re }
  have hU_open : ∀ p : C_set, IsOpen (U p) := fun p => by
    refine isOpen_lt continuous_const ?_
    exact Complex.continuous_re.comp (Continuous.inner
      ((A_fn p).continuous.comp continuous_fst) continuous_snd)
  have hU_cover : C_set ⊆ ⋃ p : C_set, U p := by
    intro q hq
    refine Set.mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
    change (inner ℂ (A_fn ⟨q, hq⟩ q.1) q.2).re / 2 < (inner ℂ (A_fn ⟨q, hq⟩ q.1) q.2).re
    linarith [hA_pos ⟨q, hq⟩]
  obtain ⟨s, hs⟩ := hC_compact.elim_finite_subcover U hU_open hU_cover
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨q, hq⟩ := hC_ne
    have := hs hq
    simp [hemp] at this
  let μ := s.inf' hs_ne r_fn
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ => hr_pos p
  refine ⟨μ, hμ_pos, ⟨hS_sub_x, hS_norm⟩, ?_, ?_⟩
  · intro v w hv hw hVm hVp
    have hmem := hs (a := (v, w)) ⟨hv, hw, hVm, hVp⟩
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨p, hp_mem, hp_U⟩ := hmem
    refine ⟨A_fn p, hA_mem p, ?_⟩
    exact le_trans (Finset.inf'_le r_fn hp_mem) hp_U.le
  · intro Aminus Aplus hAminus hAplus
    exact step_split B τ hτ hnorm D hD u hu0 huLast huInt hprod Aminus Aplus hAminus hAplus

end IspPartB

attribute [local instance] IspPartB.Block.instNormed IspPartB.Block.instInner
  IspPartB.Block.instComplete IspPartB.Block.instFinDim

namespace IspPartC

open scoped InnerProductSpace
open Filter Topology

abbrev Block := IspPartB.Block

local instance Block.instNontrivial (B : Block) : Nontrivial B.K := by
  have hne : (B.t ^ (0 : ℕ)) B.e ≠ 0 := B.he_cyc.ne_zero ⟨0, B.hd⟩
  exact ⟨⟨(B.t ^ (0 : ℕ)) B.e, 0, hne⟩⟩

/-- Output of Lemma 3.2 (the inductive step) from a block `(B.K, B.t)` with parameter `τ`. -/
structure StepData (I1 : ∀ B : Block, Set (B.K →L[ℂ] B.K)) (L_const : Block → ℝ)
    (B : Block) (τ : ℝ) where
  B' : Block
  e : B.K →ₗᵢ[ℂ] B'.K
  Vminus : B'.K →L[ℂ] B.K
  Vplus : B'.K →L[ℂ] B.K
  tensorOp : (B.K →L[ℂ] B.K) → (B'.K →L[ℂ] B'.K)
  diagEnds : (B.K →L[ℂ] B.K) → (B.K →L[ℂ] B.K) → (B'.K →L[ℂ] B'.K)
  μ : ℝ
  dim_gt : Module.finrank ℂ B.K < Module.finrank ℂ B'.K
  hμ : 0 < μ
  Vminus_e : ∀ b : B.K, Vminus (e b) = b
  Vplus_e : ∀ b : B.K, Vplus (e b) = b
  V_norm_sq : ∀ v : B'.K, ‖Vminus v‖ ^ 2 + ‖Vplus v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2
  tensorOp_e : ∀ (A : B.K →L[ℂ] B.K) (b : B.K), tensorOp A (e b) = e (A b)
  tensorOp_norm : ∀ A : B.K →L[ℂ] B.K, ‖tensorOp A‖ ≤ ‖A‖
  tensorOp_one : tensorOp 1 = 1
  tensorOp_add : ∀ A₁ A₂, tensorOp (A₁ + A₂) = tensorOp A₁ + tensorOp A₂
  tensorOp_smul : ∀ (c : ℂ) A, tensorOp (c • A) = c • tensorOp A
  tensorOp_mul : ∀ A₁ A₂, tensorOp (A₁ * A₂) = tensorOp A₁ * tensorOp A₂
  diagEnds_eq : ∀ Aminus Aplus : B.K →L[ℂ] B.K,
    diagEnds Aminus Aplus =
      (1 / 2 : ℂ) • (Vminus.adjoint.comp (Aminus.comp Vminus) +
        Vplus.adjoint.comp (Aplus.comp Vplus))
  step_norm : ‖B'.t - tensorOp B.t‖ ≤ τ
  step_contraction : ‖B'.t‖ ≤ ‖B.t‖ + τ
  reach : ∀ v w : B'.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
    (1 / 2 : ℝ) ≤ ‖Vminus v‖ → (1 / 2 : ℝ) ≤ ‖Vplus w‖ →
    ∃ A ∈ I1 B', μ ≤ (inner ℂ (A v) w).re
  split : ∀ Aminus ∈ I1 B, ∀ Aplus ∈ I1 B,
    ∃ G ∈ I1 B', ‖G - diagEnds Aminus Aplus‖ ≤ 24 * L_const B * τ

/-- Abstract interface for the block-step results of Sections 2 and 3. -/
structure BlockStepAxioms where
  I1 : ∀ B : Block, Set (B.K →L[ℂ] B.K)
  L_const : Block → ℝ
  poly_of : ∀ B : Block, (B.K →L[ℂ] B.K) → Polynomial ℂ
  zero_mem_I1 : ∀ B : Block, (0 : B.K →L[ℂ] B.K) ∈ I1 B
  norm_le_one_of_mem_I1 : ∀ B : Block, ∀ A ∈ I1 B, ‖A‖ ≤ 1
  L_const_ge_one : ∀ B : Block, 1 ≤ L_const B
  aeval_poly_of : ∀ B : Block, ∀ A ∈ I1 B, Polynomial.aeval B.t (poly_of B A) = A
  poly_of_lip : ∀ B : Block, ∀ A ∈ I1 B,
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X Y : H →L[ℂ] H), ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖Polynomial.aeval X (poly_of B A) - Polynomial.aeval Y (poly_of B A)‖ ≤
        2 * L_const B * ‖X - Y‖
  step_lemma : ∀ (B : Block) (τ : ℝ), 0 < τ → ‖B.t‖ + τ ≤ 1 →
    Nonempty (StepData I1 L_const B τ)

/-! ### Section 4: The Inductive Tower -/

/-- Base block `K₀ = ℂ`, `T₀ = 0`. -/
noncomputable def baseBlock : Block where
  K := ℂ
  d := 1
  hd := le_rfl
  hdim := Module.finrank_self ℂ
  t := 0
  ht_nil := pow_one 0
  e := (1 : ℂ)
  he_cyc := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa using hg

/-- State of the inductive tower at level `n`. -/
structure TowerNode where
  B : Block
  τ : ℝ
  μ : ℝ
  minμ : ℝ
  hτ_pos : 0 < τ
  hμ_pos : 0 < μ
  hminμ_pos : 0 < minμ
  hminμ_le_one : minμ ≤ 1
  hminμ_le : minμ ≤ μ

/-- Next perturbation parameter `τ_{n+1}`. -/
noncomputable def nextTau (ax : BlockStepAxioms) (s : TowerNode) (n : ℕ) : ℝ :=
  min (s.τ / 2) ((2 : ℝ) ^ (-(n : ℤ) - 3) * s.minμ / (24 * ax.L_const s.B))

lemma nextTau_pos (ax : BlockStepAxioms) (s : TowerNode) (n : ℕ) :
    0 < nextTau ax s n := by
  unfold nextTau
  refine lt_min (half_pos s.hτ_pos) (div_pos ?_ ?_)
  · exact mul_pos (by positivity) s.hminμ_pos
  · linarith [ax.L_const_ge_one s.B]

lemma nextTau_le_half (ax : BlockStepAxioms) (s : TowerNode) (n : ℕ) :
    nextTau ax s n ≤ s.τ / 2 :=
  min_le_left _ _

lemma nextTau_gamma_le (ax : BlockStepAxioms) (s : TowerNode) (n : ℕ) :
    24 * ax.L_const s.B * nextTau ax s n ≤ (2 : ℝ) ^ (-(n : ℤ) - 3) * s.minμ := by
  have hL : ax.L_const s.B ≠ 0 := by linarith [ax.L_const_ge_one s.B]
  have h24L : 0 < 24 * ax.L_const s.B := by linarith [ax.L_const_ge_one s.B]
  calc 24 * ax.L_const s.B * nextTau ax s n
      ≤ 24 * ax.L_const s.B *
          ((2 : ℝ) ^ (-(n : ℤ) - 3) * s.minμ / (24 * ax.L_const s.B)) := by
        gcongr
        exact min_le_right _ _
    _ = (2 : ℝ) ^ (-(n : ℤ) - 3) * s.minμ := by
        field_simp

/-- Single step from a `TowerNode` satisfying the inductive invariants. -/
noncomputable def stepFrom (ax : BlockStepAxioms) (n : ℕ) (s : TowerNode)
    (hs : s.τ ≤ (2 : ℝ) ^ (-(n : ℤ)) ∧ ‖s.B.t‖ ≤ 1 - (2 : ℝ) ^ (-(n : ℤ))) :
    StepData ax.I1 ax.L_const s.B (nextTau ax s n) :=
  Classical.choice (ax.step_lemma s.B (nextTau ax s n) (nextTau_pos ax s n) (by
    have hτ'_le : nextTau ax s n ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      calc nextTau ax s n ≤ s.τ / 2 := nextTau_le_half ax s n
        _ ≤ (2 : ℝ) ^ (-(n : ℤ)) / 2 := by gcongr; exact hs.1
        _ = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
          ring
    have hpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
      gcongr
      · norm_num
      · omega
    linarith [hs.2]))

/-- Inductive tower `(B_n, τ_n, μ_n, minμ_n)` with the invariant `‖B_n.t‖ ≤ 1 - 2^{-n}` and
`τ_n ≤ 2^{-n}`. -/
noncomputable def towerRec (ax : BlockStepAxioms) :
    (n : ℕ) → { s : TowerNode // s.τ ≤ (2 : ℝ) ^ (-(n : ℤ)) ∧
      ‖s.B.t‖ ≤ 1 - (2 : ℝ) ^ (-(n : ℤ)) }
  | 0 => ⟨{
      B := baseBlock
      τ := 1
      μ := 1
      minμ := 1
      hτ_pos := one_pos
      hμ_pos := one_pos
      hminμ_pos := one_pos
      hminμ_le_one := le_rfl
      hminμ_le := le_rfl },
    by norm_num, by change ‖(0 : ℂ →L[ℂ] ℂ)‖ ≤ 1 - (2 : ℝ) ^ (-(0 : ℤ)); simp⟩
  | n + 1 =>
    let prev := (towerRec ax n).1
    let hprev := (towerRec ax n).2
    let τ' := nextTau ax prev n
    have hτ'_pos : 0 < τ' := nextTau_pos ax prev n
    have hτ'_le : τ' ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      calc τ' ≤ prev.τ / 2 := nextTau_le_half ax prev n
        _ ≤ (2 : ℝ) ^ (-(n : ℤ)) / 2 := by gcongr; exact hprev.1
        _ = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
          ring
    let sd := stepFrom ax n prev hprev
    ⟨{
      B := sd.B'
      τ := τ'
      μ := sd.μ
      minμ := min prev.minμ sd.μ
      hτ_pos := hτ'_pos
      hμ_pos := sd.hμ
      hminμ_pos := lt_min prev.hminμ_pos sd.hμ
      hminμ_le_one := le_trans (min_le_left _ _) prev.hminμ_le_one
      hminμ_le := min_le_right _ _ },
    hτ'_le,
    by
      calc ‖sd.B'.t‖ ≤ ‖prev.B.t‖ + τ' := sd.step_contraction
        _ ≤ (1 - (2 : ℝ) ^ (-(n : ℤ))) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
          add_le_add hprev.2 hτ'_le
        _ = 1 - (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
          have h2 : (2 : ℝ) ^ (-(n : ℤ)) = 2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
            rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
            ring
          linarith⟩

/-- Node at level `n` of the tower. -/
noncomputable def towerNode (ax : BlockStepAxioms) (n : ℕ) : TowerNode :=
  (towerRec ax n).1

/-- Block at level `n`. -/
noncomputable def B (ax : BlockStepAxioms) (n : ℕ) : Block :=
  (towerNode ax n).B

/-- Hilbert space `K_n` at level `n`. -/
abbrev K (ax : BlockStepAxioms) (n : ℕ) : Type := (B ax n).K

/-- Operator `T_n` on `K_n`. -/
noncomputable def Tn (ax : BlockStepAxioms) (n : ℕ) : K ax n →L[ℂ] K ax n :=
  (B ax n).t

/-- Step data from level `n` to level `n + 1`. -/
noncomputable def towerStep (ax : BlockStepAxioms) (n : ℕ) :
    StepData ax.I1 ax.L_const (B ax n) (towerNode ax (n + 1)).τ :=
  stepFrom ax n (towerRec ax n).1 (towerRec ax n).2

lemma τ_le_zpow (ax : BlockStepAxioms) (n : ℕ) :
    (towerNode ax n).τ ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
  (towerRec ax n).2.1

lemma norm_Tn_le_one (ax : BlockStepAxioms) (n : ℕ) :
    ‖Tn ax n‖ ≤ 1 := by
  have h : ‖(towerRec ax n).1.B.t‖ ≤ 1 - (2 : ℝ) ^ (-(n : ℤ)) := (towerRec ax n).2.2
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  change ‖(towerRec ax n).1.B.t‖ ≤ 1
  linarith

lemma minμ_antitone (ax : BlockStepAxioms) :
    ∀ {m n : ℕ}, m ≤ n → (towerNode ax n).minμ ≤ (towerNode ax m).minμ := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact le_trans (min_le_left _ _) ih

lemma minμ_le_μ_of_le (ax : BlockStepAxioms) {n m : ℕ} (hnm : n ≤ m) :
    (towerNode ax m).minμ ≤ (towerNode ax n).μ :=
  le_trans (minμ_antitone ax hnm) (towerNode ax n).hminμ_le

/-- Step cost `γ_{m+1} := 24 * L_m * τ_{m+1}`. -/
noncomputable def gamma (ax : BlockStepAxioms) (m : ℕ) : ℝ :=
  24 * ax.L_const (B ax m) * (towerNode ax (m + 1)).τ

lemma gamma_nonneg (ax : BlockStepAxioms) (m : ℕ) : 0 ≤ gamma ax m := by
  unfold gamma
  have hL : 0 ≤ ax.L_const (B ax m) := le_trans zero_le_one (ax.L_const_ge_one _)
  exact mul_nonneg (mul_nonneg (by norm_num) hL) (towerNode ax (m + 1)).hτ_pos.le

lemma gamma_le (ax : BlockStepAxioms) {n m : ℕ} (hnm : n ≤ m) :
    gamma ax m ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) * (towerNode ax n).μ := by
  calc gamma ax m
      = 24 * ax.L_const (B ax m) * nextTau ax (towerNode ax m) m := rfl
    _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) * (towerNode ax m).minμ :=
        nextTau_gamma_le ax (towerNode ax m) m
    _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) * (towerNode ax n).μ := by
        gcongr
        exact minμ_le_μ_of_le ax hnm

lemma gamma_le_eighth (ax : BlockStepAxioms) (m : ℕ) :
    gamma ax m ≤ 1 / 8 := by
  have h := gamma_le ax (Nat.zero_le m)
  have hμ0 : (towerNode ax 0).μ = 1 := rfl
  rw [hμ0, mul_one] at h
  have hpow : (2 : ℝ) ^ (-(m : ℤ) - 3) ≤ 1 / 8 := by
    have hm3 : -(m : ℤ) - 3 ≤ -3 := by omega
    calc (2 : ℝ) ^ (-(m : ℤ) - 3) ≤ (2 : ℝ) ^ (-3 : ℤ) := by
          gcongr
          norm_num
      _ = 1 / 8 := by norm_num
  linarith

lemma sum_gamma_le (ax : BlockStepAxioms) {n : ℕ} (hn : 1 ≤ n) (K_cnt : ℕ) :
    ∑ j ∈ Finset.range K_cnt, gamma ax (n + j) ≤ (towerNode ax n).μ / 4 := by
  calc ∑ j ∈ Finset.range K_cnt, gamma ax (n + j)
      ≤ ∑ j ∈ Finset.range K_cnt,
          (2 : ℝ) ^ (-((n + j : ℕ) : ℤ) - 3) * (towerNode ax n).μ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact gamma_le ax (Nat.le_add_right n j)
    _ = (∑ j ∈ Finset.range K_cnt, (2 : ℝ) ^ (-((n + j : ℕ) : ℤ) - 3)) *
          (towerNode ax n).μ := by
        rw [Finset.sum_mul]
    _ ≤ ((1 / 8 : ℝ) * ∑ j ∈ Finset.range K_cnt, (1 / 2 : ℝ) ^ j) *
          (towerNode ax n).μ := by
        gcongr
        · exact (towerNode ax n).hμ_pos.le
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hexp : (-((n + j : ℕ) : ℤ) - 3) = (-(n : ℤ) - 3) + (-(j : ℤ)) := by
            push_cast
            ring
          rw [hexp, zpow_add₀ (by norm_num)]
          have h1 : (2 : ℝ) ^ (-(n : ℤ) - 3) ≤ 1 / 16 := by
            have hn4 : -(n : ℤ) - 3 ≤ -4 := by omega
            calc (2 : ℝ) ^ (-(n : ℤ) - 3) ≤ (2 : ℝ) ^ (-4 : ℤ) := by
                  gcongr
                  norm_num
              _ = 1 / 16 := by norm_num
          have h2 : (2 : ℝ) ^ (-(j : ℤ)) = (1 / 2 : ℝ) ^ j := by
            rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
          rw [h2]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
    _ ≤ ((1 / 8 : ℝ) * 2) * (towerNode ax n).μ := by
        gcongr
        · exact (towerNode ax n).hμ_pos.le
        · exact sum_geometric_two_le K_cnt
    _ = (towerNode ax n).μ / 4 := by ring

/-! ### Isometric Embeddings into `ℓ²` via Nested Orthonormal Bases -/

/-- Canonical separable infinite-dimensional Hilbert space `ℓ²(ℕ, ℂ)`. -/
noncomputable abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- Isometric embedding `e_n : K_n →ₗᵢ[ℂ] K_{n+1}`. -/
noncomputable def eStep (ax : BlockStepAxioms) (n : ℕ) :
    K ax n →ₗᵢ[ℂ] K ax (n + 1) :=
  (towerStep ax n).e

/-- Composed isometric embedding `K_m →ₗᵢ[ℂ] K_n` for `m ≤ n`. -/
noncomputable def eChain (ax : BlockStepAxioms) :
    ∀ {m n : ℕ}, m ≤ n → (K ax m →ₗᵢ[ℂ] K ax n)
  | m, 0, hm => by
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    subst this
    exact LinearIsometry.id
  | m, n + 1, hm =>
    if h : m = n + 1 then by
      subst h
      exact LinearIsometry.id
    else
      (eStep ax n).comp (eChain ax (Nat.le_of_lt_succ (lt_of_le_of_ne hm h)))

lemma eChain_refl (ax : BlockStepAxioms) (m : ℕ) :
    eChain ax (le_refl m) = LinearIsometry.id := by
  cases m <;> simp [eChain]

lemma eChain_succ_right (ax : BlockStepAxioms) {m n : ℕ} (hm : m ≤ n) :
    eChain ax (Nat.le_succ_of_le hm) = (eStep ax n).comp (eChain ax hm) := by
  have hne : m ≠ n + 1 := by omega
  simp [eChain, hne]

/-- Dimension `d_n := finrank ℂ K_n`. -/
noncomputable def dimK (ax : BlockStepAxioms) (n : ℕ) : ℕ :=
  Module.finrank ℂ (K ax n)

lemma dimK_lt_succ (ax : BlockStepAxioms) (n : ℕ) :
    dimK ax n < dimK ax (n + 1) :=
  (towerStep ax n).dim_gt

lemma dimK_mono (ax : BlockStepAxioms) {m n : ℕ} (hmn : m ≤ n) :
    dimK ax m ≤ dimK ax n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans ih (dimK_lt_succ ax k).le

lemma dimK_zero (ax : BlockStepAxioms) : dimK ax 0 = 1 := by
  change Module.finrank ℂ ℂ = 1
  simp

lemma succ_le_dimK (ax : BlockStepAxioms) (n : ℕ) :
    n + 1 ≤ dimK ax n := by
  induction n with
  | zero => rw [dimK_zero]
  | succ n ih => exact Nat.lt_of_le_of_lt ih (dimK_lt_succ ax n)

/-- Nested orthonormal bases `b_n : OrthonormalBasis (Fin (dimK ax n)) ℂ (K ax n)` such that
`b_{n+1} ⟨i.1, _⟩ = eStep ax n (b_n i)`. -/
noncomputable def nestedBasisRec (ax : BlockStepAxioms) :
    (n : ℕ) → OrthonormalBasis (Fin (dimK ax n)) ℂ (K ax n)
  | 0 =>
    let v : Fin (dimK ax 0) → K ax 0 := fun _ => (1 : ℂ)
    have hv : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro i j
      have hij : i = j := by
        ext
        have hi : i.1 < 1 := by simpa [dimK_zero] using i.2
        have hj : j.1 < 1 := by simpa [dimK_zero] using j.2
        omega
      subst hij
      simp only [↓reduceIte]
      change ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1
      simp
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
      intro x _
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun _ => x, ?_⟩
      have h0 : 0 < dimK ax 0 := by rw [dimK_zero]; omega
      have huniq : ∀ i : Fin (dimK ax 0), i = ⟨0, h0⟩ := fun i => by
        have hi : i.1 < 1 := by rw [← dimK_zero ax]; exact i.2
        simp only [Fin.ext_iff]
        omega
      rw [Finset.sum_eq_single ⟨0, h0⟩]
      · rw [show v ⟨0, h0⟩ = (1 : ℂ) from rfl]
        erw [smul_eq_mul, mul_one]
      · intro j _ hj
        exact absurd (huniq j) hj
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    OrthonormalBasis.mk hv hsp
  | n + 1 =>
    let b_n := nestedBasisRec ax n
    let s : Set (Fin (dimK ax (n + 1))) := { j | j.1 < dimK ax n }
    let v : Fin (dimK ax (n + 1)) → K ax (n + 1) :=
      fun j => if h : j.1 < dimK ax n then eStep ax n (b_n ⟨j.1, h⟩) else 0
    have hv : Orthonormal ℂ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]
      intro j₁ j₂
      have hj₁ : j₁.1.1 < dimK ax n := j₁.2
      have hj₂ : j₂.1.1 < dimK ax n := j₂.2
      simp only [Set.domRestrict_apply, v, dite_eq_left hj₁, dite_eq_left hj₂]
      rw [LinearIsometry.inner_map_map]
      have hb := orthonormal_iff_ite.mp b_n.orthonormal ⟨j₁.1.1, hj₁⟩ ⟨j₂.1.1, hj₂⟩
      rw [hb]
      congr 1
      apply propext
      constructor
      · intro h
        ext
        simpa [Fin.ext_iff] using h
      · intro h
        ext
        have := congrArg (fun x : s => x.1.1) h
        simpa [Fin.ext_iff] using this
    Classical.choose
      (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (Fintype.card_fin (dimK ax (n + 1))).symm hv)

lemma nestedBasis_succ (ax : BlockStepAxioms) (n : ℕ) (i : Fin (dimK ax n)) :
    nestedBasisRec ax (n + 1) ⟨i.1, lt_trans i.2 (dimK_lt_succ ax n)⟩ =
      eStep ax n (nestedBasisRec ax n i) := by
  set b_n := nestedBasisRec ax n
  set s : Set (Fin (dimK ax (n + 1))) := { j | j.1 < dimK ax n }
  set v : Fin (dimK ax (n + 1)) → K ax (n + 1) :=
    fun j => if h : j.1 < dimK ax n then eStep ax n (b_n ⟨j.1, h⟩) else 0
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hj₁ : j₁.1.1 < dimK ax n := j₁.2
    have hj₂ : j₂.1.1 < dimK ax n := j₂.2
    simp only [Set.domRestrict_apply, v, dite_eq_left hj₁, dite_eq_left hj₂]
    rw [LinearIsometry.inner_map_map]
    rw [orthonormal_iff_ite.mp b_n.orthonormal ⟨j₁.1.1, hj₁⟩ ⟨j₂.1.1, hj₂⟩]
    congr 1
    apply propext
    constructor
    · intro h
      ext
      simpa [Fin.ext_iff] using h
    · intro h
      ext
      have := congrArg (fun x : s => x.1.1) h
      simpa [Fin.ext_iff] using this
  have hspec := Classical.choose_spec
    (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (Fintype.card_fin (dimK ax (n + 1))).symm hv)
  have hmem : (⟨i.1, lt_trans i.2 (dimK_lt_succ ax n)⟩ : Fin (dimK ax (n + 1))) ∈ s := i.2
  simpa [nestedBasisRec, v, dite_eq_left i.2] using
    hspec ⟨i.1, lt_trans i.2 (dimK_lt_succ ax n)⟩ hmem

/-- Standard Hilbert basis of `L2`. -/
noncomputable def stdHilbertBasis : HilbertBasis ℕ ℂ L2 := default

/-- Isometric embedding `ι_n : K_n →ₗᵢ[ℂ] L2` via `nestedBasisRec`. -/
noncomputable def iota (ax : BlockStepAxioms) (n : ℕ) : K ax n →ₗᵢ[ℂ] L2 where
  toFun x := ∑ i : Fin (dimK ax n), (nestedBasisRec ax n).repr x i • stdHilbertBasis i.1
  map_add' x y := by
    simp only [map_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
  norm_map' x := by
    set b := nestedBasisRec ax n
    have horth : Orthonormal ℂ (fun i : Fin (dimK ax n) => stdHilbertBasis i.1) :=
      stdHilbertBasis.orthonormal.comp _ Fin.val_injective
    have hsq : ‖∑ i : Fin (dimK ax n), b.repr x i • stdHilbertBasis i.1‖ ^ 2 =
        ∑ i : Fin (dimK ax n), ‖b.repr x i‖ ^ 2 := by
      rw [@norm_sq_eq_re_inner ℂ, horth.inner_sum]
      simp only [map_sum, RCLike.conj_mul, RCLike.re_to_complex]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq, Complex.mul_re]
    have hsq2 : ‖x‖ ^ 2 = ∑ i : Fin (dimK ax n), ‖b.repr x i‖ ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq.trans hsq2.symm)

lemma iota_basis (ax : BlockStepAxioms) (n : ℕ) (i : Fin (dimK ax n)) :
    iota ax n (nestedBasisRec ax n i) = stdHilbertBasis i.1 := by
  simp only [iota, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp [OrthonormalBasis.repr_self]
  · intro j _ hji
    simp [OrthonormalBasis.repr_self, hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma iota_comp_eStep (ax : BlockStepAxioms) (n : ℕ) (x : K ax n) :
    iota ax (n + 1) (eStep ax n x) = iota ax n x := by
  set b := nestedBasisRec ax n
  have hx : x = ∑ i : Fin (dimK ax n), b.repr x i • b i := (b.sum_repr x).symm
  conv_lhs => rw [hx, map_sum, map_sum]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul, iota_basis]
  congr 1
  rw [← nestedBasis_succ ax n i, iota_basis]

lemma iota_comp_eChain (ax : BlockStepAxioms) {m n : ℕ} (hm : m ≤ n) (x : K ax m) :
    iota ax n (eChain ax hm x) = iota ax m x := by
  induction hm with
  | refl => simp [eChain_refl]
  | @step k hk ih =>
    rw [eChain_succ_right ax hk]
    dsimp [LinearIsometry.comp]
    rw [iota_comp_eStep, ih]

lemma stdHilbertBasis_mem_range_iota (ax : BlockStepAxioms) (k : ℕ) :
    stdHilbertBasis k ∈ Set.range (iota ax k) := by
  refine ⟨nestedBasisRec ax k ⟨k, succ_le_dimK ax k⟩, ?_⟩
  rw [iota_basis]

lemma dense_union_range_iota (ax : BlockStepAxioms) :
    Dense (⋃ n, Set.range (iota ax n)) := by
  let S : Submodule ℂ L2 := ⨆ n, LinearMap.range (iota ax n).toLinearMap
  have hsub : (S : Set L2) ⊆ ⋃ n, Set.range (iota ax n) := by
    intro ξ hξ
    have hdir : Directed (· ≤ ·) (fun n => LinearMap.range (iota ax n).toLinearMap) := by
      intro m n
      refine ⟨max m n, ?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨eChain ax (le_max_left m n) x, iota_comp_eChain ax (le_max_left m n) x⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨eChain ax (le_max_right m n) x, iota_comp_eChain ax (le_max_right m n) x⟩
    rw [SetLike.mem_coe, Submodule.mem_iSup_of_directed _ hdir] at hξ
    obtain ⟨n, hn⟩ := hξ
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hspan : Submodule.span ℂ (Set.range stdHilbertBasis) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Submodule.mem_iSup_of_mem k ?_
    exact stdHilbertBasis_mem_range_iota ax k
  have htop : S.topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← stdHilbertBasis.dense_span]
    exact Submodule.topologicalClosure_mono hspan
  have hdenseS : Dense (S : Set L2) := by
    rw [dense_iff_closure_eq]
    exact congrArg (SetLike.coe : Submodule ℂ L2 → Set L2) htop
  exact hdenseS.mono hsub

/-- Orthogonal projection `P_n : L2 →L[ℂ] K_n`, defined as `ι_n^*`. -/
noncomputable def P (ax : BlockStepAxioms) (n : ℕ) : L2 →L[ℂ] K ax n :=
  (iota ax n).toContinuousLinearMap.adjoint

lemma norm_P_le_one (ax : BlockStepAxioms) (n : ℕ) : ‖P ax n‖ ≤ 1 := by
  rw [P, ContinuousLinearMap.adjoint.norm_map]
  exact (iota ax n).toContinuousLinearMap.opNorm_le_bound zero_le_one (fun x => by simp)

lemma P_iota (ax : BlockStepAxioms) (n : ℕ) (x : K ax n) :
    P ax n (iota ax n x) = x := by
  apply ext_inner_right ℂ
  intro y
  rw [P, ContinuousLinearMap.adjoint_inner_left]
  exact (iota ax n).inner_map_map x y

lemma P_iota_of_le (ax : BlockStepAxioms) {m n : ℕ} (hmn : m ≤ n) (x : K ax m) :
    P ax n (iota ax m x) = eChain ax hmn x := by
  rw [← iota_comp_eChain ax hmn x, P_iota]

lemma tendsto_iota_P (ax : BlockStepAxioms) (ξ : L2) :
    Tendsto (fun n => iota ax n (P ax n ξ)) atTop (𝓝 ξ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_dist⟩ :=
    (dense_union_range_iota ax).exists_dist_lt ξ (half_pos hε)
  obtain ⟨m, x, rfl⟩ := Set.mem_iUnion.mp hξ₀_mem
  rw [dist_comm] at hξ₀_dist
  refine ⟨m, fun n hmn => ?_⟩
  have hfix : iota ax n (P ax n (iota ax m x)) = iota ax m x := by
    rw [P_iota_of_le ax hmn x, iota_comp_eChain]
  rw [dist_eq_norm]
  calc ‖iota ax n (P ax n ξ) - ξ‖
      = ‖iota ax n (P ax n (ξ - iota ax m x)) + (iota ax m x - ξ)‖ := by
        rw [map_sub, map_sub, hfix]
        abel_nf
    _ ≤ ‖iota ax n (P ax n (ξ - iota ax m x))‖ + ‖iota ax m x - ξ‖ := norm_add_le _ _
    _ = ‖P ax n (ξ - iota ax m x)‖ + dist (iota ax m x) ξ := by
        rw [(iota ax n).norm_map, dist_eq_norm]
    _ ≤ 1 * ‖ξ - iota ax m x‖ + dist (iota ax m x) ξ := by
        gcongr
        exact (P ax n).le_of_opNorm_le (norm_P_le_one ax n) _
    _ = dist (iota ax m x) ξ + dist (iota ax m x) ξ := by
        rw [one_mul, ← dist_eq_norm, dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add hξ₀_dist hξ₀_dist
    _ = ε := add_halves ε

/-! ### Strong Limit Operator `T` on `L2` -/

/-- `T_n` extended by zero to `L2`: `ι_n ∘ T_n ∘ P_n`. -/
noncomputable def TExt (ax : BlockStepAxioms) (n : ℕ) : L2 →L[ℂ] L2 :=
  (iota ax n).toContinuousLinearMap.comp ((Tn ax n).comp (P ax n))

lemma norm_TExt_le_one (ax : BlockStepAxioms) (n : ℕ) : ‖TExt ax n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  simp only [TExt, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    (iota ax n).norm_map]
  calc ‖Tn ax n (P ax n ξ)‖
      ≤ ‖Tn ax n‖ * ‖P ax n ξ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (1 * ‖ξ‖) := by
      gcongr
      · exact norm_Tn_le_one ax n
      · exact (P ax n).le_of_opNorm_le (norm_P_le_one ax n) _
    _ = 1 * ‖ξ‖ := by ring

lemma TExt_iota_succ_sub (ax : BlockStepAxioms) {m n : ℕ} (hmn : m ≤ n) (x : K ax m) :
    ‖TExt ax (n + 1) (iota ax m x) - TExt ax n (iota ax m x)‖ ≤
      (towerNode ax (n + 1)).τ * ‖x‖ := by
  have h1 : TExt ax (n + 1) (iota ax m x) =
      iota ax (n + 1) (Tn ax (n + 1) (eStep ax n (eChain ax hmn x))) := by
    simp only [TExt, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      P_iota_of_le ax (Nat.le_succ_of_le hmn) x, eChain_succ_right ax hmn]
    rfl
  have h2 : TExt ax n (iota ax m x) =
      iota ax (n + 1) ((towerStep ax n).tensorOp (Tn ax n) (eStep ax n (eChain ax hmn x))) := by
    simp only [TExt, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      P_iota_of_le ax hmn x]
    rw [← iota_comp_eStep ax n]
    erw [(towerStep ax n).tensorOp_e]
    rfl
  rw [h1, h2]
  erw [← (iota ax (n + 1)).map_sub]
  rw [(iota ax (n + 1)).norm_map]
  let topTn : K ax (n + 1) →L[ℂ] K ax (n + 1) := (towerStep ax n).tensorOp (Tn ax n)
  calc ‖(Tn ax (n + 1) - topTn) (eStep ax n (eChain ax hmn x))‖
      ≤ ‖Tn ax (n + 1) - topTn‖ *
          ‖eStep ax n (eChain ax hmn x)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (towerNode ax (n + 1)).τ * ‖x‖ := by
      refine mul_le_mul ?_ ?_ (norm_nonneg _)
        ((norm_nonneg _).trans (towerStep ax n).step_norm)
      · exact (towerStep ax n).step_norm
      · rw [(eStep ax n).norm_map, (eChain ax hmn).norm_map]

lemma cauchySeq_TExt_iota (ax : BlockStepAxioms) (m : ℕ) (x : K ax m) :
    CauchySeq (fun n => TExt ax n (iota ax m x)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hx1_pos : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (div_pos hε hx1_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max m N₀, fun n hn k hk => ?_⟩
  wlog hnk : n ≤ k
  · rw [dist_comm]
    exact this ax m x ε hε hx1_pos N₀ hN₀ k hk n hn (le_of_not_ge hnk)
  have hm_n : m ≤ n := le_trans (le_max_left m N₀) hn
  have hsum : ‖TExt ax k (iota ax m x) - TExt ax n (iota ax m x)‖ ≤
      ∑ j ∈ Finset.Ico n k, (towerNode ax (j + 1)).τ * ‖x‖ := by
    clear hn hk hN₀ N₀
    induction hnk with
    | refl => simp
    | @step k' hnk' ih =>
      rw [Finset.sum_Ico_succ_top hnk']
      calc ‖TExt ax (k' + 1) (iota ax m x) - TExt ax n (iota ax m x)‖
          ≤ ‖TExt ax (k' + 1) (iota ax m x) - TExt ax k' (iota ax m x)‖ +
            ‖TExt ax k' (iota ax m x) - TExt ax n (iota ax m x)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (towerNode ax (k' + 1)).τ * ‖x‖ +
            ∑ j ∈ Finset.Ico n k', (towerNode ax (j + 1)).τ * ‖x‖ :=
          add_le_add (TExt_iota_succ_sub ax (le_trans hm_n hnk') x) ih
        _ = _ := by ring
  have hsum2 : ∑ j ∈ Finset.Ico n k, (towerNode ax (j + 1)).τ * ‖x‖ ≤
      ((1 / 2 : ℝ) ^ N₀) * ‖x‖ := by
    calc ∑ j ∈ Finset.Ico n k, (towerNode ax (j + 1)).τ * ‖x‖
        ≤ ∑ j ∈ Finset.Ico n k, (1 / 2 : ℝ) ^ (j + 1) * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          gcongr
          have hτ := τ_le_zpow ax (j + 1)
          rw [zpow_neg, zpow_natCast, inv_eq_one_div, ← one_div_pow] at hτ
          exact hτ
      _ = (∑ j ∈ Finset.Ico n k, (1 / 2 : ℝ) ^ (j + 1)) * ‖x‖ := by rw [Finset.sum_mul]
      _ ≤ ((1 / 2 : ℝ) ^ N₀) * ‖x‖ := by
          gcongr
          have hn0 : N₀ ≤ n := le_trans (le_max_right m N₀) hn
          calc ∑ j ∈ Finset.Ico n k, (1 / 2 : ℝ) ^ (j + 1)
              = ∑ j ∈ Finset.range (k - n), (1 / 2 : ℝ) ^ (n + 1 + j) := by
                rw [Finset.sum_Ico_eq_sum_range]
                refine Finset.sum_congr rfl fun j _ => by ring_nf
            _ = (1 / 2 : ℝ) ^ (n + 1) * ∑ j ∈ Finset.range (k - n), (1 / 2 : ℝ) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
            _ ≤ (1 / 2 : ℝ) ^ (n + 1) * 2 := by
                gcongr
                exact sum_geometric_two_le _
            _ = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
            _ ≤ (1 / 2 : ℝ) ^ N₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn0
  rw [dist_comm, dist_eq_norm]
  calc ‖TExt ax k (iota ax m x) - TExt ax n (iota ax m x)‖
      ≤ (1 / 2 : ℝ) ^ N₀ * ‖x‖ := hsum.trans hsum2
    _ ≤ (1 / 2 : ℝ) ^ N₀ * (‖x‖ + 1) := by
        gcongr
        linarith
    _ < (ε / (‖x‖ + 1)) * (‖x‖ + 1) := by gcongr
    _ = ε := by
        have hx1_ne : ‖x‖ + 1 ≠ 0 := ne_of_gt hx1_pos
        field_simp

lemma cauchySeq_TExt (ax : BlockStepAxioms) (ξ : L2) :
    CauchySeq (fun n => TExt ax n ξ) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_dist⟩ :=
    (dense_union_range_iota ax).exists_dist_lt ξ (by linarith : 0 < ε / 3)
  obtain ⟨m, x, rfl⟩ := Set.mem_iUnion.mp hξ₀_mem
  rw [dist_comm] at hξ₀_dist
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (cauchySeq_TExt_iota ax m x) (ε / 3) (by linarith)
  simp only [dist_eq_norm] at hN
  refine ⟨N, fun n hn k hk => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖TExt ax n (ξ - iota ax m x)‖ ≤ ‖ξ - iota ax m x‖ := by
    simpa using (TExt ax n).le_of_opNorm_le (norm_TExt_le_one ax n) (ξ - iota ax m x)
  have h2 : ‖TExt ax k (iota ax m x - ξ)‖ ≤ ‖iota ax m x - ξ‖ := by
    simpa using (TExt ax k).le_of_opNorm_le (norm_TExt_le_one ax k) (iota ax m x - ξ)
  have htri : ‖TExt ax n ξ - TExt ax k ξ‖ ≤
      ‖TExt ax n (ξ - iota ax m x)‖ + ‖TExt ax n (iota ax m x) - TExt ax k (iota ax m x)‖ +
        ‖TExt ax k (iota ax m x - ξ)‖ := by
    have heq : TExt ax n ξ - TExt ax k ξ =
        TExt ax n (ξ - iota ax m x) + (TExt ax n (iota ax m x) - TExt ax k (iota ax m x)) +
          TExt ax k (iota ax m x - ξ) := by
      simp only [map_sub]
      abel
    calc ‖TExt ax n ξ - TExt ax k ξ‖
        = ‖(TExt ax n (ξ - iota ax m x) +
            (TExt ax n (iota ax m x) - TExt ax k (iota ax m x))) +
            TExt ax k (iota ax m x - ξ)‖ := by rw [heq]
      _ ≤ ‖TExt ax n (ξ - iota ax m x) +
            (TExt ax n (iota ax m x) - TExt ax k (iota ax m x))‖ +
            ‖TExt ax k (iota ax m x - ξ)‖ := norm_add_le _ _
      _ ≤ ‖TExt ax n (ξ - iota ax m x)‖ +
            ‖TExt ax n (iota ax m x) - TExt ax k (iota ax m x)‖ +
            ‖TExt ax k (iota ax m x - ξ)‖ := by
          gcongr
          exact norm_add_le _ _
  have hd1 : ‖ξ - iota ax m x‖ < ε / 3 := by rwa [← dist_eq_norm, dist_comm]
  have hd2 : ‖iota ax m x - ξ‖ < ε / 3 := by rwa [← dist_eq_norm]
  have hd3 : ‖TExt ax n (iota ax m x) - TExt ax k (iota ax m x)‖ < ε / 3 := hN n hn k hk
  linarith

/-- Linear map underlying `limitOp`. -/
noncomputable def limitLinearMap (ax : BlockStepAxioms) : L2 →ₗ[ℂ] L2 where
  toFun := fun ξ => limUnder atTop (fun n => TExt ax n ξ)
  map_add' := fun ξ η => by
    have hξ := (cauchySeq_TExt ax ξ).tendsto_limUnder
    have hη := (cauchySeq_TExt ax η).tendsto_limUnder
    have hsum : Tendsto (fun n => TExt ax n (ξ + η)) atTop
        (𝓝 (limUnder atTop (fun n => TExt ax n ξ) +
          limUnder atTop (fun n => TExt ax n η))) := by
      simpa only [map_add] using hξ.add hη
    exact hsum.limUnder_eq
  map_smul' := fun c ξ => by
    have hξ := (cauchySeq_TExt ax ξ).tendsto_limUnder
    have hsmul : Tendsto (fun n => TExt ax n (c • ξ)) atTop
        (𝓝 (c • limUnder atTop (fun n => TExt ax n ξ))) := by
      simpa only [map_smul] using hξ.const_smul c
    exact hsmul.limUnder_eq

/-- Strong limit operator `T : L2 →L[ℂ] L2` of `TExt ax n`. -/
noncomputable def limitOp (ax : BlockStepAxioms) : L2 →L[ℂ] L2 :=
  (limitLinearMap ax).mkContinuous 1 fun ξ => by
    have hξ := (cauchySeq_TExt ax ξ).tendsto_limUnder
    have hnorm : Tendsto (fun n => ‖TExt ax n ξ‖) atTop
        (𝓝 ‖limUnder atTop (fun n => TExt ax n ξ)‖) := hξ.norm
    have hle : ∀ n, ‖TExt ax n ξ‖ ≤ 1 * ‖ξ‖ := fun n =>
      (TExt ax n).le_of_opNorm_le (norm_TExt_le_one ax n) ξ
    exact le_of_tendsto hnorm (Eventually.of_forall hle)

lemma tendsto_TExt_limitOp (ax : BlockStepAxioms) (ξ : L2) :
    Tendsto (fun n => TExt ax n ξ) atTop (𝓝 (limitOp ax ξ)) :=
  (cauchySeq_TExt ax ξ).tendsto_limUnder

lemma norm_limitOp_le_one (ax : BlockStepAxioms) : ‖limitOp ax‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma tendsto_pow_Tn (ax : BlockStepAxioms) (k : ℕ) (ξ : L2) :
    Tendsto (fun m => iota ax m ((Tn ax m ^ k) (P ax m ξ))) atTop
      (𝓝 ((limitOp ax ^ k) ξ)) := by
  induction k with
  | zero =>
    simpa using tendsto_iota_P ax ξ
  | succ k ih =>
    have hpow : ∀ m, iota ax m ((Tn ax m ^ (k + 1)) (P ax m ξ)) =
        TExt ax m (iota ax m ((Tn ax m ^ k) (P ax m ξ))) := fun m => by
      simp only [TExt, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        P_iota, pow_succ']
      rfl
    simp_rw [hpow]
    have hlim := tendsto_TExt_limitOp ax ((limitOp ax ^ k) ξ)
    rw [Metric.tendsto_atTop] at ih hlim ⊢
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := ih (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂⟩ := hlim (ε / 2) (half_pos hε)
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    rw [dist_eq_norm, pow_succ']
    change ‖TExt ax m (iota ax m ((Tn ax m ^ k) (P ax m ξ))) -
      limitOp ax ((limitOp ax ^ k) ξ)‖ < ε
    set y := iota ax m ((Tn ax m ^ k) (P ax m ξ))
    set z := (limitOp ax ^ k) ξ
    have h1 : ‖TExt ax m (y - z)‖ ≤ ‖y - z‖ := by
      simpa using (TExt ax m).le_of_opNorm_le (norm_TExt_le_one ax m) (y - z)
    have htri : ‖TExt ax m y - limitOp ax z‖ ≤
        ‖TExt ax m (y - z)‖ + ‖TExt ax m z - limitOp ax z‖ := by
      have heq : TExt ax m y - limitOp ax z = TExt ax m (y - z) + (TExt ax m z - limitOp ax z) := by
        rw [map_sub]
        abel
      rw [heq]
      exact norm_add_le _ _
    have ha : ‖y - z‖ < ε / 2 := by
      have hm1 := hM₁ m (le_trans (le_max_left _ _) hm)
      rwa [dist_eq_norm] at hm1
    have hb : ‖TExt ax m z - limitOp ax z‖ < ε / 2 := by
      have hm2 := hM₂ m (le_trans (le_max_right _ _) hm)
      rwa [dist_eq_norm] at hm2
    linarith

lemma tendsto_aeval_Tn (ax : BlockStepAxioms) (q : Polynomial ℂ) (ξ : L2) :
    Tendsto (fun m => iota ax m (Polynomial.aeval (Tn ax m) q (P ax m ξ))) atTop
      (𝓝 (Polynomial.aeval (limitOp ax) q ξ)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_apply]
    exact hp.add hq
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_apply, map_smul]
    exact (tendsto_pow_Tn ax n ξ).const_smul c

/-- Lifted operator `T_N` acting on `K_m` via `tensorOp` for `N ≤ m`. -/
noncomputable def liftOp (ax : BlockStepAxioms) (N : ℕ) :
    ∀ {m : ℕ}, N ≤ m → (K ax m →L[ℂ] K ax m)
  | 0, h => by
    have : N = 0 := Nat.eq_zero_of_le_zero h
    subst this
    exact Tn ax 0
  | m + 1, h =>
    if hNm : N = m + 1 then by
      subst hNm
      exact Tn ax (m + 1)
    else
      (towerStep ax m).tensorOp (liftOp ax N (Nat.le_of_lt_succ (lt_of_le_of_ne h hNm)))

lemma liftOp_refl (ax : BlockStepAxioms) (N : ℕ) :
    liftOp ax N (le_refl N) = Tn ax N := by
  cases N <;> simp [liftOp]

lemma liftOp_succ_right (ax : BlockStepAxioms) {N m : ℕ} (hNm : N ≤ m) :
    liftOp ax N (Nat.le_succ_of_le hNm) = (towerStep ax m).tensorOp (liftOp ax N hNm) := by
  have hne : N ≠ m + 1 := by omega
  dsimp [liftOp]
  erw [dite_eq_right hne]

lemma norm_liftOp_le_one (ax : BlockStepAxioms) {N m : ℕ} (hNm : N ≤ m) :
    ‖liftOp ax N hNm‖ ≤ 1 := by
  induction hNm with
  | refl => rw [liftOp_refl]; exact norm_Tn_le_one ax N
  | @step m' h ih =>
    rw [liftOp_succ_right ax h]
    exact le_trans ((towerStep ax m').tensorOp_norm _) ih

lemma aeval_tensorOp (ax : BlockStepAxioms) (n : ℕ) (q : Polynomial ℂ)
    (X : K ax n →L[ℂ] K ax n) :
    Polynomial.aeval ((towerStep ax n).tensorOp X : K ax (n + 1) →L[ℂ] K ax (n + 1)) q =
      (towerStep ax n).tensorOp (Polynomial.aeval X q) := by
  let top : (K ax n →L[ℂ] K ax n) → (K ax (n + 1) →L[ℂ] K ax (n + 1)) :=
    (towerStep ax n).tensorOp
  let φ : (K ax n →L[ℂ] K ax n) →ₐ[ℂ] (K ax (n + 1) →L[ℂ] K ax (n + 1)) :=
    { toFun := top
      map_one' := (towerStep ax n).tensorOp_one
      map_mul' := (towerStep ax n).tensorOp_mul
      map_zero' := by
        dsimp only [top]
        change (towerStep ax n).tensorOp 0 = (0 : K ax (n + 1) →L[ℂ] K ax (n + 1))
        rw [← zero_smul ℂ (0 : K ax n →L[ℂ] K ax n)]
        erw [(towerStep ax n).tensorOp_smul]
        simp
        rfl
      map_add' := (towerStep ax n).tensorOp_add
      commutes' := fun c => by
        dsimp only [top]
        have h1 := (towerStep ax n).tensorOp_smul c 1
        rw [(towerStep ax n).tensorOp_one] at h1
        exact h1 }
  change Polynomial.aeval (φ X) q = φ (Polynomial.aeval X q)
  exact Polynomial.aeval_algHom_apply φ X q

lemma norm_aeval_liftOp_le (ax : BlockStepAxioms) {N m : ℕ} (hNm : N ≤ m)
    {A : K ax N →L[ℂ] K ax N} (hA : A ∈ ax.I1 (B ax N)) :
    ‖Polynomial.aeval (liftOp ax N hNm) (ax.poly_of (B ax N) A)‖ ≤ 1 := by
  induction hNm with
  | refl =>
    rw [liftOp_refl]
    change ‖Polynomial.aeval (B ax N).t (ax.poly_of (B ax N) A)‖ ≤ 1
    rw [ax.aeval_poly_of (B ax N) A hA]
    exact ax.norm_le_one_of_mem_I1 (B ax N) A hA
  | @step m' h ih =>
    rw [liftOp_succ_right ax h]
    erw [aeval_tensorOp]
    exact le_trans ((towerStep ax m').tensorOp_norm _) ih

lemma aeval_liftOp_eChain (ax : BlockStepAxioms) {N m : ℕ} (hNm : N ≤ m)
    {A : K ax N →L[ℂ] K ax N} (hA : A ∈ ax.I1 (B ax N)) (v : K ax N) :
    Polynomial.aeval (liftOp ax N hNm) (ax.poly_of (B ax N) A) (eChain ax hNm v) =
      eChain ax hNm (A v) := by
  induction hNm with
  | refl =>
    rw [liftOp_refl, eChain_refl]
    change Polynomial.aeval (B ax N).t (ax.poly_of (B ax N) A) v = A v
    rw [ax.aeval_poly_of (B ax N) A hA]
  | @step m' h ih =>
    rw [liftOp_succ_right ax h, eChain_succ_right ax h]
    erw [aeval_tensorOp]
    dsimp [LinearIsometry.comp, eStep]
    erw [(towerStep ax m').tensorOp_e]
    rw [ih]
    rfl

lemma norm_Tn_sub_liftOp (ax : BlockStepAxioms) {N m : ℕ} (hNm : N ≤ m) :
    ‖Tn ax m - liftOp ax N hNm‖ ≤ 2 * (towerNode ax (N + 1)).τ := by
  have hsum : ‖Tn ax m - liftOp ax N hNm‖ ≤
      ∑ j ∈ Finset.Ico N m, (towerNode ax (j + 1)).τ := by
    induction hNm with
    | refl => simp [liftOp_refl]
    | @step m' h ih =>
      rw [liftOp_succ_right ax h, Finset.sum_Ico_succ_top h]
      let top : (K ax m' →L[ℂ] K ax m') → (K ax (m' + 1) →L[ℂ] K ax (m' + 1)) :=
        (towerStep ax m').tensorOp
      have hneg : top (-liftOp ax N h) = -top (liftOp ax N h) := by
        dsimp only [top]
        have h0 := (towerStep ax m').tensorOp_smul (-1) (liftOp ax N h)
        rw [neg_one_smul, neg_one_smul] at h0
        exact h0
      have hsub : top (Tn ax m' - liftOp ax N h) =
          top (Tn ax m') - top (liftOp ax N h) := by
        have h1 : top (Tn ax m' + -liftOp ax N h) = top (Tn ax m') + top (-liftOp ax N h) :=
          (towerStep ax m').tensorOp_add _ _
        rw [sub_eq_add_neg, h1, hneg, ← sub_eq_add_neg]
      calc ‖Tn ax (m' + 1) - top (liftOp ax N h)‖
          = ‖(Tn ax (m' + 1) - top (Tn ax m')) + top (Tn ax m' - liftOp ax N h)‖ := by
            rw [hsub]
            congr 1
            abel
        _ ≤ ‖Tn ax (m' + 1) - top (Tn ax m')‖ + ‖top (Tn ax m' - liftOp ax N h)‖ :=
            norm_add_le _ _
        _ ≤ (towerNode ax (m' + 1)).τ + ‖Tn ax m' - liftOp ax N h‖ :=
            add_le_add (towerStep ax m').step_norm ((towerStep ax m').tensorOp_norm _)
        _ ≤ (towerNode ax (m' + 1)).τ + ∑ j ∈ Finset.Ico N m', (towerNode ax (j + 1)).τ :=
            add_le_add le_rfl ih
        _ = (∑ j ∈ Finset.Ico N m', (towerNode ax (j + 1)).τ) +
              (towerNode ax (m' + 1)).τ := by
            rw [add_comm]
  have hgeo : ∑ j ∈ Finset.Ico N m, (towerNode ax (j + 1)).τ ≤
      2 * (towerNode ax (N + 1)).τ := by
    have hτ_dec : ∀ k : ℕ, (towerNode ax (N + 1 + k)).τ ≤
        (1 / 2 : ℝ) ^ k * (towerNode ax (N + 1)).τ := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have hhalf : (towerNode ax (N + 1 + (k + 1))).τ ≤
            (towerNode ax (N + 1 + k)).τ / 2 := nextTau_le_half _ _ _
        calc (towerNode ax (N + 1 + (k + 1))).τ
            ≤ (towerNode ax (N + 1 + k)).τ / 2 := hhalf
          _ ≤ ((1 / 2 : ℝ) ^ k * (towerNode ax (N + 1)).τ) / 2 := by gcongr
          _ = (1 / 2 : ℝ) ^ (k + 1) * (towerNode ax (N + 1)).τ := by
            rw [pow_succ']
            ring
    calc ∑ j ∈ Finset.Ico N m, (towerNode ax (j + 1)).τ
        = ∑ k ∈ Finset.range (m - N), (towerNode ax (N + 1 + k)).τ := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => by ring_nf
      _ ≤ ∑ k ∈ Finset.range (m - N), (1 / 2 : ℝ) ^ k * (towerNode ax (N + 1)).τ := by
          refine Finset.sum_le_sum fun k _ => hτ_dec k
      _ = (∑ k ∈ Finset.range (m - N), (1 / 2 : ℝ) ^ k) * (towerNode ax (N + 1)).τ := by
          rw [Finset.sum_mul]
      _ ≤ 2 * (towerNode ax (N + 1)).τ := by
          gcongr
          · exact (towerNode ax (N + 1)).hτ_pos.le
          · exact sum_geometric_two_le _
  exact hsum.trans hgeo

lemma norm_aeval_limitOp_le_two (ax : BlockStepAxioms) (N : ℕ)
    {A : K ax N →L[ℂ] K ax N} (hA : A ∈ ax.I1 (B ax N)) :
    ‖Polynomial.aeval (limitOp ax) (ax.poly_of (B ax N) A)‖ ≤ 2 := by
  set q := ax.poly_of (B ax N) A
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ξ => ?_
  have hlim := (tendsto_aeval_Tn ax q ξ).norm
  refine le_of_tendsto hlim ?_
  rw [eventually_atTop]
  refine ⟨N, fun m hm => ?_⟩
  rw [(iota ax m).norm_map]
  have hdiff : ‖Polynomial.aeval (Tn ax m) q - Polynomial.aeval (liftOp ax N hm) q‖ ≤
      4 * ax.L_const (B ax N) * (towerNode ax (N + 1)).τ := by
    calc ‖Polynomial.aeval (Tn ax m) q - Polynomial.aeval (liftOp ax N hm) q‖
        ≤ 2 * ax.L_const (B ax N) * ‖Tn ax m - liftOp ax N hm‖ :=
          ax.poly_of_lip (B ax N) A hA (K ax m) (Tn ax m) (liftOp ax N hm)
            (norm_Tn_le_one ax m) (norm_liftOp_le_one ax hm)
      _ ≤ 2 * ax.L_const (B ax N) * (2 * (towerNode ax (N + 1)).τ) := by
          gcongr
          · linarith [ax.L_const_ge_one (B ax N)]
          · exact norm_Tn_sub_liftOp ax hm
      _ = 4 * ax.L_const (B ax N) * (towerNode ax (N + 1)).τ := by ring
  have h4 : 4 * ax.L_const (B ax N) * (towerNode ax (N + 1)).τ ≤ 1 := by
    have hg := gamma_le_eighth ax N
    unfold gamma at hg
    have hL : 0 ≤ ax.L_const (B ax N) := le_trans zero_le_one (ax.L_const_ge_one _)
    have hτ : 0 ≤ (towerNode ax (N + 1)).τ := (towerNode ax (N + 1)).hτ_pos.le
    linarith
  have hop : ‖Polynomial.aeval (Tn ax m) q‖ ≤ 2 := by
    calc ‖Polynomial.aeval (Tn ax m) q‖
        = ‖(Polynomial.aeval (Tn ax m) q - Polynomial.aeval (liftOp ax N hm) q) +
            Polynomial.aeval (liftOp ax N hm) q‖ := by
          congr 1
          abel
      _ ≤ ‖Polynomial.aeval (Tn ax m) q - Polynomial.aeval (liftOp ax N hm) q‖ +
            ‖Polynomial.aeval (liftOp ax N hm) q‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (hdiff.trans h4) (norm_aeval_liftOp_le ax hm hA)
      _ = 2 := by norm_num
  calc ‖Polynomial.aeval (Tn ax m) q (P ax m ξ)‖
      ≤ ‖Polynomial.aeval (Tn ax m) q‖ * ‖P ax m ξ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * (1 * ‖ξ‖) := by
      gcongr
      exact (P ax m).le_of_opNorm_le (norm_P_le_one ax m) ξ
    _ = 2 * ‖ξ‖ := by ring

lemma norm_aeval_limitOp_iota_sub (ax : BlockStepAxioms) (N : ℕ)
    {A : K ax N →L[ℂ] K ax N} (hA : A ∈ ax.I1 (B ax N)) (v : K ax N) :
    ‖Polynomial.aeval (limitOp ax) (ax.poly_of (B ax N) A) (iota ax N v) -
        iota ax N (A v)‖ ≤
      4 * ax.L_const (B ax N) * (towerNode ax (N + 1)).τ * ‖v‖ := by
  set q := ax.poly_of (B ax N) A
  have hlim := ((tendsto_aeval_Tn ax q (iota ax N v)).sub_const (iota ax N (A v))).norm
  refine le_of_tendsto hlim ?_
  rw [eventually_atTop]
  refine ⟨N, fun m hm => ?_⟩
  rw [P_iota_of_le ax hm v, ← iota_comp_eChain ax hm (A v), ← map_sub, (iota ax m).norm_map,
    ← aeval_liftOp_eChain ax hm hA v]
  change ‖(Polynomial.aeval (Tn ax m) q - Polynomial.aeval (liftOp ax N hm) q)
    (eChain ax hm v)‖ ≤ _
  calc ‖(Polynomial.aeval (Tn ax m) q - Polynomial.aeval (liftOp ax N hm) q)
        (eChain ax hm v)‖
      ≤ ‖Polynomial.aeval (Tn ax m) q - Polynomial.aeval (liftOp ax N hm) q‖ *
          ‖eChain ax hm v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 * ax.L_const (B ax N) * ‖Tn ax m - liftOp ax N hm‖) * ‖v‖ := by
        rw [(eChain ax hm).norm_map]
        gcongr
        exact ax.poly_of_lip (B ax N) A hA (K ax m) (Tn ax m) (liftOp ax N hm)
          (norm_Tn_le_one ax m) (norm_liftOp_le_one ax hm)
    _ ≤ (2 * ax.L_const (B ax N) * (2 * (towerNode ax (N + 1)).τ)) * ‖v‖ := by
        gcongr
        · linarith [ax.L_const_ge_one (B ax N)]
        · exact norm_Tn_sub_liftOp ax hm
    _ = 4 * ax.L_const (B ax N) * (towerNode ax (N + 1)).τ * ‖v‖ := by ring

/-! ### Section 5: Fibers, Splitting, Limit -/

/-- Word map `V^s : K_{n+k} →L[ℂ] K_n` for `s : Fin k → Bool`. -/
noncomputable def VWord (ax : BlockStepAxioms) (n : ℕ) :
    ∀ {k : ℕ}, (Fin k → Bool) → (K ax (n + k) →L[ℂ] K ax n)
  | 0, _ => ContinuousLinearMap.id ℂ (K ax n)
  | k + 1, s =>
    (VWord ax n (fun i => s i.castSucc)).comp
      (if s (Fin.last k) then (towerStep ax (n + k)).Vplus else (towerStep ax (n + k)).Vminus)

lemma VWord_eChain (ax : BlockStepAxioms) (n : ℕ) {k : ℕ} (s : Fin k → Bool) (u : K ax n) :
    VWord ax n s (eChain ax (Nat.le_add_right n k) u) = u := by
  induction k with
  | zero =>
    simp [VWord, eChain_refl]
  | succ k ih =>
    rw [VWord, ContinuousLinearMap.comp_apply]
    have hle : n ≤ n + k := Nat.le_add_right n k
    have hchain : eChain ax (Nat.le_add_right n (k + 1)) u =
        eStep ax (n + k) (eChain ax hle u) := by
      rw [eChain_succ_right ax hle]
      rfl
    rw [hchain]
    cases hs : s (Fin.last k)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [eStep]
      erw [(towerStep ax (n + k)).Vminus_e]
      exact ih _
    · simp only [↓reduceIte]
      dsimp only [eStep]
      erw [(towerStep ax (n + k)).Vplus_e]
      exact ih _

lemma sum_norm_sq_VWord_le (ax : BlockStepAxioms) (n : ℕ) (k : ℕ) (u : K ax (n + k)) :
    ∑ s : Fin k → Bool, ‖VWord ax n s u‖ ^ 2 ≤ (2 : ℝ) ^ k * ‖u‖ ^ 2 := by
  induction k with
  | zero =>
    simp [VWord]
  | succ k ih =>
    let eEquiv : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun s => (fun i => s i.castSucc, s (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun s => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
        right_inv := fun ⟨s', b⟩ => by
          apply Prod.ext
          · ext i; simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    rw [Fintype.sum_equiv eEquiv _ (fun p =>
      ‖VWord ax n p.1
        (if p.2 then (towerStep ax (n + k)).Vplus u else (towerStep ax (n + k)).Vminus u)‖ ^ 2)]
    · rw [Fintype.sum_prod_type_right]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have h1 := ih ((towerStep ax (n + k)).Vplus u)
      have h2 := ih ((towerStep ax (n + k)).Vminus u)
      have hV := (towerStep ax (n + k)).V_norm_sq u
      calc (∑ x : Fin k → Bool, ‖VWord ax n x ((towerStep ax (n + k)).Vplus u)‖ ^ 2) +
            (∑ x : Fin k → Bool, ‖VWord ax n x ((towerStep ax (n + k)).Vminus u)‖ ^ 2)
          ≤ (2 : ℝ) ^ k * ‖(towerStep ax (n + k)).Vplus u‖ ^ 2 +
            (2 : ℝ) ^ k * ‖(towerStep ax (n + k)).Vminus u‖ ^ 2 := add_le_add h1 h2
        _ = (2 : ℝ) ^ k * (‖(towerStep ax (n + k)).Vminus u‖ ^ 2 +
            ‖(towerStep ax (n + k)).Vplus u‖ ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ k * (2 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hV (by positivity)
        _ = (2 : ℝ) ^ (k + 1) * ‖u‖ ^ 2 := by rw [pow_succ]; ring
    · intro s
      simp only [eEquiv, Equiv.coe_fn_mk, VWord, ContinuousLinearMap.comp_apply]
      by_cases h : s (Fin.last k) = true
      · simp only [h, ↓reduceIte]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rfl

lemma norm_Vminus_le (ax : BlockStepAxioms) (n : ℕ) (v : K ax (n + 1)) :
    ‖(towerStep ax n).Vminus v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  have hsq : ‖(towerStep ax n).Vminus v‖ ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hV : ‖(towerStep ax n).Vminus v‖ ^ 2 + ‖(towerStep ax n).Vplus v‖ ^ 2 ≤
        2 * ‖v‖ ^ 2 := (towerStep ax n).V_norm_sq v
    have hp : 0 ≤ ‖(towerStep ax n).Vplus v‖ ^ 2 := sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma norm_Vplus_le (ax : BlockStepAxioms) (n : ℕ) (v : K ax (n + 1)) :
    ‖(towerStep ax n).Vplus v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  have hsq : ‖(towerStep ax n).Vplus v‖ ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hV : ‖(towerStep ax n).Vminus v‖ ^ 2 + ‖(towerStep ax n).Vplus v‖ ^ 2 ≤
        2 * ‖v‖ ^ 2 := (towerStep ax n).V_norm_sq v
    have hm : 0 ≤ ‖(towerStep ax n).Vminus v‖ ^ 2 := sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma norm_diagEnds_le (ax : BlockStepAxioms) (n : ℕ) (X Y : K ax n →L[ℂ] K ax n) :
    ‖(towerStep ax n).diagEnds X Y‖ ≤ max ‖X‖ ‖Y‖ := by
  have hM : 0 ≤ max ‖X‖ ‖Y‖ := le_max_of_le_left (norm_nonneg X)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u => ?_
  set D := (towerStep ax n).diagEnds X Y
  by_cases hDu : D u = 0
  · simp [hDu]
    exact mul_nonneg hM (norm_nonneg u)
  have hinner : ‖D u‖ ^ 2 ≤ max ‖X‖ ‖Y‖ * ‖u‖ * ‖D u‖ := by
    have h1 : (‖D u‖ ^ 2 : ℝ) = (inner ℂ (D u) (D u)).re := by
      simp only [@norm_sq_eq_re_inner ℂ, RCLike.re_to_complex]
    have h2 : inner ℂ (D u) (D u) =
        (1 / 2 : ℂ) * (inner ℂ (X ((towerStep ax n).Vminus u)) ((towerStep ax n).Vminus (D u)) +
          inner ℂ (Y ((towerStep ax n).Vplus u)) ((towerStep ax n).Vplus (D u))) := by
      nth_rw 1 [show D = (towerStep ax n).diagEnds X Y from rfl, (towerStep ax n).diagEnds_eq X Y]
      simp only [FunLike.coe_smul, Pi.smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, inner_smul_left, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left]
      have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        simpa using Complex.conj_ofReal (1 / 2 : ℝ)
      rw [hhalf]
    have hre : (inner ℂ (D u) (D u)).re ≤
        (1 / 2 : ℝ) * (‖X ((towerStep ax n).Vminus u)‖ * ‖(towerStep ax n).Vminus (D u)‖ +
          ‖Y ((towerStep ax n).Vplus u)‖ * ‖(towerStep ax n).Vplus (D u)‖) := by
      rw [h2]
      have hc : ((1 / 2 : ℂ) * (inner ℂ (X ((towerStep ax n).Vminus u))
          ((towerStep ax n).Vminus (D u)) +
          inner ℂ (Y ((towerStep ax n).Vplus u)) ((towerStep ax n).Vplus (D u)))).re =
          (1 / 2 : ℝ) * ((inner ℂ (X ((towerStep ax n).Vminus u))
            ((towerStep ax n).Vminus (D u))).re +
            (inner ℂ (Y ((towerStep ax n).Vplus u)) ((towerStep ax n).Vplus (D u))).re) := by
        simp [Complex.mul_re]
      rw [hc]
      gcongr
      · exact (le_abs_self _).trans
          ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
      · exact (le_abs_self _).trans
          ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    have hcs :
        ‖(towerStep ax n).Vminus u‖ * ‖(towerStep ax n).Vminus (D u)‖ +
          ‖(towerStep ax n).Vplus u‖ * ‖(towerStep ax n).Vplus (D u)‖ ≤
        2 * ‖u‖ * ‖D u‖ := by
      set a₁ := ‖(towerStep ax n).Vminus u‖
      set a₂ := ‖(towerStep ax n).Vplus u‖
      set b₁ := ‖(towerStep ax n).Vminus (D u)‖
      set b₂ := ‖(towerStep ax n).Vplus (D u)‖
      have hsq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (2 * ‖u‖ * ‖D u‖) ^ 2 := by
        have hcauchy :
            (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
          nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
        have ha : a₁ ^ 2 + a₂ ^ 2 ≤ 2 * ‖u‖ ^ 2 := (towerStep ax n).V_norm_sq u
        have hb : b₁ ^ 2 + b₂ ^ 2 ≤ 2 * ‖D u‖ ^ 2 := (towerStep ax n).V_norm_sq (D u)
        calc (a₁ * b₁ + a₂ * b₂) ^ 2
            ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := hcauchy
          _ ≤ (2 * ‖u‖ ^ 2) * (2 * ‖D u‖ ^ 2) := by gcongr
          _ = (2 * ‖u‖ * ‖D u‖) ^ 2 := by ring
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    calc ‖D u‖ ^ 2
        = (inner ℂ (D u) (D u)).re := h1
      _ ≤ (1 / 2 : ℝ) * (‖X ((towerStep ax n).Vminus u)‖ *
            ‖(towerStep ax n).Vminus (D u)‖ +
            ‖Y ((towerStep ax n).Vplus u)‖ * ‖(towerStep ax n).Vplus (D u)‖) := hre
      _ ≤ (1 / 2 : ℝ) * (max ‖X‖ ‖Y‖ * (‖(towerStep ax n).Vminus u‖ *
            ‖(towerStep ax n).Vminus (D u)‖ +
            ‖(towerStep ax n).Vplus u‖ * ‖(towerStep ax n).Vplus (D u)‖)) := by
          have hX : ‖X ((towerStep ax n).Vminus u)‖ ≤ max ‖X‖ ‖Y‖ *
              ‖(towerStep ax n).Vminus u‖ := by
            calc ‖X ((towerStep ax n).Vminus u)‖
                ≤ ‖X‖ * ‖(towerStep ax n).Vminus u‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ max ‖X‖ ‖Y‖ * ‖(towerStep ax n).Vminus u‖ := by
                gcongr
                exact le_max_left _ _
          have hY : ‖Y ((towerStep ax n).Vplus u)‖ ≤ max ‖X‖ ‖Y‖ *
              ‖(towerStep ax n).Vplus u‖ := by
            calc ‖Y ((towerStep ax n).Vplus u)‖
                ≤ ‖Y‖ * ‖(towerStep ax n).Vplus u‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ max ‖X‖ ‖Y‖ * ‖(towerStep ax n).Vplus u‖ := by
                gcongr
                exact le_max_right _ _
          have hb1 : 0 ≤ ‖(towerStep ax n).Vminus (D u)‖ := norm_nonneg _
          have hb2 : 0 ≤ ‖(towerStep ax n).Vplus (D u)‖ := norm_nonneg _
          nlinarith
      _ ≤ (1 / 2 : ℝ) * (max ‖X‖ ‖Y‖ * (2 * ‖u‖ * ‖D u‖)) := by
          gcongr
      _ = max ‖X‖ ‖Y‖ * ‖u‖ * ‖D u‖ := by ring
  have hpos : 0 < ‖D u‖ := norm_pos_iff.mpr hDu
  nlinarith

/-- Splitting lemma (Section 5): approximating `E_s (V^s)^* A_s V^s` by an element of `I1`. -/
lemma splitting_lemma (ax : BlockStepAxioms) (n k : ℕ)
    (As : (Fin k → Bool) → (K ax n →L[ℂ] K ax n)) (hAs : ∀ s, As s ∈ ax.I1 (B ax n)) :
    ∃ A ∈ ax.I1 (B ax (n + k)),
      ‖A - ((2 : ℂ) ^ k)⁻¹ • ∑ s : Fin k → Bool,
        (VWord ax n s).adjoint.comp ((As s).comp (VWord ax n s))‖ ≤
        ∑ j ∈ Finset.range k, gamma ax (n + j) := by
  induction k with
  | zero =>
    let s0 : Fin 0 → Bool := fun i => i.elim0
    refine ⟨As s0, hAs s0, ?_⟩
    have hsum : ∑ s : Fin 0 → Bool,
        (VWord ax n s).adjoint.comp ((As s).comp (VWord ax n s)) = As s0 := by
      rw [Fintype.sum_unique]
      have h1 : ∀ s : Fin 0 → Bool,
          (VWord ax n s).adjoint.comp ((As s).comp (VWord ax n s)) = As s0 := by
        intro s
        rw [Subsingleton.elim s s0]
        change (ContinuousLinearMap.id ℂ (K ax n)).adjoint.comp
          ((As s0).comp (ContinuousLinearMap.id ℂ (K ax n))) = As s0
        simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
          ContinuousLinearMap.comp_id]
      exact h1 _
    rw [hsum]
    simp
  | succ k ih =>
    let As_minus : (Fin k → Bool) → (K ax n →L[ℂ] K ax n) := fun s => As (Fin.snoc s false)
    let As_plus : (Fin k → Bool) → (K ax n →L[ℂ] K ax n) := fun s => As (Fin.snoc s true)
    obtain ⟨Aminus, hAminus, hdist_minus⟩ := ih As_minus (fun s => hAs _)
    obtain ⟨Aplus, hAplus, hdist_plus⟩ := ih As_plus (fun s => hAs _)
    obtain ⟨G, hG, hsplit⟩ := (towerStep ax (n + k)).split Aminus hAminus Aplus hAplus
    let G' : K ax (n + (k + 1)) →L[ℂ] K ax (n + (k + 1)) := G
    have hG' : G' ∈ ax.I1 (B ax (n + (k + 1))) := hG
    refine ⟨G', hG', ?_⟩
    set C_minus := ((2 : ℂ) ^ k)⁻¹ • ∑ s : Fin k → Bool,
      (VWord ax n s).adjoint.comp ((As_minus s).comp (VWord ax n s))
    set C_plus := ((2 : ℂ) ^ k)⁻¹ • ∑ s : Fin k → Bool,
      (VWord ax n s).adjoint.comp ((As_plus s).comp (VWord ax n s))
    set C_all := ((2 : ℂ) ^ (k + 1))⁻¹ • ∑ s : Fin (k + 1) → Bool,
      (VWord ax n s).adjoint.comp ((As s).comp (VWord ax n s))
    let Vm : K ax (n + (k + 1)) →L[ℂ] K ax (n + k) := (towerStep ax (n + k)).Vminus
    let Vp : K ax (n + (k + 1)) →L[ℂ] K ax (n + k) := (towerStep ax (n + k)).Vplus
    let DE : (K ax (n + k) →L[ℂ] K ax (n + k)) → (K ax (n + k) →L[ℂ] K ax (n + k)) →
        (K ax (n + (k + 1)) →L[ℂ] K ax (n + (k + 1))) := (towerStep ax (n + k)).diagEnds
    have hDE_eq : ∀ X Y, DE X Y =
        (1 / 2 : ℂ) • (Vm.adjoint.comp (X.comp Vm) + Vp.adjoint.comp (Y.comp Vp)) :=
      fun X Y => (towerStep ax (n + k)).diagEnds_eq X Y
    have hC_eq : C_all = DE C_minus C_plus := by
      rw [hDE_eq C_minus C_plus]
      let eEquiv : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
        { toFun := fun s => (fun i => s i.castSucc, s (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun s => by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          right_inv := fun ⟨s', b⟩ => by
            apply Prod.ext
            · ext i; simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last] }
      have hsplit_sum : ∑ s : Fin (k + 1) → Bool,
          (VWord ax n s).adjoint.comp ((As s).comp (VWord ax n s)) =
          (∑ s : Fin k → Bool,
            ((VWord ax n s).comp Vm).adjoint.comp ((As_minus s).comp ((VWord ax n s).comp Vm))) +
          (∑ s : Fin k → Bool,
            ((VWord ax n s).comp Vp).adjoint.comp ((As_plus s).comp ((VWord ax n s).comp Vp))) := by
        rw [Fintype.sum_equiv eEquiv _ (fun p =>
          (VWord ax n (Fin.snoc p.1 p.2)).adjoint.comp
            ((As (Fin.snoc p.1 p.2)).comp (VWord ax n (Fin.snoc p.1 p.2))))]
        · rw [Fintype.sum_prod_type_right]
          simp only [Fintype.sum_bool]
          conv_lhs => rw [add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun s _ => ?_
            have hV : VWord ax n (Fin.snoc s false) = (VWord ax n s).comp Vm := by
              rw [VWord]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
              rfl
            rw [hV]
          · refine Finset.sum_congr rfl fun s _ => ?_
            have hV : VWord ax n (Fin.snoc s true) = (VWord ax n s).comp Vp := by
              rw [VWord]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
              rfl
            rw [hV]
        · intro s
          have hinv : Fin.snoc (fun i : Fin k => s i.castSucc) (s (Fin.last k)) = s :=
            eEquiv.left_inv s
          simp [eEquiv, hinv]
      have hcomp_adj : ∀ (f : K ax (n + (k + 1)) →L[ℂ] K ax (n + k))
          (g : K ax (n + k) →L[ℂ] K ax n) (A : K ax n →L[ℂ] K ax n),
          (g.comp f).adjoint.comp (A.comp (g.comp f)) =
            f.adjoint.comp ((g.adjoint.comp (A.comp g)).comp f) := by
        intro f g A
        rw [ContinuousLinearMap.adjoint_comp]
        ext u
        rfl
      simp only [hcomp_adj] at hsplit_sum
      have hfactor_l : ∀ (f : K ax (n + (k + 1)) →L[ℂ] K ax (n + k))
          (F : (Fin k → Bool) → (K ax (n + k) →L[ℂ] K ax (n + k))),
          ∑ s : Fin k → Bool, f.adjoint.comp ((F s).comp f) =
            f.adjoint.comp ((∑ s : Fin k → Bool, F s).comp f) := by
        intro f F
        ext u
        simp [ContinuousLinearMap.comp_apply, map_sum]
      rw [hfactor_l, hfactor_l] at hsplit_sum
      change C_all = _
      rw [show C_all = ((2 : ℂ) ^ (k + 1))⁻¹ • ∑ s : Fin (k + 1) → Bool,
        (VWord ax n s).adjoint.comp ((As s).comp (VWord ax n s)) from rfl, hsplit_sum]
      ext u
      simp only [C_minus, C_plus, FunLike.coe_smul, Pi.smul_apply,
        add_apply, ContinuousLinearMap.comp_apply, map_smul,
        smul_add, smul_smul]
      congr 1
      · congr 1
        rw [pow_succ, mul_inv, one_div, mul_comm]
      · congr 1
        rw [pow_succ, mul_inv, one_div, mul_comm]
    have hdiag_diff : DE Aminus Aplus - DE C_minus C_plus =
        DE (Aminus - C_minus) (Aplus - C_plus) := by
      rw [hDE_eq, hDE_eq, hDE_eq]
      ext u
      simp [ContinuousLinearMap.comp_apply]
      module
    have hdiag_norm : ‖DE Aminus Aplus - C_all‖ ≤
        ∑ j ∈ Finset.range k, gamma ax (n + j) := by
      rw [hC_eq, hdiag_diff]
      exact (norm_diagEnds_le ax (n + k) (Aminus - C_minus) (Aplus - C_plus)).trans
        (max_le hdist_minus hdist_plus)
    refine le_trans ?_ (le_of_eq (by rw [Finset.sum_range_succ, add_comm]))
    calc ‖G' - C_all‖
        = ‖(G' - DE Aminus Aplus) + (DE Aminus Aplus - C_all)‖ := by
          congr 1
          abel
      _ ≤ ‖G' - DE Aminus Aplus‖ + ‖DE Aminus Aplus - C_all‖ := norm_add_le _ _
      _ ≤ gamma ax (n + k) + ∑ j ∈ Finset.range k, gamma ax (n + j) :=
          add_le_add hsplit hdiag_norm

/-- Fibers lemma (Section 5): given `a, b ∈ K_{m0}` with norm `≥ 7/8` and `v, w ∈ K_{m0+1+k}`
within `1/8` of `a, b`, construct `As` in `I1(B_{m0+1})` with `Re⟨C v, w⟩ ≥ μ/2`. -/
lemma fibers_lemma (ax : BlockStepAxioms) (m0 k : ℕ)
    (a b : K ax m0) (ha_ge : 7 / 8 ≤ ‖a‖) (hb_ge : 7 / 8 ≤ ‖b‖)
    (ha_le : ‖a‖ ≤ 1) (hb_le : ‖b‖ ≤ 1)
    (v w : K ax (m0 + 1 + k))
    (hva : ‖v - eChain ax (Nat.le_add_right (m0 + 1) k) (eStep ax m0 a)‖ ≤ 1 / 8)
    (hwb : ‖w - eChain ax (Nat.le_add_right (m0 + 1) k) (eStep ax m0 b)‖ ≤ 1 / 8) :
    ∃ As : (Fin k → Bool) → (K ax (m0 + 1) →L[ℂ] K ax (m0 + 1)),
      (∀ s, As s ∈ ax.I1 (B ax (m0 + 1))) ∧
      (towerNode ax (m0 + 1)).μ / 2 ≤
        (inner ℂ ((((2 : ℂ) ^ k)⁻¹ • ∑ s : Fin k → Bool,
          (VWord ax (m0 + 1) s).adjoint.comp ((As s).comp (VWord ax (m0 + 1) s))) v) w).re := by
  let a_n : K ax (m0 + 1) := eStep ax m0 a
  let b_n : K ax (m0 + 1) := eStep ax m0 b
  let a_N : K ax (m0 + 1 + k) := eChain ax (Nat.le_add_right (m0 + 1) k) a_n
  let b_N : K ax (m0 + 1 + k) := eChain ax (Nat.le_add_right (m0 + 1) k) b_n
  let Sv : Finset (Fin k → Bool) :=
    Finset.univ.filter fun s => (1 / 4 : ℝ) ≤ ‖VWord ax (m0 + 1) s v - a_n‖
  let Sw : Finset (Fin k → Bool) :=
    Finset.univ.filter fun s => (1 / 4 : ℝ) ≤ ‖VWord ax (m0 + 1) s w - b_n‖
  have hSv_card : 4 * Sv.card ≤ 2 ^ k := by
    have hsum : (Sv.card : ℝ) * (1 / 16) ≤ (2 : ℝ) ^ k * (1 / 64) := by
      calc (Sv.card : ℝ) * (1 / 16)
          = ∑ _s ∈ Sv, (1 / 4 : ℝ) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ s ∈ Sv, ‖VWord ax (m0 + 1) s v - a_n‖ ^ 2 := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hmem : (1 / 4 : ℝ) ≤ ‖VWord ax (m0 + 1) s v - a_n‖ :=
            (Finset.mem_filter.mp hs).2
          gcongr
        _ ≤ ∑ s : Fin k → Bool, ‖VWord ax (m0 + 1) s v - a_n‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun s => sq_nonneg _
        _ = ∑ s : Fin k → Bool, ‖VWord ax (m0 + 1) s (v - a_N)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_sub, VWord_eChain]
        _ ≤ (2 : ℝ) ^ k * ‖v - a_N‖ ^ 2 := sum_norm_sq_VWord_le ax (m0 + 1) k (v - a_N)
        _ ≤ (2 : ℝ) ^ k * (1 / 64) := by
          gcongr
          nlinarith [norm_nonneg (v - a_N), hva]
    have hle : (4 * Sv.card : ℝ) ≤ (2 ^ k : ℝ) := by linarith
    exact_mod_cast hle
  have hSw_card : 4 * Sw.card ≤ 2 ^ k := by
    have hsum : (Sw.card : ℝ) * (1 / 16) ≤ (2 : ℝ) ^ k * (1 / 64) := by
      calc (Sw.card : ℝ) * (1 / 16)
          = ∑ _s ∈ Sw, (1 / 4 : ℝ) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ s ∈ Sw, ‖VWord ax (m0 + 1) s w - b_n‖ ^ 2 := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hmem : (1 / 4 : ℝ) ≤ ‖VWord ax (m0 + 1) s w - b_n‖ :=
            (Finset.mem_filter.mp hs).2
          gcongr
        _ ≤ ∑ s : Fin k → Bool, ‖VWord ax (m0 + 1) s w - b_n‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun s => sq_nonneg _
        _ = ∑ s : Fin k → Bool, ‖VWord ax (m0 + 1) s (w - b_N)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_sub, VWord_eChain]
        _ ≤ (2 : ℝ) ^ k * ‖w - b_N‖ ^ 2 := sum_norm_sq_VWord_le ax (m0 + 1) k (w - b_N)
        _ ≤ (2 : ℝ) ^ k * (1 / 64) := by
          gcongr
          nlinarith [norm_nonneg (w - b_N), hwb]
    have hle : (4 * Sw.card : ℝ) ≤ (2 ^ k : ℝ) := by linarith
    exact_mod_cast hle
  let Gset : Finset (Fin k → Bool) := Finset.univ \ (Sv ∪ Sw)
  have hGset_card : 2 ^ k ≤ 2 * Gset.card := by
    have huniv : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
    have hsub : (Sv ∪ Sw).card ≤ Sv.card + Sw.card := Finset.card_union_le _ _
    have hsdiff : Gset.card = 2 ^ k - (Sv ∪ Sw).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv]
    omega
  have hgood : ∀ s ∈ Gset, ∃ A ∈ ax.I1 (B ax (m0 + 1)),
      (towerNode ax (m0 + 1)).μ ≤
        (inner ℂ (A (VWord ax (m0 + 1) s v)) (VWord ax (m0 + 1) s w)).re := by
    intro s hs
    have hnsv : s ∉ Sv := fun h => (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ h)
    have hnsw : s ∉ Sw := fun h => (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_right _ h)
    have hvs : ‖VWord ax (m0 + 1) s v - a_n‖ < 1 / 4 := by
      by_contra h
      push Not at h
      exact hnsv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hws : ‖VWord ax (m0 + 1) s w - b_n‖ < 1 / 4 := by
      by_contra h
      push Not at h
      exact hnsw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hv_le2 : ‖VWord ax (m0 + 1) s v‖ ≤ 2 := by
      calc ‖VWord ax (m0 + 1) s v‖
          = ‖(VWord ax (m0 + 1) s v - a_n) + a_n‖ := by congr 1; abel
        _ ≤ ‖VWord ax (m0 + 1) s v - a_n‖ + ‖a_n‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 1 := by
          gcongr
          rwa [show a_n = eStep ax m0 a from rfl, (eStep ax m0).norm_map]
        _ ≤ 2 := by norm_num
    have hw_le2 : ‖VWord ax (m0 + 1) s w‖ ≤ 2 := by
      calc ‖VWord ax (m0 + 1) s w‖
          = ‖(VWord ax (m0 + 1) s w - b_n) + b_n‖ := by congr 1; abel
        _ ≤ ‖VWord ax (m0 + 1) s w - b_n‖ + ‖b_n‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 1 := by
          gcongr
          rwa [show b_n = eStep ax m0 b from rfl, (eStep ax m0).norm_map]
        _ ≤ 2 := by norm_num
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hVminus : (1 / 2 : ℝ) ≤ ‖(towerStep ax m0).Vminus (VWord ax (m0 + 1) s v)‖ := by
      have hsub := (towerStep ax m0).Vminus.map_sub (VWord ax (m0 + 1) s v) a_n
      have h1 := norm_sub_le ((towerStep ax m0).Vminus (VWord ax (m0 + 1) s v))
        ((towerStep ax m0).Vminus (VWord ax (m0 + 1) s v - a_n))
      have h2 : (towerStep ax m0).Vminus (VWord ax (m0 + 1) s v) -
          (towerStep ax m0).Vminus (VWord ax (m0 + 1) s v - a_n) =
          (towerStep ax m0).Vminus a_n := by
        erw [hsub]
        exact sub_sub_cancel _ _
      have htri : ‖(towerStep ax m0).Vminus a_n‖ ≤
          ‖(towerStep ax m0).Vminus (VWord ax (m0 + 1) s v)‖ +
          ‖(towerStep ax m0).Vminus (VWord ax (m0 + 1) s v - a_n)‖ := by
        simpa only [h2] using h1
      have hVa : (towerStep ax m0).Vminus a_n = a := (towerStep ax m0).Vminus_e a
      have hVb : ‖(towerStep ax m0).Vminus (VWord ax (m0 + 1) s v - a_n)‖ ≤
          Real.sqrt 2 * ‖VWord ax (m0 + 1) s v - a_n‖ := norm_Vminus_le ax m0 _
      rw [hVa] at htri
      nlinarith [Real.sqrt_nonneg 2, norm_nonneg (VWord ax (m0 + 1) s v - a_n)]
    have hVplus : (1 / 2 : ℝ) ≤ ‖(towerStep ax m0).Vplus (VWord ax (m0 + 1) s w)‖ := by
      have hsub := (towerStep ax m0).Vplus.map_sub (VWord ax (m0 + 1) s w) b_n
      have h1 := norm_sub_le ((towerStep ax m0).Vplus (VWord ax (m0 + 1) s w))
        ((towerStep ax m0).Vplus (VWord ax (m0 + 1) s w - b_n))
      have h2 : (towerStep ax m0).Vplus (VWord ax (m0 + 1) s w) -
          (towerStep ax m0).Vplus (VWord ax (m0 + 1) s w - b_n) =
          (towerStep ax m0).Vplus b_n := by
        erw [hsub]
        exact sub_sub_cancel _ _
      have htri : ‖(towerStep ax m0).Vplus b_n‖ ≤
          ‖(towerStep ax m0).Vplus (VWord ax (m0 + 1) s w)‖ +
          ‖(towerStep ax m0).Vplus (VWord ax (m0 + 1) s w - b_n)‖ := by
        simpa only [h2] using h1
      have hVb : (towerStep ax m0).Vplus b_n = b := (towerStep ax m0).Vplus_e b
      have hVw : ‖(towerStep ax m0).Vplus (VWord ax (m0 + 1) s w - b_n)‖ ≤
          Real.sqrt 2 * ‖VWord ax (m0 + 1) s w - b_n‖ := norm_Vplus_le ax m0 _
      rw [hVb] at htri
      nlinarith [Real.sqrt_nonneg 2, norm_nonneg (VWord ax (m0 + 1) s w - b_n)]
    exact (towerStep ax m0).reach (VWord ax (m0 + 1) s v) (VWord ax (m0 + 1) s w)
      hv_le2 hw_le2 hVminus hVplus
  classical
  let As : (Fin k → Bool) → (K ax (m0 + 1) →L[ℂ] K ax (m0 + 1)) := fun s =>
    if h : s ∈ Gset then Classical.choose (hgood s h) else 0
  refine ⟨As, fun s => ?_, ?_⟩
  · by_cases h : s ∈ Gset
    · simp only [As, dite_eq_left h]
      exact (Classical.choose_spec (hgood s h)).1
    · simp only [As, dite_eq_right h]
      exact ax.zero_mem_I1 (B ax (m0 + 1))
  · have hAs_re : ∀ s ∈ Gset, (towerNode ax (m0 + 1)).μ ≤
        (inner ℂ (As s (VWord ax (m0 + 1) s v)) (VWord ax (m0 + 1) s w)).re := fun s hs => by
      simp only [As, dite_eq_left hs]
      exact (Classical.choose_spec (hgood s hs)).2
    set C : K ax (m0 + 1 + k) →L[ℂ] K ax (m0 + 1 + k) :=
      ((2 : ℂ) ^ k)⁻¹ • ∑ s : Fin k → Bool,
        (VWord ax (m0 + 1) s).adjoint.comp ((As s).comp (VWord ax (m0 + 1) s))
    have hpow_eq : (((2 : ℂ) ^ k)⁻¹ : ℂ) = (((2 : ℝ) ^ k)⁻¹ : ℝ) := by push_cast; rfl
    have hinner : inner ℂ (C v) w = (((2 : ℝ) ^ k)⁻¹ : ℝ) * ∑ s : Fin k → Bool,
        inner ℂ (As s (VWord ax (m0 + 1) s v)) (VWord ax (m0 + 1) s w) := by
      dsimp [C]
      rw [smul_apply, inner_smul_left, FunLike.coe_sum, Finset.sum_apply,
        sum_inner, hpow_eq, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left]
    have hre : (inner ℂ (C v) w).re = ((2 : ℝ) ^ k)⁻¹ * ∑ s : Fin k → Bool,
        (inner ℂ (As s (VWord ax (m0 + 1) s v)) (VWord ax (m0 + 1) s w)).re := by
      rw [hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum]
      simp
    rw [hre]
    have hsum_ge : (Gset.card : ℝ) * (towerNode ax (m0 + 1)).μ ≤ ∑ s : Fin k → Bool,
        (inner ℂ (As s (VWord ax (m0 + 1) s v)) (VWord ax (m0 + 1) s w)).re := by
      calc (Gset.card : ℝ) * (towerNode ax (m0 + 1)).μ
          = ∑ _s ∈ Gset, (towerNode ax (m0 + 1)).μ := by simp
        _ ≤ ∑ s ∈ Gset,
            (inner ℂ (As s (VWord ax (m0 + 1) s v)) (VWord ax (m0 + 1) s w)).re :=
          Finset.sum_le_sum fun s hs => hAs_re s hs
        _ = ∑ s : Fin k → Bool,
            (inner ℂ (As s (VWord ax (m0 + 1) s v)) (VWord ax (m0 + 1) s w)).re := by
          rw [← Finset.sum_subset (Finset.subset_univ Gset)]
          intro s _ hns
          simp [As, dite_eq_right hns]
    have hμ_pos : 0 ≤ (towerNode ax (m0 + 1)).μ := (towerNode ax (m0 + 1)).hμ_pos.le
    calc (towerNode ax (m0 + 1)).μ / 2
        = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k / 2 * (towerNode ax (m0 + 1)).μ) := by
          have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp
      _ ≤ ((2 : ℝ) ^ k)⁻¹ * ((Gset.card : ℝ) * (towerNode ax (m0 + 1)).μ) := by
          gcongr
          have hG : ((2 : ℝ) ^ k) ≤ 2 * (Gset.card : ℝ) := by exact_mod_cast hGset_card
          linarith
      _ ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ s : Fin k → Bool,
            (inner ℂ (As s (VWord ax (m0 + 1) s v)) (VWord ax (m0 + 1) s w)).re := by
          gcongr

/-- Limit step: given `A ∈ I1(B_{m0+1+k})` with `Re⟨A v, w⟩ ≥ μ/2 - ∑_{j<k} γ_{m0+1+j}`,
choosing `q = poly_of A` contradicts `⟨q(T) ξ, ζ⟩ = 0`. -/
lemma limit_contradiction_step (ax : BlockStepAxioms) (m0 k : ℕ)
    (ξ ζ : L2) (hζ_norm : ‖ζ‖ = 1)
    (hpoly_orth : ∀ q : Polynomial ℂ, inner ℂ (Polynomial.aeval (limitOp ax) q ξ) ζ = 0)
    (v w : K ax (m0 + 1 + k)) (hv_norm : ‖v‖ ≤ 1) (hw_norm : ‖w‖ ≤ 1)
    (hδN_lt : ‖ξ - iota ax (m0 + 1 + k) v‖ + ‖ζ - iota ax (m0 + 1 + k) w‖ <
      (towerNode ax (m0 + 1)).μ / 8)
    (A : K ax (m0 + 1 + k) →L[ℂ] K ax (m0 + 1 + k))
    (hA_mem : A ∈ ax.I1 (B ax (m0 + 1 + k)))
    (hA_re : (towerNode ax (m0 + 1)).μ / 2 - ∑ j ∈ Finset.range k, gamma ax (m0 + 1 + j) ≤
      (inner ℂ (A v) w).re) : False := by
  let q := ax.poly_of (B ax (m0 + 1 + k)) A
  have hq_norm : ‖Polynomial.aeval (limitOp ax) q‖ ≤ 2 :=
    norm_aeval_limitOp_le_two ax (m0 + 1 + k) hA_mem
  have hq_sub : ‖Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v) -
      iota ax (m0 + 1 + k) (A v)‖ ≤ gamma ax (m0 + 1 + k) := by
    calc ‖Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v) -
          iota ax (m0 + 1 + k) (A v)‖
        ≤ 4 * ax.L_const (B ax (m0 + 1 + k)) * (towerNode ax (m0 + 1 + k + 1)).τ * ‖v‖ :=
          norm_aeval_limitOp_iota_sub ax (m0 + 1 + k) hA_mem v
      _ ≤ 4 * ax.L_const (B ax (m0 + 1 + k)) * (towerNode ax (m0 + 1 + k + 1)).τ * 1 := by
          gcongr
          have hL : 0 ≤ ax.L_const (B ax (m0 + 1 + k)) :=
            le_trans zero_le_one (ax.L_const_ge_one _)
          have hτ : 0 ≤ (towerNode ax (m0 + 1 + k + 1)).τ :=
            (towerNode ax (m0 + 1 + k + 1)).hτ_pos.le
          positivity
      _ ≤ gamma ax (m0 + 1 + k) := by
          unfold gamma
          have hL : 0 ≤ ax.L_const (B ax (m0 + 1 + k)) :=
            le_trans zero_le_one (ax.L_const_ge_one _)
          have hτ : 0 ≤ (towerNode ax (m0 + 1 + k + 1)).τ :=
            (towerNode ax (m0 + 1 + k + 1)).hτ_pos.le
          nlinarith
  have herr1 : |(inner ℂ (Polynomial.aeval (limitOp ax) q ξ) ζ -
      inner ℂ (Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v))
        (iota ax (m0 + 1 + k) w)).re| ≤
      2 * (‖ξ - iota ax (m0 + 1 + k) v‖ + ‖ζ - iota ax (m0 + 1 + k) w‖) := by
    have hsplit_inner : inner ℂ (Polynomial.aeval (limitOp ax) q ξ) ζ -
        inner ℂ (Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v))
          (iota ax (m0 + 1 + k) w) =
        inner ℂ (Polynomial.aeval (limitOp ax) q (ξ - iota ax (m0 + 1 + k) v)) ζ +
        inner ℂ (Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v))
          (ζ - iota ax (m0 + 1 + k) w) := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    calc |(inner ℂ (Polynomial.aeval (limitOp ax) q ξ) ζ -
          inner ℂ (Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v))
            (iota ax (m0 + 1 + k) w)).re|
        ≤ ‖inner ℂ (Polynomial.aeval (limitOp ax) q ξ) ζ -
            inner ℂ (Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v))
              (iota ax (m0 + 1 + k) w)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖inner ℂ (Polynomial.aeval (limitOp ax) q (ξ - iota ax (m0 + 1 + k) v)) ζ‖ +
            ‖inner ℂ (Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v))
              (ζ - iota ax (m0 + 1 + k) w)‖ := by
          rw [hsplit_inner]
          exact norm_add_le _ _
      _ ≤ ‖Polynomial.aeval (limitOp ax) q (ξ - iota ax (m0 + 1 + k) v)‖ * ‖ζ‖ +
            ‖Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v)‖ *
              ‖ζ - iota ax (m0 + 1 + k) w‖ := add_le_add (norm_inner_le_norm _ _)
            (norm_inner_le_norm _ _)
      _ ≤ (2 * ‖ξ - iota ax (m0 + 1 + k) v‖) * 1 +
            (2 * ‖iota ax (m0 + 1 + k) v‖) * ‖ζ - iota ax (m0 + 1 + k) w‖ := by
          gcongr
          · exact (Polynomial.aeval (limitOp ax) q).le_of_opNorm_le hq_norm _
          · rw [hζ_norm]
          · exact (Polynomial.aeval (limitOp ax) q).le_of_opNorm_le hq_norm _
      _ ≤ 2 * ‖ξ - iota ax (m0 + 1 + k) v‖ + 2 * ‖ζ - iota ax (m0 + 1 + k) w‖ := by
          rw [(iota ax (m0 + 1 + k)).norm_map, mul_one]
          gcongr
          calc 2 * ‖v‖ ≤ 2 * 1 := by gcongr
            _ = 2 := mul_one 2
      _ = 2 * (‖ξ - iota ax (m0 + 1 + k) v‖ + ‖ζ - iota ax (m0 + 1 + k) w‖) := by ring
  have herr2 : |(inner ℂ (Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v))
        (iota ax (m0 + 1 + k) w) - inner ℂ (A v) w).re| ≤ gamma ax (m0 + 1 + k) := by
    rw [← (iota ax (m0 + 1 + k)).inner_map_map (A v) w, ← inner_sub_left]
    calc |(inner ℂ (Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v) -
          iota ax (m0 + 1 + k) (A v)) (iota ax (m0 + 1 + k) w)).re|
        ≤ ‖inner ℂ (Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v) -
            iota ax (m0 + 1 + k) (A v)) (iota ax (m0 + 1 + k) w)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Polynomial.aeval (limitOp ax) q (iota ax (m0 + 1 + k) v) -
            iota ax (m0 + 1 + k) (A v)‖ * ‖iota ax (m0 + 1 + k) w‖ := norm_inner_le_norm _ _
      _ ≤ gamma ax (m0 + 1 + k) * 1 := by
          rw [(iota ax (m0 + 1 + k)).norm_map]
          gcongr
          exact gamma_nonneg ax (m0 + 1 + k)
      _ = gamma ax (m0 + 1 + k) := mul_one _
  have hzero : (inner ℂ (Polynomial.aeval (limitOp ax) q ξ) ζ).re = 0 := by
    rw [hpoly_orth q, Complex.zero_re]
  have hsum_gamma := sum_gamma_le ax (Nat.le_add_left 1 m0) (k + 1)
  rw [Finset.sum_range_succ] at hsum_gamma
  have h1 := (abs_le.mp herr1).1
  have h2 := (abs_le.mp herr2).1
  rw [Complex.sub_re] at h1 h2
  linarith

/-- Main Section 5 theorem: `limitOp ax` has no nontrivial closed invariant subspace on `L2`. -/
theorem no_closed_invariant_subspace (ax : BlockStepAxioms) :
    ∀ M : Submodule ℂ L2, IsClosed (M : Set L2) → M.map (limitOp ax).toLinearMap ≤ M →
      M = ⊥ ∨ M = ⊤ := by
  intro M hM_closed hM_inv
  by_contra hnot
  push Not at hnot
  obtain ⟨hM_bot, hM_top⟩ := hnot
  have : CompleteSpace M := hM_closed.completeSpace_coe
  -- Pick unit vector ξ ∈ M
  have hM_ne : ∃ ξ₀ ∈ M, ξ₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hM_bot
    rw [eq_bot_iff]
    intro x hx
    exact h x hx
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_ne⟩ := hM_ne
  let ξ : L2 := (‖ξ₀‖⁻¹ : ℂ) • ξ₀
  have hξ_mem : ξ ∈ M := M.smul_mem _ hξ₀_mem
  have hξ_norm : ‖ξ‖ = 1 := by
    simp only [ξ, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (norm_pos_iff.mpr hξ₀_ne)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ₀_ne)
  -- Pick unit vector ζ ∈ Mᗮ
  have hM_orth_bot : Mᗮ ≠ ⊥ := by
    intro hbot
    apply hM_top
    rw [← Submodule.orthogonal_orthogonal M, hbot, eq_top_iff]
    intro x _
    rw [Submodule.mem_orthogonal]
    intro y hy
    simp only [Submodule.mem_bot] at hy
    rw [hy, inner_zero_left]
  have hM_orth_ne : ∃ ζ₀ ∈ Mᗮ, ζ₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hM_orth_bot
    rw [eq_bot_iff]
    intro x hx
    exact h x hx
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_ne⟩ := hM_orth_ne
  let ζ : L2 := (‖ζ₀‖⁻¹ : ℂ) • ζ₀
  have hζ_mem : ζ ∈ Mᗮ := Mᗮ.smul_mem _ hζ₀_mem
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (norm_pos_iff.mpr hζ₀_ne)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hζ₀_ne)
  -- For all polynomials q, ⟨q(T) ξ, ζ⟩ = 0
  have hpoly_orth :
      ∀ q : Polynomial ℂ, inner ℂ (Polynomial.aeval (limitOp ax) q ξ) ζ = 0 := by
    intro q
    have hpow_mem : ∀ k : ℕ, (limitOp ax ^ k) ξ ∈ M := by
      intro k
      induction k with
      | zero => simpa using hξ_mem
      | succ k ih =>
        rw [pow_succ']
        exact hM_inv (Submodule.mem_map_of_mem ih)
    have hq_mem : Polynomial.aeval (limitOp ax) q ξ ∈ M := by
      induction q using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, add_apply]
        exact M.add_mem hp hq
      | monomial n c =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          smul_apply]
        exact M.smul_mem _ (hpow_mem n)
    exact (Submodule.mem_orthogonal M ζ).mp hζ_mem _ hq_mem
  -- Fix m0 and n = m0 + 1 with a = P_{m0} ξ, b = P_{m0} ζ within 1/8 of ξ, ζ
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (tendsto_iota_P ax ξ) (1 / 8) (by norm_num)
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp (tendsto_iota_P ax ζ) (1 / 8) (by norm_num)
  let m0 := max n₀ n₁
  have hn_ge : 1 ≤ m0 + 1 := Nat.le_add_left 1 m0
  let a : K ax m0 := P ax m0 ξ
  let b : K ax m0 := P ax m0 ζ
  have ha_dist : ‖ξ - iota ax m0 a‖ < 1 / 8 := by
    rw [← dist_eq_norm, dist_comm]
    exact hn₀ m0 (le_max_left n₀ n₁)
  have hb_dist : ‖ζ - iota ax m0 b‖ < 1 / 8 := by
    rw [← dist_eq_norm, dist_comm]
    exact hn₁ m0 (le_max_right n₀ n₁)
  have ha_norm_ge : 7 / 8 ≤ ‖a‖ := by
    have h1 := norm_sub_norm_le ξ (iota ax m0 a)
    rw [(iota ax m0).norm_map, hξ_norm] at h1
    linarith
  have hb_norm_ge : 7 / 8 ≤ ‖b‖ := by
    have h1 := norm_sub_norm_le ζ (iota ax m0 b)
    rw [(iota ax m0).norm_map, hζ_norm] at h1
    linarith
  have ha_norm_le : ‖a‖ ≤ 1 := by
    calc ‖a‖ = ‖P ax m0 ξ‖ := rfl
      _ ≤ 1 * ‖ξ‖ := (P ax m0).le_of_opNorm_le (norm_P_le_one ax m0) ξ
      _ = 1 := by rw [one_mul, hξ_norm]
  have hb_norm_le : ‖b‖ ≤ 1 := by
    calc ‖b‖ = ‖P ax m0 ζ‖ := rfl
      _ ≤ 1 * ‖ζ‖ := (P ax m0).le_of_opNorm_le (norm_P_le_one ax m0) ζ
      _ = 1 := by rw [one_mul, hζ_norm]
  -- Put μ = μ_{m0+1} > 0 and choose N = m0 + 1 + k large enough
  let μ : ℝ := (towerNode ax (m0 + 1)).μ
  have hμ_pos : 0 < μ := (towerNode ax (m0 + 1)).hμ_pos
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp (tendsto_iota_P ax ξ) (μ / 16) (by positivity)
  obtain ⟨N₂, hN₂⟩ :=
    Metric.tendsto_atTop.mp (tendsto_iota_P ax ζ) (μ / 16) (by positivity)
  let N := max (m0 + 1) (max N₁ N₂)
  let k := N - (m0 + 1)
  have hN_eq : m0 + 1 + k = N := Nat.add_sub_cancel' (le_max_left _ _)
  let v : K ax (m0 + 1 + k) := P ax (m0 + 1 + k) ξ
  let w : K ax (m0 + 1 + k) := P ax (m0 + 1 + k) ζ
  have hv_norm : ‖v‖ ≤ 1 := by
    calc ‖v‖ = ‖P ax (m0 + 1 + k) ξ‖ := rfl
      _ ≤ 1 * ‖ξ‖ := (P ax (m0 + 1 + k)).le_of_opNorm_le (norm_P_le_one ax (m0 + 1 + k)) ξ
      _ = 1 := by rw [one_mul, hξ_norm]
  have hw_norm : ‖w‖ ≤ 1 := by
    calc ‖w‖ = ‖P ax (m0 + 1 + k) ζ‖ := rfl
      _ ≤ 1 * ‖ζ‖ := (P ax (m0 + 1 + k)).le_of_opNorm_le (norm_P_le_one ax (m0 + 1 + k)) ζ
      _ = 1 := by rw [one_mul, hζ_norm]
  let δN : ℝ := ‖ξ - iota ax (m0 + 1 + k) v‖ + ‖ζ - iota ax (m0 + 1 + k) w‖
  have hδN_lt : δN < μ / 8 := by
    have h1 : ‖ξ - iota ax (m0 + 1 + k) v‖ < μ / 16 := by
      rw [← dist_eq_norm, dist_comm]
      exact hN₁ (m0 + 1 + k) (by omega)
    have h2 : ‖ζ - iota ax (m0 + 1 + k) w‖ < μ / 16 := by
      rw [← dist_eq_norm, dist_comm]
      exact hN₂ (m0 + 1 + k) (by omega)
    linarith
  have hva_dist : ‖v - eChain ax (Nat.le_add_right (m0 + 1) k) (eStep ax m0 a)‖ ≤ 1 / 8 := by
    have haN_iota : iota ax (m0 + 1 + k)
        (eChain ax (Nat.le_add_right (m0 + 1) k) (eStep ax m0 a)) = iota ax m0 a := by
      rw [iota_comp_eChain ax (Nat.le_add_right (m0 + 1) k), iota_comp_eStep ax m0 a]
    have h : v - eChain ax (Nat.le_add_right (m0 + 1) k) (eStep ax m0 a) =
        P ax (m0 + 1 + k) (ξ - iota ax m0 a) := by
      rw [map_sub, ← haN_iota, P_iota]
    rw [h]
    calc ‖P ax (m0 + 1 + k) (ξ - iota ax m0 a)‖
        ≤ 1 * ‖ξ - iota ax m0 a‖ :=
          (P ax (m0 + 1 + k)).le_of_opNorm_le (norm_P_le_one ax (m0 + 1 + k)) _
      _ ≤ 1 / 8 := by linarith
  have hwb_dist : ‖w - eChain ax (Nat.le_add_right (m0 + 1) k) (eStep ax m0 b)‖ ≤ 1 / 8 := by
    have hbN_iota : iota ax (m0 + 1 + k)
        (eChain ax (Nat.le_add_right (m0 + 1) k) (eStep ax m0 b)) = iota ax m0 b := by
      rw [iota_comp_eChain ax (Nat.le_add_right (m0 + 1) k), iota_comp_eStep ax m0 b]
    have h : w - eChain ax (Nat.le_add_right (m0 + 1) k) (eStep ax m0 b) =
        P ax (m0 + 1 + k) (ζ - iota ax m0 b) := by
      rw [map_sub, ← hbN_iota, P_iota]
    rw [h]
    calc ‖P ax (m0 + 1 + k) (ζ - iota ax m0 b)‖
        ≤ 1 * ‖ζ - iota ax m0 b‖ :=
          (P ax (m0 + 1 + k)).le_of_opNorm_le (norm_P_le_one ax (m0 + 1 + k)) _
      _ ≤ 1 / 8 := by linarith
  -- Fibers step
  obtain ⟨As, hAs_mem, hC_re⟩ :=
    fibers_lemma ax m0 k a b ha_norm_ge hb_norm_ge ha_norm_le hb_norm_le v w hva_dist hwb_dist
  set C : K ax (m0 + 1 + k) →L[ℂ] K ax (m0 + 1 + k) :=
    ((2 : ℂ) ^ k)⁻¹ • ∑ s : Fin k → Bool,
      (VWord ax (m0 + 1) s).adjoint.comp ((As s).comp (VWord ax (m0 + 1) s))
  -- Splitting step
  obtain ⟨A, hA_mem, hA_dist⟩ := splitting_lemma ax (m0 + 1) k As hAs_mem
  have hA_re :
      μ / 2 - ∑ j ∈ Finset.range k, gamma ax (m0 + 1 + j) ≤ (inner ℂ (A v) w).re := by
    have hdiff : |(inner ℂ ((A - C) v) w).re| ≤
        ∑ j ∈ Finset.range k, gamma ax (m0 + 1 + j) := by
      calc |(inner ℂ ((A - C) v) w).re|
          ≤ ‖inner ℂ ((A - C) v) w‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(A - C) v‖ * ‖w‖ := norm_inner_le_norm _ _
        _ ≤ (‖A - C‖ * ‖v‖) * ‖w‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((∑ j ∈ Finset.range k, gamma ax (m0 + 1 + j)) * 1) * 1 := by
          gcongr
          · exact mul_nonneg (Finset.sum_nonneg fun j _ => gamma_nonneg ax (m0 + 1 + j))
              zero_le_one
          · exact Finset.sum_nonneg fun j _ => gamma_nonneg ax (m0 + 1 + j)
        _ = ∑ j ∈ Finset.range k, gamma ax (m0 + 1 + j) := by ring
    have hsub : inner ℂ ((A - C) v) w = inner ℂ (A v) w - inner ℂ (C v) w := by
      simp
    rw [hsub, Complex.sub_re] at hdiff
    linarith [(abs_le.mp hdiff).1, hC_re]
  -- Limit step
  exact limit_contradiction_step ax m0 k ξ ζ hζ_norm hpoly_orth v w hv_norm hw_norm hδN_lt
    A hA_mem hA_re

/-! ### Disproof of `Invariant_subspace_problem` -/

lemma rank_L2_ge_two : 2 ≤ Module.rank ℂ L2 := by
  have hli : LinearIndependent ℂ (fun i : Fin 2 => stdHilbertBasis i.1) :=
    (stdHilbertBasis.orthonormal.comp _ Fin.val_injective).linearIndependent
  simpa using hli.cardinal_le_rank

lemma separableSpace_L2 : TopologicalSpace.SeparableSpace L2 := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hcl : closure (Submodule.span ℂ (Set.range stdHilbertBasis) : Set L2) = Set.univ :=
    congrArg (SetLike.coe : Submodule ℂ L2 → Set L2) stdHilbertBasis.dense_span
  rw [← hcl]
  exact ((Set.countable_range stdHilbertBasis).isSeparable).span.closure

/-- Disproof of the Invariant Subspace Problem on separable Hilbert spaces of dimension `≥ 2`,
parameterized over `BlockStepAxioms`. -/
theorem not_isp_from_step (ax : BlockStepAxioms) :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [TopologicalSpace.SeparableSpace H] [CompleteSpace H],
      2 ≤ Module.rank ℂ H → ∀ (T : H →L[ℂ] H),
        ∃ M : Submodule ℂ H, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsClosed (M : Set H) ∧
          M.map T.toLinearMap ≤ M := by
  intro h
  have : TopologicalSpace.SeparableSpace L2 := separableSpace_L2
  obtain ⟨M, hbot, htop, hclosed, hinv⟩ := h L2 rank_L2_ge_two (limitOp ax)
  rcases no_closed_invariant_subspace ax M hclosed hinv with rfl | rfl
  · exact hbot rfl
  · exact htop rfl

end IspPartC
namespace IspBridge

open scoped ComplexInnerProductSpace

private lemma slotProj_adjoint {B : IspPartB.Block} {D : ℕ} (j : Fin D) :
    (IspPartB.slotProj (B := B) j).adjoint = IspPartB.slotEmbed j := by
  apply ContinuousLinearMap.ext
  intro b
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, IspPartB.slotProj_apply,
    IspPartB.inner_slotEmbed_left]

private noncomputable def concreteStepData (B : IspPartB.Block) (τ : ℝ) (hτ : 0 < τ)
    (hnorm : ‖B.t‖ + τ ≤ 1) :
    IspPartC.StepData (fun X => IspPartB.I1 X.t) IspPartB.L_const B τ := by
  have hτ1 : τ ≤ 1 := by linarith [norm_nonneg B.t]
  have hmult := IspPartA.multipliers_exist B.d B.hd τ hτ hτ1
  let D : ℕ := Classical.choose hmult
  have hmult1 := Classical.choose_spec hmult
  have hD : 2 * B.d + 1 ≤ D := Classical.choose hmult1
  have hmult2 := Classical.choose_spec hmult1
  let u : Fin D → ℂ := Classical.choose hmult2
  have hu := Classical.choose_spec hmult2
  have hu0 : u ⟨0, by have := B.hd; omega⟩ = -1 := hu.1
  have huLast : u ⟨D - 1, by have := B.hd; omega⟩ = 1 := hu.2.1
  have huInt : ∀ j : Fin D, j.val ≠ 0 → j.val ≠ D - 1 → ‖u j‖ ≤ τ := hu.2.2.1
  have hcoeff : ∀ k : ℕ, k < B.d →
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)).coeff k =
        if k = 0 then 1 else 0 := hu.2.2.2
  have hDpos : 0 < D := by have := B.hd; omega
  have hD2 : 2 ≤ D := by have := B.hd; omega
  have hD3 : 3 ≤ D := by have := B.hd; omega
  have h0neL : (⟨0, hDpos⟩ : Fin D) ≠ ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hprod : Polynomial.X ^ B.d ∣
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) - 1 := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, hcoeff k hk, Polynomial.coeff_one]
    split_ifs <;> simp
  have huInt' : ∀ j : Fin D, j ≠ ⟨0, by omega⟩ → j ≠ ⟨D - 1, by omega⟩ → ‖u j‖ ≤ τ :=
    fun j h0 hL => huInt j (fun h => h0 (Fin.ext h)) (fun h => hL (Fin.ext h))
  have hstep := IspPartB.step_lemma B τ hτ hnorm D hD u hu0 huLast huInt' hprod
  let μ : ℝ := Classical.choose hstep
  have hspec := Classical.choose_spec hstep
  have hμ : 0 < μ := hspec.1
  have hS_sub : ‖IspPartB.stepS B hDpos u hτ - IspPartB.tensorOp B.t‖ ≤ τ := hspec.2.1.1
  have hreach := hspec.2.2.1
  have hsplit := hspec.2.2.2
  let e : B.K →ₗᵢ[ℂ] IspPartB.KD B D :=
    { toFun := fun b =>
        ((Real.sqrt 2 : ℂ)⁻¹) •
          (IspPartB.slotEmbed ⟨0, hDpos⟩ b +
            IspPartB.slotEmbed ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩ b)
      map_add' := fun a b => by
        simp only [map_add, smul_add]
        abel
      map_smul' := fun c a => by
        rw [RingHom.id_apply, map_smul, map_smul, ← smul_add, smul_comm]
      norm_map' := fun b => by
        have hsq : ‖IspPartB.slotEmbed ⟨0, hDpos⟩ b +
            IspPartB.slotEmbed ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩ b‖ ^ 2 =
            2 * ‖b‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ), IspPartB.norm_slotEmbed, IspPartB.norm_slotEmbed]
          have hinn0 : inner ℂ (IspPartB.slotEmbed ⟨0, hDpos⟩ b)
              (IspPartB.slotEmbed ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩ b) = 0 := by
            rw [IspPartB.inner_slotEmbed_left, IspPartB.slotEmbed_apply_ne h0neL,
              inner_zero_right]
          rw [hinn0]
          simp
          ring
        have hsum_norm : ‖IspPartB.slotEmbed ⟨0, hDpos⟩ b +
            IspPartB.slotEmbed ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩ b‖ =
            Real.sqrt 2 * ‖b‖ := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg b)]
        change ‖((Real.sqrt 2 : ℂ)⁻¹) •
            (IspPartB.slotEmbed ⟨0, hDpos⟩ b +
              IspPartB.slotEmbed ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩ b)‖ = ‖b‖
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), hsum_norm, ← mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_mul] }
  have hVm_e : ∀ b : B.K, IspPartB.Vminus hDpos (e b) = b := fun b => by
    have h0 : (e b) ⟨0, hDpos⟩ = ((Real.sqrt 2 : ℂ)⁻¹) • b := by
      simp [e, IspPartB.slotEmbed_apply_self, IspPartB.slotEmbed_apply_ne h0neL]
    rw [IspPartB.Vminus, smul_apply, IspPartB.slotProj_apply, h0, smul_smul,
      show (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 from by
        norm_cast; exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_smul]
  have hVp_e : ∀ b : B.K, IspPartB.Vplus hDpos (e b) = b := fun b => by
    have hL : (e b) ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩ =
        ((Real.sqrt 2 : ℂ)⁻¹) • b := by
      simp [e, IspPartB.slotEmbed_apply_self, IspPartB.slotEmbed_apply_ne h0neL.symm]
    rw [IspPartB.Vplus, smul_apply, IspPartB.slotProj_apply, hL, smul_smul,
      show (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 from by
        norm_cast; exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_smul]
  have hV_sq : ∀ v : IspPartB.KD B D,
      ‖IspPartB.Vminus hDpos v‖ ^ 2 + ‖IspPartB.Vplus hDpos v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := fun v => by
    have hVm : ‖IspPartB.Vminus hDpos v‖ ^ 2 = 2 * ‖v ⟨0, hDpos⟩‖ ^ 2 := by
      rw [IspPartB.Vminus, smul_apply, IspPartB.slotProj_apply,
        norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num)]
    have hVp : ‖IspPartB.Vplus hDpos v‖ ^ 2 =
        2 * ‖v ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩‖ ^ 2 := by
      rw [IspPartB.Vplus, smul_apply, IspPartB.slotProj_apply,
        norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hVm, hVp, ← mul_add, PiLp.norm_eq_of_L2,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    gcongr
    have hsub : ({⟨0, hDpos⟩, ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩} : Finset (Fin D)) ⊆
        Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun j : Fin D => ‖v j‖ ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair h0neL] at hle
    exact hle
  have htensor_e : ∀ (A : B.K →L[ℂ] B.K) (b : B.K),
      IspPartB.tensorOp (D := D) A (e b) = e (A b) := fun A b => by
    ext j
    simp only [IspPartB.tensorOp_apply, e, LinearIsometry.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.smul_apply, PiLp.add_apply, map_smul, map_add]
    by_cases h0 : j = ⟨0, hDpos⟩
    · subst h0
      simp [IspPartB.slotEmbed_apply_self, IspPartB.slotEmbed_apply_ne h0neL]
    · by_cases hL : j = ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩
      · subst hL
        simp [IspPartB.slotEmbed_apply_self, IspPartB.slotEmbed_apply_ne h0neL.symm]
      · simp [IspPartB.slotEmbed_apply_ne h0, IspPartB.slotEmbed_apply_ne hL]
  have hdiag_eq : ∀ Aminus Aplus : B.K →L[ℂ] B.K,
      IspPartB.diagEnds (D := D) hD2 Aminus Aplus =
        (1 / 2 : ℂ) • ((IspPartB.Vminus hDpos).adjoint.comp
          (Aminus.comp (IspPartB.Vminus hDpos)) +
          (IspPartB.Vplus hDpos).adjoint.comp
            (Aplus.comp (IspPartB.Vplus hDpos))) := fun Aminus Aplus => by
    have hVm_adj : (IspPartB.Vminus (B := B) hDpos).adjoint =
        (Real.sqrt 2 : ℂ) • IspPartB.slotEmbed ⟨0, hDpos⟩ := by
      rw [IspPartB.Vminus, map_smulₛₗ, slotProj_adjoint, Complex.conj_ofReal]
    have hVp_adj : (IspPartB.Vplus (B := B) hDpos).adjoint =
        (Real.sqrt 2 : ℂ) •
          IspPartB.slotEmbed ⟨D - 1, Nat.sub_lt hDpos Nat.one_pos⟩ := by
      rw [IspPartB.Vplus, map_smulₛₗ, slotProj_adjoint, Complex.conj_ofReal]
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    have hhalf : (1 / 2 : ℂ) * 2 = 1 := by norm_num
    rw [hVm_adj, hVp_adj, IspPartB.Vminus, IspPartB.Vplus]
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_add,
      smul_smul, hsq2, hhalf, one_smul]
    rfl
  refine
    { B' := IspPartB.stepBlock B τ hτ D hDpos u hprod
      e := e
      Vminus := IspPartB.Vminus hDpos
      Vplus := IspPartB.Vplus hDpos
      tensorOp := IspPartB.tensorOp
      diagEnds := IspPartB.diagEnds hD2
      μ := μ
      dim_gt := by
        show Module.finrank ℂ B.K < Module.finrank ℂ (IspPartB.KD B D)
        rw [B.hdim, IspPartB.finrank_KD]
        nlinarith [B.hd, hD3]
      hμ := hμ
      Vminus_e := hVm_e
      Vplus_e := hVp_e
      V_norm_sq := hV_sq
      tensorOp_e := htensor_e
      tensorOp_norm := IspPartB.norm_tensorOp_le
      tensorOp_one := by ext v j; rfl
      tensorOp_add := fun A₁ A₂ => by ext v j; rfl
      tensorOp_smul := fun c A => by ext v j; rfl
      tensorOp_mul := fun A₁ A₂ => by ext v j; rfl
      diagEnds_eq := hdiag_eq
      step_norm := hS_sub
      step_contraction := by
        show ‖IspPartB.stepS B hDpos u hτ‖ ≤ ‖B.t‖ + τ
        calc ‖IspPartB.stepS B hDpos u hτ‖
            = ‖IspPartB.tensorOp B.t +
                (IspPartB.stepS B hDpos u hτ - IspPartB.tensorOp B.t)‖ := by
              rw [add_sub_cancel]
          _ ≤ ‖IspPartB.tensorOp B.t‖ +
                ‖IspPartB.stepS B hDpos u hτ - IspPartB.tensorOp B.t‖ :=
              norm_add_le _ _
          _ ≤ ‖B.t‖ + τ := add_le_add (IspPartB.norm_tensorOp_le B.t) hS_sub
      reach := hreach
      split := fun Aminus hAm Aplus hAp => hsplit Aminus Aplus hAm hAp }

open Classical in
private noncomputable def concreteBlockStepAxioms : IspPartC.BlockStepAxioms where
  I1 B := IspPartB.I1 B.t
  L_const := IspPartB.L_const
  poly_of B A :=
    if hA : A ∈ IspPartB.I1 B.t then IspPartB.poly_of B A hA * Polynomial.X ^ 2 else 0
  zero_mem_I1 B := ⟨by simp, 0, by simp⟩
  norm_le_one_of_mem_I1 _ _ hA := hA.1
  L_const_ge_one := IspPartB.one_le_L_const
  aeval_poly_of B A hA := by
    simp only [dite_eq_left hA, map_mul, map_pow, Polynomial.aeval_X]
    exact (IspPartB.poly_of_spec B A hA).symm
  poly_of_lip B A hA H _ _ _ X Y hX hY := by
    simp only [dite_eq_left hA, map_mul, map_pow, Polynomial.aeval_X]
    exact IspPartB.norm_aeval_poly_of_mul_sq_sub_le B A hA hX hY
  step_lemma B τ hτ hnorm := ⟨concreteStepData B τ hτ hnorm⟩

theorem not_isp_counterexample :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [TopologicalSpace.SeparableSpace H] [CompleteSpace H],
      2 ≤ Module.rank ℂ H → ∀ (T : H →L[ℂ] H),
        ∃ M : Submodule ℂ H, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsClosed (M : Set H) ∧
          M.map T.toLinearMap ≤ M :=
  IspPartC.not_isp_from_step concreteBlockStepAxioms

end IspBridge

end InvariantSubspaceHelpers

@[expose] public section

namespace InvariantSubspaceProblem

variable {H : Type*} [NormedAddCommGroup H]

/-- `ClosedInvariantSubspace T` is the type of non-trivial (different from `H`
and `{0}`) closed subspaces of a complex vector space `H` that are invariant
under the action of linear map `T`. -/
structure ClosedInvariantSubspace [Module ℂ H] (T : H →L[ℂ] H) where
  toSubspace : Submodule ℂ H
  ne_bot : toSubspace ≠ ⊥
  ne_top : toSubspace ≠ ⊤
  is_closed : IsClosed (toSubspace : Set H)
  is_fixed : toSubspace.map T.toLinearMap ≤ toSubspace

theorem Invariant_subspace_problem_proof :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [TopologicalSpace.SeparableSpace H] [CompleteSpace H],
      2 ≤ Module.rank ℂ H → ∀ (T : H →L[ℂ] H), Nonempty (ClosedInvariantSubspace T) := by
  intro h
  exact IspBridge.not_isp_counterexample fun H _ _ _ _ hdim T =>
    let ⟨W⟩ := h H hdim T
    ⟨W.toSubspace, W.ne_bot, W.ne_top, W.is_closed, W.is_fixed⟩

end InvariantSubspaceProblem
