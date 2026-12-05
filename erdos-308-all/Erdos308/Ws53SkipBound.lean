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
public import Erdos308.Ws53Chebyshev30
public import Erdos308.Ws53ClearingCore

/-!
# Erdős Problem 308: Upper Bound on Skipped-Prime Harmonic Loss (`E_skip`)

Proves the universal `Finset.sum_comm` + Chebyshev Abel summation + integral comparison bound
on `∑ n ∈ skippedSet N y, (1 : ℝ) / n`, used by both the Olson (`190000 ≤ N ≤ 2^35`) and
Dyadic (`2^35 ≤ N`) budget modules.
-/

@[expose] public section

namespace Erdos308Ws53SkipBound

open Finset

/-! ### Section 1: Swapping the skipped-prime harmonic sum -/

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

/-- Swapping `n = p * m` bounds the harmonic sum of `skippedSet N y` by a double sum over
cofactors `m ∈ [1, ⌊N / (y + 1)⌋]` and primes `p ∈ (y, ⌊N / m⌋]`. -/
theorem sum_skippedSet_le_sum_m (N y : ℕ) :
    ∑ n ∈ Erdos308Ws53ClearingCore.skippedSet N y, (1 : ℝ) / n
    ≤ ∑ m ∈ Finset.Icc 1 (N / (y + 1)),
        (1 / (m : ℝ)) * ∑ p ∈ (Finset.Ioc y (N / m)).filter Nat.Prime, (1 : ℝ) / p := by
  let U : Finset ℕ :=
    (Finset.Icc 1 (N / (y + 1))).biUnion (fun m =>
      ((Finset.Ioc y (N / m)).filter Nat.Prime).image (fun p => p * m))
  have hsub : Erdos308Ws53ClearingCore.skippedSet N y ⊆ U := by
    intro n hn
    rcases Erdos308Ws53ClearingCore.mem_skippedSet.mp hn with ⟨hn1, hnN, p, hp, hyp, ⟨m, rfl⟩⟩
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hn1
      · exact hm
    have hm_le : m ≤ N / (y + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos y)]
      have h1 : m * (y + 1) ≤ m * p := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hyp)
      linarith
    have hp_le : p ≤ N / m := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact hnN
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hyp, hp_le⟩, hp⟩, rfl⟩
  calc ∑ n ∈ Erdos308Ws53ClearingCore.skippedSet N y, (1 : ℝ) / n
      ≤ ∑ n ∈ U, (1 : ℝ) / n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro x _ _
        positivity
    _ ≤ ∑ m ∈ Finset.Icc 1 (N / (y + 1)),
          ∑ n ∈ ((Finset.Ioc y (N / m)).filter Nat.Prime).image (fun p => p * m), (1 : ℝ) / n := by
        exact sum_biUnion_le_of_nonneg _ _ (fun n : ℕ => (1 : ℝ) / n) (fun _ => by positivity)
    _ = ∑ m ∈ Finset.Icc 1 (N / (y + 1)),
          (1 / (m : ℝ)) * ∑ p ∈ (Finset.Ioc y (N / m)).filter Nat.Prime, (1 : ℝ) / p := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          push_cast
          ring
        · intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_right (by omega) hab

/-! ### Section 2: Elementary harmonic upper bounds -/

private lemma inv_succ_le_log_sub (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (x := (k : ℝ) / ((k + 1 : ℕ) : ℝ)) (by positivity)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h
  have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp
    ring
  linarith

/-- Elementary harmonic upper bound `H_L ≤ log L + 1` for `L ≥ 1`. -/
theorem sum_inv_Icc_le_log_add_one (L : ℕ) (hL : 1 ≤ L) :
    ∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / m ≤ Real.log (L : ℝ) + 1 := by
  induction L, hL using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep := inv_succ_le_log_sub k hk
    linarith

/-- Sharper harmonic upper bound `H_L ≤ log L + 0.65` for `L ≥ 10`. -/
theorem sum_inv_Icc_le_log_add_065 (L : ℕ) (hL : 10 ≤ L) :
    ∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / m ≤ Real.log (L : ℝ) + (65 : ℝ) / 100 := by
  induction L, hL using Nat.le_induction with
  | base =>
    have hsum10 : ∑ m ∈ Finset.Icc (1 : ℕ) 10, (1 : ℝ) / (m : ℝ) = (7381 : ℝ) / 2520 := by
      rw [show Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
      norm_num
    have hlog10 : (2.302585 : ℝ) < Real.log (10 : ℝ) := by
      rw [Real.log_ten_eq]
      linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
    rw [hsum10]
    norm_num at hlog10 ⊢
    linarith
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep := inv_succ_le_log_sub k (by omega)
    linarith

/-! ### Section 3: MVT antiderivative comparison for the skipped-prime log-log kernel -/

/-- Antiderivative building block `-(logN - u) log(logN - u) + (logN - u)`. -/
noncomputable def skipF (logN u : ℝ) : ℝ :=
  -(logN - u) * Real.log (logN - u) + (logN - u)

private noncomputable def skipG (N y : ℕ) (t : ℝ) : ℝ :=
  skipF (Real.log (N : ℝ)) (Real.log t) - Real.log t * Real.log (Real.log (y : ℝ))

private noncomputable def skipKernel (N y : ℕ) (t : ℝ) : ℝ :=
  (1 / t) * Real.log (Real.log ((N : ℝ) / t) / Real.log (y : ℝ))

private lemma hasDerivAt_skipG {N y : ℕ} (hy : 3 ≤ y) {t : ℝ}
    (ht0 : 0 < t) (hty : t ≤ (N : ℝ) / (y : ℝ)) :
    HasDerivAt (skipG N y) (skipKernel N y t) t := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hy_gt1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos hy_gt1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hmul : t * (y : ℝ) ≤ (N : ℝ) := (le_div_iff₀ hy_pos).mp hty
    have : 0 < t * (y : ℝ) := mul_pos ht0 hy_pos
    linarith
  have hdiv_ge : (y : ℝ) ≤ (N : ℝ) / t := by
    rw [le_div_iff₀ ht0]
    have := (le_div_iff₀ hy_pos).mp hty
    linarith
  have hlog_div : Real.log ((N : ℝ) / t) = Real.log (N : ℝ) - Real.log t :=
    Real.log_div hN_pos.ne' ht0.ne'
  have hv_pos : 0 < Real.log (N : ℝ) - Real.log t := by
    rw [← hlog_div]
    exact lt_of_lt_of_le hly_pos (Real.log_le_log hy_pos hdiv_ge)
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
  have hv : HasDerivAt (fun x => Real.log (N : ℝ) - Real.log x) (0 - t⁻¹) t :=
    (hasDerivAt_const t (Real.log (N : ℝ))).sub hlog
  have hlogv : HasDerivAt (fun x => Real.log (Real.log (N : ℝ) - Real.log x))
      ((Real.log (N : ℝ) - Real.log t)⁻¹ * (0 - t⁻¹)) t := by
    simpa [Function.comp_def] using HasDerivAt.comp t (Real.hasDerivAt_log hv_pos.ne') hv
  have hpart1 : HasDerivAt
      (fun x => -(Real.log (N : ℝ) - Real.log x) * Real.log (Real.log (N : ℝ) - Real.log x) +
        (Real.log (N : ℝ) - Real.log x))
      ((-(0 - t⁻¹)) * Real.log (Real.log (N : ℝ) - Real.log t) +
        (-(Real.log (N : ℝ) - Real.log t)) * ((Real.log (N : ℝ) - Real.log t)⁻¹ * (0 - t⁻¹)) +
        (0 - t⁻¹)) t :=
    (hv.neg.mul hlogv).add hv
  have hpart2 : HasDerivAt (fun x => Real.log x * Real.log (Real.log (y : ℝ)))
      (t⁻¹ * Real.log (Real.log (y : ℝ))) t :=
    hlog.mul_const (Real.log (Real.log (y : ℝ)))
  have hG : HasDerivAt (skipG N y)
      ((-(0 - t⁻¹)) * Real.log (Real.log (N : ℝ) - Real.log t) +
        (-(Real.log (N : ℝ) - Real.log t)) * ((Real.log (N : ℝ) - Real.log t)⁻¹ * (0 - t⁻¹)) +
        (0 - t⁻¹) - t⁻¹ * Real.log (Real.log (y : ℝ))) t :=
    hpart1.sub hpart2
  convert hG using 1
  have hlog_quot : Real.log (Real.log ((N : ℝ) / t) / Real.log (y : ℝ)) =
      Real.log (Real.log (N : ℝ) - Real.log t) - Real.log (Real.log (y : ℝ)) := by
    rw [hlog_div, Real.log_div hv_pos.ne' hly_pos.ne']
  unfold skipKernel
  rw [hlog_quot]
  have hv_ne : Real.log (N : ℝ) - Real.log t ≠ 0 := hv_pos.ne'
  have ht_ne : t ≠ 0 := ht0.ne'
  field_simp [hv_ne, ht_ne]
  ring

private lemma skipKernel_nonneg {N y : ℕ} (hy : 3 ≤ y) {t : ℝ}
    (ht0 : 0 < t) (hty : t ≤ (N : ℝ) / (y : ℝ)) :
    0 ≤ skipKernel N y t := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hdiv_ge : (y : ℝ) ≤ (N : ℝ) / t := by
    rw [le_div_iff₀ ht0]
    have := (le_div_iff₀ hy_pos).mp hty
    linarith
  have hlog_ge : Real.log (y : ℝ) ≤ Real.log ((N : ℝ) / t) := Real.log_le_log hy_pos hdiv_ge
  have hratio_ge1 : (1 : ℝ) ≤ Real.log ((N : ℝ) / t) / Real.log (y : ℝ) :=
    (one_le_div hly_pos).mpr hlog_ge
  have hlog_nn : 0 ≤ Real.log (Real.log ((N : ℝ) / t) / Real.log (y : ℝ)) :=
    Real.log_nonneg hratio_ge1
  unfold skipKernel
  positivity

private lemma skipKernel_anti {N y : ℕ} (hy : 3 ≤ y) {s t : ℝ}
    (hs0 : 0 < s) (hst : s ≤ t) (hty : t ≤ (N : ℝ) / (y : ℝ)) :
    skipKernel N y t ≤ skipKernel N y s := by
  have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hdiv_ge_t : (y : ℝ) ≤ (N : ℝ) / t := by
    rw [le_div_iff₀ ht0]
    have := (le_div_iff₀ hy_pos).mp hty
    linarith
  have hdiv_le : (N : ℝ) / t ≤ (N : ℝ) / s := div_le_div_of_nonneg_left hN_nn hs0 hst
  have hlog_t_pos : 0 < Real.log ((N : ℝ) / t) :=
    lt_of_lt_of_le hly_pos (Real.log_le_log hy_pos hdiv_ge_t)
  have hlog_le : Real.log ((N : ℝ) / t) ≤ Real.log ((N : ℝ) / s) :=
    Real.log_le_log (lt_of_lt_of_le hy_pos hdiv_ge_t) hdiv_le
  have hratio_t_pos : 0 < Real.log ((N : ℝ) / t) / Real.log (y : ℝ) :=
    div_pos hlog_t_pos hly_pos
  have hratio_le : Real.log ((N : ℝ) / t) / Real.log (y : ℝ) ≤
      Real.log ((N : ℝ) / s) / Real.log (y : ℝ) :=
    div_le_div_of_nonneg_right hlog_le hly_pos.le
  have hlog_ratio_nn : 0 ≤ Real.log (Real.log ((N : ℝ) / t) / Real.log (y : ℝ)) := by
    apply Real.log_nonneg
    exact (one_le_div hly_pos).mpr (Real.log_le_log hy_pos hdiv_ge_t)
  have hlog_ratio_le : Real.log (Real.log ((N : ℝ) / t) / Real.log (y : ℝ)) ≤
      Real.log (Real.log ((N : ℝ) / s) / Real.log (y : ℝ)) :=
    Real.log_le_log hratio_t_pos hratio_le
  have hinv_le : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs0 hst
  unfold skipKernel
  exact mul_le_mul hinv_le hlog_ratio_le hlog_ratio_nn (by positivity)

private lemma skipG_mono {N y : ℕ} (hy : 3 ≤ y) {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hby : b ≤ (N : ℝ) / (y : ℝ)) :
    skipG N y a ≤ skipG N y b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt (skipG N y) (skipKernel N y x) x :=
      fun x hx => hasDerivAt_skipG hy (lt_of_lt_of_le ha0 hx.1) (le_trans hx.2 hby)
    have hcont : ContinuousOn (skipG N y) (Set.Icc a b) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope (skipG N y) (skipKernel N y) hlt hcont
        (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨ξ, hξ, hslope⟩
    have hnn : 0 ≤ skipKernel N y ξ :=
      skipKernel_nonneg hy (lt_trans ha0 hξ.1) (le_trans hξ.2.le hby)
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hdiff_nn : 0 ≤ skipG N y b - skipG N y a := by
      have := (div_nonneg_iff.mp (hslope ▸ hnn))
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    linarith

private lemma skipKernel_le_skipG_sub {N y m : ℕ} (hy : 3 ≤ y) (hm : 2 ≤ m)
    (hmy : (m : ℝ) ≤ (N : ℝ) / (y : ℝ)) :
    skipKernel N y (m : ℝ) ≤ skipG N y (m : ℝ) - skipG N y ((m - 1 : ℕ) : ℝ) := by
  set a : ℝ := ((m - 1 : ℕ) : ℝ)
  set b : ℝ := (m : ℝ)
  have ha0 : 0 < a := by
    simp only [a]
    exact_mod_cast (by omega : 0 < m - 1)
  have hab : a < b := by
    simp only [a, b]
    exact_mod_cast (by omega : m - 1 < m)
  have hba : b - a = 1 := by
    simp only [a, b]
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt (skipG N y) (skipKernel N y x) x :=
    fun x hx => hasDerivAt_skipG hy (lt_of_lt_of_le ha0 hx.1) (le_trans hx.2 hmy)
  have hcont : ContinuousOn (skipG N y) (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope (skipG N y) (skipKernel N y) hab hcont
      (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨ξ, hξ, hslope⟩
  rw [hba, div_one] at hslope
  have hanti : skipKernel N y b ≤ skipKernel N y ξ :=
    skipKernel_anti hy (lt_trans ha0 hξ.1) hξ.2.le hmy
  linarith

/-- Telescoping MVT comparison bounding the tail of `∑ (1/m) log(log(N/m) / log y)` above
`M_cut` by the explicit antiderivative difference `skipG N y (N / y) - skipG N y M_cut`. -/
theorem sum_skip_kernel_le {N y M_cut L : ℕ}
    (hy : 3 ≤ y) (hM : 1 ≤ M_cut) (hML : M_cut ≤ L)
    (hLy : (L : ℝ) ≤ (N : ℝ) / (y : ℝ)) :
    ∑ m ∈ Finset.Icc (M_cut + 1) L,
        (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ)) ≤
      (skipF (Real.log (N : ℝ)) (Real.log ((N : ℝ) / (y : ℝ))) -
       skipF (Real.log (N : ℝ)) (Real.log (M_cut : ℝ))) -
      (Real.log ((N : ℝ) / (y : ℝ)) - Real.log (M_cut : ℝ)) * Real.log (Real.log (y : ℝ)) := by
  have htele : ∑ m ∈ Finset.Icc (M_cut + 1) L, skipKernel N y (m : ℝ) ≤
      skipG N y (L : ℝ) - skipG N y (M_cut : ℝ) := by
    induction L, hML using Nat.le_induction with
    | base =>
      have hempty : Finset.Icc (M_cut + 1) M_cut = ∅ := by
        ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty, sub_self]
    | succ k hk ih =>
      have hk_le : (k : ℝ) ≤ (N : ℝ) / (y : ℝ) := by
        have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        exact le_trans hk1 hLy
      have hih := ih hk_le
      have hIcc : Finset.Icc (M_cut + 1) (k + 1) = insert (k + 1) (Finset.Icc (M_cut + 1) k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep := skipKernel_le_skipG_sub (N := N) (y := y) (m := k + 1) hy (by omega) hLy
      simp only [Nat.add_sub_cancel] at hstep
      linarith
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hmono : skipG N y (L : ℝ) ≤ skipG N y ((N : ℝ) / (y : ℝ)) :=
    skipG_mono hy hL0 hLy le_rfl
  have hrhs : skipG N y ((N : ℝ) / (y : ℝ)) - skipG N y (M_cut : ℝ) =
      (skipF (Real.log (N : ℝ)) (Real.log ((N : ℝ) / (y : ℝ))) -
       skipF (Real.log (N : ℝ)) (Real.log (M_cut : ℝ))) -
      (Real.log ((N : ℝ) / (y : ℝ)) - Real.log (M_cut : ℝ)) * Real.log (Real.log (y : ℝ)) := by
    unfold skipG
    ring
  calc ∑ m ∈ Finset.Icc (M_cut + 1) L,
          (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ))
      = ∑ m ∈ Finset.Icc (M_cut + 1) L, skipKernel N y (m : ℝ) := rfl
    _ ≤ skipG N y (L : ℝ) - skipG N y (M_cut : ℝ) := htele
    _ ≤ skipG N y ((N : ℝ) / (y : ℝ)) - skipG N y (M_cut : ℝ) := by linarith
    _ = _ := hrhs

/-! ### Section 4: Main explicit and asymptotic bounds on `skippedSet N y` -/

private lemma div_nat_le_div_real {N y : ℕ} (hy : 1 ≤ y) :
    ((N / (y + 1) : ℕ) : ℝ) ≤ (N : ℝ) / (y : ℝ) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  rw [le_div_iff₀ hy_pos]
  have h1 : (N / (y + 1)) * y ≤ (N / (y + 1)) * (y + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ y)
  have h2 : (N / (y + 1)) * (y + 1) ≤ N := Nat.div_mul_le_self N (y + 1)
  exact_mod_cast le_trans h1 h2

private lemma inner_prime_sum_le {N y m : ℕ} {c_hi c_lo : ℝ}
    (hy : 3 ≤ y) (hm1 : 1 ≤ m) (hmL : m ≤ N / (y + 1)) (hc : 0 ≤ c_hi)
    (h_hi : ∀ n ∈ Finset.Icc y N, Chebyshev.theta (n : ℝ) ≤ c_hi * (n : ℝ))
    (h_lo : c_lo * (y : ℝ) ≤ Chebyshev.theta (y : ℝ)) :
    ∑ p ∈ (Finset.Ioc y (N / m)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      c_hi * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ)) +
        (c_hi - c_lo) / Real.log (y : ℝ) := by
  have hyX : y ≤ N / m := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : m * (y + 1) ≤ N := (Nat.le_div_iff_mul_le (Nat.succ_pos y)).mp hmL
    nlinarith
  have hXN : N / m ≤ N := Nat.div_le_self N m
  have habel := Erdos308Ws53Chebyshev30.sum_inv_primes_Ioc_le (y := y) (X := N / m)
    hy hyX hc (fun n hn => h_hi n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      le_trans (Finset.mem_Icc.mp hn).2 hXN⟩)) h_lo
  have hX_gt1 : (1 : ℝ) < ((N / m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < N / m)
  have hX_pos : (0 : ℝ) < ((N / m : ℕ) : ℝ) := by linarith
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlX_pos : 0 < Real.log ((N / m : ℕ) : ℝ) := Real.log_pos hX_gt1
  have hdiv_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
  have hlog_le : Real.log ((N / m : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / (m : ℝ)) :=
    Real.log_le_log hX_pos hdiv_le
  have hlog_ratio_le :
      Real.log (Real.log ((N / m : ℕ) : ℝ) / Real.log (y : ℝ)) ≤
        Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ)) :=
    Real.log_le_log (div_pos hlX_pos hly_pos) (div_le_div_of_nonneg_right hlog_le hly_pos.le)
  have hmul : c_hi * Real.log (Real.log ((N / m : ℕ) : ℝ) / Real.log (y : ℝ)) ≤
      c_hi * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_ratio_le hc
  linarith

/-- Explicit upper bound on the skipped-prime harmonic loss `∑_{n ∈ skippedSet N y} 1/n`,
keeping exact small cofactors `m ≤ M_cut` and comparing `m > M_cut` against `skipF`. -/
theorem sum_skippedSet_le_explicit {N y M_cut : ℕ} {c_hi c_lo : ℝ}
    (hN : 70000 ≤ N) (hy : 3 ≤ y) (hM : 1 ≤ M_cut) (hML : M_cut ≤ N / (y + 1))
    (hL10 : 10 ≤ N / (y + 1)) (hc : 0 ≤ c_hi) (hclo_le : c_lo ≤ c_hi)
    (h_hi : ∀ n ∈ Finset.Icc y N, Chebyshev.theta (n : ℝ) ≤ c_hi * (n : ℝ))
    (h_lo : c_lo * (y : ℝ) ≤ Chebyshev.theta (y : ℝ)) :
    ∑ n ∈ Erdos308Ws53ClearingCore.skippedSet N y, (1 : ℝ) / n
    ≤ c_hi * (∑ m ∈ Finset.Icc 1 M_cut,
          (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / m) / Real.log (y : ℝ)) +
          (skipF (Real.log (N : ℝ)) (Real.log ((N : ℝ) / (y : ℝ))) -
           skipF (Real.log (N : ℝ)) (Real.log (M_cut : ℝ))) -
          (Real.log ((N : ℝ) / (y : ℝ)) - Real.log (M_cut : ℝ)) * Real.log (Real.log (y : ℝ))) +
      (c_hi - c_lo) * (Real.log ((N : ℝ) / (y : ℝ)) + (65 : ℝ) / 100) / Real.log (y : ℝ) := by
  have _ := hN
  set L : ℕ := N / (y + 1)
  have hswap := sum_skippedSet_le_sum_m N y
  have hstep1 :
      ∑ m ∈ Finset.Icc 1 L,
          (1 / (m : ℝ)) * ∑ p ∈ (Finset.Ioc y (N / m)).filter Nat.Prime, (1 : ℝ) / p ≤
      c_hi * (∑ m ∈ Finset.Icc 1 L,
          (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ))) +
        ((c_hi - c_lo) / Real.log (y : ℝ)) * (∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (m : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hinner := inner_prime_sum_le hy hm.1 hm.2 hc h_hi h_lo
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    linarith
  have hsplit :
      ∑ m ∈ Finset.Icc 1 L,
          (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ)) =
      (∑ m ∈ Finset.Icc 1 M_cut,
          (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ))) +
      (∑ m ∈ Finset.Icc (M_cut + 1) L,
          (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ))) := by
    have hunion : Finset.Icc 1 L = Finset.Icc 1 M_cut ∪ Finset.Icc (M_cut + 1) L := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M_cut) (Finset.Icc (M_cut + 1) L) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_Icc] at hm1 hm2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hLy : (L : ℝ) ≤ (N : ℝ) / (y : ℝ) := div_nat_le_div_real (by omega)
  have htail := sum_skip_kernel_le hy hM hML hLy
  have hmain :
      c_hi * (∑ m ∈ Finset.Icc 1 L,
          (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ))) ≤
      c_hi * (∑ m ∈ Finset.Icc 1 M_cut,
          (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / m) / Real.log (y : ℝ)) +
          (skipF (Real.log (N : ℝ)) (Real.log ((N : ℝ) / (y : ℝ))) -
           skipF (Real.log (N : ℝ)) (Real.log (M_cut : ℝ))) -
          (Real.log ((N : ℝ) / (y : ℝ)) - Real.log (M_cut : ℝ)) * Real.log (Real.log (y : ℝ))) := by
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ hc
    linarith
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hH : ∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (m : ℝ) ≤
      Real.log ((N : ℝ) / (y : ℝ)) + (65 : ℝ) / 100 := by
    have h1 := sum_inv_Icc_le_log_add_065 L hL10
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hlogL : Real.log (L : ℝ) ≤ Real.log ((N : ℝ) / (y : ℝ)) := Real.log_le_log hL_pos hLy
    linarith
  have herr :
      ((c_hi - c_lo) / Real.log (y : ℝ)) * (∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (m : ℝ)) ≤
      (c_hi - c_lo) * (Real.log ((N : ℝ) / (y : ℝ)) + (65 : ℝ) / 100) / Real.log (y : ℝ) := by
    have hcoeff_nn : 0 ≤ (c_hi - c_lo) / Real.log (y : ℝ) :=
      div_nonneg (sub_nonneg.mpr hclo_le) hly_pos.le
    have hmul := mul_le_mul_of_nonneg_left hH hcoeff_nn
    linarith [show ((c_hi - c_lo) / Real.log (y : ℝ)) *
        (Real.log ((N : ℝ) / (y : ℝ)) + (65 : ℝ) / 100) =
        (c_hi - c_lo) * (Real.log ((N : ℝ) / (y : ℝ)) + (65 : ℝ) / 100) / Real.log (y : ℝ) by ring]
  linarith

/-- Crude asymptotic upper bound on `∑_{n ∈ skippedSet N y} 1/n`, obtained from the universal
bound `log (log (N / m) / log y) ≤ log (N / y) / log y` and `H_L ≤ log (N / y) + 1`. -/
theorem sum_skippedSet_le_crude {N y : ℕ} {c_hi c_lo : ℝ}
    (hy : 3 ≤ y) (hyN : y ≤ N) (hc : 0 ≤ c_hi) (hclo_le : c_lo ≤ c_hi)
    (h_hi : ∀ n ∈ Finset.Icc y N, Chebyshev.theta (n : ℝ) ≤ c_hi * (n : ℝ))
    (h_lo : c_lo * (y : ℝ) ≤ Chebyshev.theta (y : ℝ)) :
    ∑ n ∈ Erdos308Ws53ClearingCore.skippedSet N y, (1 : ℝ) / n ≤
      c_hi * (Real.log ((N : ℝ) / (y : ℝ)) + 1) * (Real.log ((N : ℝ) / (y : ℝ)) / Real.log (y : ℝ)) +
        (c_hi - c_lo) * (Real.log ((N : ℝ) / (y : ℝ)) + 1) / Real.log (y : ℝ) := by
  set L : ℕ := N / (y + 1)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNy_ge1 : (1 : ℝ) ≤ (N : ℝ) / (y : ℝ) := (one_le_div hy_pos).mpr (by exact_mod_cast hyN)
  have hlogNy_nn : 0 ≤ Real.log ((N : ℝ) / (y : ℝ)) := Real.log_nonneg hNy_ge1
  have hswap := sum_skippedSet_le_sum_m N y
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · have hempty : Finset.Icc 1 L = ∅ := by
      rw [hL0]; ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty] at hswap
    have hdiff_nn : 0 ≤ c_hi - c_lo := sub_nonneg.mpr hclo_le
    have hrhs_nn : 0 ≤ c_hi * (Real.log ((N : ℝ) / (y : ℝ)) + 1) *
        (Real.log ((N : ℝ) / (y : ℝ)) / Real.log (y : ℝ)) +
        (c_hi - c_lo) * (Real.log ((N : ℝ) / (y : ℝ)) + 1) / Real.log (y : ℝ) := by
      positivity
    linarith
  · have hlog_crude : Real.log (Real.log (N : ℝ) / Real.log (y : ℝ)) ≤
        Real.log ((N : ℝ) / (y : ℝ)) / Real.log (y : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (x := Real.log (N : ℝ) / Real.log (y : ℝ))
        (div_pos hlN_pos hly_pos)
      have hsub : Real.log (N : ℝ) / Real.log (y : ℝ) - 1 =
          Real.log ((N : ℝ) / (y : ℝ)) / Real.log (y : ℝ) := by
        rw [Real.log_div hN_pos.ne' hy_pos.ne']
        field_simp [hly_pos.ne']
      linarith
    have hstep1 :
        ∑ m ∈ Finset.Icc 1 L,
            (1 / (m : ℝ)) * ∑ p ∈ (Finset.Ioc y (N / m)).filter Nat.Prime, (1 : ℝ) / p ≤
        (c_hi * (Real.log ((N : ℝ) / (y : ℝ)) / Real.log (y : ℝ)) +
          (c_hi - c_lo) / Real.log (y : ℝ)) * (∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hinner := inner_prime_sum_le hy hm.1 hm.2 hc h_hi h_lo
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hNm_le_N : (N : ℝ) / (m : ℝ) ≤ (N : ℝ) := div_le_self hN_pos.le hm_ge1
      have hNm_ge_y : (y : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
        have h1 : m * (y + 1) ≤ N := (Nat.le_div_iff_mul_le (Nat.succ_pos y)).mp hm.2
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
        exact_mod_cast (by nlinarith : y * m ≤ N)
      have hlogNm_pos : 0 < Real.log ((N : ℝ) / (m : ℝ)) :=
        lt_of_lt_of_le hly_pos (Real.log_le_log hy_pos hNm_ge_y)
      have hlog_le : Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ)) ≤
          Real.log (Real.log (N : ℝ) / Real.log (y : ℝ)) := by
        apply Real.log_le_log (div_pos hlogNm_pos hly_pos)
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (lt_of_lt_of_le hy_pos hNm_ge_y) hNm_le_N) hly_pos.le
      have hterm : ∑ p ∈ (Finset.Ioc y (N / m)).filter Nat.Prime, (1 : ℝ) / p ≤
          c_hi * (Real.log ((N : ℝ) / (y : ℝ)) / Real.log (y : ℝ)) +
            (c_hi - c_lo) / Real.log (y : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left (le_trans hlog_le hlog_crude) hc
        linarith
      have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
      linarith
    have hH : ∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (m : ℝ) ≤ Real.log ((N : ℝ) / (y : ℝ)) + 1 := by
      have h1 := sum_inv_Icc_le_log_add_one L hLpos
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
      have hlogL : Real.log (L : ℝ) ≤ Real.log ((N : ℝ) / (y : ℝ)) :=
        Real.log_le_log hL_pos (div_nat_le_div_real (by omega))
      linarith
    have hcoeff_nn : 0 ≤ c_hi * (Real.log ((N : ℝ) / (y : ℝ)) / Real.log (y : ℝ)) +
        (c_hi - c_lo) / Real.log (y : ℝ) := by
      have hdiff_nn : 0 ≤ c_hi - c_lo := sub_nonneg.mpr hclo_le
      positivity
    have hfinal := mul_le_mul_of_nonneg_left hH hcoeff_nn
    have hring : (c_hi * (Real.log ((N : ℝ) / (y : ℝ)) / Real.log (y : ℝ)) +
          (c_hi - c_lo) / Real.log (y : ℝ)) * (Real.log ((N : ℝ) / (y : ℝ)) + 1) =
        c_hi * (Real.log ((N : ℝ) / (y : ℝ)) + 1) *
          (Real.log ((N : ℝ) / (y : ℝ)) / Real.log (y : ℝ)) +
          (c_hi - c_lo) * (Real.log ((N : ℝ) / (y : ℝ)) + 1) / Real.log (y : ℝ) := by
      ring
    linarith

end Erdos308Ws53SkipBound
