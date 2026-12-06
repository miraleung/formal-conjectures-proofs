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

/-!
# WS54 Mean Value Theorem & Gallagher Sobolev Lemma for Dirichlet Polynomials
-/

@[expose] public section

namespace Erdos1201.Ws54

/-- Dirichlet polynomial $\sum_{n \in [1, N]} a(n) n^{-it}$. -/
noncomputable def dirPoly (a : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))

/-- A finite set of real numbers is 1-well-spaced if distinct elements are at distance $\ge 1$. -/
def WellSpaced (W : Finset ℝ) : Prop :=
  ∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|

/- Section 1: Continuous Mean Value Theorem via Fejér Triangle Kernel -/

private lemma continuous_dirPoly (a : ℕ → ℂ) (N : ℕ) : Continuous (dirPoly a N) := by
  unfold dirPoly
  refine continuous_finsetSum _ fun n _ ↦ ?_
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)

private lemma norm_dirPoly_sq (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    ‖dirPoly a N t‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ((a m * starRingEnd ℂ (a n)).re *
            Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) -
          (a m * starRingEnd ℂ (a n)).im *
            Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) := by
  have hsq : ‖dirPoly a N t‖ ^ 2 = (dirPoly a N t * starRingEnd ℂ (dirPoly a N t)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq]
  unfold dirPoly
  rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp :
      a m * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) *
        starRingEnd ℂ (a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) =
      (a m * starRingEnd ℂ (a n)) *
        Complex.exp ((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) =
          (t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hmul :
        a m * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) *
          (starRingEnd ℂ (a n) * Complex.exp ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) =
        (a m * starRingEnd ℂ (a n)) *
          (Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) *
            Complex.exp ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) := by ring
    rw [hmul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]

private lemma integral_odd_symm {f : ℝ → ℝ} (L : ℝ) (hodd : ∀ t, f (-t) = -f t) :
    ∫ t in (-L)..L, f t = 0 := by
  have h1 : ∫ t in (-L)..L, f (-t) = ∫ t in (-L)..L, f t := by
    have h := intervalIntegral.integral_comp_neg (a := -L) (b := L) f
    simp only [neg_neg] at h
    exact h
  have h2 : ∫ t in (-L)..L, f (-t) = -(∫ t in (-L)..L, f t) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  linarith

private lemma integral_even_symm {f : ℝ → ℝ} (L : ℝ)
    (heven : ∀ t, f (-t) = f t) (hcont : Continuous f) :
    ∫ t in (-L)..L, f t = 2 * ∫ t in (0 : ℝ)..L, f t := by
  have hsplit : (∫ t in (-L)..(0 : ℝ), f t) + (∫ t in (0 : ℝ)..L, f t) = ∫ t in (-L)..L, f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hneg : ∫ t in (-L)..(0 : ℝ), f t = ∫ t in (0 : ℝ)..L, f t := by
    have h := intervalIntegral.integral_comp_neg (a := -L) (b := (0 : ℝ)) f
    simp only [neg_zero, neg_neg, heven] at h
    exact h
  linarith

private lemma fejer_sin_integral_zero (L α : ℝ) :
    ∫ t in (-L)..L, (1 - |t| / L) * Real.sin (α * t) = 0 := by
  refine integral_odd_symm L fun t ↦ ?_
  simp [abs_neg, Real.sin_neg]

private lemma fejer_cos_integral_zero (L : ℝ) (hL : 0 < L) :
    ∫ t in (-L)..L, (1 - |t| / L) * Real.cos (0 * t) = L := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - |t| / L) * Real.cos (0 * t)) :=
    (continuous_const.sub (continuous_abs.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [integral_even_symm L (fun t ↦ by simp [abs_neg]) hcont]
  have hcongr :
      ∫ t in (0 : ℝ)..L, (1 - |t| / L) * Real.cos (0 * t) =
        ∫ t in (0 : ℝ)..L, (1 - t / L) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hL.le] at ht
    simp [abs_of_nonneg ht.1]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / (2 * L)) (1 - t / L) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * L)) ((2 * t) / (2 * L)) t :=
      h2.div_const (2 * L)
    refine (h1.fun_sub h3).congr_deriv ?_
    field_simp [hL.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 - t / L) MeasureTheory.volume 0 L :=
    (continuous_const.sub (continuous_id.div_const L)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [hL.ne']
  ring

private lemma fejer_cos_integral_ne (L α : ℝ) (hL : 0 < L) (hα : α ≠ 0) :
    ∫ t in (-L)..L, (1 - |t| / L) * Real.cos (α * t) =
      2 * (1 - Real.cos (α * L)) / (L * α ^ 2) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - |t| / L) * Real.cos (α * t)) :=
    (continuous_const.sub (continuous_abs.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [integral_even_symm L (fun t ↦ by simp [abs_neg, Real.cos_neg]) hcont]
  have hcongr :
      ∫ t in (0 : ℝ)..L, (1 - |t| / L) * Real.cos (α * t) =
        ∫ t in (0 : ℝ)..L, (1 - t / L) * Real.cos (α * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hL.le] at ht
    simp [abs_of_nonneg ht.1]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt
        (fun x : ℝ ↦ (1 - x / L) * (Real.sin (α * x) / α) - Real.cos (α * x) / (L * α ^ 2))
        ((1 - t / L) * Real.cos (α * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x / L) (-(1 / L)) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const L)).congr_deriv ?_
      ring
    have hαt : HasDerivAt (fun x : ℝ ↦ α * x) α t := by
      simpa using ((hasDerivAt_id t).const_mul α)
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (α * x) / α) (Real.cos (α * t)) t := by
      refine ((hαt.sin).div_const α).congr_deriv ?_
      exact mul_div_cancel_right₀ (Real.cos (α * t)) hα
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (α * x) / (L * α ^ 2))
        (-Real.sin (α * t) * α / (L * α ^ 2)) t :=
      (hαt.cos).div_const (L * α ^ 2)
    refine ((hlin.fun_mul hsin).fun_sub hcos).congr_deriv ?_
    field_simp [hL.ne', hα]
    ring
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ (1 - t / L) * Real.cos (α * t)) MeasureTheory.volume 0 L :=
    ((continuous_const.sub (continuous_id.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_div, sub_zero, div_self hL.ne',
    sub_self, zero_mul]
  field_simp [hL.ne', hα]
  ring

private lemma abs_log_sub_ge {N m n : ℕ}
    (hm : m ∈ Finset.Icc 1 N) (hn : n ∈ Finset.Icc 1 N) :
    |(n : ℝ) - (m : ℝ)| / (N : ℝ) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hmpos : (0 : ℝ) < m := by positivity
  have hnpos : (0 : ℝ) < n := by positivity
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans hm1 hmN
    positivity
  have hlog_ge : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ (N : ℝ) →
      (b - a) / (N : ℝ) ≤ Real.log b - Real.log a := by
    intro a b ha hab hbN
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : Real.log (a / b) = Real.log a - Real.log b := Real.log_div ha.ne' hb.ne'
    have h3 : (b - a) / b ≤ Real.log b - Real.log a := by
      have : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
      linarith
    have h4 : (b - a) / (N : ℝ) ≤ (b - a) / b :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hb hbN
    linarith
  rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
  · have hstep := hlog_ge hmpos hmn (by exact_mod_cast hnN)
    rw [abs_of_nonneg (sub_nonneg.mpr hmn),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hmpos hmn))]
    exact hstep
  · have hstep := hlog_ge hnpos hnm (by exact_mod_cast hmN)
    rw [abs_sub_comm (n : ℝ) (m : ℝ), abs_sub_comm (Real.log (n : ℝ)) (Real.log (m : ℝ)),
      abs_of_nonneg (sub_nonneg.mpr hnm),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hnpos hnm))]
    exact hstep

private lemma sum_inv_sq_Icc_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have haux : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have hmpos : (0 : ℝ) < m := by positivity
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hdiff : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          have : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hmpos.ne', hm1pos.ne']
            ring
          rw [this]
          apply one_div_le_one_div_of_le (mul_pos hmpos hm1pos)
          nlinarith
        push_cast
        linarith
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hMpos : (0 : ℝ) < M := by positivity
    have hle := haux M hM1
    have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith

private lemma sum_inv_sub_sq_erase_le (N m : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).erase m, (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 4 := by
  have hsplit :
      (Finset.Icc 1 N).erase m =
        ((Finset.Icc 1 N).filter (· < m)) ∪ ((Finset.Icc 1 N).filter (m < ·)) := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_filter]
    omega
  have hdisj : Disjoint ((Finset.Icc 1 N).filter (· < m)) ((Finset.Icc 1 N).filter (m < ·)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft :
      ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 2 := by
    have hinj : Set.InjOn (fun n : ℕ ↦ m - n) ((Finset.Icc 1 N).filter (· < m) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
      dsimp only at hxy
      omega
    have hmaps :
        Set.MapsTo (fun n : ℕ ↦ m - n)
          ((Finset.Icc 1 N).filter (· < m) : Set ℕ) (Finset.Icc 1 m : Set ℕ) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      omega
    have hle :
        ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
      calc
        ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2
            = ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((m - n : ℕ) : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hlt : n < m := (Finset.mem_filter.mp hn).2
              rw [Nat.cast_sub hlt.le]
              ring
        _ = ∑ k ∈ ((Finset.Icc 1 N).filter (· < m)).image (fun n ↦ m - n),
              (1 : ℝ) / (k : ℝ) ^ 2 := by
              rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
        _ ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
              exact hmaps hn
    exact le_trans hle (sum_inv_sq_Icc_le m)
  have hright :
      ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 2 := by
    have hinj : Set.InjOn (fun n : ℕ ↦ n - m) ((Finset.Icc 1 N).filter (m < ·) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
      dsimp only at hxy
      omega
    have hmaps :
        Set.MapsTo (fun n : ℕ ↦ n - m)
          ((Finset.Icc 1 N).filter (m < ·) : Set ℕ) (Finset.Icc 1 N : Set ℕ) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      omega
    have hle :
        ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
      calc
        ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2
            = ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n - m : ℕ) : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hlt : m < n := (Finset.mem_filter.mp hn).2
              rw [Nat.cast_sub hlt.le]
        _ = ∑ k ∈ ((Finset.Icc 1 N).filter (m < ·)).image (fun n ↦ n - m),
              (1 : ℝ) / (k : ℝ) ^ 2 := by
              rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
        _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
              exact hmaps hn
    exact le_trans hle (sum_inv_sq_Icc_le N)
  linarith

/-- Continuous Mean Value Theorem for Dirichlet polynomials via the elementary Fejér
triangle kernel. -/
theorem dirichlet_mvt :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  refine ⟨20, by norm_num, fun T N a hT hN ↦ ?_⟩
  set T' : ℝ := max T (N : ℝ)
  have hT_le_T' : T ≤ T' := le_max_left T (N : ℝ)
  have hN_le_T' : (N : ℝ) ≤ T' := le_max_right T (N : ℝ)
  have hT'_pos : 0 < T' := lt_of_lt_of_le hT hT_le_T'
  have hN_pos : (0 : ℝ) < N := by positivity
  have hT'_le_sum : T' ≤ T + (N : ℝ) := max_le (by linarith) (by linarith)
  set L : ℝ := 2 * T'
  have hL_pos : 0 < L := by positivity
  have hcontD : Continuous (fun t : ℝ ↦ ‖dirPoly a N t‖ ^ 2) :=
    ((continuous_dirPoly a N).norm).pow 2
  have hcontW : Continuous (fun t : ℝ ↦ (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) :=
    (continuous_const.sub (continuous_abs.div_const L)).mul hcontD
  -- Step 1: Compare ∫_{-T}^T ‖D‖^2 to 2 * ∫_{-L}^L (1 - |t|/L) ‖D‖^2
  have hstep1 :
      ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2 ≤
        2 * ∫ t in (-L)..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 := by
    have hmono1 :
        ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2 ≤
          ∫ t in (-T)..T, 2 * ((1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcontD.intervalIntegrable _ _) ((continuous_const.mul hcontW).intervalIntegrable _ _) ?_
      intro t ht
      have habs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
      have hdiv : |t| / L ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp only [L]
        linarith
      have hsq : 0 ≤ ‖dirPoly a N t‖ ^ 2 := sq_nonneg _
      nlinarith
    have hnonnegW : ∀ t ∈ Set.Icc (-L) L, 0 ≤ (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 := by
      intro t ht
      have habs : |t| ≤ L := abs_le.mpr ⟨ht.1, ht.2⟩
      have hw : 0 ≤ 1 - |t| / L := by
        have : |t| / L ≤ 1 := (div_le_one hL_pos).mpr habs
        linarith
      exact mul_nonneg hw (sq_nonneg _)
    have hsplit1 :
        (∫ t in (-L)..(-T), (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) +
          (∫ t in (-T)..T, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) =
        ∫ t in (-L)..T, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcontW.intervalIntegrable _ _) (hcontW.intervalIntegrable _ _)
    have hsplit2 :
        (∫ t in (-L)..T, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) +
          (∫ t in T..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) =
        ∫ t in (-L)..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcontW.intervalIntegrable _ _) (hcontW.intervalIntegrable _ _)
    have hleft_nn : 0 ≤ ∫ t in (-L)..(-T), (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by dsimp only [L]; linarith) fun t ht ↦
        hnonnegW t ⟨ht.1, by dsimp only [L] at *; linarith [ht.2]⟩
    have hright_nn : 0 ≤ ∫ t in T..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by dsimp only [L]; linarith) fun t ht ↦
        hnonnegW t ⟨by dsimp only [L] at *; linarith [ht.1], ht.2⟩
    have hmono2 :
        ∫ t in (-T)..T, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 ≤
          ∫ t in (-L)..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 := by
      linarith
    rw [intervalIntegral.integral_const_mul] at hmono1
    linarith
  -- Step 2: Expand weighted integral into double sum over m, n ∈ Icc 1 N
  have hexpand :
      ∫ t in (-L)..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * starRingEnd ℂ (a n)).re *
            ∫ t in (-L)..L, (1 - |t| / L) *
              Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) := by
    have hfn :
        (fun t : ℝ ↦ (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) =
          fun t : ℝ ↦ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ((a m * starRingEnd ℂ (a n)).re *
                ((1 - |t| / L) * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) -
              (a m * starRingEnd ℂ (a n)).im *
                ((1 - |t| / L) * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) := by
      ext t
      rw [norm_dirPoly_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hfn]
    have hterm_cont : ∀ m n : ℕ,
        Continuous (fun t : ℝ ↦
          (a m * starRingEnd ℂ (a n)).re *
              ((1 - |t| / L) * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) -
            (a m * starRingEnd ℂ (a n)).im *
              ((1 - |t| / L) * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) := by
      intro m n
      have hw : Continuous (fun t : ℝ ↦ 1 - |t| / L) :=
        continuous_const.sub (continuous_abs.div_const L)
      exact (continuous_const.mul (hw.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).sub
        (continuous_const.mul (hw.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))))
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      (continuous_finsetSum _ fun n _ ↦ hterm_cont m n).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun n _ ↦ (hterm_cont m n).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hw : Continuous (fun t : ℝ ↦ 1 - |t| / L) :=
      continuous_const.sub (continuous_abs.div_const L)
    have hcos_int :
        IntervalIntegrable
          (fun t : ℝ ↦ (a m * starRingEnd ℂ (a n)).re *
            ((1 - |t| / L) * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)))
          MeasureTheory.volume (-L) L :=
      (continuous_const.mul (hw.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hsin_int :
        IntervalIntegrable
          (fun t : ℝ ↦ (a m * starRingEnd ℂ (a n)).im *
            ((1 - |t| / L) * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)))
          MeasureTheory.volume (-L) L :=
      (continuous_const.mul (hw.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hcos_int hsin_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      fejer_sin_integral_zero, mul_zero, sub_zero]
  -- Step 3: Split diagonal and off-diagonal terms and bound each
  have hdiag_off :
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (a m * starRingEnd ℂ (a n)).re *
          ∫ t in (-L)..L, (1 - |t| / L) *
            Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) ≤
        L * (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2) +
          (8 * (N : ℝ) ^ 2 / T') * (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2) := by
    have hsplit_diag :
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * starRingEnd ℂ (a n)).re *
            ∫ t in (-L)..L, (1 - |t| / L) *
              Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) =
          L * (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2) +
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
            (a m * starRingEnd ℂ (a n)).re *
              ∫ t in (-L)..L, (1 - |t| / L) *
                Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [← Finset.add_sum_erase _ _ hm]
      congr 1
      rw [sub_self, fejer_cos_integral_zero L hL_pos, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, mul_comm]
    rw [hsplit_diag]
    apply add_le_add le_rfl
    -- Bound each off-diagonal term
    have hoff_term : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ (Finset.Icc 1 N).erase m,
        (a m * starRingEnd ℂ (a n)).re *
            ∫ t in (-L)..L, (1 - |t| / L) *
              Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) ≤
          ((N : ℝ) ^ 2 / T') *
            ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / ((n : ℝ) - (m : ℝ)) ^ 2) := by
      intro m hm n hn
      have hne : n ≠ m := (Finset.mem_erase.mp hn).1
      have hnIcc : n ∈ Finset.Icc 1 N := (Finset.mem_erase.mp hn).2
      have hsub_ne : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have hlog_ge : |(n : ℝ) - (m : ℝ)| / (N : ℝ) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| :=
        abs_log_sub_ge hm hnIcc
      have hlog_pos : 0 < |Real.log (n : ℝ) - Real.log (m : ℝ)| :=
        lt_of_lt_of_le (div_pos (abs_pos.mpr hsub_ne) hN_pos) hlog_ge
      have hα_ne : Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := abs_pos.mp hlog_pos
      rw [fejer_cos_integral_ne L (Real.log (n : ℝ) - Real.log (m : ℝ)) hL_pos hα_ne]
      have hK_nn :
          0 ≤ 2 * (1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)) /
            (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2) := by
        apply div_nonneg
        · have := Real.cos_le_one ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)
          linarith
        · positivity
      have hK_le :
          2 * (1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)) /
            (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2) ≤
          2 * (N : ℝ) ^ 2 / (T' * ((n : ℝ) - (m : ℝ)) ^ 2) := by
        have hcos : 1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L) ≤ 2 := by
          have := Real.neg_one_le_cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)
          linarith
        have hsq_ge : ((n : ℝ) - (m : ℝ)) ^ 2 / (N : ℝ) ^ 2 ≤
            (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 := by
          have h := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hN_pos.le) hlog_ge 2
          simpa [div_pow, sq_abs] using h
        calc
          2 * (1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)) /
              (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2)
              ≤ 2 * 2 / (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2) := by
                apply div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ 2 * 2 / (L * (((n : ℝ) - (m : ℝ)) ^ 2 / (N : ℝ) ^ 2)) := by
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                exact mul_le_mul_of_nonneg_left hsq_ge hL_pos.le
          _ = 2 * (N : ℝ) ^ 2 / (T' * ((n : ℝ) - (m : ℝ)) ^ 2) := by
                dsimp only [L]
                field_simp [hT'_pos.ne', hsub_ne, hN_pos.ne']
      have hre_le : (a m * starRingEnd ℂ (a n)).re ≤ ‖a m‖ * ‖a n‖ := by
        calc
          (a m * starRingEnd ℂ (a n)).re ≤ ‖a m * starRingEnd ℂ (a n)‖ :=
            Complex.re_le_norm _
          _ = ‖a m‖ * ‖a n‖ := by simp
      have hamgm : 2 * (‖a m‖ * ‖a n‖) ≤ ‖a m‖ ^ 2 + ‖a n‖ ^ 2 := by
        nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
      calc
        (a m * starRingEnd ℂ (a n)).re *
            (2 * (1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)) /
              (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2))
            ≤ (‖a m‖ * ‖a n‖) *
              (2 * (1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)) /
                (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_right hre_le hK_nn
        _ ≤ (‖a m‖ * ‖a n‖) * (2 * (N : ℝ) ^ 2 / (T' * ((n : ℝ) - (m : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ = ((N : ℝ) ^ 2 / T') * ((2 * (‖a m‖ * ‖a n‖)) / ((n : ℝ) - (m : ℝ)) ^ 2) := by
              field_simp [hT'_pos.ne', hsub_ne]
        _ ≤ ((N : ℝ) ^ 2 / T') * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / ((n : ℝ) - (m : ℝ)) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact div_le_div_of_nonneg_right hamgm (sq_nonneg _)
    -- Sum off-diagonal bound over m and n ≠ m
    calc
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
          (a m * starRingEnd ℂ (a n)).re *
            ∫ t in (-L)..L, (1 - |t| / L) *
              Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)
          ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
              ((N : ℝ) ^ 2 / T') *
                ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / ((n : ℝ) - (m : ℝ)) ^ 2) :=
            Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ hoff_term m hm n hn
      _ = ((N : ℝ) ^ 2 / T') *
            (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
              ‖a m‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2 +
             ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
              ‖a n‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            ring
      _ = ((N : ℝ) ^ 2 / T') *
            (2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
              ‖a m‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2) := by
            congr 1
            have hswap :
                ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
                  ‖a n‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2 =
                ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
                  ‖a m‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2 := by
              have hfilter : ∀ f : ℕ → ℕ → ℝ,
                  ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m, f m n =
                    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if n = m then 0 else f m n := by
                intro f
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                rw [← Finset.add_sum_erase _ _ hm]
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun n hn ↦ ?_
                rw [ite_eq_right (Finset.mem_erase.mp hn).1]
              rw [hfilter, hfilter, Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
              by_cases hnm : n = m
              · simp [hnm]
              · have hmn : m ≠ n := Ne.symm hnm
                rw [ite_eq_right hnm, ite_eq_right hmn]
                congr 1
                ring
            rw [hswap, two_mul]
      _ ≤ ((N : ℝ) ^ 2 / T') * (2 * (4 * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m _ ↦ ?_
            calc
              ∑ n ∈ (Finset.Icc 1 N).erase m, ‖a m‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2
                  = ‖a m‖ ^ 2 *
                      ∑ n ∈ (Finset.Icc 1 N).erase m, (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun n _ ↦ ?_
                    ring
              _ ≤ ‖a m‖ ^ 2 * 4 :=
                    mul_le_mul_of_nonneg_left (sum_inv_sub_sq_erase_le N m) (sq_nonneg _)
              _ = 4 * ‖a m‖ ^ 2 := mul_comm _ _
      _ = (8 * (N : ℝ) ^ 2 / T') * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := by ring
  -- Step 4: Combine all inequalities
  have hS_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN2_div : (N : ℝ) ^ 2 / T' ≤ (N : ℝ) := by
    rw [div_le_iff₀ hT'_pos]
    nlinarith
  have hfinal_coeff : 2 * (L + 8 * (N : ℝ) ^ 2 / T') ≤ 20 * (T + (N : ℝ)) := by
    have h8 : 8 * (N : ℝ) ^ 2 / T' = 8 * ((N : ℝ) ^ 2 / T') := mul_div_assoc _ _ _
    dsimp only [L]
    linarith
  calc
    ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2
        ≤ 2 * ∫ t in (-L)..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 := hstep1
    _ ≤ 2 * (L * (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2) +
          (8 * (N : ℝ) ^ 2 / T') * (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2)) := by
          rw [hexpand]
          exact mul_le_mul_of_nonneg_left hdiag_off (by norm_num)
    _ = (2 * (L + 8 * (N : ℝ) ^ 2 / T')) * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := by ring
    _ ≤ (20 * (T + (N : ℝ))) * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfinal_coeff hS_nn

/- Section 2: Convenience Wrapper on [0, T] -/

/-- Continuous Mean Value Theorem for Dirichlet polynomials on $[0, T]$. -/
theorem dirichlet_mvt_zero_T :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hmvt⟩ := dirichlet_mvt
  refine ⟨C, hC, fun T N a hT hN ↦ ?_⟩
  have hcont : Continuous (fun t : ℝ ↦ ‖dirPoly a N t‖ ^ 2) :=
    ((continuous_dirPoly a N).norm).pow 2
  have hsplit :
      (∫ t in (-T)..(0 : ℝ), ‖dirPoly a N t‖ ^ 2) +
        (∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2) =
      ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hleft_nn : 0 ≤ ∫ t in (-T)..(0 : ℝ), ‖dirPoly a N t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  linarith [hmvt T N a hT hN]

/- Section 3: Gallagher 1D Sobolev Lemma on a Unit Interval -/

private lemma hasDerivAt_norm_sq_complex {F F' : ℝ → ℂ} {t : ℝ}
    (h : HasDerivAt F (F' t) t) :
    HasDerivAt (fun s : ℝ ↦ ‖F s‖ ^ 2) (2 * (F t * starRingEnd ℂ (F' t)).re) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ (F s).re) (F' t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have him : HasDerivAt (fun s : ℝ ↦ (F s).im) (F' t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hsum :
      HasDerivAt (fun s : ℝ ↦ (F s).re ^ 2 + (F s).im ^ 2)
        (2 * (F t).re * (F' t).re + 2 * (F t).im * (F' t).im) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (F s).re ^ 2) (2 * (F t).re ^ 1 * (F' t).re) t :=
      hre.pow 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (F s).im ^ 2) (2 * (F t).im ^ 1 * (F' t).im) t :=
      him.pow 2
    refine (h1.fun_add h2).congr_deriv ?_
    ring
  have hfn : (fun s : ℝ ↦ ‖F s‖ ^ 2) = fun s : ℝ ↦ (F s).re ^ 2 + (F s).im ^ 2 := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hfn]
  convert hsum using 1
  simp [Complex.mul_re]
  ring

/-- 1D Sobolev bound (Gallagher's lemma) on a unit interval $[a, a + 1]$. -/
theorem gallagher_sobolev {F F' : ℝ → ℂ} {a t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a (a + 1))
    (hderiv : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt F (F' t) t)
    (hcont : ContinuousOn F' (Set.Icc a (a + 1))) :
    ‖F t₀‖ ^ 2 ≤ 3 * (∫ t in a..(a + 1), ‖F t‖ ^ 2) + ∫ t in a..(a + 1), ‖F' t‖ ^ 2 := by
  have hF_cont : ContinuousOn F (Set.Icc a (a + 1)) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun t : ℝ ↦ 2 * (F t * starRingEnd ℂ (F' t)).re)
      (Set.Icc a (a + 1)) := by
    refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ?_)
    exact hF_cont.mul (Complex.continuous_conj.comp_continuousOn hcont)
  have hFsq_cont : ContinuousOn (fun t : ℝ ↦ ‖F t‖ ^ 2) (Set.Icc a (a + 1)) :=
    (continuous_norm.comp_continuousOn hF_cont).pow 2
  have hF'sq_cont : ContinuousOn (fun t : ℝ ↦ ‖F' t‖ ^ 2) (Set.Icc a (a + 1)) :=
    (continuous_norm.comp_continuousOn hcont).pow 2
  have hFsq_int : IntervalIntegrable (fun t : ℝ ↦ ‖F t‖ ^ 2) MeasureTheory.volume a (a + 1) :=
    hFsq_cont.intervalIntegrable_of_Icc (by linarith)
  have hF'sq_int : IntervalIntegrable (fun t : ℝ ↦ ‖F' t‖ ^ 2) MeasureTheory.volume a (a + 1) :=
    hF'sq_cont.intervalIntegrable_of_Icc (by linarith)
  -- Pointwise bound on |g'(u)| ≤ ‖F u‖^2 + ‖F' u‖^2
  have hg_bound : ∀ u : ℝ,
      |2 * (F u * starRingEnd ℂ (F' u)).re| ≤ ‖F u‖ ^ 2 + ‖F' u‖ ^ 2 := by
    intro u
    have hre : |(F u * starRingEnd ℂ (F' u)).re| ≤ ‖F u‖ * ‖F' u‖ := by
      calc
        |(F u * starRingEnd ℂ (F' u)).re| ≤ ‖F u * starRingEnd ℂ (F' u)‖ :=
          Complex.abs_re_le_norm _
        _ = ‖F u‖ * ‖F' u‖ := by simp
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (‖F u‖ - ‖F' u‖)]
  -- For every s ∈ [a, a + 1], ‖F t₀‖^2 ≤ ‖F s‖^2 + ∫_a^{a+1} (‖F u‖^2 + ‖F' u‖^2) du
  have hpt : ∀ s ∈ Set.Icc a (a + 1),
      ‖F t₀‖ ^ 2 ≤
        ‖F s‖ ^ 2 + ((∫ u in a..(a + 1), ‖F u‖ ^ 2) + ∫ u in a..(a + 1), ‖F' u‖ ^ 2) := by
    intro s hs
    have hsub_uIcc : Set.uIcc s t₀ ⊆ Set.Icc a (a + 1) :=
      Set.uIcc_subset_Icc hs ht₀
    have hg_int_st :
        IntervalIntegrable (fun u : ℝ ↦ 2 * (F u * starRingEnd ℂ (F' u)).re)
          MeasureTheory.volume s t₀ :=
      (hg_cont.mono hsub_uIcc).intervalIntegrable
    have hftc :
        ∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re = ‖F t₀‖ ^ 2 - ‖F s‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hasDerivAt_norm_sq_complex (hderiv u (hsub_uIcc hu))) hg_int_st
    -- Bound |∫_s^{t₀} g'| ≤ ∫_a^{a+1} (‖F‖^2 + ‖F'‖^2)
    have habs_int :
        |∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re| ≤
          (∫ u in a..(a + 1), ‖F u‖ ^ 2) + ∫ u in a..(a + 1), ‖F' u‖ ^ 2 := by
      have hsub_le : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ a + 1 →
          |∫ u in p..q, 2 * (F u * starRingEnd ℂ (F' u)).re| ≤
            ∫ u in a..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) := by
        intro p q hap hpq hqa
        have hpq_sub : Set.Icc p q ⊆ Set.Icc a (a + 1) :=
          fun u hu ↦ ⟨le_trans hap hu.1, le_trans hu.2 hqa⟩
        have hg_abs_int :
            IntervalIntegrable (fun u : ℝ ↦ |2 * (F u * starRingEnd ℂ (F' u)).re|)
              MeasureTheory.volume p q :=
          ((continuous_abs.comp_continuousOn (hg_cont.mono hpq_sub))).intervalIntegrable_of_Icc hpq
        have hsum_cont :
            ContinuousOn (fun u : ℝ ↦ ‖F u‖ ^ 2 + ‖F' u‖ ^ 2) (Set.Icc a (a + 1)) :=
          hFsq_cont.add hF'sq_cont
        have h1 :
            |∫ u in p..q, 2 * (F u * starRingEnd ℂ (F' u)).re| ≤
              ∫ u in p..q, |2 * (F u * starRingEnd ℂ (F' u)).re| :=
          intervalIntegral.abs_integral_le_integral_abs hpq
        have h2 :
            ∫ u in p..q, |2 * (F u * starRingEnd ℂ (F' u)).re| ≤
              ∫ u in p..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
          intervalIntegral.integral_mono_on hpq hg_abs_int
            ((hsum_cont.mono hpq_sub).intervalIntegrable_of_Icc hpq) (fun u _ ↦ hg_bound u)
        have h3 :
            ∫ u in p..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) ≤
              ∫ u in a..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) := by
          have ha_p :
              (∫ u in a..p, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) +
                (∫ u in p..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) =
              ∫ u in a..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_add_adjacent_intervals
              ((hsum_cont.mono (fun u hu ↦ ⟨hu.1, le_trans hu.2 (le_trans hpq hqa)⟩)).intervalIntegrable_of_Icc hap)
              ((hsum_cont.mono hpq_sub).intervalIntegrable_of_Icc hpq)
          have ha_q :
              (∫ u in a..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) +
                (∫ u in q..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) =
              ∫ u in a..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_add_adjacent_intervals
              ((hsum_cont.mono (fun u hu ↦ ⟨hu.1, le_trans hu.2 hqa⟩)).intervalIntegrable_of_Icc
                (le_trans hap hpq))
              ((hsum_cont.mono (fun u hu ↦ ⟨le_trans (le_trans hap hpq) hu.1, hu.2⟩)).intervalIntegrable_of_Icc hqa)
          have hnn1 : 0 ≤ ∫ u in a..p, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_nonneg hap fun _ _ ↦ by positivity
          have hnn2 : 0 ≤ ∫ u in q..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_nonneg hqa fun _ _ ↦ by positivity
          linarith
        exact le_trans h1 (le_trans h2 h3)
      rw [← intervalIntegral.integral_add hFsq_int hF'sq_int]
      rcases le_total s t₀ with hst | hts
      · exact hsub_le hs.1 hst ht₀.2
      · rw [intervalIntegral.integral_symm, abs_neg]
        exact hsub_le ht₀.1 hts hs.2
    have hle_abs : ∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re ≤
        |∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re| := le_abs_self _
    linarith
  -- Integrate s over [a, a + 1]
  have hint_mono :=
    intervalIntegral.integral_mono_on (a := a) (b := a + 1) (by linarith)
      intervalIntegrable_const
      (hFsq_int.add intervalIntegrable_const)
      hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hFsq_int intervalIntegrable_const,
    intervalIntegral.integral_const] at hint_mono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hint_mono
  have hFsq_nn : 0 ≤ ∫ t in a..(a + 1), ‖F t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  linarith

/- Section 4: Discrete Mean Value Theorem on 1-Well-Spaced Sets -/

private lemma hasDerivAt_dirPoly (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    HasDerivAt (dirPoly a N)
      (dirPoly (fun n ↦ -Complex.I * (Real.log (n : ℝ) : ℂ) * a n) N t) t := by
  unfold dirPoly
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 N)
    (A := fun n (s : ℝ) ↦ a n * Complex.exp (-(s : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
    (A' := fun n ↦ (-Complex.I * (Real.log (n : ℝ) : ℂ) * a n) *
      Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
    fun n _ ↦ by
      have harg :
          HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
            (-(1 : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt
        exact ((h1.neg).mul_const Complex.I).mul_const (Real.log (n : ℝ) : ℂ)
      have hexp := harg.cexp
      have hmul := hexp.const_mul (a n)
      exact hmul.congr_deriv (by ring)
  exact hsum

private lemma sum_integral_unit_intervals_le {f : ℝ → ℝ} {W : Finset ℝ} {T : ℝ}
    (hT : 0 ≤ T)
    (hf_cont : Continuous f) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hW : WellSpaced W) (hbound : ∀ t ∈ W, |t| ≤ T) :
    ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), f t ≤
      ∫ t in (-(T + 1))..(T + 1), f t := by
  have hcongr :
      ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), f t =
        ∑ t₀ ∈ W, ∫ t in Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2), f t := by
    refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
    exact intervalIntegral.integral_of_le (by linarith)
  rw [hcongr, intervalIntegral.integral_of_le (by linarith)]
  have hdisj :
      (W : Set ℝ).PairwiseDisjoint (fun t₀ : ℝ ↦ Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have hsep : 1 ≤ |t₁ - t₂| := hW t₁ ht₁ t₂ ht₂ hne
    rcases le_or_gt t₁ t₂ with hle | hgt
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsep
      linarith [hx₁.2, hx₂.1]
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hsep
      linarith [hx₂.2, hx₁.1]
  have hmeas : ∀ t₀ ∈ W, MeasurableSet (Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2)) :=
    fun _ _ ↦ measurableSet_Ioc
  have hint_each : ∀ t₀ ∈ W,
      MeasureTheory.IntegrableOn f (Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2)) MeasureTheory.volume :=
    fun t₀ _ ↦ (hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← MeasureTheory.integral_biUnion_finset W hmeas hdisj hint_each]
  have hsub :
      (⋃ t₀ ∈ W, Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2)) ⊆ Set.Ioc (-(T + 1)) (T + 1) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_Ioc] at hx ⊢
    rcases hx with ⟨t₀, ht₀, hx₁, hx₂⟩
    have ht₀_abs : -T ≤ t₀ ∧ t₀ ≤ T := abs_le.mp (hbound t₀ ht₀)
    exact ⟨by linarith, by linarith⟩
  exact MeasureTheory.setIntegral_mono_set
    ((hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall hf_nonneg)
    (Filter.Eventually.of_forall fun x hx ↦ hsub hx)

/-- Discrete Mean Value Theorem for Dirichlet polynomials on any 1-well-spaced finite set
$W \subset [-T, T]$. -/
theorem dirichlet_discrete_mvt :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (W : Finset ℝ),
      1 ≤ T → 1 ≤ N → WellSpaced W → (∀ t ∈ W, |t| ≤ T) →
      ∑ t ∈ W, ‖dirPoly a N t‖ ^ 2 ≤
        C * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨Cm, hCm, hmvt⟩ := dirichlet_mvt
  refine ⟨6 * Cm, by positivity, fun T N a W hT hN hW hbound ↦ ?_⟩
  set a' : ℕ → ℂ := fun n ↦ -Complex.I * (Real.log (n : ℝ) : ℂ) * a n
  -- Apply Gallagher Sobolev on [t₀ - 1/2, t₀ + 1/2] for each t₀ ∈ W
  have hpt : ∀ t₀ ∈ W,
      ‖dirPoly a N t₀‖ ^ 2 ≤
        3 * (∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a N t‖ ^ 2) +
          ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a' N t‖ ^ 2 := by
    intro t₀ _
    have hunit : (t₀ - 1 / 2) + 1 = t₀ + 1 / 2 := by ring
    have hsob := gallagher_sobolev (F := dirPoly a N) (F' := dirPoly a' N)
      (a := t₀ - 1 / 2) (t₀ := t₀)
      (by rw [hunit]; exact ⟨by linarith, by linarith⟩)
      (fun t _ ↦ hasDerivAt_dirPoly a N t)
      (continuous_dirPoly a' N).continuousOn
    rwa [hunit] at hsob
  have hsum_sob :
      ∑ t₀ ∈ W, ‖dirPoly a N t₀‖ ^ 2 ≤
        3 * (∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a N t‖ ^ 2) +
          ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a' N t‖ ^ 2 := by
    calc
      ∑ t₀ ∈ W, ‖dirPoly a N t₀‖ ^ 2
          ≤ ∑ t₀ ∈ W,
              (3 * (∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a N t‖ ^ 2) +
                ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a' N t‖ ^ 2) :=
            Finset.sum_le_sum hpt
      _ = 3 * (∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a N t‖ ^ 2) +
            ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a' N t‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hint1 :
      ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a N t‖ ^ 2 ≤
        ∫ t in (-(T + 1))..(T + 1), ‖dirPoly a N t‖ ^ 2 :=
    sum_integral_unit_intervals_le (by linarith)
      (((continuous_dirPoly a N).norm).pow 2) (fun _ ↦ sq_nonneg _) hW hbound
  have hint2 :
      ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a' N t‖ ^ 2 ≤
        ∫ t in (-(T + 1))..(T + 1), ‖dirPoly a' N t‖ ^ 2 :=
    sum_integral_unit_intervals_le (by linarith)
      (((continuous_dirPoly a' N).norm).pow 2) (fun _ ↦ sq_nonneg _) hW hbound
  have hmvt1 := hmvt (T + 1) N a (by linarith) hN
  have hmvt2 := hmvt (T + 1) N a' (by linarith) hN
  -- Bound ∑ ‖a' n‖^2 ≤ (log N)^2 * ∑ ‖a n‖^2
  have ha'_sum :
      ∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2 ≤
        (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) hnN
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hnorm : ‖a' n‖ ^ 2 = (Real.log (n : ℝ)) ^ 2 * ‖a n‖ ^ 2 := by
      dsimp only [a']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right hlog_sq (sq_nonneg _)
  have hS_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT1 : T + 1 + (N : ℝ) ≤ 2 * (T + (N : ℝ)) := by linarith
  have hCm_T1 : 0 ≤ Cm * (T + 1 + (N : ℝ)) := by positivity
  have hmvt2' :
      ∫ t in (-(T + 1))..(T + 1), ‖dirPoly a' N t‖ ^ 2 ≤
        Cm * (T + 1 + (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) :=
    le_trans hmvt2 (mul_le_mul_of_nonneg_left ha'_sum hCm_T1)
  have hlogN_sq_nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
  have hcomb :
      3 * (Cm * (T + 1 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
        Cm * (T + 1 + (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) ≤
      6 * Cm * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    have hcoeff :
        Cm * (T + 1 + (N : ℝ)) * (3 + (Real.log (N : ℝ)) ^ 2) ≤
          6 * Cm * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) := by
      have h1 : Cm * (T + 1 + (N : ℝ)) ≤ 2 * Cm * (T + (N : ℝ)) := by
        nlinarith
      have h2 : 3 + (Real.log (N : ℝ)) ^ 2 ≤ 3 * (1 + (Real.log (N : ℝ)) ^ 2) := by
        linarith
      calc
        Cm * (T + 1 + (N : ℝ)) * (3 + (Real.log (N : ℝ)) ^ 2)
            ≤ (2 * Cm * (T + (N : ℝ))) * (3 * (1 + (Real.log (N : ℝ)) ^ 2)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 6 * Cm * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) := by ring
    have heq :
        3 * (Cm * (T + 1 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
          Cm * (T + 1 + (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) =
        (Cm * (T + 1 + (N : ℝ)) * (3 + (Real.log (N : ℝ)) ^ 2)) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcoeff hS_nn
  linarith

end Erdos1201.Ws54
