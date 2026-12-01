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

public import OeisA190969Conjecture1.SplitSetup
public import Mathlib

/-!
# Explicit CM Endomorphisms, Palindromic Duality, and Reduced Endomorphisms
-/

@[expose] public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace OeisA190969

namespace Conjecture1Proof

open Polynomial Finset

namespace SplitCase

/- ## Module 3: Explicit CM Endomorphisms, Palindromic Duality, and Reduced `(N_π, D_π)` -/

section Module3

open Polynomial EtaRing

/- ### 3.1 Basic PowerSeries rescaling and polynomial differential/curve consequences -/

lemma algebraMap_K_ps (c : K) : algebraMap K (PowerSeries K) c = PowerSeries.C c := rfl

lemma V_ps_sq_rescale (γ : K) :
    PowerSeries.rescale γ V_ps ^ 2 =
      1 - PowerSeries.C (2 * x1K) * PowerSeries.rescale γ T_ps ^ 2 +
        PowerSeries.rescale γ T_ps ^ 4 := by
  have hr := congr_arg (PowerSeries.rescale γ) V_ps_sq
  simp only [map_pow, map_add, map_sub, map_one, map_mul, ps_rescale_C] at hr
  rw [← map_mul PowerSeries.C] at hr
  exact hr

lemma ps_rescale_mul (a b : K) (f : PowerSeries K) :
    PowerSeries.rescale a (PowerSeries.rescale b f) = PowerSeries.rescale (a * b) f := by
  refine PowerSeries.ext fun n => ?_
  simp only [PowerSeries.coeff_rescale, mul_pow]
  ring

lemma ps_rescale_aeval (a : K) (f : K[X]) (g : PowerSeries K) :
    PowerSeries.rescale a (Polynomial.aeval g f) =
      Polynomial.aeval (PowerSeries.rescale a g) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, algebraMap_K_ps, ps_rescale_C]

lemma T_ps_neg_rescale :
    PowerSeries.rescale (-1 : K) T_ps = -T_ps ∧
    PowerSeries.rescale (-1 : K) V_ps = V_ps := by
  have h0 : PowerSeries.coeff 0 (-T_ps) = 0 := by
    rw [map_neg, PowerSeries.coeff_zero_eq_constantCoeff]
    simp [T_ps, TV_zero]
  have hv0 : PowerSeries.coeff 0 V_ps = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [V_ps, TV_zero]
  have hcurve : V_ps ^ 2 = 1 - PowerSeries.C (2 * x1K) * (-T_ps) ^ 2 + (-T_ps) ^ 4 := by
    rw [neg_sq, show (-T_ps) ^ 4 = T_ps ^ 4 by ring]
    exact V_ps_sq
  have hderiv : psDeriv (-T_ps) = PowerSeries.C (-1 : K) * V_ps := by
    rw [psDeriv_neg, psDeriv_T_ps, map_neg, map_one]; ring
  have huniq := jacobi_ode_unique (-1 : K) (-T_ps) V_ps h0 hv0 hcurve hderiv
  exact ⟨huniq.1.symm, huniq.2.symm⟩

lemma V_ps_ne_zero : V_ps ≠ 0 := by
  intro h
  have h0 := congr_arg PowerSeries.constantCoeff h
  rw [V_ps_constantCoeff, map_zero] at h0
  exact one_ne_zero h0

lemma aeval_T_ps_P_K : Polynomial.aeval T_ps P_K = V_ps ^ 2 := by
  rw [V_ps_sq]
  simp only [P_K, map_add, map_sub, map_one, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, algebraMap_K_ps]

lemma aeval_T_ps_constantCoeff (f : K[X]) :
    PowerSeries.constantCoeff (Polynomial.aeval T_ps f) = f.eval 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
    cases n with
    | zero =>
      simp only [Polynomial.aeval_monomial, pow_zero, mul_one, Polynomial.eval_monomial]
      rfl
    | succ k =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero k),
        mul_zero, map_mul, map_pow, T_ps_constantCoeff]

lemma aeval_T_ps_coeff_one (f : K[X]) :
    PowerSeries.coeff 1 (Polynomial.aeval T_ps f) = f.coeff 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n c =>
    cases n with
    | zero =>
      simp only [Polynomial.aeval_monomial, pow_zero, mul_one, Polynomial.coeff_monomial,
        algebraMap_K_ps]
      simp
    | succ k =>
      cases k with
      | zero =>
        simp only [Polynomial.aeval_monomial, Polynomial.coeff_monomial, Nat.zero_add, pow_one,
          ↓reduceIte, algebraMap_K_ps, PowerSeries.coeff_C_mul, T_ps_coeff_one, mul_one]
      | succ m =>
        have hne : ¬ (m + 1 + 1 = 1) := by omega
        simp only [Polynomial.aeval_monomial, Polynomial.coeff_monomial, hne, ↓reduceIte,
          algebraMap_K_ps, PowerSeries.coeff_C_mul]
        have hpow : PowerSeries.coeff 1 (T_ps ^ (m + 1 + 1)) = 0 := by
          rw [pow_succ, ps_coeff_mul_eq]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
            Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, T_ps_constantCoeff,
            zero_pow (Nat.succ_ne_zero m), zero_mul, mul_zero, add_zero]
        rw [hpow, mul_zero]

lemma poly_coeff_one_of_aeval_eq {γ : K} {N D : K[X]}
    (h : Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D)
    (hD0 : D.eval 0 = 1) :
    N.coeff 1 = γ := by
  have h1 := congr_arg (PowerSeries.coeff 1) h
  rw [aeval_T_ps_coeff_one, ps_coeff_mul_eq] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff, T_ps_constantCoeff,
    PowerSeries.coeff_rescale, pow_zero, pow_one, T_ps_coeff_one, mul_one, mul_zero, zero_mul,
    aeval_T_ps_constantCoeff, hD0] at h1
  exact h1

lemma poly_diff_curve_of_aeval_eq {γ : K} {N D : K[X]}
    (h : Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) :
    (Polynomial.derivative N * D - N * Polynomial.derivative D) ^ 2 * P_K =
      C (γ ^ 2) * (D ^ 4 - C (2 * x1K) * N ^ 2 * D ^ 2 + N ^ 4) := by
  apply aeval_T_ps_injective
  have hd := congr_arg psDeriv h
  rw [psDeriv_aeval, psDeriv_mul, psDeriv_rescale, psDeriv_T_ps, psDeriv_aeval, psDeriv_T_ps] at hd
  have hW : Polynomial.aeval T_ps (Polynomial.derivative N * D - N * Polynomial.derivative D) * V_ps =
      PowerSeries.C γ * PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2 := by
    simp only [map_sub, map_mul]
    calc (Polynomial.aeval T_ps (Polynomial.derivative N) * Polynomial.aeval T_ps D -
            Polynomial.aeval T_ps N * Polynomial.aeval T_ps (Polynomial.derivative D)) * V_ps
        = (Polynomial.aeval T_ps (Polynomial.derivative N) * V_ps) * Polynomial.aeval T_ps D -
            Polynomial.aeval T_ps N * (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps) := by ring
      _ = (PowerSeries.C γ * PowerSeries.rescale γ V_ps * Polynomial.aeval T_ps D +
            PowerSeries.rescale γ T_ps * (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps)) *
              Polynomial.aeval T_ps D -
            (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) *
              (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps) := by rw [hd, h]
      _ = PowerSeries.C γ * PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2 := by ring
  have hv_sq := V_ps_sq_rescale γ
  have hW_sq := congr_arg (· ^ 2) hW
  simp only [mul_pow, map_mul, map_pow, map_add, map_sub, Polynomial.aeval_C, algebraMap_K_ps] at hW_sq ⊢
  rw [aeval_T_ps_P_K, ← map_mul PowerSeries.C (2 : K) x1K]
  calc (Polynomial.aeval T_ps (Polynomial.derivative N) * Polynomial.aeval T_ps D -
          Polynomial.aeval T_ps N * Polynomial.aeval T_ps (Polynomial.derivative D)) ^ 2 * V_ps ^ 2
      = (PowerSeries.C γ) ^ 2 * (PowerSeries.rescale γ V_ps) ^ 2 * (Polynomial.aeval T_ps D) ^ 4 := by
          linear_combination hW_sq
    _ = (PowerSeries.C γ) ^ 2 *
          ((Polynomial.aeval T_ps D) ^ 4 -
            PowerSeries.C (2 * x1K) * (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 2 *
              (Polynomial.aeval T_ps D) ^ 2 +
            (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 4) := by
          rw [hv_sq]; ring
    _ = (PowerSeries.C γ) ^ 2 *
          ((Polynomial.aeval T_ps D) ^ 4 -
            PowerSeries.C (2 * x1K) * (Polynomial.aeval T_ps N) ^ 2 * (Polynomial.aeval T_ps D) ^ 2 +
            (Polynomial.aeval T_ps N) ^ 4) := by rw [← h]

lemma poly_curve_of_odd_aeval {γ : K} {N D V : K[X]}
    (hN : Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D)
    (hV : V_ps * Polynomial.aeval T_ps V = PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2) :
    P_K * V ^ 2 = D ^ 4 - C (2 * x1K) * N ^ 2 * D ^ 2 + N ^ 4 := by
  apply aeval_T_ps_injective
  have hv_sq := V_ps_sq_rescale γ
  have hsq := congr_arg (· ^ 2) hV
  simp only [map_mul, map_pow, map_add, map_sub, Polynomial.aeval_C, algebraMap_K_ps]
  rw [aeval_T_ps_P_K, ← map_mul PowerSeries.C (2 : K) x1K]
  calc V_ps ^ 2 * Polynomial.aeval T_ps V ^ 2
      = (V_ps * Polynomial.aeval T_ps V) ^ 2 := by ring
    _ = PowerSeries.rescale γ V_ps ^ 2 * (Polynomial.aeval T_ps D) ^ 4 := by rw [hsq]; ring
    _ = (Polynomial.aeval T_ps D) ^ 4 -
          PowerSeries.C (2 * x1K) * (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 2 *
            (Polynomial.aeval T_ps D) ^ 2 +
          (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 4 := by rw [hv_sq]; ring
    _ = (Polynomial.aeval T_ps D) ^ 4 -
          PowerSeries.C (2 * x1K) * Polynomial.aeval T_ps N ^ 2 * Polynomial.aeval T_ps D ^ 2 +
          Polynomial.aeval T_ps N ^ 4 := by rw [← hN]

lemma poly_curve_of_even_aeval {γ : K} {N D V : K[X]}
    (hN : V_ps * Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D)
    (hV : Polynomial.aeval T_ps V = PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2) :
    V ^ 2 = D ^ 4 - C (2 * x1K) * P_K * N ^ 2 * D ^ 2 + P_K ^ 2 * N ^ 4 := by
  apply aeval_T_ps_injective
  have hv_sq := V_ps_sq_rescale γ
  have hsq := congr_arg (· ^ 2) hV
  simp only [map_mul, map_pow, map_add, map_sub, Polynomial.aeval_C, algebraMap_K_ps]
  rw [aeval_T_ps_P_K, ← map_mul PowerSeries.C (2 : K) x1K]
  calc Polynomial.aeval T_ps V ^ 2
      = PowerSeries.rescale γ V_ps ^ 2 * (Polynomial.aeval T_ps D) ^ 4 := by rw [hsq]; ring
    _ = (Polynomial.aeval T_ps D) ^ 4 -
          PowerSeries.C (2 * x1K) * (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 2 *
            (Polynomial.aeval T_ps D) ^ 2 +
          (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 4 := by rw [hv_sq]; ring
    _ = (Polynomial.aeval T_ps D) ^ 4 -
          PowerSeries.C (2 * x1K) * (V_ps * Polynomial.aeval T_ps N) ^ 2 *
            (Polynomial.aeval T_ps D) ^ 2 +
          (V_ps * Polynomial.aeval T_ps N) ^ 4 := by rw [← hN]
    _ = Polynomial.aeval T_ps D ^ 4 -
          PowerSeries.C (2 * x1K) * V_ps ^ 2 * Polynomial.aeval T_ps N ^ 2 *
            Polynomial.aeval T_ps D ^ 2 +
          (V_ps ^ 2) ^ 2 * Polynomial.aeval T_ps N ^ 4 := by ring

lemma poly_wronskian_of_odd_aeval {γ : K} {N D V : K[X]}
    (hN : Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D)
    (hV : V_ps * Polynomial.aeval T_ps V = PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2) :
    Polynomial.derivative N * D - N * Polynomial.derivative D = C γ * V := by
  apply aeval_T_ps_injective
  have hd := congr_arg psDeriv hN
  rw [psDeriv_aeval, psDeriv_mul, psDeriv_rescale, psDeriv_T_ps, psDeriv_aeval, psDeriv_T_ps] at hd
  have hmul : Polynomial.aeval T_ps (Polynomial.derivative N * D - N * Polynomial.derivative D) * V_ps =
      Polynomial.aeval T_ps (C γ * V) * V_ps := by
    simp only [map_sub, map_mul, Polynomial.aeval_C]
    have hC : algebraMap K (PowerSeries K) γ = PowerSeries.C γ := rfl
    rw [hC]
    calc (Polynomial.aeval T_ps (Polynomial.derivative N) * Polynomial.aeval T_ps D -
            Polynomial.aeval T_ps N * Polynomial.aeval T_ps (Polynomial.derivative D)) * V_ps
        = (Polynomial.aeval T_ps (Polynomial.derivative N) * V_ps) * Polynomial.aeval T_ps D -
            Polynomial.aeval T_ps N * (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps) := by ring
      _ = (PowerSeries.C γ * PowerSeries.rescale γ V_ps * Polynomial.aeval T_ps D +
            PowerSeries.rescale γ T_ps * (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps)) *
              Polynomial.aeval T_ps D -
            (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) *
              (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps) := by rw [hd, hN]
      _ = PowerSeries.C γ * (PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2) := by ring
      _ = PowerSeries.C γ * (V_ps * Polynomial.aeval T_ps V) := by rw [← hV]
      _ = PowerSeries.C γ * Polynomial.aeval T_ps V * V_ps := by ring
  exact mul_right_cancel₀ V_ps_ne_zero hmul

/- ### 3.2 Degree-`d` polynomial reversal `revDeg` -/

noncomputable def revDeg (d : ℕ) (f : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (d + 1), C (f.coeff (d - i)) * X ^ i

lemma revDeg_coeff (d : ℕ) (f : K[X]) (i : ℕ) :
    (revDeg d f).coeff i = if i ≤ d then f.coeff (d - i) else 0 := by
  simp only [revDeg, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i ≤ d
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]

lemma revDeg_natDegree_le (d : ℕ) (f : K[X]) : (revDeg d f).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [revDeg_coeff, if_neg (by omega)]

lemma revDeg_zero (d : ℕ) : revDeg d 0 = 0 := by
  refine Polynomial.ext fun i => ?_
  simp [revDeg_coeff]

lemma revDeg_add (d : ℕ) (f g : K[X]) : revDeg d (f + g) = revDeg d f + revDeg d g := by
  refine Polynomial.ext fun i => ?_
  simp only [Polynomial.coeff_add, revDeg_coeff]
  split_ifs <;> ring

lemma revDeg_neg (d : ℕ) (f : K[X]) : revDeg d (-f) = -revDeg d f := by
  refine Polynomial.ext fun i => ?_
  simp only [Polynomial.coeff_neg, revDeg_coeff]
  split_ifs <;> ring

lemma revDeg_sub (d : ℕ) (f g : K[X]) : revDeg d (f - g) = revDeg d f - revDeg d g := by
  rw [sub_eq_add_neg, revDeg_add, revDeg_neg, sub_eq_add_neg]

lemma revDeg_C_mul (d : ℕ) (c : K) (f : K[X]) : revDeg d (C c * f) = C c * revDeg d f := by
  refine Polynomial.ext fun i => ?_
  simp only [Polynomial.coeff_C_mul, revDeg_coeff]
  split_ifs <;> ring

lemma revDeg_sum {ι : Type*} (s : Finset ι) (d : ℕ) (F : ι → K[X]) :
    revDeg d (∑ x ∈ s, F x) = ∑ x ∈ s, revDeg d (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [revDeg_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, revDeg_add, ih]

lemma revDeg_shift {m r : ℕ} {f : K[X]} (hf : f.natDegree ≤ m) :
    revDeg (m + r) f = X ^ r * revDeg m f := by
  refine Polynomial.ext fun i => ?_
  rw [revDeg_coeff, Polynomial.coeff_X_pow_mul']
  by_cases hi : i ≤ m + r
  · rw [if_pos hi]
    by_cases hir : r ≤ i
    · rw [if_pos hir, revDeg_coeff, if_pos (by omega)]
      congr 1; omega
    · rw [if_neg hir]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [if_neg hi, if_pos (by omega), revDeg_coeff, if_neg (by omega)]

lemma revDeg_mul {d1 d2 : ℕ} {f g : K[X]} (hf : f.natDegree ≤ d1) (hg : g.natDegree ≤ d2) :
    revDeg (d1 + d2) (f * g) = revDeg d1 f * revDeg d2 g := by
  refine Polynomial.ext fun m => ?_
  rw [revDeg_coeff]
  by_cases hm : m ≤ d1 + d2
  · rw [if_pos hm, Polynomial.coeff_mul, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (revDeg d1 f).coeff a * (revDeg d2 g).coeff b)]
    let P1 : ℕ → Prop := fun a => a ≤ d1 ∧ d1 + d2 - m - a ≤ d2
    let P2 : ℕ → Prop := fun b => b ≤ d1 ∧ m - b ≤ d2
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d1 + d2 - m + 1)) P1]
    have h1 : ∑ a ∈ (Finset.range (d1 + d2 - m + 1)).filter (fun a => ¬ P1 a),
        f.coeff a * g.coeff (d1 + d2 - m - a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha
      by_cases ha1 : a ≤ d1
      · have ha2 : d2 < d1 + d2 - m - a := by simp only [P1] at ha; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega), zero_mul]
    rw [h1, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) P2]
    have h2 : ∑ b ∈ (Finset.range (m + 1)).filter (fun b => ¬ P2 b),
        (revDeg d1 f).coeff b * (revDeg d2 g).coeff (m - b) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_filter] at hb
      rw [revDeg_coeff, revDeg_coeff]
      by_cases hb1 : b ≤ d1
      · have hb2 : ¬ (m - b ≤ d2) := by simp only [P2] at hb; omega
        rw [if_pos hb1, if_neg hb2, mul_zero]
      · rw [if_neg hb1, zero_mul]
    rw [h2, add_zero]
    refine Finset.sum_nbij (fun a => d1 - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, P1, P2] at ha ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, P1] at ha hb
      dsimp only at hab
      omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, P2] at hb
      refine ⟨d1 - b, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, P1]
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, P1] at ha
      rw [revDeg_coeff, revDeg_coeff, if_pos (by omega), if_pos (by omega)]
      have heq1 : d1 - (d1 - a) = a := by omega
      have heq2 : d2 - (m - (d1 - a)) = d1 + d2 - m - a := by omega
      rw [heq1, heq2]
  · rw [if_neg hm]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Polynomial.natDegree_mul_le)
        (by have := revDeg_natDegree_le d1 f; have := revDeg_natDegree_le d2 g; omega))

lemma revDeg_pow {d : ℕ} {f : K[X]} (hf : f.natDegree ≤ d) :
    ∀ n : ℕ, revDeg (n * d) (f ^ n) = (revDeg d f) ^ n
  | 0 => by
    refine Polynomial.ext fun i => ?_
    cases i <;> simp [revDeg_coeff, Polynomial.coeff_one]
  | n + 1 => by
    rw [show (n + 1) * d = n * d + d by ring, pow_succ, pow_succ]
    have hfn : (f ^ n).natDegree ≤ n * d :=
      le_trans (Polynomial.natDegree_pow_le) (Nat.mul_le_mul_left n hf)
    rw [revDeg_mul hfn hf, revDeg_pow hf n]

lemma revDeg_revDeg {d : ℕ} {f : K[X]} (hf : f.natDegree ≤ d) :
    revDeg d (revDeg d f) = f := by
  refine Polynomial.ext fun i => ?_
  rw [revDeg_coeff]
  by_cases hi : i ≤ d
  · rw [if_pos hi, revDeg_coeff, if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hi]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma revDeg_succ_eq_X_mul {d : ℕ} {f g : K[X]} (hf : f.natDegree ≤ d + 1)
    (h : revDeg (d + 1) f = X * g) :
    f.natDegree ≤ d ∧ revDeg d f = g := by
  have hdeg : f.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases hn1 : n = d + 1
    · subst hn1
      have h0 := congr_arg (fun p : K[X] => p.coeff 0) h
      rw [revDeg_coeff, if_pos (Nat.zero_le _), Nat.sub_zero, Polynomial.coeff_X_mul_zero] at h0
      exact h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨hdeg, ?_⟩
  refine Polynomial.ext fun i => ?_
  have h1 := congr_arg (fun p : K[X] => p.coeff (i + 1)) h
  rw [revDeg_coeff, Polynomial.coeff_X_mul] at h1
  rw [revDeg_coeff]
  by_cases hi : i ≤ d
  · rw [if_pos hi]
    rw [if_pos (by omega)] at h1
    simpa [show d + 1 - (i + 1) = d - i by omega] using h1
  · rw [if_neg hi]
    rw [if_neg (by omega)] at h1
    exact h1

lemma revDeg_P_K : revDeg 4 P_K = P_K := by
  refine Polynomial.ext fun i => ?_
  rw [revDeg_coeff]
  have hP : ∀ k : ℕ, P_K.coeff k =
      if k = 0 then 1 else if k = 2 then -(2 * x1K) else if k = 4 then 1 else 0 := by
    intro k
    simp only [P_K, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> first | omega | ring
  by_cases hi : i ≤ 4
  · rw [if_pos hi, hP, hP]
    interval_cases i <;> simp
  · rw [if_neg hi, hP]
    have h0 : i ≠ 0 := by omega
    have h2 : i ≠ 2 := by omega
    have h4 : i ≠ 4 := by omega
    simp [h0, h2, h4]

lemma revDeg_wronskian {d : ℕ} (hd : 1 ≤ d) {f g : K[X]} {eps : K}
    (heps : eps ^ 2 = 1) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (hrev : revDeg d f = C eps * g) :
    (Polynomial.derivative f * g - f * Polynomial.derivative g).natDegree ≤ 2 * d - 2 ∧
    revDeg (2 * d - 2) (Polynomial.derivative f * g - f * Polynomial.derivative g) =
      Polynomial.derivative f * g - f * Polynomial.derivative g := by
  have hrev_g : revDeg d g = C eps * f := by
    have h := congr_arg (revDeg d) hrev
    rw [revDeg_revDeg hf, revDeg_C_mul] at h
    calc revDeg d g = C (eps ^ 2) * revDeg d g := by rw [heps, map_one, one_mul]
      _ = C eps * (C eps * revDeg d g) := by rw [map_pow, pow_two]; ring
      _ = C eps * f := by rw [← h]
  have hf_rev : ∀ j ≤ d, f.coeff (d - j) = eps * g.coeff j := by
    intro j hj
    have h := congr_arg (fun p : K[X] => p.coeff j) hrev
    rw [revDeg_coeff, if_pos hj, Polynomial.coeff_C_mul] at h
    exact h
  have hg_rev : ∀ j ≤ d, g.coeff (d - j) = eps * f.coeff j := by
    intro j hj
    have h := congr_arg (fun p : K[X] => p.coeff j) hrev_g
    rw [revDeg_coeff, if_pos hj, Polynomial.coeff_C_mul] at h
    exact h
  set W := Polynomial.derivative f * g - f * Polynomial.derivative g
  have hW_coeff : ∀ m : ℕ, W.coeff m =
      ∑ a ∈ Finset.range (m + 2),
        ((a : K) - ((m + 1 - a : ℕ) : K)) * f.coeff a * g.coeff (m + 1 - a) := by
    intro m
    simp only [W, Polynomial.coeff_sub, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (Polynomial.derivative f).coeff i * g.coeff j)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => f.coeff i * (Polynomial.derivative g).coeff j)]
    have hsum1 : ∑ i ∈ Finset.range (m + 1), (Polynomial.derivative f).coeff i * g.coeff (m - i) =
        ∑ a ∈ Finset.range (m + 2), (a : K) * f.coeff a * g.coeff (m + 1 - a) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_derivative]
      have hsub : m + 1 - (i + 1) = m - i := by omega
      rw [hsub]; push_cast; ring
    have hsum2 : ∑ i ∈ Finset.range (m + 1), f.coeff i * (Polynomial.derivative g).coeff (m - i) =
        ∑ a ∈ Finset.range (m + 2), ((m + 1 - a : ℕ) : K) * f.coeff a * g.coeff (m + 1 - a) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_derivative]
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      rw [hsub]; push_cast; ring
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hdeg : W.natDegree ≤ 2 * d - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hW_coeff]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_range] at ha
    by_cases ha1 : a ≤ d
    · by_cases ha2 : m + 1 - a ≤ d
      · have h_eq : a = m + 1 - a := by omega
        rw [← h_eq, sub_self, zero_mul, zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega), mul_zero, zero_mul]
  refine ⟨hdeg, ?_⟩
  refine Polynomial.ext fun m => ?_
  rw [revDeg_coeff]
  by_cases hm : m ≤ 2 * d - 2
  · rw [if_pos hm, hW_coeff, hW_coeff]
    set m' := 2 * d - 2 - m
    let Q1 : ℕ → Prop := fun a => a ≤ d ∧ m' + 1 - a ≤ d
    let Q2 : ℕ → Prop := fun a => a ≤ d ∧ m + 1 - a ≤ d
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m' + 2)) Q1]
    have hq1 : ∑ a ∈ (Finset.range (m' + 2)).filter (fun a => ¬ Q1 a),
        ((a : K) - ((m' + 1 - a : ℕ) : K)) * f.coeff a * g.coeff (m' + 1 - a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha
      by_cases ha1 : a ≤ d
      · have ha2 : d < m' + 1 - a := by simp only [Q1] at ha; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega), mul_zero, zero_mul]
    rw [hq1, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 2)) Q2]
    have hq2 : ∑ a ∈ (Finset.range (m + 2)).filter (fun a => ¬ Q2 a),
        ((a : K) - ((m + 1 - a : ℕ) : K)) * f.coeff a * g.coeff (m + 1 - a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha
      by_cases ha1 : a ≤ d
      · have ha2 : d < m + 1 - a := by simp only [Q2] at ha; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega), mul_zero, zero_mul]
    rw [hq2, add_zero]
    refine Finset.sum_nbij (fun a => d - (m' + 1 - a)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, Q1, Q2] at ha ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Q1] at ha hb
      dsimp only at hab
      omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Q2] at hb
      refine ⟨d - (m + 1 - b), ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Q1]
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, Q1] at ha
      set b := d - (m' + 1 - a)
      have hb_le : b ≤ d := by omega
      have hmb_eq : m + 1 - b = d - a := by omega
      have ha_eq : a = d - (m + 1 - b) := by omega
      have hma_eq : m' + 1 - a = d - b := by omega
      rw [hmb_eq, hma_eq]
      have h1 : f.coeff a = eps * g.coeff (d - a) := by
        have := hf_rev (d - a) (by omega)
        rw [show d - (d - a) = a by omega] at this
        exact this
      have h2 : g.coeff (d - b) = eps * f.coeff b := hg_rev b hb_le
      rw [h1, h2]
      have hcast1 : ((d - b : ℕ) : K) = (d : K) - (b : K) := Nat.cast_sub hb_le
      have hcast2 : ((d - a : ℕ) : K) = (d : K) - (a : K) := Nat.cast_sub ha.2.1
      rw [hcast1, hcast2]
      calc ((a : K) - ((d : K) - (b : K))) * (eps * g.coeff (d - a)) * (eps * f.coeff b)
          = (eps ^ 2) * (((b : K) - ((d : K) - (a : K))) * f.coeff b * g.coeff (d - a)) := by ring
        _ = ((b : K) - ((d : K) - (a : K))) * f.coeff b * g.coeff (d - a) := by rw [heps, one_mul]
  · rw [if_neg hm]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/- ### 3.3 Homogeneous evaluation `homEval` -/

noncomputable def homEval (f N D : K[X]) (d : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * N ^ i * D ^ (d - i)

lemma homEval_inS {f N D : K[X]} {d : ℕ}
    (hf : ∀ i, f.coeff i ∈ S) (hN : ∀ i, N.coeff i ∈ S) (hD : ∀ i, D.coeff i ∈ S) :
    ∀ i, (homEval f N D d).coeff i ∈ S := by
  intro i
  rw [homEval, Polynomial.finsetSum_coeff]
  refine S.sum_mem fun j _ => ?_
  have h1 : ∀ k, (C (f.coeff j) * N ^ j * D ^ (d - j)).coeff k ∈ S :=
    polyInS_mul (polyInS_mul (fun k => by
      rw [Polynomial.coeff_C]; split_ifs; exact hf j; exact S.zero_mem)
      (polyInS_pow hN j)) (polyInS_pow hD (d - j))
  exact h1 i

lemma homEval_eval_zero {f N D : K[X]} {d : ℕ} (hN0 : N.eval 0 = 0) (hD0 : D.eval 0 = 1) :
    (homEval f N D d).eval 0 = f.eval 0 := by
  simp only [homEval, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, hN0, hD0, one_pow, mul_one]
  rw [Finset.sum_eq_single 0]
  · simp [Polynomial.coeff_zero_eq_eval_zero]
  · intro j _ hj; rw [zero_pow hj, mul_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos d))

lemma homEval_natDegree_le {f N D : K[X]} {d k : ℕ}
    (hN : N.natDegree ≤ k) (hD : D.natDegree ≤ k) :
    (homEval f N D d).natDegree ≤ d * k := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  rw [Finset.mem_range] at hi
  calc (C (f.coeff i) * N ^ i * D ^ (d - i)).natDegree
      ≤ (C (f.coeff i) * N ^ i).natDegree + (D ^ (d - i)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((C (f.coeff i)).natDegree + (N ^ i).natDegree) + (D ^ (d - i)).natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ (0 + i * N.natDegree) + (d - i) * D.natDegree := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
          Polynomial.natDegree_pow_le
    _ ≤ i * k + (d - i) * k := by
        simp only [zero_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left i hN) (Nat.mul_le_mul_left (d - i) hD)
    _ = d * k := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]

lemma homEval_add (f g N D : K[X]) (d : ℕ) :
    homEval (f + g) N D d = homEval f N D d + homEval g N D d := by
  simp only [homEval, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

lemma homEval_C_mul (c : K) (f N D : K[X]) (d : ℕ) :
    homEval (C c * f) N D d = C c * homEval f N D d := by
  simp only [homEval, Polynomial.coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

lemma homEval_one (N D : K[X]) (d : ℕ) : homEval 1 N D d = D ^ d := by
  rw [homEval, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Polynomial.coeff_one, hi]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos d))

lemma homEval_mul {f g N D : K[X]} {d1 d2 : ℕ}
    (hf : f.natDegree ≤ d1) (hg : g.natDegree ≤ d2) :
    homEval (f * g) N D (d1 + d2) = homEval f N D d1 * homEval g N D d2 := by
  rw [homEval, homEval, homEval, Finset.sum_mul]
  conv_rhs => arg 2; ext i; rw [Finset.mul_sum]
  have h1 : ∀ n ∈ Finset.range (d1 + d2 + 1),
      C ((f * g).coeff n) * N ^ n * D ^ (d1 + d2 - n) =
        ∑ i ∈ Finset.range (d1 + 1), ∑ j ∈ Finset.range (d2 + 1),
          if i + j = n then
            C (f.coeff i) * N ^ i * D ^ (d1 - i) * (C (g.coeff j) * N ^ j * D ^ (d2 - j))
          else 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b)]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    have hinner : ∀ i ∈ Finset.range (d1 + 1),
        ∑ j ∈ Finset.range (d2 + 1),
          (if i + j = n then
            C (f.coeff i) * N ^ i * D ^ (d1 - i) * (C (g.coeff j) * N ^ j * D ^ (d2 - j))
          else 0) =
        if i ≤ n ∧ n - i ≤ d2 then
          C (f.coeff i * g.coeff (n - i)) * N ^ n * D ^ (d1 + d2 - n)
        else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hcond : i ≤ n ∧ n - i ≤ d2
      · rw [if_pos hcond, Finset.sum_eq_single (n - i)]
        · rw [if_pos (by omega), map_mul]
          have hNp : N ^ i * N ^ (n - i) = N ^ n := by rw [← pow_add]; congr 1; omega
          have hDp : D ^ (d1 - i) * D ^ (d2 - (n - i)) = D ^ (d1 + d2 - n) := by
            rw [← pow_add]; congr 1; omega
          calc C (f.coeff i) * N ^ i * D ^ (d1 - i) * (C (g.coeff (n - i)) * N ^ (n - i) * D ^ (d2 - (n - i)))
              = C (f.coeff i) * C (g.coeff (n - i)) * (N ^ i * N ^ (n - i)) *
                  (D ^ (d1 - i) * D ^ (d2 - (n - i))) := by ring
            _ = C (f.coeff i) * C (g.coeff (n - i)) * N ^ n * D ^ (d1 + d2 - n) := by rw [hNp, hDp]
        · intro j _ hne; rw [if_neg (by omega)]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hinner]
    let Q : ℕ → Prop := fun i => i ≤ d1 ∧ n - i ≤ d2
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Q]
    have hz1 : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ Q i),
        C (f.coeff i * g.coeff (n - i)) * N ^ n * D ^ (d1 + d2 - n) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      by_cases h1i : i ≤ d1
      · have h2i : d2 < n - i := by simp only [Q] at hi; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero, map_zero, zero_mul, zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega), zero_mul, map_zero, zero_mul, zero_mul]
    rw [hz1, add_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Q]
    omega
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Finset.sum_eq_single (i + j)]
  · rw [if_pos rfl]
  · intro n _ hne; rw [if_neg (Ne.symm hne)]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

lemma homEval_aeval {f N D : K[X]} {d : ℕ} {h : PowerSeries K}
    (hf : f.natDegree ≤ d)
    (hND : Polynomial.aeval T_ps N = h * Polynomial.aeval T_ps D) :
    Polynomial.aeval T_ps (homEval f N D d) =
      Polynomial.aeval h f * (Polynomial.aeval T_ps D) ^ d := by
  have hf_sum : f = ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range' f (d + 1) (by omega)]
    refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.C_mul_X_pow_eq_monomial]
  have haev := congr_arg (Polynomial.aeval h) hf_sum
  rw [haev]
  simp only [homEval, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [hND, mul_pow]
  have hpow : (Polynomial.aeval T_ps D) ^ i * (Polynomial.aeval T_ps D) ^ (d - i) =
      (Polynomial.aeval T_ps D) ^ d := by
    rw [← pow_add]; congr 1; omega
  calc algebraMap K (PowerSeries K) (f.coeff i) *
        (h ^ i * (Polynomial.aeval T_ps D) ^ i) * (Polynomial.aeval T_ps D) ^ (d - i)
      = algebraMap K (PowerSeries K) (f.coeff i) * h ^ i *
          ((Polynomial.aeval T_ps D) ^ i * (Polynomial.aeval T_ps D) ^ (d - i)) := by ring
    _ = algebraMap K (PowerSeries K) (f.coeff i) * h ^ i * (Polynomial.aeval T_ps D) ^ d := by
        rw [hpow]

lemma homEval_revDeg {f N D : K[X]} {d k : ℕ} {eps : K}
    (heps : eps ^ 2 = 1) (hN : N.natDegree ≤ k) (hD : D.natDegree ≤ k)
    (hrevN : revDeg k N = C eps * D) :
    revDeg (d * k) (homEval f N D d) = C (eps ^ d) * homEval (revDeg d f) N D d := by
  have hrevD : revDeg k D = C eps * N := by
    have h := congr_arg (revDeg k) hrevN
    rw [revDeg_revDeg hN, revDeg_C_mul] at h
    calc revDeg k D = C (eps ^ 2) * revDeg k D := by rw [heps, map_one, one_mul]
      _ = C eps * (C eps * revDeg k D) := by rw [map_pow, pow_two]; ring
      _ = C eps * N := by rw [← h]
  rw [homEval, revDeg_sum, homEval, Finset.mul_sum]
  refine Finset.sum_nbij (fun i => d - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp only at hab; omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨d - j, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_range]; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_assoc, revDeg_C_mul]
    have hdk : d * k = i * k + (d - i) * k := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have hNi : (N ^ i).natDegree ≤ i * k :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left i hN)
    have hDi : (D ^ (d - i)).natDegree ≤ (d - i) * k :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (d - i) hD)
    rw [hdk, revDeg_mul hNi hDi, revDeg_pow hN i, revDeg_pow hD (d - i), hrevN, hrevD]
    rw [revDeg_coeff, if_pos (by omega), show d - (d - i) = i by omega]
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
    have heps_mul : C (eps ^ i) * C (eps ^ (d - i)) = C (eps ^ d) := by
      rw [← map_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
    calc C (f.coeff i) * (C (eps ^ i) * D ^ i * (C (eps ^ (d - i)) * N ^ (d - i)))
        = (C (eps ^ i) * C (eps ^ (d - i))) * (C (f.coeff i) * N ^ (d - i) * D ^ i) := by ring
      _ = C (eps ^ d) * (C (f.coeff i) * N ^ (d - i) * D ^ i) := by rw [heps_mul]

lemma homEval_natDegree_exact {f N D : K[X]} {d k : ℕ}
    (hf : f.natDegree = d) (hf_ne : f ≠ 0)
    (hN : N.natDegree = k) (hD : D.natDegree < k) :
    (homEval f N D d).natDegree = d * k := by
  have hk_pos : 0 < k := by omega
  have hN_ne : N ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hlead_ne : f.coeff d ≠ 0 := by rw [← hf]; exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  rw [homEval, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  set rest := ∑ i ∈ Finset.range d, C (f.coeff i) * N ^ i * D ^ (d - i)
  set top := C (f.coeff d) * N ^ d
  have htop_deg : top.natDegree = d * k := by
    rw [Polynomial.natDegree_C_mul hlead_ne, Polynomial.natDegree_pow, hN]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [rest, Finset.range_zero, Finset.sum_empty, zero_add]
    exact htop_deg
  · have hrest_lt : rest.natDegree < d * k := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      have hle : (Finset.range d).fold max 0
          (Polynomial.natDegree ∘ fun i => C (f.coeff i) * N ^ i * D ^ (d - i)) ≤ d * k - 1 := by
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun i hi => ?_⟩
        rw [Finset.mem_range] at hi
        dsimp only [Function.comp_apply]
        calc (C (f.coeff i) * N ^ i * D ^ (d - i)).natDegree
            ≤ (C (f.coeff i) * N ^ i).natDegree + (D ^ (d - i)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((C (f.coeff i)).natDegree + (N ^ i).natDegree) + (D ^ (d - i)).natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ (0 + i * k) + (d - i) * (k - 1) := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add
                (Nat.add_le_add_left (le_trans Polynomial.natDegree_pow_le (by rw [hN])) _)
                (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ (by omega)))
          _ ≤ d * k - 1 := by
              have h1 : i * k + (d - i) * (k - 1) + (d - i) = d * k := by
                calc i * k + (d - i) * (k - 1) + (d - i)
                    = i * k + (d - i) * ((k - 1) + 1) := by ring
                  _ = i * k + (d - i) * k := by rw [Nat.sub_add_cancel hk_pos]
                  _ = (i + (d - i)) * k := by rw [Nat.add_mul]
                  _ = d * k := by rw [Nat.add_sub_of_le (by omega)]
              omega
      have hdk_pos : 0 < d * k := Nat.mul_pos (by omega) hk_pos
      omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega)]
    exact htop_deg

lemma homEval_coprime {f g N D : K[X]} {d : ℕ}
    (hfg : IsCoprime f g) (hND : IsCoprime N D)
    (hf : f.natDegree = d) (hf_ne : f ≠ 0) (hg : g.natDegree ≤ d) :
    IsCoprime (homEval f N D d) (homEval g N D d) := by
  classical
  set Nc := homEval f N D d
  set Dc := homEval g N D d
  set G := EuclideanDomain.gcd Nc Dc
  have hG_unit : IsUnit G := by
    by_contra hnot
    have hG_ne0 : G ≠ 0 := by
      intro h0
      have hNc0 : Nc = 0 := by
        have h1 : G ∣ Nc := EuclideanDomain.gcd_dvd_left Nc Dc
        rw [h0, zero_dvd_iff] at h1
        exact h1
      have hDc0 : Dc = 0 := by
        have h1 : G ∣ Dc := EuclideanDomain.gcd_dvd_right Nc Dc
        rw [h0, zero_dvd_iff] at h1
        exact h1
      obtain ⟨A, B, hAB⟩ := hfg
      set e := max A.natDegree B.natDegree
      have hbez : homEval A N D e * Nc + homEval B N D e * Dc = D ^ (e + d) := by
        rw [← homEval_mul (le_max_left _ _) (le_of_eq hf),
          ← homEval_mul (le_max_right _ _) hg, ← homEval_add, hAB, homEval_one]
      rw [hNc0, hDc0, mul_zero, mul_zero, add_zero] at hbez
      have hD0 : D = 0 := eq_zero_of_pow_eq_zero hbez.symm
      rw [hD0] at hND
      -- If D = 0 and IsCoprime N 0, then IsUnit N, and Nc = C (f.coeff d) * N^d ≠ 0!
      have htop : Nc = C (f.coeff d) * N ^ d := by
        simp only [Nc, homEval, hD0, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hzero : ∑ i ∈ Finset.range d, C (f.coeff i) * N ^ i * (0 : K[X]) ^ (d - i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [zero_pow (by omega), mul_zero]
        rw [hzero, zero_add]
      rw [htop] at hNc0
      have hlead_ne : f.coeff d ≠ 0 := by rw [← hf]; exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
      have hN_ne0 : N ≠ 0 := by
        intro hN0
        rw [hN0] at hND
        obtain ⟨u, v, huv⟩ := hND
        simp at huv
      have hne : C (f.coeff d) * N ^ d ≠ 0 :=
        mul_ne_zero (by rwa [Ne, Polynomial.C_eq_zero]) (pow_ne_zero d hN_ne0)
      exact hne hNc0
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot hG_ne0
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_Nc : q ∣ Nc := dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_left Nc Dc)
    have hq_Dc : q ∣ Dc := dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_right Nc Dc)
    obtain ⟨A, B, hAB⟩ := hfg
    set e := max A.natDegree B.natDegree
    have hbez : homEval A N D e * Nc + homEval B N D e * Dc = D ^ (e + d) := by
      rw [← homEval_mul (le_max_left _ _) (le_of_eq hf),
        ← homEval_mul (le_max_right _ _) hg, ← homEval_add, hAB, homEval_one]
    have hq_Dpow : q ∣ D ^ (e + d) := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hq_Nc _) (dvd_mul_of_dvd_right hq_Dc _)
    have hq_D : q ∣ D := hq_prime.dvd_of_dvd_pow hq_Dpow
    have hNc_split : Nc = C (f.coeff d) * N ^ d +
        D * ∑ i ∈ Finset.range d, C (f.coeff i) * N ^ i * D ^ (d - 1 - i) := by
      rw [show Nc = homEval f N D d from rfl, homEval, Finset.sum_range_succ, Nat.sub_self,
        pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hpow : D * D ^ (d - 1 - i) = D ^ (d - i) := by
        rw [← pow_succ']; congr 1; omega
      calc C (f.coeff i) * N ^ i * D ^ (d - i)
          = C (f.coeff i) * N ^ i * (D * D ^ (d - 1 - i)) := by rw [hpow]
        _ = D * (C (f.coeff i) * N ^ i * D ^ (d - 1 - i)) := by ring
    have hq_top : q ∣ C (f.coeff d) * N ^ d := by
      have h1 : C (f.coeff d) * N ^ d =
          Nc - D * ∑ i ∈ Finset.range d, C (f.coeff i) * N ^ i * D ^ (d - 1 - i) := by
        linear_combination -hNc_split
      rw [h1]
      exact dvd_sub hq_Nc (dvd_mul_of_dvd_left hq_D _)
    have hlead_ne : f.coeff d ≠ 0 := by rw [← hf]; exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have hq_Npow : q ∣ N ^ d := by
      obtain ⟨r, hr⟩ := hq_top
      refine ⟨C (f.coeff d)⁻¹ * r, ?_⟩
      calc N ^ d = C (f.coeff d)⁻¹ * (C (f.coeff d) * N ^ d) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlead_ne, map_one, one_mul]
        _ = C (f.coeff d)⁻¹ * (q * r) := by rw [hr]
        _ = q * (C (f.coeff d)⁻¹ * r) := by ring
    have hq_N : q ∣ N := hq_prime.dvd_of_dvd_pow hq_Npow
    obtain ⟨U, V, hUV⟩ := hND
    have hq_one : q ∣ 1 := by
      rw [← hUV]
      exact dvd_add (dvd_mul_of_dvd_right hq_N _) (dvd_mul_of_dvd_right hq_D _)
    exact hq_prime.not_isUnit (isUnit_of_dvd_one hq_one)
  obtain ⟨u, hu⟩ := hG_unit
  refine ⟨C (1 : K) * (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA Nc Dc,
    C (1 : K) * (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB Nc Dc, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab Nc Dc
  calc C (1 : K) * ↑u⁻¹ * EuclideanDomain.gcdA Nc Dc * Nc +
        C (1 : K) * ↑u⁻¹ * EuclideanDomain.gcdB Nc Dc * Dc
      = ↑u⁻¹ * (Nc * EuclideanDomain.gcdA Nc Dc + Dc * EuclideanDomain.gcdB Nc Dc) := by
          rw [map_one, one_mul]; ring
    _ = ↑u⁻¹ * G := by rw [← hbez]
    _ = ↑u⁻¹ * ↑u := by rw [hu]
    _ = 1 := Units.inv_mul u

/- ### 3.4 Explicit CM endomorphism `[s]` (`s^2 = -7`) -/

noncomputable def N_s : K[X] :=
  C Quad7.s * X - C Quad7.s * X ^ 3 + C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 5 - X ^ 7

noncomputable def D_s : K[X] :=
  1 - C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 2 + C Quad7.s * X ^ 4 - C Quad7.s * X ^ 6

noncomputable def V_s : K[X] :=
  1 + C (⟨1 / 2, 1 / 2⟩ : K) * X ^ 2 + C (⟨6, -5⟩ : K) * X ^ 4 +
    C (⟨-21 / 2, 23 / 2⟩ : K) * X ^ 6 + C (⟨6, -5⟩ : K) * X ^ 8 +
    C (⟨1 / 2, 1 / 2⟩ : K) * X ^ 10 + X ^ 12

lemma quad7_half_mem_S (a b : ℤ) : (⟨(a : ℚ) / 2, (b : ℚ) / 2⟩ : K) ∈ S := by
  refine ⟨1, ⟨a - b, 2 * b⟩, ?_⟩
  ext <;> simp [toK] <;> ring

lemma N_s_inS (i : ℕ) : N_s.coeff i ∈ S := by
  have hs : (Quad7.s : K) ∈ S := by
    have h : (Quad7.s : K) = toK ⟨-1, 2⟩ := by ext <;> simp [toK, Quad7.s]
    rw [h]; exact toK_mem_S _
  have hc5 : (⟨7 / 2, 1 / 2⟩ : K) ∈ S := by simpa using quad7_half_mem_S 7 1
  simp only [N_s, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  refine S.sub_mem (S.add_mem (S.sub_mem ?_ ?_) ?_) ?_
  · split_ifs <;> simp only [mul_one, mul_zero, hs, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hs, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc5, S.zero_mem]
  · split_ifs <;> simp only [S.one_mem, S.zero_mem]

lemma D_s_inS (i : ℕ) : D_s.coeff i ∈ S := by
  have hs : (Quad7.s : K) ∈ S := by
    have h : (Quad7.s : K) = toK ⟨-1, 2⟩ := by ext <;> simp [toK, Quad7.s]
    rw [h]; exact toK_mem_S _
  have hc2 : (⟨7 / 2, 1 / 2⟩ : K) ∈ S := by simpa using quad7_half_mem_S 7 1
  simp only [D_s, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine S.sub_mem (S.add_mem (S.sub_mem ?_ ?_) ?_) ?_
  · split_ifs <;> simp only [S.one_mem, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc2, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hs, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hs, S.zero_mem]

lemma V_s_inS (i : ℕ) : V_s.coeff i ∈ S := by
  have hc2 : (⟨1 / 2, 1 / 2⟩ : K) ∈ S := by simpa using quad7_half_mem_S 1 1
  have hc4 : (⟨6, -5⟩ : K) ∈ S := by
    have h : (⟨6, -5⟩ : K) = toK ⟨11, -10⟩ := by ext <;> simp [toK] <;> ring
    rw [h]; exact toK_mem_S _
  have hc6 : (⟨-21 / 2, 23 / 2⟩ : K) ∈ S := by simpa using quad7_half_mem_S (-21) 23
  simp only [V_s, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  refine S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · split_ifs <;> simp only [S.one_mem, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc2, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc4, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc6, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc4, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc2, S.zero_mem]
  · split_ifs <;> simp only [S.one_mem, S.zero_mem]

lemma N_s_eval_zero : N_s.eval 0 = 0 := by simp [N_s]
lemma D_s_eval_zero : D_s.eval 0 = 1 := by simp [D_s]
lemma V_s_eval_zero : V_s.eval 0 = 1 := by simp [V_s]

lemma N_s_natDegree_le : N_s.natDegree ≤ 7 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [N_s, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have h1 : 1 ≠ n := by omega
  have h3 : n ≠ 3 := by omega
  have h5 : n ≠ 5 := by omega
  have h7 : n ≠ 7 := by omega
  simp [h1, h3, h5, h7]

lemma D_s_natDegree_le : D_s.natDegree ≤ 6 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [D_s, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have h0 : n ≠ 0 := by omega
  have h2 : n ≠ 2 := by omega
  have h4 : n ≠ 4 := by omega
  have h6 : n ≠ 6 := by omega
  simp [h0, h2, h4, h6]

lemma V_s_natDegree_le : V_s.natDegree ≤ 12 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [V_s, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  have h0 : n ≠ 0 := by omega
  have h2 : n ≠ 2 := by omega
  have h4 : n ≠ 4 := by omega
  have h6 : n ≠ 6 := by omega
  have h8 : n ≠ 8 := by omega
  have h10 : n ≠ 10 := by omega
  have h12 : n ≠ 12 := by omega
  simp [h0, h2, h4, h6, h8, h10, h12]

lemma revDeg_N_s : revDeg 7 N_s = C (-1 : K) * D_s := by
  refine Polynomial.ext fun i => ?_
  rw [revDeg_coeff]
  have hN : ∀ k : ℕ, N_s.coeff k =
      if k = 1 then Quad7.s else if k = 3 then -Quad7.s
      else if k = 5 then ⟨7 / 2, 1 / 2⟩ else if k = 7 then -1 else 0 := by
    intro k
    simp only [N_s, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    split_ifs <;> first | omega | ring
  have hD : ∀ k : ℕ, (C (-1 : K) * D_s).coeff k =
      if k = 0 then -1 else if k = 2 then ⟨7 / 2, 1 / 2⟩
      else if k = 4 then -Quad7.s else if k = 6 then Quad7.s else 0 := by
    intro k
    simp only [D_s, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_X_pow]
    split_ifs <;> first | omega | ring
  by_cases hi : i ≤ 7
  · rw [if_pos hi, hN, hD]
    interval_cases i <;> simp
  · rw [if_neg hi, hD]
    have h0 : i ≠ 0 := by omega
    have h2 : i ≠ 2 := by omega
    have h4 : i ≠ 4 := by omega
    have h6 : i ≠ 6 := by omega
    simp [h0, h2, h4, h6]

lemma revDeg_V_s : revDeg 12 V_s = V_s := by
  refine Polynomial.ext fun i => ?_
  rw [revDeg_coeff]
  have hV : ∀ k : ℕ, V_s.coeff k =
      if k = 0 then 1 else if k = 2 then ⟨1 / 2, 1 / 2⟩
      else if k = 4 then ⟨6, -5⟩ else if k = 6 then ⟨-21 / 2, 23 / 2⟩
      else if k = 8 then ⟨6, -5⟩ else if k = 10 then ⟨1 / 2, 1 / 2⟩
      else if k = 12 then 1 else 0 := by
    intro k
    simp only [V_s, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs <;> first | omega | ring
  by_cases hi : i ≤ 12
  · rw [if_pos hi, hV, hV]
    interval_cases i <;> simp
  · rw [if_neg hi, hV]
    have h0 : i ≠ 0 := by omega
    have h2 : i ≠ 2 := by omega
    have h4 : i ≠ 4 := by omega
    have h6 : i ≠ 6 := by omega
    have h8 : i ≠ 8 := by omega
    have h10 : i ≠ 10 := by omega
    have h12 : i ≠ 12 := by omega
    simp [h0, h2, h4, h6, h8, h10, h12]

def ofBaseHom : ℚ →+* K where
  toFun := Quad7.ofBase
  map_one' := by ext <;> simp [Quad7.ofBase]
  map_mul' := fun a b => by ext <;> simp [Quad7.ofBase]
  map_zero' := by ext <;> simp [Quad7.ofBase]
  map_add' := fun a b => by ext <;> simp [Quad7.ofBase]

lemma mapQ_C (a : ℚ) : Polynomial.mapRingHom ofBaseHom (C a) = C (Quad7.ofBase a) := by
  change (C a).map ofBaseHom = C (ofBaseHom a)
  exact Polynomial.map_C ofBaseHom

lemma mapQ_X : Polynomial.mapRingHom ofBaseHom X = X := by
  change (X : ℚ[X]).map ofBaseHom = X
  exact Polynomial.map_X ofBaseHom

lemma nat_mul_C_rat (n : ℕ) (q : ℚ) (m : ℕ) (h : (n : ℚ) * q = m) :
    (n : ℚ[X]) * C q = (m : ℚ[X]) := by
  rw [← map_natCast C n, ← map_mul, h, map_natCast]

lemma C_quad7_split (a b : ℚ) :
    C (⟨a, b⟩ : K) = C (Quad7.ofBase a) + C (Quad7.ofBase b) * C Quad7.s := by
  rw [← map_mul, ← map_add]
  congr 1
  ext <;> simp [Quad7.ofBase, Quad7.s]

lemma poly_quad7_mul {a b c d cs : K[X]} (hcs : cs ^ 2 = -7) :
    (a + b * cs) * (c + d * cs) = (a * c - 7 * b * d) + (a * d + b * c) * cs := by
  linear_combination b * d * hcs

lemma poly_quad7_sq {a b cs : K[X]} (hcs : cs ^ 2 = -7) :
    (a + b * cs) ^ 2 = (a ^ 2 - 7 * b ^ 2) + (2 * a * b) * cs := by
  linear_combination b ^ 2 * hcs

lemma N_s_curve_eq :
    P_K * V_s ^ 2 = D_s ^ 4 - C (2 * x1K) * N_s ^ 2 * D_s ^ 2 + N_s ^ 4 := by
  set cs : K[X] := C Quad7.s
  have hcs : cs ^ 2 = -7 := by
    rw [show cs ^ 2 = C (Quad7.s ^ 2) from (map_pow C _ 2).symm, Quad7.s_sq]
    change C (⟨-7, 0⟩ : K) = -7
    have h : (⟨-7, 0⟩ : K) = (-7 : K) := by ext <;> simp
    rw [h, map_neg, map_ofNat]
  let mapQ : ℚ[X] →+* K[X] := Polynomial.mapRingHom ofBaseHom
  have hmapC : ∀ a b : ℚ, C (⟨a, b⟩ : K) = mapQ (C a) + mapQ (C b) * cs := fun a b => by
    rw [C_quad7_split, ← mapQ_C, ← mapQ_C]
  have hmapQ_X : mapQ X = X := mapQ_X
  have hP : P_K = mapQ (1 - C (15 / 8) * X ^ 2 + X ^ 4) + mapQ (-(C (3 / 8) * X ^ 2)) * cs := by
    have hx : (2 * x1K : K) = ⟨15 / 8, 3 / 8⟩ := by ext <;> simp [x1K] <;> norm_num
    simp only [P_K, hx, hmapC, map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    ring
  have hc2x : C (2 * x1K) = mapQ (C (15 / 8)) + mapQ (C (3 / 8)) * cs := by
    have hx : (2 * x1K : K) = ⟨15 / 8, 3 / 8⟩ := by ext <;> simp [x1K] <;> norm_num
    rw [hx, hmapC]
  have hN : N_s = mapQ (C (7 / 2) * X ^ 5 - X ^ 7) + mapQ (X - X ^ 3 + C (1 / 2) * X ^ 5) * cs := by
    change cs * X - cs * X ^ 3 + C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 5 - X ^ 7 = _
    rw [hmapC]
    simp only [map_add, map_sub, map_mul, map_pow, hmapQ_X]
    ring
  have hD : D_s = mapQ (1 - C (7 / 2) * X ^ 2) + mapQ (-(C (1 / 2) * X ^ 2) + X ^ 4 - X ^ 6) * cs := by
    change 1 - C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 2 + cs * X ^ 4 - cs * X ^ 6 = _
    rw [hmapC]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    ring
  have hV : V_s =
      mapQ (1 + C (1 / 2) * X ^ 2 + C 6 * X ^ 4 - C (21 / 2) * X ^ 6 + C 6 * X ^ 8 +
        C (1 / 2) * X ^ 10 + X ^ 12) +
      mapQ (C (1 / 2) * X ^ 2 - C 5 * X ^ 4 + C (23 / 2) * X ^ 6 - C 5 * X ^ 8 +
        C (1 / 2) * X ^ 10) * cs := by
    simp only [V_s, hmapC, map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    have hm21 : mapQ (C (-21 / 2 : ℚ)) = -mapQ (C (21 / 2)) := by rw [neg_div, map_neg, map_neg]
    rw [hm21]
    ring
  set P0 : ℚ[X] := 1 - C (15 / 8) * X ^ 2 + X ^ 4
  set P1 : ℚ[X] := -(C (3 / 8) * X ^ 2)
  set N0 : ℚ[X] := C (7 / 2) * X ^ 5 - X ^ 7
  set N1 : ℚ[X] := X - X ^ 3 + C (1 / 2) * X ^ 5
  set D0 : ℚ[X] := 1 - C (7 / 2) * X ^ 2
  set D1 : ℚ[X] := -(C (1 / 2) * X ^ 2) + X ^ 4 - X ^ 6
  set V0 : ℚ[X] := 1 + C (1 / 2) * X ^ 2 + C 6 * X ^ 4 - C (21 / 2) * X ^ 6 + C 6 * X ^ 8 +
    C (1 / 2) * X ^ 10 + X ^ 12
  set V1 : ℚ[X] := C (1 / 2) * X ^ 2 - C 5 * X ^ 4 + C (23 / 2) * X ^ 6 - C 5 * X ^ 8 +
    C (1 / 2) * X ^ 10
  have hV2 : V_s ^ 2 = mapQ (V0 ^ 2 - 7 * V1 ^ 2) + mapQ (2 * V0 * V1) * cs := by
    rw [hV, poly_quad7_sq hcs]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  have hPV2 : P_K * V_s ^ 2 =
      mapQ (P0 * (V0 ^ 2 - 7 * V1 ^ 2) - 7 * P1 * (2 * V0 * V1)) +
      mapQ (P0 * (2 * V0 * V1) + P1 * (V0 ^ 2 - 7 * V1 ^ 2)) * cs := by
    rw [hP, hV2, poly_quad7_mul hcs]
    simp only [map_add, map_sub, map_mul, map_ofNat]
  have hN2 : N_s ^ 2 = mapQ (N0 ^ 2 - 7 * N1 ^ 2) + mapQ (2 * N0 * N1) * cs := by
    rw [hN, poly_quad7_sq hcs]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  have hD2 : D_s ^ 2 = mapQ (D0 ^ 2 - 7 * D1 ^ 2) + mapQ (2 * D0 * D1) * cs := by
    rw [hD, poly_quad7_sq hcs]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  set N20 := N0 ^ 2 - 7 * N1 ^ 2
  set N21 := 2 * N0 * N1
  set D20 := D0 ^ 2 - 7 * D1 ^ 2
  set D21 := 2 * D0 * D1
  have hN4 : N_s ^ 4 = mapQ (N20 ^ 2 - 7 * N21 ^ 2) + mapQ (2 * N20 * N21) * cs := by
    rw [show N_s ^ 4 = (N_s ^ 2) ^ 2 by ring, hN2, poly_quad7_sq hcs]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  have hD4 : D_s ^ 4 = mapQ (D20 ^ 2 - 7 * D21 ^ 2) + mapQ (2 * D20 * D21) * cs := by
    rw [show D_s ^ 4 = (D_s ^ 2) ^ 2 by ring, hD2, poly_quad7_sq hcs]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  have hN2D2 : N_s ^ 2 * D_s ^ 2 =
      mapQ (N20 * D20 - 7 * N21 * D21) + mapQ (N20 * D21 + N21 * D20) * cs := by
    rw [hN2, hD2, poly_quad7_mul hcs]
    simp only [map_add, map_sub, map_mul, map_ofNat]
  have hcN2D2 : C (2 * x1K) * N_s ^ 2 * D_s ^ 2 =
      mapQ (C (15 / 8) * (N20 * D20 - 7 * N21 * D21) - 7 * C (3 / 8) * (N20 * D21 + N21 * D20)) +
      mapQ (C (15 / 8) * (N20 * D21 + N21 * D20) + C (3 / 8) * (N20 * D20 - 7 * N21 * D21)) * cs := by
    rw [mul_assoc, hc2x, hN2D2, poly_quad7_mul hcs]
    simp only [map_add, map_sub, map_mul, map_ofNat]
  rw [hPV2, hD4, hcN2D2, hN4]
  have h8c15 : (8 : ℚ[X]) * C (15 / 8 : ℚ) = 15 := nat_mul_C_rat 8 (15 / 8) 15 (by norm_num)
  have h8c3 : (8 : ℚ[X]) * C (3 / 8 : ℚ) = 3 := nat_mul_C_rat 8 (3 / 8) 3 (by norm_num)
  have h2c7 : (2 : ℚ[X]) * C (7 / 2 : ℚ) = 7 := nat_mul_C_rat 2 (7 / 2) 7 (by norm_num)
  have h2c1 : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := nat_mul_C_rat 2 (1 / 2) 1 (by norm_num)
  have h2c6 : (2 : ℚ[X]) * C (6 : ℚ) = 12 := nat_mul_C_rat 2 6 12 (by norm_num)
  have h2c21 : (2 : ℚ[X]) * C (21 / 2 : ℚ) = 21 := nat_mul_C_rat 2 (21 / 2) 21 (by norm_num)
  have h2c5 : (2 : ℚ[X]) * C (5 : ℚ) = 10 := nat_mul_C_rat 2 5 10 (by norm_num)
  have h2c23 : (2 : ℚ[X]) * C (23 / 2 : ℚ) = 23 := nat_mul_C_rat 2 (23 / 2) 23 (by norm_num)
  have h8P0 : (8 : ℚ[X]) * P0 = 8 - 15 * X ^ 2 + 8 * X ^ 4 := by
    simp only [P0, mul_add, mul_sub, mul_one, ← mul_assoc, h8c15]
  have h8P1 : (8 : ℚ[X]) * P1 = -(3 * X ^ 2) := by
    simp only [P1, mul_neg, ← mul_assoc, h8c3]
  have h2N0 : (2 : ℚ[X]) * N0 = 7 * X ^ 5 - 2 * X ^ 7 := by
    simp only [N0, mul_sub, ← mul_assoc, h2c7]
  have h2N1 : (2 : ℚ[X]) * N1 = 2 * X - 2 * X ^ 3 + X ^ 5 := by
    simp only [N1, mul_add, mul_sub, ← mul_assoc, h2c1, one_mul]
  have h2D0 : (2 : ℚ[X]) * D0 = 2 - 7 * X ^ 2 := by
    simp only [D0, mul_sub, mul_one, ← mul_assoc, h2c7]
  have h2D1 : (2 : ℚ[X]) * D1 = -X ^ 2 + 2 * X ^ 4 - 2 * X ^ 6 := by
    simp only [D1, mul_add, mul_sub, mul_neg, ← mul_assoc, h2c1, one_mul]
  have h2V0 : (2 : ℚ[X]) * V0 =
      2 + X ^ 2 + 12 * X ^ 4 - 21 * X ^ 6 + 12 * X ^ 8 + X ^ 10 + 2 * X ^ 12 := by
    simp only [V0, mul_add, mul_sub, mul_one, ← mul_assoc, h2c1, h2c6, h2c21, one_mul]
  have h2V1 : (2 : ℚ[X]) * V1 = X ^ 2 - 10 * X ^ 4 + 23 * X ^ 6 - 10 * X ^ 8 + X ^ 10 := by
    simp only [V1, mul_add, mul_sub, ← mul_assoc, h2c1, h2c5, h2c23, one_mul]
  have h128_ne : (128 : ℚ[X]) ≠ 0 := by
    rw [← map_ofNat C 128, Ne, Polynomial.C_eq_zero]; norm_num
  have hreal : P0 * (V0 ^ 2 - 7 * V1 ^ 2) - 7 * P1 * (2 * V0 * V1) =
      (D20 ^ 2 - 7 * D21 ^ 2) -
        (C (15 / 8) * (N20 * D20 - 7 * N21 * D21) - 7 * C (3 / 8) * (N20 * D21 + N21 * D20)) +
        (N20 ^ 2 - 7 * N21 ^ 2) := by
    apply mul_left_cancel₀ h128_ne
    have h4N20 : (4 : ℚ[X]) * N20 = (2 * N0) ^ 2 - 7 * (2 * N1) ^ 2 := by simp only [N20]; ring
    have h4N21 : (4 : ℚ[X]) * N21 = 2 * (2 * N0) * (2 * N1) := by simp only [N21]; ring
    have h4D20 : (4 : ℚ[X]) * D20 = (2 * D0) ^ 2 - 7 * (2 * D1) ^ 2 := by simp only [D20]; ring
    have h4D21 : (4 : ℚ[X]) * D21 = 2 * (2 * D0) * (2 * D1) := by simp only [D21]; ring
    have hL : 128 * (P0 * (V0 ^ 2 - 7 * V1 ^ 2) - 7 * P1 * (2 * V0 * V1)) =
        4 * ((8 * P0) * ((2 * V0) ^ 2 - 7 * (2 * V1) ^ 2) - 7 * (8 * P1) * (2 * (2 * V0) * (2 * V1))) := by ring
    have hR : 128 * ((D20 ^ 2 - 7 * D21 ^ 2) -
          (C (15 / 8) * (N20 * D20 - 7 * N21 * D21) - 7 * C (3 / 8) * (N20 * D21 + N21 * D20)) +
          (N20 ^ 2 - 7 * N21 ^ 2)) =
        8 * ((4 * D20) ^ 2 - 7 * (4 * D21) ^ 2) -
          ((8 * C (15 / 8)) * ((4 * N20) * (4 * D20) - 7 * (4 * N21) * (4 * D21)) -
            7 * (8 * C (3 / 8)) * ((4 * N20) * (4 * D21) + (4 * N21) * (4 * D20))) +
          8 * ((4 * N20) ^ 2 - 7 * (4 * N21) ^ 2) := by ring
    rw [hL, hR, h4N20, h4N21, h4D20, h4D21, h8P0, h8P1, h2N0, h2N1, h2D0, h2D1, h2V0, h2V1, h8c15, h8c3]
    ring
  have himag : P0 * (2 * V0 * V1) + P1 * (V0 ^ 2 - 7 * V1 ^ 2) =
      2 * D20 * D21 -
        (C (15 / 8) * (N20 * D21 + N21 * D20) + C (3 / 8) * (N20 * D20 - 7 * N21 * D21)) +
        2 * N20 * N21 := by
    apply mul_left_cancel₀ h128_ne
    have h4N20 : (4 : ℚ[X]) * N20 = (2 * N0) ^ 2 - 7 * (2 * N1) ^ 2 := by simp only [N20]; ring
    have h4N21 : (4 : ℚ[X]) * N21 = 2 * (2 * N0) * (2 * N1) := by simp only [N21]; ring
    have h4D20 : (4 : ℚ[X]) * D20 = (2 * D0) ^ 2 - 7 * (2 * D1) ^ 2 := by simp only [D20]; ring
    have h4D21 : (4 : ℚ[X]) * D21 = 2 * (2 * D0) * (2 * D1) := by simp only [D21]; ring
    have hL : 128 * (P0 * (2 * V0 * V1) + P1 * (V0 ^ 2 - 7 * V1 ^ 2)) =
        4 * ((8 * P0) * (2 * (2 * V0) * (2 * V1)) + (8 * P1) * ((2 * V0) ^ 2 - 7 * (2 * V1) ^ 2)) := by ring
    have hR : 128 * (2 * D20 * D21 -
          (C (15 / 8) * (N20 * D21 + N21 * D20) + C (3 / 8) * (N20 * D20 - 7 * N21 * D21)) +
          2 * N20 * N21) =
        8 * (2 * (4 * D20) * (4 * D21)) -
          ((8 * C (15 / 8)) * ((4 * N20) * (4 * D21) + (4 * N21) * (4 * D20)) +
            (8 * C (3 / 8)) * ((4 * N20) * (4 * D20) - 7 * (4 * N21) * (4 * D21))) +
          8 * (2 * (4 * N20) * (4 * N21)) := by ring
    rw [hL, hR, h4N20, h4N21, h4D20, h4D21, h8P0, h8P1, h2N0, h2N1, h2D0, h2D1, h2V0, h2V1, h8c15, h8c3]
    ring
  rw [hreal, himag]
  simp only [map_add, map_sub]
  ring

lemma N_s_deriv_eq :
    Polynomial.derivative N_s * D_s - N_s * Polynomial.derivative D_s = C Quad7.s * V_s := by
  set cs : K[X] := C Quad7.s
  have hcs : cs ^ 2 = -7 := by
    rw [show cs ^ 2 = C (Quad7.s ^ 2) from (map_pow C _ 2).symm, Quad7.s_sq]
    change C (⟨-7, 0⟩ : K) = -7
    have h : (⟨-7, 0⟩ : K) = (-7 : K) := by ext <;> simp
    rw [h, map_neg, map_ofNat]
  let mapQ : ℚ[X] →+* K[X] := Polynomial.mapRingHom ofBaseHom
  have hmapC : ∀ a b : ℚ, C (⟨a, b⟩ : K) = mapQ (C a) + mapQ (C b) * cs := fun a b => by
    rw [C_quad7_split, ← mapQ_C, ← mapQ_C]
  have hmapQ_X : mapQ X = X := mapQ_X
  have hN' : Polynomial.derivative N_s =
      cs - C (3 : K) * cs * X ^ 2 +
        C (⟨35 / 2, 5 / 2⟩ : K) * X ^ 4 - C (7 : K) * X ^ 6 := by
    have h5 : (5 : K) * (⟨7 / 2, 1 / 2⟩ : K) = ⟨35 / 2, 5 / 2⟩ := by ext <;> simp <;> norm_num
    simp only [N_s, Polynomial.derivative_sub, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_X, Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat]
    have h5' : C (⟨7 / 2, 1 / 2⟩ : K) * (C (5 : K) * X ^ 4) = C (⟨35 / 2, 5 / 2⟩ : K) * X ^ 4 := by
      rw [← mul_assoc, mul_comm (C _), ← map_mul, h5]
    change cs * 1 - cs * (C 3 * X ^ 2) + C (⟨7 / 2, 1 / 2⟩ : K) * (C 5 * X ^ 4) - C 7 * X ^ 6 = _
    rw [h5']; ring
  have hD' : Polynomial.derivative D_s =
      -(C (⟨7, 1⟩ : K) * X) + C (4 : K) * cs * X ^ 3 - C (6 : K) * cs * X ^ 5 := by
    have h2 : (2 : K) * (⟨7 / 2, 1 / 2⟩ : K) = ⟨7, 1⟩ := by
      ext
      · simp; norm_num
      · simp
    simp only [D_s, Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat]
    have h2' : C (⟨7 / 2, 1 / 2⟩ : K) * (C (2 : K) * X ^ 1) = C (⟨7, 1⟩ : K) * X := by
      rw [← mul_assoc, mul_comm (C _), ← map_mul, h2, pow_one]
    change 0 - C (⟨7 / 2, 1 / 2⟩ : K) * (C 2 * X ^ 1) + cs * (C 4 * X ^ 3) - cs * (C 6 * X ^ 5) = _
    rw [h2']; ring
  have hN_sp : N_s = mapQ (C (7 / 2) * X ^ 5 - X ^ 7) + mapQ (X - X ^ 3 + C (1 / 2) * X ^ 5) * cs := by
    change cs * X - cs * X ^ 3 + C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 5 - X ^ 7 = _
    rw [hmapC]
    simp only [map_add, map_sub, map_mul, map_pow, hmapQ_X]
    ring
  have hD_sp : D_s = mapQ (1 - C (7 / 2) * X ^ 2) + mapQ (-(C (1 / 2) * X ^ 2) + X ^ 4 - X ^ 6) * cs := by
    change 1 - C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 2 + cs * X ^ 4 - cs * X ^ 6 = _
    rw [hmapC]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    ring
  have hN'_sp : Polynomial.derivative N_s =
      mapQ (C (35 / 2) * X ^ 4 - C 7 * X ^ 6) + mapQ (1 - C 3 * X ^ 2 + C (5 / 2) * X ^ 4) * cs := by
    rw [hN', hmapC (35 / 2) (5 / 2)]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hmapQ_X]
    have h3 : mapQ (C (3 : ℚ)) = C (3 : K) := by rw [mapQ_C]; rfl
    have h7 : mapQ (C (7 : ℚ)) = C (7 : K) := by rw [mapQ_C]; rfl
    rw [h3, h7]; ring
  have hD'_sp : Polynomial.derivative D_s =
      mapQ (-(C 7 * X)) + mapQ (-X + C 4 * X ^ 3 - C 6 * X ^ 5) * cs := by
    rw [hD', hmapC 7 1]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    have h4 : mapQ (C (4 : ℚ)) = C (4 : K) := by rw [mapQ_C]; rfl
    have h6 : mapQ (C (6 : ℚ)) = C (6 : K) := by rw [mapQ_C]; rfl
    rw [h4, h6]; ring
  have hV_sp : V_s =
      mapQ (1 + C (1 / 2) * X ^ 2 + C 6 * X ^ 4 - C (21 / 2) * X ^ 6 + C 6 * X ^ 8 +
        C (1 / 2) * X ^ 10 + X ^ 12) +
      mapQ (C (1 / 2) * X ^ 2 - C 5 * X ^ 4 + C (23 / 2) * X ^ 6 - C 5 * X ^ 8 +
        C (1 / 2) * X ^ 10) * cs := by
    simp only [V_s, hmapC, map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    have hm21 : mapQ (C (-21 / 2 : ℚ)) = -mapQ (C (21 / 2)) := by rw [neg_div, map_neg, map_neg]
    rw [hm21]; ring
  set N0 : ℚ[X] := C (7 / 2) * X ^ 5 - X ^ 7
  set N1 : ℚ[X] := X - X ^ 3 + C (1 / 2) * X ^ 5
  set D0 : ℚ[X] := 1 - C (7 / 2) * X ^ 2
  set D1 : ℚ[X] := -(C (1 / 2) * X ^ 2) + X ^ 4 - X ^ 6
  set Np0 : ℚ[X] := C (35 / 2) * X ^ 4 - C 7 * X ^ 6
  set Np1 : ℚ[X] := 1 - C 3 * X ^ 2 + C (5 / 2) * X ^ 4
  set Dp0 : ℚ[X] := -(C 7 * X)
  set Dp1 : ℚ[X] := -X + C 4 * X ^ 3 - C 6 * X ^ 5
  set V0 : ℚ[X] := 1 + C (1 / 2) * X ^ 2 + C 6 * X ^ 4 - C (21 / 2) * X ^ 6 + C 6 * X ^ 8 +
    C (1 / 2) * X ^ 10 + X ^ 12
  set V1 : ℚ[X] := C (1 / 2) * X ^ 2 - C 5 * X ^ 4 + C (23 / 2) * X ^ 6 - C 5 * X ^ 8 +
    C (1 / 2) * X ^ 10
  rw [hN'_sp, hD'_sp, hD_sp, hN_sp, hV_sp]
  change (mapQ Np0 + mapQ Np1 * cs) * (mapQ D0 + mapQ D1 * cs) -
      (mapQ N0 + mapQ N1 * cs) * (mapQ Dp0 + mapQ Dp1 * cs) =
    cs * (mapQ V0 + mapQ V1 * cs)
  rw [poly_quad7_mul hcs, poly_quad7_mul hcs]
  have hrhs : cs * (mapQ V0 + mapQ V1 * cs) = mapQ (-7 * V1) + mapQ V0 * cs := by
    simp only [map_mul, map_neg, map_ofNat]
    linear_combination mapQ V1 * hcs
  rw [hrhs]
  have h2c7 : (2 : ℚ[X]) * C (7 / 2 : ℚ) = 7 := nat_mul_C_rat 2 (7 / 2) 7 (by norm_num)
  have h2c1 : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := nat_mul_C_rat 2 (1 / 2) 1 (by norm_num)
  have h2c35 : (2 : ℚ[X]) * C (35 / 2 : ℚ) = 35 := nat_mul_C_rat 2 (35 / 2) 35 (by norm_num)
  have h2c7i : (2 : ℚ[X]) * C (7 : ℚ) = 14 := nat_mul_C_rat 2 7 14 (by norm_num)
  have h2c3i : (2 : ℚ[X]) * C (3 : ℚ) = 6 := nat_mul_C_rat 2 3 6 (by norm_num)
  have h2c5h : (2 : ℚ[X]) * C (5 / 2 : ℚ) = 5 := nat_mul_C_rat 2 (5 / 2) 5 (by norm_num)
  have h2c4i : (2 : ℚ[X]) * C (4 : ℚ) = 8 := nat_mul_C_rat 2 4 8 (by norm_num)
  have h2c6i : (2 : ℚ[X]) * C (6 : ℚ) = 12 := nat_mul_C_rat 2 6 12 (by norm_num)
  have h2c21 : (2 : ℚ[X]) * C (21 / 2 : ℚ) = 21 := nat_mul_C_rat 2 (21 / 2) 21 (by norm_num)
  have h2c5i : (2 : ℚ[X]) * C (5 : ℚ) = 10 := nat_mul_C_rat 2 5 10 (by norm_num)
  have h2c23 : (2 : ℚ[X]) * C (23 / 2 : ℚ) = 23 := nat_mul_C_rat 2 (23 / 2) 23 (by norm_num)
  have h2N0 : (2 : ℚ[X]) * N0 = 7 * X ^ 5 - 2 * X ^ 7 := by
    simp only [N0, mul_sub, ← mul_assoc, h2c7]
  have h2N1 : (2 : ℚ[X]) * N1 = 2 * X - 2 * X ^ 3 + X ^ 5 := by
    simp only [N1, mul_add, mul_sub, ← mul_assoc, h2c1, one_mul]
  have h2D0 : (2 : ℚ[X]) * D0 = 2 - 7 * X ^ 2 := by
    simp only [D0, mul_sub, mul_one, ← mul_assoc, h2c7]
  have h2D1 : (2 : ℚ[X]) * D1 = -X ^ 2 + 2 * X ^ 4 - 2 * X ^ 6 := by
    simp only [D1, mul_add, mul_sub, mul_neg, ← mul_assoc, h2c1, one_mul]
  have h2Np0 : (2 : ℚ[X]) * Np0 = 35 * X ^ 4 - 14 * X ^ 6 := by
    simp only [Np0, mul_sub, ← mul_assoc, h2c35, h2c7i]
  have h2Np1 : (2 : ℚ[X]) * Np1 = 2 - 6 * X ^ 2 + 5 * X ^ 4 := by
    simp only [Np1, mul_add, mul_sub, mul_one, ← mul_assoc, h2c3i, h2c5h]
  have h2Dp0 : (2 : ℚ[X]) * Dp0 = -(14 * X) := by
    simp only [Dp0, mul_neg, ← mul_assoc, h2c7i]
  have h2Dp1 : (2 : ℚ[X]) * Dp1 = -(2 * X) + 8 * X ^ 3 - 12 * X ^ 5 := by
    simp only [Dp1, mul_add, mul_sub, mul_neg, ← mul_assoc, h2c4i, h2c6i]
  have h2V0 : (2 : ℚ[X]) * V0 =
      2 + X ^ 2 + 12 * X ^ 4 - 21 * X ^ 6 + 12 * X ^ 8 + X ^ 10 + 2 * X ^ 12 := by
    simp only [V0, mul_add, mul_sub, mul_one, ← mul_assoc, h2c1, h2c6i, h2c21, one_mul]
  have h2V1 : (2 : ℚ[X]) * V1 = X ^ 2 - 10 * X ^ 4 + 23 * X ^ 6 - 10 * X ^ 8 + X ^ 10 := by
    simp only [V1, mul_add, mul_sub, ← mul_assoc, h2c1, h2c5i, h2c23, one_mul]
  have h4_ne : (4 : ℚ[X]) ≠ 0 := by rw [← map_ofNat C 4, Ne, Polynomial.C_eq_zero]; norm_num
  have hreal : (Np0 * D0 - 7 * Np1 * D1) - (N0 * Dp0 - 7 * N1 * Dp1) = -7 * V1 := by
    apply mul_left_cancel₀ h4_ne
    have hL : 4 * ((Np0 * D0 - 7 * Np1 * D1) - (N0 * Dp0 - 7 * N1 * Dp1)) =
        ((2 * Np0) * (2 * D0) - 7 * (2 * Np1) * (2 * D1)) -
          ((2 * N0) * (2 * Dp0) - 7 * (2 * N1) * (2 * Dp1)) := by ring
    have hR : 4 * (-7 * V1) = -14 * (2 * V1) := by ring
    rw [hL, hR, h2Np0, h2Np1, h2D0, h2D1, h2N0, h2N1, h2Dp0, h2Dp1, h2V1]
    ring
  have himag : (Np0 * D1 + Np1 * D0) - (N0 * Dp1 + N1 * Dp0) = V0 := by
    apply mul_left_cancel₀ h4_ne
    have hL : 4 * ((Np0 * D1 + Np1 * D0) - (N0 * Dp1 + N1 * Dp0)) =
        ((2 * Np0) * (2 * D1) + (2 * Np1) * (2 * D0)) -
          ((2 * N0) * (2 * Dp1) + (2 * N1) * (2 * Dp0)) := by ring
    have hR : 4 * V0 = 2 * (2 * V0) := by ring
    rw [hL, hR, h2Np0, h2Np1, h2D0, h2D1, h2N0, h2N1, h2Dp0, h2Dp1, h2V0]
    ring
  have hsub1 : mapQ Np0 * mapQ D0 - 7 * mapQ Np1 * mapQ D1 -
      (mapQ N0 * mapQ Dp0 - 7 * mapQ N1 * mapQ Dp1) =
      mapQ ((Np0 * D0 - 7 * Np1 * D1) - (N0 * Dp0 - 7 * N1 * Dp1)) := by
    simp only [map_sub, map_mul, map_ofNat]
  have hsub2 : mapQ Np0 * mapQ D1 + mapQ Np1 * mapQ D0 -
      (mapQ N0 * mapQ Dp1 + mapQ N1 * mapQ Dp0) =
      mapQ ((Np0 * D1 + Np1 * D0) - (N0 * Dp1 + N1 * Dp0)) := by
    simp only [map_sub, map_add, map_mul]
  rw [← hreal, ← himag]
  linear_combination hsub1 + cs * hsub2

lemma N_s_aeval :
    Polynomial.aeval T_ps N_s = PowerSeries.rescale Quad7.s T_ps * Polynomial.aeval T_ps D_s ∧
    V_ps * Polynomial.aeval T_ps V_s =
      PowerSeries.rescale Quad7.s V_ps * (Polynomial.aeval T_ps D_s) ^ 2 := by
  set Ds := Polynomial.aeval T_ps D_s
  set Ns := Polynomial.aeval T_ps N_s
  set Vs := Polynomial.aeval T_ps V_s
  have hDs0 : PowerSeries.constantCoeff Ds = 1 := by rw [aeval_T_ps_constantCoeff, D_s_eval_zero]
  have hDu : IsUnit Ds := by rw [PowerSeries.isUnit_iff_constantCoeff, hDs0]; exact isUnit_one
  obtain ⟨uD, huD⟩ := hDu
  let invD : PowerSeries K := (uD⁻¹ : (PowerSeries K)ˣ)
  have hD_inv : Ds * invD = 1 := by rw [← huD]; exact Units.mul_inv uD
  have hinv_D : invD * Ds = 1 := by rw [mul_comm, hD_inv]
  have hinv0 : PowerSeries.constantCoeff invD = 1 := by
    have h0 := congr_arg PowerSeries.constantCoeff hD_inv
    simp only [map_mul, hDs0, one_mul, map_one] at h0; exact h0
  let H := Ns * invD
  let W := V_ps * Vs * invD ^ 2
  have hH0 : PowerSeries.coeff 0 H = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [H, Ns, aeval_T_ps_constantCoeff, N_s_eval_zero]
  have hW0 : PowerSeries.coeff 0 W = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [W, Vs, V_ps_constantCoeff, aeval_T_ps_constantCoeff, V_s_eval_zero, hinv0]
  have hcurve_num : V_ps ^ 2 * Vs ^ 2 =
      Ds ^ 4 - PowerSeries.C (2 * x1K) * Ns ^ 2 * Ds ^ 2 + Ns ^ 4 := by
    have h := congr_arg (Polynomial.aeval T_ps) N_s_curve_eq
    simp only [map_mul, map_pow, map_add, map_sub, Polynomial.aeval_C, algebraMap_K_ps] at h
    rw [aeval_T_ps_P_K, ← map_mul PowerSeries.C (2 : K) x1K] at h
    exact h
  have hcurve : W ^ 2 = 1 - PowerSeries.C (2 * x1K) * H ^ 2 + H ^ 4 := by
    have h4 := congr_arg (invD ^ 4 * ·) hcurve_num
    calc W ^ 2 = invD ^ 4 * (V_ps ^ 2 * Vs ^ 2) := by simp only [W]; ring
      _ = (invD * Ds) ^ 4 - PowerSeries.C (2 * x1K) * (Ns * invD) ^ 2 * (invD * Ds) ^ 2 +
            (Ns * invD) ^ 4 := by rw [h4]; ring
      _ = 1 - PowerSeries.C (2 * x1K) * H ^ 2 + H ^ 4 := by rw [hinv_D]; simp only [H]; ring
  have hderiv : psDeriv H = PowerSeries.C Quad7.s * W := by
    have hinv' : psDeriv invD = -(psDeriv Ds * invD ^ 2) := by
      have h0 := congr_arg psDeriv hD_inv
      rw [psDeriv_mul, psDeriv_one] at h0
      have h1 : Ds * (psDeriv invD + psDeriv Ds * invD ^ 2) = 0 := by
        calc Ds * (psDeriv invD + psDeriv Ds * invD ^ 2)
            = psDeriv Ds * invD + Ds * psDeriv invD + psDeriv Ds * invD * (Ds * invD - 1) := by ring
          _ = 0 := by rw [h0, hD_inv]; ring
      have h2 := congr_arg (invD * ·) h1
      rw [mul_zero, ← mul_assoc, hinv_D, one_mul] at h2
      linear_combination h2
    have hND' : psDeriv Ns * Ds - Ns * psDeriv Ds = PowerSeries.C Quad7.s * V_ps * Vs := by
      have h := congr_arg (Polynomial.aeval T_ps) N_s_deriv_eq
      simp only [map_sub, map_mul, Polynomial.aeval_C] at h
      have hC : algebraMap K (PowerSeries K) Quad7.s = PowerSeries.C Quad7.s := rfl
      rw [hC] at h
      simp only [Ns, Ds, psDeriv_aeval, psDeriv_T_ps]
      calc Polynomial.aeval T_ps (Polynomial.derivative N_s) * V_ps * Ds -
            Ns * (Polynomial.aeval T_ps (Polynomial.derivative D_s) * V_ps)
          = (Polynomial.aeval T_ps (Polynomial.derivative N_s) * Ds -
              Ns * Polynomial.aeval T_ps (Polynomial.derivative D_s)) * V_ps := by ring
        _ = PowerSeries.C Quad7.s * Vs * V_ps := by rw [h]
        _ = PowerSeries.C Quad7.s * V_ps * Vs := by ring
    rw [show H = Ns * invD from rfl, psDeriv_mul, hinv']
    calc psDeriv Ns * invD + Ns * -(psDeriv Ds * invD ^ 2)
        = (psDeriv Ns * (Ds * invD) - Ns * psDeriv Ds * invD) * invD := by rw [hD_inv]; ring
      _ = (psDeriv Ns * Ds - Ns * psDeriv Ds) * invD ^ 2 := by ring
      _ = PowerSeries.C Quad7.s * W := by rw [hND']; simp only [W]; ring
  obtain ⟨hHT, hWV⟩ := jacobi_ode_unique Quad7.s H W hH0 hW0 hcurve hderiv
  constructor
  · calc Ns = Ns * (invD * Ds) := by rw [hinv_D, mul_one]
      _ = H * Ds := by simp only [H]; ring
      _ = PowerSeries.rescale Quad7.s T_ps * Ds := by rw [hHT]
  · calc V_ps * Vs = (V_ps * Vs) * (invD * Ds) ^ 2 := by rw [hinv_D, one_pow, mul_one]
      _ = W * Ds ^ 2 := by simp only [W]; ring
      _ = PowerSeries.rescale Quad7.s V_ps * Ds ^ 2 := by rw [hWV]

/- ### 3.5 `JPoint`, `ValidJPoint`, Doubling, Addition, 1D Ladder, and Composition with `[s]` -/

structure JPoint where
  typ : Bool
  N : K[X]
  D : K[X]
  V : K[X]

structure ValidJPoint (γ : K) (d : ℕ) (eps : K) (pt : JPoint) : Prop where
  heps : eps ^ 2 = 1
  hN_inS : ∀ i, pt.N.coeff i ∈ S
  hD_inS : ∀ i, pt.D.coeff i ∈ S
  hV_inS : ∀ i, pt.V.coeff i ∈ S
  hN0 : pt.N.eval 0 = 0
  hD0 : pt.D.eval 0 = 1
  hV0 : pt.V.eval 0 = 1
  hdeg : if pt.typ then
      4 ≤ d ∧ Even d ∧ pt.D.natDegree ≤ d ∧ pt.N.natDegree ≤ d - 2 ∧ pt.V.natDegree ≤ 2 * d
    else
      1 ≤ d ∧ pt.N.natDegree ≤ d ∧ pt.D.natDegree ≤ d - 1 ∧ pt.V.natDegree ≤ 2 * d - 2
  hrev : if pt.typ then
      revDeg d pt.D = C eps * pt.D ∧ revDeg (d - 2) pt.N = C (-eps) * pt.N ∧ revDeg (2 * d) pt.V = pt.V
    else
      revDeg d pt.N = C eps * pt.D ∧ revDeg d pt.D = C eps * pt.N ∧ revDeg (2 * d - 2) pt.V = pt.V
  heval : if pt.typ then
      V_ps * Polynomial.aeval T_ps pt.N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps pt.D ∧
      Polynomial.aeval T_ps pt.V = PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps pt.D) ^ 2
    else
      Polynomial.aeval T_ps pt.N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps pt.D ∧
      V_ps * Polynomial.aeval T_ps pt.V = PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps pt.D) ^ 2

noncomputable def pt1 : JPoint := ⟨false, X, 1, 1⟩

lemma valid_pt1 : ValidJPoint 1 1 1 pt1 where
  heps := by ring
  hN_inS := fun i => by
    rw [pt1]; dsimp only; rw [Polynomial.coeff_X]; split_ifs; exact S.one_mem; exact S.zero_mem
  hD_inS := fun i => by
    rw [pt1]; dsimp only; rw [Polynomial.coeff_one]; split_ifs; exact S.one_mem; exact S.zero_mem
  hV_inS := fun i => by
    rw [pt1]; dsimp only; rw [Polynomial.coeff_one]; split_ifs; exact S.one_mem; exact S.zero_mem
  hN0 := by simp [pt1]
  hD0 := by simp [pt1]
  hV0 := by simp [pt1]
  hdeg := by simp [pt1]
  hrev := by
    simp only [pt1, Bool.false_eq_true, ↓reduceIte, map_one, one_mul, Nat.mul_one, Nat.sub_self]
    refine ⟨?_, ?_, ?_⟩
    · refine Polynomial.ext fun i => ?_; rw [revDeg_coeff, Polynomial.coeff_one]
      cases i with | zero => simp | succ k => simp [Polynomial.coeff_X]
    · refine Polynomial.ext fun i => ?_; rw [revDeg_coeff, Polynomial.coeff_X]
      cases i with
      | zero => simp [Polynomial.coeff_one]
      | succ k => cases k with | zero => simp [Polynomial.coeff_one] | succ m => simp [show ¬(m + 2 ≤ 1) by omega]
    · refine Polynomial.ext fun i => ?_; rw [revDeg_coeff, Polynomial.coeff_one]
      cases i <;> simp [Polynomial.coeff_one]
  heval := by simp [pt1, PowerSeries.rescale_one]

noncomputable def ptS : JPoint := ⟨false, N_s, D_s, V_s⟩

lemma valid_ptS : ValidJPoint Quad7.s 7 (-1) ptS where
  heps := by ring
  hN_inS := N_s_inS
  hD_inS := D_s_inS
  hV_inS := V_s_inS
  hN0 := N_s_eval_zero
  hD0 := D_s_eval_zero
  hV0 := V_s_eval_zero
  hdeg := by
    simp only [ptS, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, N_s_natDegree_le, D_s_natDegree_le, V_s_natDegree_le⟩
  hrev := by
    simp only [ptS, Bool.false_eq_true, ↓reduceIte]
    have hrevD : revDeg 7 D_s = C (-1 : K) * N_s := by
      have h := congr_arg (revDeg 7) revDeg_N_s
      rw [revDeg_revDeg N_s_natDegree_le, revDeg_C_mul] at h
      calc revDeg 7 D_s = C (-1 : K) * (C (-1 : K) * revDeg 7 D_s) := by
              rw [← mul_assoc, ← map_mul]; simp
        _ = C (-1 : K) * N_s := by rw [← h]
    exact ⟨revDeg_N_s, hrevD, revDeg_V_s⟩
  heval := by
    simp only [ptS, Bool.false_eq_true, ↓reduceIte]
    exact N_s_aeval

noncomputable def negJPoint (pt : JPoint) : JPoint := ⟨pt.typ, -pt.N, pt.D, pt.V⟩

lemma valid_negJPoint {γ : K} {d : ℕ} {eps : K} {pt : JPoint} (h : ValidJPoint γ d eps pt) :
    ValidJPoint (-γ) d (if pt.typ then eps else -eps) (negJPoint pt) := by
  have hresT : PowerSeries.rescale (-γ) T_ps = -PowerSeries.rescale γ T_ps := by
    rw [show -γ = γ * (-1) by ring, ← ps_rescale_mul, T_ps_neg_rescale.1, map_neg]
  have hresV : PowerSeries.rescale (-γ) V_ps = PowerSeries.rescale γ V_ps := by
    rw [show -γ = γ * (-1) by ring, ← ps_rescale_mul, T_ps_neg_rescale.2]
  cases htyp : pt.typ
  · have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, Bool.false_eq_true, ↓reduceIte] at hdeg hrev heval
    refine ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; linear_combination h.heps,
      polyInS_neg h.hN_inS, h.hD_inS, h.hV_inS,
      by simp [negJPoint, h.hN0], h.hD0, h.hV0, ?_, ?_, ?_⟩
    · simp only [negJPoint, htyp, Bool.false_eq_true, ↓reduceIte, Polynomial.natDegree_neg]
      exact hdeg
    · simp only [negJPoint, htyp, Bool.false_eq_true, ↓reduceIte, revDeg_neg, map_neg, neg_mul,
        mul_neg, neg_neg]
      exact ⟨by rw [hrev.1], by rw [hrev.2.1], hrev.2.2⟩
    · simp only [negJPoint, htyp, Bool.false_eq_true, ↓reduceIte, map_neg, hresT, hresV, neg_mul]
      exact ⟨by rw [heval.1], heval.2⟩
  · have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, ↓reduceIte] at hdeg hrev heval
    refine ⟨h.heps, polyInS_neg h.hN_inS, h.hD_inS, h.hV_inS,
      by simp [negJPoint, h.hN0], h.hD0, h.hV0, ?_, ?_, ?_⟩
    · simp only [negJPoint, htyp, ↓reduceIte, Polynomial.natDegree_neg]
      exact hdeg
    · simp only [negJPoint, htyp, ↓reduceIte, revDeg_neg, mul_neg]
      exact ⟨hrev.1, by rw [hrev.2.1], hrev.2.2⟩
    · simp only [negJPoint, htyp, ↓reduceIte, map_neg, mul_neg, hresT, hresV, neg_mul]
      exact ⟨by rw [heval.1], heval.2⟩

noncomputable def dblJPoint (pt : JPoint) : JPoint :=
  if pt.typ then
    ⟨true,
      C 2 * pt.N * pt.V * pt.D,
      pt.D ^ 4 - P_K ^ 2 * pt.N ^ 4,
      (pt.V ^ 2 - C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2) * (pt.D ^ 4 + P_K ^ 2 * pt.N ^ 4) +
        C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4⟩
  else
    ⟨true,
      C 2 * pt.N * pt.V * pt.D,
      pt.D ^ 4 - pt.N ^ 4,
      (P_K * pt.V ^ 2 - C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2) * (pt.D ^ 4 + pt.N ^ 4) +
        C 4 * pt.N ^ 4 * pt.D ^ 4⟩

lemma polyInS_C {c : K} (hc : c ∈ S) : ∀ i, (C c : K[X]).coeff i ∈ S := by
  intro i; rw [Polynomial.coeff_C]; split_ifs; exact hc; exact S.zero_mem

lemma valid_dblJPoint {γ : K} {d : ℕ} {eps : K} {pt : JPoint} (h : ValidJPoint γ d eps pt) :
    ValidJPoint (2 * γ) (4 * d) (if pt.typ then 1 else -1) (dblJPoint pt) := by
  have h2S : (2 : K) ∈ S := by rw [show (2 : K) = 1 + 1 by norm_num]; exact S.add_mem S.one_mem S.one_mem
  have h4S : (4 : K) ∈ S := by rw [show (4 : K) = 2 * 2 by norm_num]; exact S.mul_mem h2S h2S
  have h2xS : (2 * x1K : K) ∈ S := S.mul_mem h2S x1K_mem_S
  have hadd := jacobi_add_law γ γ
  have h2γ : γ + γ = 2 * γ := by ring
  rw [h2γ] at hadd
  cases htyp : pt.typ
  · -- Odd → Even
    have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, Bool.false_eq_true, ↓reduceIte] at hdeg hrev heval
    obtain ⟨hd1, hNd, hDd, hVd⟩ := hdeg
    obtain ⟨hrevN, hrevD, hrevV⟩ := hrev
    obtain ⟨hevalN, hevalV⟩ := heval
    have hDd' : pt.D.natDegree ≤ d := by omega
    have hdbl : dblJPoint pt =
        ⟨true, C 2 * pt.N * pt.V * pt.D, pt.D ^ 4 - pt.N ^ 4,
          (P_K * pt.V ^ 2 - C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2) * (pt.D ^ 4 + pt.N ^ 4) +
            C 4 * pt.N ^ 4 * pt.D ^ 4⟩ := by simp [dblJPoint, htyp]
    rw [hdbl]
    refine ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h2S) h.hN_inS) h.hV_inS) h.hD_inS
    · exact polyInS_sub (polyInS_pow h.hD_inS 4) (polyInS_pow h.hN_inS 4)
    · exact polyInS_add
        (polyInS_mul
          (polyInS_sub (polyInS_mul P_K_inS (polyInS_pow h.hV_inS 2))
            (polyInS_mul (polyInS_mul (polyInS_C h2xS) (polyInS_pow h.hN_inS 2))
              (polyInS_pow h.hD_inS 2)))
          (polyInS_add (polyInS_pow h.hD_inS 4) (polyInS_pow h.hN_inS 4)))
        (polyInS_mul (polyInS_mul (polyInS_C h4S) (polyInS_pow h.hN_inS 4))
          (polyInS_pow h.hD_inS 4))
    · simp [h.hN0]
    · simp [h.hD0, h.hN0]
    · simp [P_K_eval_zero, h.hV0, h.hN0, h.hD0]
    · simp only [↓reduceIte]
      refine ⟨by omega, ⟨2 * d, by omega⟩, ?_, ?_, ?_⟩
      · exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le
          (le_trans Polynomial.natDegree_pow_le (by omega))
          (le_trans Polynomial.natDegree_pow_le (by omega)))
      · calc (C 2 * pt.N * pt.V * pt.D).natDegree
            ≤ (C 2 * pt.N * pt.V).natDegree + pt.D.natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((C 2 * pt.N).natDegree + pt.V.natDegree) + pt.D.natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ (((C (2 : K)).natDegree + pt.N.natDegree) + pt.V.natDegree) + pt.D.natDegree :=
              Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
          _ ≤ 4 * d - 2 := by rw [Polynomial.natDegree_C]; omega
      · have hPV2_deg : (P_K * pt.V ^ 2).natDegree ≤ 4 * d := by
          calc (P_K * pt.V ^ 2).natDegree
              ≤ P_K.natDegree + (pt.V ^ 2).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 4 + 2 * pt.V.natDegree := by rw [P_K_natDegree]; exact Nat.add_le_add_left Polynomial.natDegree_pow_le _
            _ ≤ 4 * d := by omega
        have hND2_deg : (C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2).natDegree ≤ 4 * d := by
          calc (C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2).natDegree
              ≤ (C (2 * x1K) * pt.N ^ 2).natDegree + (pt.D ^ 2).natDegree := Polynomial.natDegree_mul_le
            _ ≤ ((C (2 * x1K)).natDegree + (pt.N ^ 2).natDegree) + (pt.D ^ 2).natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ ≤ (0 + 2 * pt.N.natDegree) + 2 * pt.D.natDegree := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
                  Polynomial.natDegree_pow_le
            _ ≤ 4 * d := by omega
        have hsum4_deg : (pt.D ^ 4 + pt.N ^ 4).natDegree ≤ 4 * d :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le
            (le_trans Polynomial.natDegree_pow_le (by omega))
            (le_trans Polynomial.natDegree_pow_le (by omega)))
        have h4ND_deg : (C 4 * pt.N ^ 4 * pt.D ^ 4).natDegree ≤ 8 * d := by
          calc (C 4 * pt.N ^ 4 * pt.D ^ 4).natDegree
              ≤ (C 4 * pt.N ^ 4).natDegree + (pt.D ^ 4).natDegree := Polynomial.natDegree_mul_le
            _ ≤ ((C (4 : K)).natDegree + (pt.N ^ 4).natDegree) + (pt.D ^ 4).natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ ≤ (0 + 4 * pt.N.natDegree) + 4 * pt.D.natDegree := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
                  Polynomial.natDegree_pow_le
            _ ≤ 8 * d := by omega
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
          (le_trans Polynomial.natDegree_mul_le (by
            have := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hPV2_deg hND2_deg); omega))
          (by omega))
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
      have he4 : eps ^ 4 = 1 := by calc eps ^ 4 = (eps ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h.heps, one_pow]
      have he2 : eps ^ 2 = 1 := h.heps
      refine ⟨?_, ?_, ?_⟩
      · rw [revDeg_sub, revDeg_pow hDd' 4, revDeg_pow hNd 4, hrevD, hrevN, mul_pow, mul_pow,
          ← map_pow, he4, map_one, one_mul, map_neg, map_one]
        ring
      · rw [show 4 * d - 2 = (d + (2 * d - 2)) + d by omega, mul_assoc (C 2), mul_assoc (C 2),
          revDeg_C_mul]
        have hNV_deg : (pt.N * pt.V).natDegree ≤ d + (2 * d - 2) :=
          le_trans Polynomial.natDegree_mul_le (by omega)
        rw [revDeg_mul hNV_deg hDd', revDeg_mul hNd hVd,
          hrevN, hrevV, hrevD, map_one, one_mul]
        calc C 2 * (C eps * pt.D * pt.V * (C eps * pt.N))
            = C (eps ^ 2) * (C 2 * (pt.N * pt.V * pt.D)) := by rw [map_pow]; ring
          _ = C 2 * (pt.N * pt.V * pt.D) := by rw [he2, map_one, one_mul]
      · have hPV2_rev : revDeg (4 * d) (P_K * pt.V ^ 2) = P_K * pt.V ^ 2 := by
          rw [show 4 * d = 4 + 2 * (2 * d - 2) by omega]
          rw [revDeg_mul (le_of_eq P_K_natDegree)
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hVd))]
          rw [revDeg_P_K, revDeg_pow hVd 2, hrevV]
        have hND2_rev : revDeg (4 * d) (C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2) =
            C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2 := by
          rw [mul_assoc, revDeg_C_mul, show 4 * d = 2 * d + 2 * d by omega]
          rw [revDeg_mul (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hNd))
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hDd'))]
          rw [revDeg_pow hNd 2, revDeg_pow hDd' 2, hrevN, hrevD, mul_pow, mul_pow, ← map_pow, he2,
            map_one, one_mul]
          ring
        have hsum4_rev : revDeg (4 * d) (pt.D ^ 4 + pt.N ^ 4) = pt.D ^ 4 + pt.N ^ 4 := by
          rw [revDeg_add, revDeg_pow hDd' 4, revDeg_pow hNd 4, hrevD, hrevN, mul_pow, mul_pow,
            ← map_pow, he4, map_one]
          ring
        have h4ND_rev : revDeg (8 * d) (C 4 * pt.N ^ 4 * pt.D ^ 4) = C 4 * pt.N ^ 4 * pt.D ^ 4 := by
          rw [mul_assoc, revDeg_C_mul, show 8 * d = 4 * d + 4 * d by omega]
          rw [revDeg_mul (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 4 hNd))
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 4 hDd'))]
          rw [revDeg_pow hNd 4, revDeg_pow hDd' 4, hrevN, hrevD, mul_pow, mul_pow, ← map_pow, he4,
            map_one, one_mul]
          ring
        have hL_deg : (P_K * pt.V ^ 2 - C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2).natDegree ≤ 4 * d := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · exact le_trans Polynomial.natDegree_mul_le
              (by rw [P_K_natDegree]; have := Polynomial.natDegree_pow_le (p := pt.V) (n := 2); omega)
          · exact le_trans Polynomial.natDegree_mul_le (by
              have h1 := Polynomial.natDegree_mul_le (p := C (2 * x1K)) (q := pt.N ^ 2)
              have h2 := Polynomial.natDegree_pow_le (p := pt.N) (n := 2)
              have h3 := Polynomial.natDegree_pow_le (p := pt.D) (n := 2)
              rw [Polynomial.natDegree_C] at h1; omega)
        have hR_deg : (pt.D ^ 4 + pt.N ^ 4).natDegree ≤ 4 * d :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le
            (le_trans Polynomial.natDegree_pow_le (by omega))
            (le_trans Polynomial.natDegree_pow_le (by omega)))
        rw [show 2 * (4 * d) = 8 * d by omega, revDeg_add, h4ND_rev,
          show 8 * d = 4 * d + 4 * d by omega, revDeg_mul hL_deg hR_deg, revDeg_sub,
          hPV2_rev, hND2_rev, hsum4_rev]
    · simp only [↓reduceIte]
      set t1 := PowerSeries.rescale γ T_ps
      set v1 := PowerSeries.rescale γ V_ps
      set aN := Polynomial.aeval T_ps pt.N
      set aD := Polynomial.aeval T_ps pt.D
      set aV := Polynomial.aeval T_ps pt.V
      have hC2 : algebraMap K (PowerSeries K) (2 : K) = (2 : PowerSeries K) := by
        rw [map_ofNat]
      have hC4 : algebraMap K (PowerSeries K) (4 : K) = (4 : PowerSeries K) := by
        rw [map_ofNat]
      have hC2x : algebraMap K (PowerSeries K) (2 * x1K) = PowerSeries.C (2 * x1K) := rfl
      have h2ps : PowerSeries.C (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
      constructor
      · simp only [map_mul, map_sub, map_pow, Polynomial.aeval_C, hC2]
        calc V_ps * (2 * aN * aV * aD)
            = (2 * (t1 * aD) * (v1 * aD ^ 2)) * aD := by rw [← hevalN, ← hevalV]; ring
          _ = (t1 * v1 + t1 * v1) * aD ^ 4 := by ring
          _ = (PowerSeries.rescale (2 * γ) T_ps * (1 - t1 ^ 2 * t1 ^ 2)) * aD ^ 4 := by rw [hadd.1]
          _ = PowerSeries.rescale (2 * γ) T_ps * (aD ^ 4 - (t1 * aD) ^ 4) := by ring
          _ = PowerSeries.rescale (2 * γ) T_ps * (aD ^ 4 - aN ^ 4) := by rw [← hevalN]
      · simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, hC4, algebraMap_K_ps, aeval_T_ps_P_K]
        rw [← map_mul PowerSeries.C (2 : K) x1K]
        calc (V_ps ^ 2 * aV ^ 2 - PowerSeries.C (2 * x1K) * aN ^ 2 * aD ^ 2) * (aD ^ 4 + aN ^ 4) +
              4 * aN ^ 4 * aD ^ 4
            = ((V_ps * aV) ^ 2 - PowerSeries.C (2 * x1K) * aN ^ 2 * aD ^ 2) * (aD ^ 4 + aN ^ 4) +
                4 * aN ^ 4 * aD ^ 4 := by ring
          _ = ((v1 * aD ^ 2) ^ 2 - PowerSeries.C (2 * x1K) * (t1 * aD) ^ 2 * aD ^ 2) *
                (aD ^ 4 + (t1 * aD) ^ 4) + 4 * (t1 * aD) ^ 4 * aD ^ 4 := by rw [hevalV, hevalN]
          _ = ((v1 * v1 - PowerSeries.C (2 * x1K) * t1 * t1) * (1 + t1 ^ 2 * t1 ^ 2) +
                PowerSeries.C 2 * t1 * t1 * (t1 ^ 2 + t1 ^ 2)) * aD ^ 8 := by rw [h2ps]; ring
          _ = (PowerSeries.rescale (2 * γ) V_ps * (1 - t1 ^ 2 * t1 ^ 2) ^ 2) * aD ^ 8 := by
                rw [hadd.2]
          _ = PowerSeries.rescale (2 * γ) V_ps * (aD ^ 4 - (t1 * aD) ^ 4) ^ 2 := by ring
          _ = PowerSeries.rescale (2 * γ) V_ps * (aD ^ 4 - aN ^ 4) ^ 2 := by rw [← hevalN]
  · -- Even → Even
    have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, ↓reduceIte] at hdeg hrev heval
    obtain ⟨hd4, hdEven, hDd, hNd, hVd⟩ := hdeg
    obtain ⟨hrevD, hrevN, hrevV⟩ := hrev
    obtain ⟨hevalN, hevalV⟩ := heval
    have hdbl : dblJPoint pt =
        ⟨true, C 2 * pt.N * pt.V * pt.D, pt.D ^ 4 - P_K ^ 2 * pt.N ^ 4,
          (pt.V ^ 2 - C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2) * (pt.D ^ 4 + P_K ^ 2 * pt.N ^ 4) +
            C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4⟩ := by simp [dblJPoint, htyp]
    rw [hdbl]
    have hPN2_deg : (P_K * pt.N ^ 2).natDegree ≤ 2 * d := by
      calc (P_K * pt.N ^ 2).natDegree
          ≤ P_K.natDegree + (pt.N ^ 2).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 4 + 2 * pt.N.natDegree := by rw [P_K_natDegree]; exact Nat.add_le_add_left Polynomial.natDegree_pow_le _
        _ ≤ 2 * d := by omega
    have hP2N4_deg : (P_K ^ 2 * pt.N ^ 4).natDegree ≤ 4 * d := by
      calc (P_K ^ 2 * pt.N ^ 4).natDegree
          ≤ (P_K ^ 2).natDegree + (pt.N ^ 4).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 2 * P_K.natDegree + 4 * pt.N.natDegree :=
            Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
        _ ≤ 4 * d := by rw [P_K_natDegree]; omega
    refine ⟨by simp only [↓reduceIte]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h2S) h.hN_inS) h.hV_inS) h.hD_inS
    · exact polyInS_sub (polyInS_pow h.hD_inS 4)
        (polyInS_mul (polyInS_pow P_K_inS 2) (polyInS_pow h.hN_inS 4))
    · exact polyInS_add
        (polyInS_mul
          (polyInS_sub (polyInS_pow h.hV_inS 2)
            (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h2xS) P_K_inS)
              (polyInS_pow h.hN_inS 2)) (polyInS_pow h.hD_inS 2)))
          (polyInS_add (polyInS_pow h.hD_inS 4)
            (polyInS_mul (polyInS_pow P_K_inS 2) (polyInS_pow h.hN_inS 4))))
        (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h4S) (polyInS_pow P_K_inS 2))
          (polyInS_pow h.hN_inS 4)) (polyInS_pow h.hD_inS 4))
    · simp [h.hN0]
    · simp [h.hD0, h.hN0]
    · simp [P_K_eval_zero, h.hV0, h.hN0, h.hD0]
    · simp only [↓reduceIte]
      refine ⟨by omega, ⟨2 * d, by omega⟩, ?_, ?_, ?_⟩
      · exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le
          (le_trans Polynomial.natDegree_pow_le (by omega)) hP2N4_deg)
      · calc (C 2 * pt.N * pt.V * pt.D).natDegree
            ≤ (C 2 * pt.N * pt.V).natDegree + pt.D.natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((C 2 * pt.N).natDegree + pt.V.natDegree) + pt.D.natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ (((C (2 : K)).natDegree + pt.N.natDegree) + pt.V.natDegree) + pt.D.natDegree :=
              Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
          _ ≤ 4 * d - 2 := by rw [Polynomial.natDegree_C]; omega
      · have hV2_deg : (pt.V ^ 2).natDegree ≤ 4 * d :=
          le_trans Polynomial.natDegree_pow_le (by omega)
        have hPND_deg : (C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2).natDegree ≤ 4 * d := by
          rw [show C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2 =
            C (2 * x1K) * (P_K * pt.N ^ 2) * pt.D ^ 2 by ring]
          calc (C (2 * x1K) * (P_K * pt.N ^ 2) * pt.D ^ 2).natDegree
              ≤ (C (2 * x1K) * (P_K * pt.N ^ 2)).natDegree + (pt.D ^ 2).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ ((C (2 * x1K)).natDegree + (P_K * pt.N ^ 2).natDegree) + (pt.D ^ 2).natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ ≤ (0 + 2 * d) + 2 * pt.D.natDegree := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add_left hPN2_deg _) Polynomial.natDegree_pow_le
            _ ≤ 4 * d := by omega
        have hsum4_deg : (pt.D ^ 4 + P_K ^ 2 * pt.N ^ 4).natDegree ≤ 4 * d :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le
            (le_trans Polynomial.natDegree_pow_le (by omega)) hP2N4_deg)
        have h4PND_deg : (C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4).natDegree ≤ 8 * d := by
          rw [show C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4 =
            C 4 * (P_K ^ 2 * pt.N ^ 4) * pt.D ^ 4 by ring]
          calc (C 4 * (P_K ^ 2 * pt.N ^ 4) * pt.D ^ 4).natDegree
              ≤ (C 4 * (P_K ^ 2 * pt.N ^ 4)).natDegree + (pt.D ^ 4).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ ((C (4 : K)).natDegree + (P_K ^ 2 * pt.N ^ 4).natDegree) + (pt.D ^ 4).natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ ≤ (0 + 4 * d) + 4 * pt.D.natDegree := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add_left hP2N4_deg _) Polynomial.natDegree_pow_le
            _ ≤ 8 * d := by omega
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
          (le_trans Polynomial.natDegree_mul_le (by
            have := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hV2_deg hPND_deg); omega))
          (by omega))
    · simp only [↓reduceIte]
      have he4 : eps ^ 4 = 1 := by calc eps ^ 4 = (eps ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h.heps, one_pow]
      have he2 : eps ^ 2 = 1 := h.heps
      have hP2N4_rev : revDeg (4 * d) (P_K ^ 2 * pt.N ^ 4) = P_K ^ 2 * pt.N ^ 4 := by
        rw [show 4 * d = 2 * 4 + 4 * (d - 2) by omega]
        rw [revDeg_mul (le_trans Polynomial.natDegree_pow_le (by rw [P_K_natDegree]))
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 4 hNd))]
        rw [revDeg_pow (le_of_eq P_K_natDegree) 2, revDeg_P_K, revDeg_pow hNd 4, hrevN, mul_pow,
          ← map_pow, show (-eps) ^ 4 = eps ^ 4 by ring, he4, map_one, one_mul]
      have hD4_rev : revDeg (4 * d) (pt.D ^ 4) = pt.D ^ 4 := by
        rw [revDeg_pow hDd 4, hrevD, mul_pow, ← map_pow, he4, map_one, one_mul]
      refine ⟨?_, ?_, ?_⟩
      · rw [revDeg_sub, hD4_rev, hP2N4_rev, map_one, one_mul]
      · rw [show 4 * d - 2 = ((d - 2) + 2 * d) + d by omega, mul_assoc (C 2), mul_assoc (C 2),
          revDeg_C_mul]
        have hNV_deg : (pt.N * pt.V).natDegree ≤ (d - 2) + 2 * d :=
          le_trans Polynomial.natDegree_mul_le (by omega)
        rw [revDeg_mul hNV_deg hDd, revDeg_mul hNd hVd, hrevN, hrevV, hrevD]
        calc C 2 * (C (-eps) * pt.N * pt.V * (C eps * pt.D))
            = -(C (eps ^ 2) * (C 2 * (pt.N * pt.V * pt.D))) := by rw [map_neg, map_pow]; ring
          _ = C (-1) * (C 2 * (pt.N * pt.V * pt.D)) := by rw [he2, map_neg, map_one]; ring
      · have hV2_rev : revDeg (4 * d) (pt.V ^ 2) = pt.V ^ 2 := by
          rw [show 4 * d = 2 * (2 * d) by omega, revDeg_pow hVd 2, hrevV]
        have hPN2_rev : revDeg (2 * d) (P_K * pt.N ^ 2) = P_K * pt.N ^ 2 := by
          rw [show 2 * d = 4 + 2 * (d - 2) by omega]
          rw [revDeg_mul (le_of_eq P_K_natDegree)
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hNd))]
          rw [revDeg_P_K, revDeg_pow hNd 2, hrevN, mul_pow, ← map_pow, neg_sq, he2, map_one, one_mul]
        have hPND_rev : revDeg (4 * d) (C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2) =
            C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2 := by
          rw [show C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2 =
            C (2 * x1K) * ((P_K * pt.N ^ 2) * pt.D ^ 2) by ring, revDeg_C_mul]
          rw [show 4 * d = 2 * d + 2 * d by omega,
            revDeg_mul hPN2_deg (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hDd)),
            hPN2_rev, revDeg_pow hDd 2, hrevD, mul_pow, ← map_pow, he2, map_one, one_mul]
        have h4PND_rev : revDeg (8 * d) (C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4) =
            C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4 := by
          rw [show C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4 =
            C 4 * ((P_K ^ 2 * pt.N ^ 4) * pt.D ^ 4) by ring, revDeg_C_mul]
          rw [show 8 * d = 4 * d + 4 * d by omega,
            revDeg_mul hP2N4_deg (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 4 hDd)),
            hP2N4_rev, hD4_rev]
        have hL_deg : (pt.V ^ 2 - C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2).natDegree ≤ 4 * d := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le
            (le_trans Polynomial.natDegree_pow_le (by omega)) ?_)
          rw [show C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2 =
            C (2 * x1K) * (P_K * pt.N ^ 2) * pt.D ^ 2 by ring]
          have h1 := Polynomial.natDegree_mul_le (p := C (2 * x1K) * (P_K * pt.N ^ 2)) (q := pt.D ^ 2)
          have h2 := Polynomial.natDegree_mul_le (p := C (2 * x1K)) (q := P_K * pt.N ^ 2)
          have h3 := Polynomial.natDegree_pow_le (p := pt.D) (n := 2)
          rw [Polynomial.natDegree_C] at h2; omega
        have hR_deg : (pt.D ^ 4 + P_K ^ 2 * pt.N ^ 4).natDegree ≤ 4 * d :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le
            (le_trans Polynomial.natDegree_pow_le (by omega)) hP2N4_deg)
        rw [show 2 * (4 * d) = 8 * d by omega, revDeg_add, h4PND_rev,
          show 8 * d = 4 * d + 4 * d by omega, revDeg_mul hL_deg hR_deg, revDeg_sub, revDeg_add,
          hV2_rev, hPND_rev, hD4_rev, hP2N4_rev]
    · simp only [↓reduceIte]
      set t1 := PowerSeries.rescale γ T_ps
      set v1 := PowerSeries.rescale γ V_ps
      set aN := Polynomial.aeval T_ps pt.N
      set aD := Polynomial.aeval T_ps pt.D
      set aV := Polynomial.aeval T_ps pt.V
      have hC2 : algebraMap K (PowerSeries K) (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
      have hC4 : algebraMap K (PowerSeries K) (4 : K) = (4 : PowerSeries K) := by rw [map_ofNat]
      have h2ps : PowerSeries.C (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
      constructor
      · simp only [map_mul, map_sub, map_pow, Polynomial.aeval_C, hC2, aeval_T_ps_P_K]
        calc V_ps * (2 * aN * aV * aD)
            = 2 * (V_ps * aN) * aV * aD := by ring
          _ = (t1 * v1 + t1 * v1) * aD ^ 4 := by rw [hevalN, hevalV]; ring
          _ = (PowerSeries.rescale (2 * γ) T_ps * (1 - t1 ^ 2 * t1 ^ 2)) * aD ^ 4 := by rw [hadd.1]
          _ = PowerSeries.rescale (2 * γ) T_ps * (aD ^ 4 - (t1 * aD) ^ 4) := by ring
          _ = PowerSeries.rescale (2 * γ) T_ps * (aD ^ 4 - (V_ps * aN) ^ 4) := by rw [← hevalN]
          _ = PowerSeries.rescale (2 * γ) T_ps * (aD ^ 4 - (V_ps ^ 2) ^ 2 * aN ^ 4) := by ring
      · simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, hC4, algebraMap_K_ps, aeval_T_ps_P_K]
        rw [← map_mul PowerSeries.C (2 : K) x1K]
        calc (aV ^ 2 - PowerSeries.C (2 * x1K) * V_ps ^ 2 * aN ^ 2 * aD ^ 2) *
                (aD ^ 4 + (V_ps ^ 2) ^ 2 * aN ^ 4) +
              4 * (V_ps ^ 2) ^ 2 * aN ^ 4 * aD ^ 4
            = (aV ^ 2 - PowerSeries.C (2 * x1K) * (V_ps * aN) ^ 2 * aD ^ 2) *
                (aD ^ 4 + (V_ps * aN) ^ 4) + 4 * (V_ps * aN) ^ 4 * aD ^ 4 := by ring
          _ = ((v1 * aD ^ 2) ^ 2 - PowerSeries.C (2 * x1K) * (t1 * aD) ^ 2 * aD ^ 2) *
                (aD ^ 4 + (t1 * aD) ^ 4) + 4 * (t1 * aD) ^ 4 * aD ^ 4 := by rw [hevalV, hevalN]
          _ = ((v1 * v1 - PowerSeries.C (2 * x1K) * t1 * t1) * (1 + t1 ^ 2 * t1 ^ 2) +
                PowerSeries.C 2 * t1 * t1 * (t1 ^ 2 + t1 ^ 2)) * aD ^ 8 := by rw [h2ps]; ring
          _ = (PowerSeries.rescale (2 * γ) V_ps * (1 - t1 ^ 2 * t1 ^ 2) ^ 2) * aD ^ 8 := by
                rw [hadd.2]
          _ = PowerSeries.rescale (2 * γ) V_ps * (aD ^ 4 - (t1 * aD) ^ 4) ^ 2 := by ring
          _ = PowerSeries.rescale (2 * γ) V_ps * (aD ^ 4 - (V_ps * aN) ^ 4) ^ 2 := by rw [← hevalN]
          _ = PowerSeries.rescale (2 * γ) V_ps * (aD ^ 4 - (V_ps ^ 2) ^ 2 * aN ^ 4) ^ 2 := by ring

/-- Mixed addition of an odd `JPoint` and an even `JPoint` (unreduced). -/
noncomputable def addMixed (p1 p2 : JPoint) : JPoint :=
  ⟨false,
    p1.N * p2.V * p1.D + P_K * p2.N * p1.V * p2.D,
    p1.D ^ 2 * p2.D ^ 2 - P_K * p1.N ^ 2 * p2.N ^ 2,
    (p1.V * p2.V - C (2 * x1K) * p1.N * p2.N * p1.D * p2.D) *
      (p1.D ^ 2 * p2.D ^ 2 + P_K * p1.N ^ 2 * p2.N ^ 2) +
    C 2 * p1.N * p2.N * p1.D * p2.D * (p1.N ^ 2 * p2.D ^ 2 + P_K * p2.N ^ 2 * p1.D ^ 2)⟩

lemma addMixed_props {γ1 γ2 : K} {d1 d2 : ℕ} {eps1 eps2 : K} {p1 p2 : JPoint}
    (h1 : ValidJPoint γ1 d1 eps1 p1) (h2 : ValidJPoint γ2 d2 eps2 p2)
    (ht1 : p1.typ = false) (ht2 : p2.typ = true) :
    let q := addMixed p1 p2
    let M := 2 * (d1 + d2)
    let Ndiff := p1.N * p2.V * p1.D - P_K * p2.N * p1.V * p2.D
    (∀ i, q.N.coeff i ∈ S) ∧ (∀ i, q.D.coeff i ∈ S) ∧ (∀ i, q.V.coeff i ∈ S) ∧
    q.N.eval 0 = 0 ∧ q.D.eval 0 = 1 ∧ q.V.eval 0 = 1 ∧
    q.N.natDegree ≤ M ∧ q.D.natDegree ≤ M ∧
    revDeg M q.N = Ndiff ∧
    revDeg M q.N * q.N = revDeg M q.D * q.D ∧
    Polynomial.aeval T_ps q.N = PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps q.D ∧
    V_ps * Polynomial.aeval T_ps q.V =
      PowerSeries.rescale (γ1 + γ2) V_ps * (Polynomial.aeval T_ps q.D) ^ 2 ∧
    Polynomial.aeval T_ps Ndiff = PowerSeries.rescale (γ1 - γ2) T_ps * Polynomial.aeval T_ps q.D := by
  intro q M Ndiff
  have hdeg1 := h1.hdeg; have hrev1 := h1.hrev; have heval1 := h1.heval
  simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hdeg1 hrev1 heval1
  obtain ⟨hd1, hN1d, hD1d, hV1d⟩ := hdeg1
  obtain ⟨hrevN1, hrevD1, hrevV1⟩ := hrev1
  obtain ⟨hevalN1, hevalV1⟩ := heval1
  have hD1d' : p1.D.natDegree ≤ d1 := by omega
  have hdeg2 := h2.hdeg; have hrev2 := h2.hrev; have heval2 := h2.heval
  simp only [ht2, ↓reduceIte] at hdeg2 hrev2 heval2
  obtain ⟨hd2, _, hD2d, hN2d, hV2d⟩ := hdeg2
  obtain ⟨hrevD2, hrevN2, hrevV2⟩ := hrev2
  obtain ⟨hevalN2, hevalV2⟩ := heval2
  have h2S : (2 : K) ∈ S := by rw [show (2 : K) = 1 + 1 by norm_num]; exact S.add_mem S.one_mem S.one_mem
  have h2xS : (2 * x1K : K) ∈ S := S.mul_mem h2S x1K_mem_S
  have hqN_inS : ∀ i, q.N.coeff i ∈ S :=
    polyInS_add (polyInS_mul (polyInS_mul h1.hN_inS h2.hV_inS) h1.hD_inS)
      (polyInS_mul (polyInS_mul (polyInS_mul P_K_inS h2.hN_inS) h1.hV_inS) h2.hD_inS)
  have hqD_inS : ∀ i, q.D.coeff i ∈ S :=
    polyInS_sub (polyInS_mul (polyInS_pow h1.hD_inS 2) (polyInS_pow h2.hD_inS 2))
      (polyInS_mul (polyInS_mul P_K_inS (polyInS_pow h1.hN_inS 2)) (polyInS_pow h2.hN_inS 2))
  have hqV_inS : ∀ i, q.V.coeff i ∈ S :=
    polyInS_add
      (polyInS_mul
        (polyInS_sub (polyInS_mul h1.hV_inS h2.hV_inS)
          (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h2xS) h1.hN_inS) h2.hN_inS)
            h1.hD_inS) h2.hD_inS))
        (polyInS_add (polyInS_mul (polyInS_pow h1.hD_inS 2) (polyInS_pow h2.hD_inS 2))
          (polyInS_mul (polyInS_mul P_K_inS (polyInS_pow h1.hN_inS 2)) (polyInS_pow h2.hN_inS 2))))
      (polyInS_mul
        (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h2S) h1.hN_inS) h2.hN_inS)
          h1.hD_inS) h2.hD_inS)
        (polyInS_add (polyInS_mul (polyInS_pow h1.hN_inS 2) (polyInS_pow h2.hD_inS 2))
          (polyInS_mul (polyInS_mul P_K_inS (polyInS_pow h2.hN_inS 2)) (polyInS_pow h1.hD_inS 2))))
  -- Degree bounds for terms
  have hT1_deg : (p1.N * p2.V * p1.D).natDegree ≤ M := by
    calc (p1.N * p2.V * p1.D).natDegree
        ≤ (p1.N * p2.V).natDegree + p1.D.natDegree := Polynomial.natDegree_mul_le
      _ ≤ (p1.N.natDegree + p2.V.natDegree) + p1.D.natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ M := by omega
  have hT2_deg : (P_K * p2.N * p1.V * p2.D).natDegree ≤ M := by
    calc (P_K * p2.N * p1.V * p2.D).natDegree
        ≤ (P_K * p2.N * p1.V).natDegree + p2.D.natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((P_K * p2.N).natDegree + p1.V.natDegree) + p2.D.natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ ((P_K.natDegree + p2.N.natDegree) + p1.V.natDegree) + p2.D.natDegree :=
          Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
      _ ≤ M := by rw [P_K_natDegree]; omega
  have hD12_deg : (p1.D ^ 2 * p2.D ^ 2).natDegree ≤ M := by
    calc (p1.D ^ 2 * p2.D ^ 2).natDegree
        ≤ (p1.D ^ 2).natDegree + (p2.D ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 2 * p1.D.natDegree + 2 * p2.D.natDegree :=
          Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
      _ ≤ M := by omega
  have hPN12_deg : (P_K * p1.N ^ 2 * p2.N ^ 2).natDegree ≤ M := by
    calc (P_K * p1.N ^ 2 * p2.N ^ 2).natDegree
        ≤ (P_K * p1.N ^ 2).natDegree + (p2.N ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (P_K.natDegree + (p1.N ^ 2).natDegree) + (p2.N ^ 2).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ (4 + 2 * p1.N.natDegree) + 2 * p2.N.natDegree := by
          rw [P_K_natDegree]
          exact Nat.add_le_add (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
            Polynomial.natDegree_pow_le
      _ ≤ M := by omega
  -- `revDeg M` computations
  have hrev_T1 : revDeg M (p1.N * p2.V * p1.D) = p1.N * p2.V * p1.D := by
    rw [show M = (d1 + 2 * d2) + d1 by omega]
    rw [revDeg_mul (le_trans Polynomial.natDegree_mul_le (by omega)) hD1d',
      revDeg_mul hN1d hV2d, hrevN1, hrevV2, hrevD1]
    calc C eps1 * p1.D * p2.V * (C eps1 * p1.N)
        = C (eps1 ^ 2) * (p1.N * p2.V * p1.D) := by rw [map_pow]; ring
      _ = p1.N * p2.V * p1.D := by rw [h1.heps, map_one, one_mul]
  have hrev_T2 : revDeg M (P_K * p2.N * p1.V * p2.D) = -(P_K * p2.N * p1.V * p2.D) := by
    rw [show M = ((4 + (d2 - 2)) + (2 * d1 - 2)) + d2 by omega]
    have hPN2 : (P_K * p2.N).natDegree ≤ 4 + (d2 - 2) :=
      le_trans Polynomial.natDegree_mul_le (by rw [P_K_natDegree]; omega)
    have hPN2V1 : (P_K * p2.N * p1.V).natDegree ≤ (4 + (d2 - 2)) + (2 * d1 - 2) :=
      le_trans Polynomial.natDegree_mul_le (by omega)
    rw [revDeg_mul hPN2V1 hD2d, revDeg_mul hPN2 hV1d, revDeg_mul (le_of_eq P_K_natDegree) hN2d,
      revDeg_P_K, hrevN2, hrevV1, hrevD2]
    calc P_K * (C (-eps2) * p2.N) * p1.V * (C eps2 * p2.D)
        = -(C (eps2 ^ 2) * (P_K * p2.N * p1.V * p2.D)) := by rw [map_neg, map_pow]; ring
      _ = -(P_K * p2.N * p1.V * p2.D) := by rw [h2.heps, map_one, one_mul]
  have hrev_qN : revDeg M q.N = Ndiff := by
    change revDeg M (p1.N * p2.V * p1.D + P_K * p2.N * p1.V * p2.D) = _
    rw [revDeg_add, hrev_T1, hrev_T2]; ring
  have hrev_qD : revDeg M q.D = p1.N ^ 2 * p2.D ^ 2 - P_K * p1.D ^ 2 * p2.N ^ 2 := by
    change revDeg M (p1.D ^ 2 * p2.D ^ 2 - P_K * p1.N ^ 2 * p2.N ^ 2) = _
    rw [revDeg_sub]
    have h1r : revDeg M (p1.D ^ 2 * p2.D ^ 2) = p1.N ^ 2 * p2.D ^ 2 := by
      rw [show M = 2 * d1 + 2 * d2 by omega]
      rw [revDeg_mul (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hD1d'))
        (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hD2d)),
        revDeg_pow hD1d' 2, revDeg_pow hD2d 2, hrevD1, hrevD2, mul_pow, mul_pow, ← map_pow,
        ← map_pow, h1.heps, h2.heps, map_one]
      ring
    have h2r : revDeg M (P_K * p1.N ^ 2 * p2.N ^ 2) = P_K * p1.D ^ 2 * p2.N ^ 2 := by
      rw [show M = (4 + 2 * d1) + 2 * (d2 - 2) by omega]
      have hPN1 : (P_K * p1.N ^ 2).natDegree ≤ 4 + 2 * d1 :=
        le_trans Polynomial.natDegree_mul_le (by
          rw [P_K_natDegree]; exact Nat.add_le_add_left
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hN1d)) _)
      rw [revDeg_mul hPN1 (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hN2d)),
        revDeg_mul (le_of_eq P_K_natDegree)
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hN1d)),
        revDeg_P_K, revDeg_pow hN1d 2, revDeg_pow hN2d 2, hrevN1, hrevN2, mul_pow, mul_pow,
        ← map_pow, ← map_pow, neg_sq, h1.heps, h2.heps, map_one]
      ring
    rw [h1r, h2r]
  -- Curve equations for p1 and p2 yield `revDeg M q.N * q.N = revDeg M q.D * q.D` in 2 lines!
  have hcurve1 := poly_curve_of_odd_aeval hevalN1 hevalV1
  have hcurve2 := poly_curve_of_even_aeval hevalN2 hevalV2
  have hpal : revDeg M q.N * q.N = revDeg M q.D * q.D := by
    rw [hrev_qN, hrev_qD]
    change (p1.N * p2.V * p1.D - P_K * p2.N * p1.V * p2.D) *
        (p1.N * p2.V * p1.D + P_K * p2.N * p1.V * p2.D) =
      (p1.N ^ 2 * p2.D ^ 2 - P_K * p1.D ^ 2 * p2.N ^ 2) *
        (p1.D ^ 2 * p2.D ^ 2 - P_K * p1.N ^ 2 * p2.N ^ 2)
    linear_combination p1.N ^ 2 * p1.D ^ 2 * hcurve2 - P_K * p2.N ^ 2 * p2.D ^ 2 * hcurve1
  -- PowerSeries evaluations via `jacobi_add_law`
  have hadd_pos := jacobi_add_law γ1 γ2
  have hadd_neg := jacobi_add_law γ1 (-γ2)
  have hresT2_neg : PowerSeries.rescale (-γ2) T_ps = -PowerSeries.rescale γ2 T_ps := by
    rw [show -γ2 = γ2 * (-1) by ring, ← ps_rescale_mul, T_ps_neg_rescale.1, map_neg]
  have hresV2_neg : PowerSeries.rescale (-γ2) V_ps = PowerSeries.rescale γ2 V_ps := by
    rw [show -γ2 = γ2 * (-1) by ring, ← ps_rescale_mul, T_ps_neg_rescale.2]
  set t1 := PowerSeries.rescale γ1 T_ps
  set v1 := PowerSeries.rescale γ1 V_ps
  set t2 := PowerSeries.rescale γ2 T_ps
  set v2 := PowerSeries.rescale γ2 V_ps
  set aN1 := Polynomial.aeval T_ps p1.N
  set aD1 := Polynomial.aeval T_ps p1.D
  set aV1 := Polynomial.aeval T_ps p1.V
  set aN2 := Polynomial.aeval T_ps p2.N
  set aD2 := Polynomial.aeval T_ps p2.D
  set aV2 := Polynomial.aeval T_ps p2.V
  have hC2 : algebraMap K (PowerSeries K) (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
  have hC2x : algebraMap K (PowerSeries K) (2 * x1K) = PowerSeries.C (2 * x1K) := rfl
  have h2ps : PowerSeries.C (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
  have haeval_qN : Polynomial.aeval T_ps q.N =
      PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps q.D := by
    simp only [q, addMixed, map_add, map_sub, map_mul, map_pow, aeval_T_ps_P_K]
    calc aN1 * aV2 * aD1 + V_ps ^ 2 * aN2 * aV1 * aD2
        = aN1 * aV2 * aD1 + (V_ps * aN2) * (V_ps * aV1) * aD2 := by ring
      _ = (t1 * aD1) * (v2 * aD2 ^ 2) * aD1 + (t2 * aD2) * (v1 * aD1 ^ 2) * aD2 := by
            rw [hevalN1, hevalV2, hevalN2, hevalV1]
      _ = (t1 * v2 + t2 * v1) * (aD1 ^ 2 * aD2 ^ 2) := by ring
      _ = (PowerSeries.rescale (γ1 + γ2) T_ps * (1 - t1 ^ 2 * t2 ^ 2)) * (aD1 ^ 2 * aD2 ^ 2) := by
            rw [hadd_pos.1]
      _ = PowerSeries.rescale (γ1 + γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - (t1 * aD1) ^ 2 * (t2 * aD2) ^ 2) := by ring
      _ = PowerSeries.rescale (γ1 + γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - aN1 ^ 2 * (V_ps * aN2) ^ 2) := by rw [← hevalN1, ← hevalN2]
      _ = PowerSeries.rescale (γ1 + γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - V_ps ^ 2 * aN1 ^ 2 * aN2 ^ 2) := by ring
  have haeval_qV : V_ps * Polynomial.aeval T_ps q.V =
      PowerSeries.rescale (γ1 + γ2) V_ps * (Polynomial.aeval T_ps q.D) ^ 2 := by
    simp only [q, addMixed, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, hC2, algebraMap_K_ps,
      aeval_T_ps_P_K]
    rw [show (2 : PowerSeries K) * PowerSeries.C x1K = PowerSeries.C (2 * x1K) by rw [map_mul, map_ofNat]]
    calc V_ps * ((aV1 * aV2 - PowerSeries.C (2 * x1K) * aN1 * aN2 * aD1 * aD2) *
            (aD1 ^ 2 * aD2 ^ 2 + V_ps ^ 2 * aN1 ^ 2 * aN2 ^ 2) +
          2 * aN1 * aN2 * aD1 * aD2 * (aN1 ^ 2 * aD2 ^ 2 + V_ps ^ 2 * aN2 ^ 2 * aD1 ^ 2))
        = ((V_ps * aV1) * aV2 - PowerSeries.C (2 * x1K) * aN1 * (V_ps * aN2) * aD1 * aD2) *
            (aD1 ^ 2 * aD2 ^ 2 + aN1 ^ 2 * (V_ps * aN2) ^ 2) +
          2 * aN1 * (V_ps * aN2) * aD1 * aD2 *
            (aN1 ^ 2 * aD2 ^ 2 + (V_ps * aN2) ^ 2 * aD1 ^ 2) := by ring
      _ = ((v1 * aD1 ^ 2) * (v2 * aD2 ^ 2) -
            PowerSeries.C (2 * x1K) * (t1 * aD1) * (t2 * aD2) * aD1 * aD2) *
            (aD1 ^ 2 * aD2 ^ 2 + (t1 * aD1) ^ 2 * (t2 * aD2) ^ 2) +
          2 * (t1 * aD1) * (t2 * aD2) * aD1 * aD2 *
            ((t1 * aD1) ^ 2 * aD2 ^ 2 + (t2 * aD2) ^ 2 * aD1 ^ 2) := by
            rw [hevalV1, hevalV2, hevalN1, hevalN2]
      _ = ((v1 * v2 - PowerSeries.C (2 * x1K) * t1 * t2) * (1 + t1 ^ 2 * t2 ^ 2) +
            PowerSeries.C 2 * t1 * t2 * (t1 ^ 2 + t2 ^ 2)) * (aD1 ^ 4 * aD2 ^ 4) := by
            rw [h2ps]; ring
      _ = (PowerSeries.rescale (γ1 + γ2) V_ps * (1 - t1 ^ 2 * t2 ^ 2) ^ 2) * (aD1 ^ 4 * aD2 ^ 4) := by
            rw [hadd_pos.2]
      _ = PowerSeries.rescale (γ1 + γ2) V_ps *
            (aD1 ^ 2 * aD2 ^ 2 - (t1 * aD1) ^ 2 * (t2 * aD2) ^ 2) ^ 2 := by ring
      _ = PowerSeries.rescale (γ1 + γ2) V_ps *
            (aD1 ^ 2 * aD2 ^ 2 - aN1 ^ 2 * (V_ps * aN2) ^ 2) ^ 2 := by rw [← hevalN1, ← hevalN2]
      _ = PowerSeries.rescale (γ1 + γ2) V_ps *
            (aD1 ^ 2 * aD2 ^ 2 - V_ps ^ 2 * aN1 ^ 2 * aN2 ^ 2) ^ 2 := by ring
  have haeval_Ndiff : Polynomial.aeval T_ps Ndiff =
      PowerSeries.rescale (γ1 - γ2) T_ps * Polynomial.aeval T_ps q.D := by
    simp only [Ndiff, q, addMixed, map_sub, map_mul, map_pow, aeval_T_ps_P_K]
    rw [show γ1 - γ2 = γ1 + -γ2 from sub_eq_add_neg γ1 γ2]
    calc aN1 * aV2 * aD1 - V_ps ^ 2 * aN2 * aV1 * aD2
        = aN1 * aV2 * aD1 - (V_ps * aN2) * (V_ps * aV1) * aD2 := by ring
      _ = (t1 * aD1) * (v2 * aD2 ^ 2) * aD1 - (t2 * aD2) * (v1 * aD1 ^ 2) * aD2 := by
            rw [hevalN1, hevalV2, hevalN2, hevalV1]
      _ = (t1 * PowerSeries.rescale (-γ2) V_ps + PowerSeries.rescale (-γ2) T_ps * v1) *
            (aD1 ^ 2 * aD2 ^ 2) := by rw [hresV2_neg, hresT2_neg]; ring
      _ = (PowerSeries.rescale (γ1 + -γ2) T_ps *
            (1 - t1 ^ 2 * PowerSeries.rescale (-γ2) T_ps ^ 2)) * (aD1 ^ 2 * aD2 ^ 2) := by
            rw [hadd_neg.1]
      _ = PowerSeries.rescale (γ1 + -γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - (t1 * aD1) ^ 2 * (t2 * aD2) ^ 2) := by
            rw [hresT2_neg, neg_sq]; ring
      _ = PowerSeries.rescale (γ1 + -γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - aN1 ^ 2 * (V_ps * aN2) ^ 2) := by rw [← hevalN1, ← hevalN2]
      _ = PowerSeries.rescale (γ1 + -γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - V_ps ^ 2 * aN1 ^ 2 * aN2 ^ 2) := by ring
  refine ⟨hqN_inS, hqD_inS, hqV_inS, ?_, ?_, ?_,
    le_trans (Polynomial.natDegree_add_le _ _) (max_le hT1_deg hT2_deg),
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le hD12_deg hPN12_deg),
    hrev_qN, hpal, haeval_qN, haeval_qV, haeval_Ndiff⟩
  · simp [q, addMixed, h1.hN0, h2.hN0]
  · simp [q, addMixed, h1.hD0, h2.hD0, h1.hN0]
  · simp [q, addMixed, h1.hV0, h2.hV0, h1.hN0, h1.hD0, h2.hD0]

/-- Exact odd-point step `addDiff1`: when `|k1 - k2| = 1`, `addMixed` is ALREADY reduced! -/
lemma valid_addDiff1 {k1 k2 : ℕ} {eps1 eps2 : K} {p1 p2 : JPoint} {δ : K}
    (h1 : ValidJPoint (k1 : K) (k1 ^ 2) eps1 p1)
    (h2 : ValidJPoint (k2 : K) (k2 ^ 2) eps2 p2)
    (ht1 : p1.typ = false) (ht2 : p2.typ = true)
    (hδ : δ ^ 2 = 1) (hdiff : (k1 : K) - (k2 : K) = δ)
    (hsum_pos : 1 ≤ k1 + k2) (hdeg_id : 2 * (k1 ^ 2 + k2 ^ 2) = (k1 + k2) ^ 2 + 1) :
    ValidJPoint ((k1 + k2 : ℕ) : K) ((k1 + k2) ^ 2) δ (addMixed p1 p2) := by
  have hp := addMixed_props h1 h2 ht1 ht2
  obtain ⟨hNinS, hDinS, hVinS, hN0, hD0, hV0, hNdegM, hDdegM, hrevN_M, _, hevalN, hevalV, hevalDiff⟩ := hp
  set q := addMixed p1 p2
  set k := k1 + k2
  have hk_cast : ((k : ℕ) : K) = (k1 : K) + (k2 : K) := Nat.cast_add k1 k2
  rw [hk_cast]
  have hres_δ : PowerSeries.rescale δ T_ps = PowerSeries.C δ * T_ps := by
    have hcases : δ = 1 ∨ δ = -1 := sq_eq_one_iff.mp hδ
    rcases hcases with rfl | rfl
    · simp [PowerSeries.rescale_one]
    · simp [T_ps_neg_rescale.1]
  have hNdiff_eq : p1.N * p2.V * p1.D - P_K * p2.N * p1.V * p2.D = C δ * X * q.D := by
    apply aeval_T_ps_injective
    rw [hevalDiff, hdiff, hres_δ]
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl
  rw [hdeg_id] at hNdegM hDdegM hrevN_M
  rw [hNdiff_eq, show C δ * X * q.D = X * (C δ * q.D) by ring] at hrevN_M
  obtain ⟨hNdeg, hrevN⟩ := revDeg_succ_eq_X_mul hNdegM hrevN_M
  have hDdeg : q.D.natDegree ≤ k ^ 2 - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases hn1 : n = k ^ 2
    · subst hn1
      have hc := congr_arg (fun p : K[X] => p.coeff (k ^ 2)) hrevN
      rw [revDeg_coeff, if_pos (le_refl _), Nat.sub_self, Polynomial.coeff_C_mul] at hc
      rw [Polynomial.coeff_zero_eq_eval_zero, hN0] at hc
      have hδ_ne : δ ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hδ; exact zero_ne_one hδ
      exact (mul_eq_zero.mp hc.symm).resolve_left hδ_ne
    · by_cases hn2 : n = k ^ 2 + 1
      · -- Wait: `hDdegM : q.D.natDegree ≤ k^2 + 1`, check `coeff (k^2 + 1)` from `revDeg_Ndiff`?
        -- Actually `D.natDegree ≤ k^2` because `revDeg (k^2) q.N = C δ * q.D` has `natDegree ≤ k^2`!
        have hDle : q.D.natDegree ≤ k ^ 2 := by
          have hδ_ne : δ ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hδ; exact zero_ne_one hδ
          have h1 := revDeg_natDegree_le (k ^ 2) q.N
          rw [hrevN, Polynomial.natDegree_C_mul hδ_ne] at h1
          exact h1
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hDdeg' : q.D.natDegree ≤ k ^ 2 := by omega
  have hrevD : revDeg (k ^ 2) q.D = C δ * q.N := by
    have h := congr_arg (revDeg (k ^ 2)) hrevN
    rw [revDeg_revDeg hNdeg, revDeg_C_mul] at h
    calc revDeg (k ^ 2) q.D = C (δ ^ 2) * revDeg (k ^ 2) q.D := by rw [hδ, map_one, one_mul]
      _ = C δ * (C δ * revDeg (k ^ 2) q.D) := by rw [map_pow, pow_two]; ring
      _ = C δ * q.N := by rw [← h]
  -- Now get `q.V.natDegree ≤ 2 * k^2 - 2` and `revDeg (2*k^2 - 2) q.V = q.V` via `revDeg_wronskian`!
  have hW_eq : Polynomial.derivative q.N * q.D - q.N * Polynomial.derivative q.D =
      C ((k1 : K) + (k2 : K)) * q.V := poly_wronskian_of_odd_aeval hevalN hevalV
  have hk_ne : ((k1 : K) + (k2 : K)) ≠ 0 := by
    rw [← hk_cast, Nat.cast_ne_zero]; omega
  have hk2_pos : 1 ≤ k ^ 2 := by nlinarith
  obtain ⟨hW_deg, hW_rev⟩ := revDeg_wronskian hk2_pos hδ hNdeg hDdeg' hrevN
  rw [hW_eq, Polynomial.natDegree_C_mul hk_ne] at hW_deg
  rw [hW_eq, revDeg_C_mul] at hW_rev
  have hV_rev : revDeg (2 * k ^ 2 - 2) q.V = q.V :=
    mul_left_cancel₀ (by rwa [Ne, Polynomial.C_eq_zero]) hW_rev
  refine ⟨hδ, hNinS, hDinS, hVinS, hN0, hD0, hV0, ?_, ?_, ?_⟩
  · simp only [q, addMixed, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hk2_pos, hNdeg, hDdeg, hW_deg⟩
  · simp only [q, addMixed, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hrevN, hrevD, hV_rev⟩
  · simp only [q, addMixed, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hevalN, hevalV⟩

/-- Every positive integer `k ≥ 1` has a valid `JPoint` of degree `k^2` and parity `k % 2 == 0`. -/
lemma exists_validJPoint_nat : ∀ k : ℕ, 1 ≤ k →
    ∃ (eps : K) (pt : JPoint), pt.typ = (k % 2 == 0) ∧ ValidJPoint (k : K) (k ^ 2) eps pt := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1
      exact ⟨1, pt1, rfl, by simpa using valid_pt1⟩
    · by_cases heven : k % 2 = 0
      · set m := k / 2
        have hm1 : 1 ≤ m := by omega
        have hmk : m < k := by omega
        obtain ⟨eps, pt, htyp, hval⟩ := ih m hmk hm1
        have hk2m : k = 2 * m := by omega
        refine ⟨if pt.typ then 1 else -1, dblJPoint pt, ?_, ?_⟩
        · simp [dblJPoint, heven]; cases pt.typ <;> rfl
        · have h1 : (k : K) = 2 * (m : K) := by rw [hk2m]; push_cast; ring
          have h2 : k ^ 2 = 4 * m ^ 2 := by rw [hk2m]; ring
          rw [h1, h2]
          exact valid_dblJPoint hval
      · set m := k / 2
        have hm1 : 1 ≤ m := by omega
        have hmk : m < k := by omega
        have hm1k : m + 1 < k := by omega
        obtain ⟨eps1, pt_m, htyp1, hval1⟩ := ih m hmk hm1
        obtain ⟨eps2, pt_m1, htyp2, hval2⟩ := ih (m + 1) hm1k (by omega)
        have hk2m1 : k = m + (m + 1) := by omega
        by_cases hm_even : m % 2 = 0
        · -- `m` even (`typ = true`), `m + 1` odd (`typ = false`)
          have ht_m : pt_m.typ = true := by rw [htyp1]; simp [hm_even]
          have ht_m1 : pt_m1.typ = false := by
            rw [htyp2]; simp only [beq_eq_false_iff_ne]; omega
          refine ⟨1, addMixed pt_m1 pt_m, ?_, ?_⟩
          · simp [addMixed, heven]
          · have hk_eq : k = (m + 1) + m := by omega
            rw [hk_eq]
            exact valid_addDiff1 hval2 hval1 ht_m1 ht_m (by ring) (by push_cast; ring) (by omega) (by ring)
        · -- `m` odd (`typ = false`), `m + 1` even (`typ = true`)
          have ht_m : pt_m.typ = false := by
            rw [htyp1]; simp only [beq_eq_false_iff_ne]; exact hm_even
          have ht_m1 : pt_m1.typ = true := by
            have hev : (m + 1) % 2 = 0 := by omega
            rw [htyp2]; simp [hev]
          refine ⟨-1, addMixed pt_m pt_m1, ?_, ?_⟩
          · simp [addMixed, heven]
          · rw [hk2m1]
            exact valid_addDiff1 hval1 hval2 ht_m ht_m1 (by ring) (by push_cast; ring) (by omega) (by ring)

/-- Compose a `JPoint` with `[s]` (`γ ↦ γ * s`, `d ↦ 7 * d`). -/
noncomputable def composeWithS (d : ℕ) (pt : JPoint) : JPoint :=
  if pt.typ then
    ⟨true,
      homEval pt.N N_s D_s (d - 2) * V_s,
      homEval pt.D N_s D_s d,
      homEval pt.V N_s D_s (2 * d)⟩
  else
    ⟨false,
      homEval pt.N N_s D_s d,
      homEval pt.D N_s D_s d,
      homEval pt.V N_s D_s (2 * d - 2) * V_s⟩

lemma valid_composeWithS {γ : K} {d : ℕ} {eps : K} {pt : JPoint} (h : ValidJPoint γ d eps pt) :
    ValidJPoint (γ * Quad7.s) (7 * d) (if pt.typ then eps else (-1 : K) ^ d * eps)
      (composeWithS d pt) := by
  have hrevNs : revDeg 7 N_s = C (-1 : K) * D_s := revDeg_N_s
  have hDs7 : D_s.natDegree ≤ 7 := le_trans D_s_natDegree_le (by omega)
  have hresT : PowerSeries.rescale Quad7.s (PowerSeries.rescale γ T_ps) =
      PowerSeries.rescale (γ * Quad7.s) T_ps := by
    rw [ps_rescale_mul, mul_comm]
  have hresV : PowerSeries.rescale Quad7.s (PowerSeries.rescale γ V_ps) =
      PowerSeries.rescale (γ * Quad7.s) V_ps := by
    rw [ps_rescale_mul, mul_comm]
  cases htyp : pt.typ
  · -- Odd `pt`
    have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, Bool.false_eq_true, ↓reduceIte] at hdeg hrev heval
    obtain ⟨hd1, hNd, hDd, hVd⟩ := hdeg
    obtain ⟨hrevN, hrevD, hrevV⟩ := hrev
    obtain ⟨hevalN, hevalV⟩ := heval
    have hDd' : pt.D.natDegree ≤ d := by omega
    have hcomp : composeWithS d pt =
        ⟨false, homEval pt.N N_s D_s d, homEval pt.D N_s D_s d,
          homEval pt.V N_s D_s (2 * d - 2) * V_s⟩ := by simp [composeWithS, htyp]
    rw [hcomp]
    have heps' : ((-1 : K) ^ d * eps) ^ 2 = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, neg_sq, one_pow, one_pow, one_mul, h.heps]
    have hN0' : (homEval pt.N N_s D_s d).eval 0 = 0 := by
      rw [homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hN0]
    have hD0' : (homEval pt.D N_s D_s d).eval 0 = 1 := by
      rw [homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hD0]
    have hV0' : (homEval pt.V N_s D_s (2 * d - 2) * V_s).eval 0 = 1 := by
      rw [Polynomial.eval_mul, homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hV0, V_s_eval_zero,
        mul_one]
    have hrevN' : revDeg (7 * d) (homEval pt.N N_s D_s d) =
        C ((-1 : K) ^ d * eps) * homEval pt.D N_s D_s d := by
      rw [mul_comm 7 d, homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hrevN,
        homEval_C_mul, ← mul_assoc, ← map_mul]
    have hrevD' : revDeg (7 * d) (homEval pt.D N_s D_s d) =
        C ((-1 : K) ^ d * eps) * homEval pt.N N_s D_s d := by
      rw [mul_comm 7 d, homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hrevD,
        homEval_C_mul, ← mul_assoc, ← map_mul]
    have hNdeg' : (homEval pt.N N_s D_s d).natDegree ≤ 7 * d := by
      rw [mul_comm 7 d]; exact homEval_natDegree_le N_s_natDegree_le hDs7
    have hDdeg' : (homEval pt.D N_s D_s d).natDegree ≤ 7 * d - 1 := by
      have hle : (homEval pt.D N_s D_s d).natDegree ≤ 7 * d := by
        rw [mul_comm 7 d]; exact homEval_natDegree_le N_s_natDegree_le hDs7
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      by_cases hne : n = 7 * d
      · subst hne
        have hc := congr_arg (fun p : K[X] => p.coeff (7 * d)) hrevN'
        rw [revDeg_coeff, if_pos (le_refl _), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, hN0',
          Polynomial.coeff_C_mul] at hc
        have hunit : (-1 : K) ^ d * eps ≠ 0 := by
          intro h0; rw [h0, zero_pow two_ne_zero] at heps'; exact zero_ne_one heps'
        exact (mul_eq_zero.mp hc.symm).resolve_left hunit
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hVdeg' : (homEval pt.V N_s D_s (2 * d - 2) * V_s).natDegree ≤ 2 * (7 * d) - 2 := by
      calc (homEval pt.V N_s D_s (2 * d - 2) * V_s).natDegree
          ≤ (homEval pt.V N_s D_s (2 * d - 2)).natDegree + V_s.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (2 * d - 2) * 7 + 12 := Nat.add_le_add (homEval_natDegree_le N_s_natDegree_le hDs7) V_s_natDegree_le
        _ = 2 * (7 * d) - 2 := by omega
    have hrevV' : revDeg (2 * (7 * d) - 2) (homEval pt.V N_s D_s (2 * d - 2) * V_s) =
        homEval pt.V N_s D_s (2 * d - 2) * V_s := by
      rw [show 2 * (7 * d) - 2 = (2 * d - 2) * 7 + 12 by omega]
      rw [revDeg_mul (homEval_natDegree_le N_s_natDegree_le hDs7) V_s_natDegree_le,
        homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hrevV, revDeg_V_s]
      have hpow1 : (-1 : K) ^ (2 * d - 2) = 1 := by
        rw [show 2 * d - 2 = 2 * (d - 1) by omega, pow_mul, neg_sq, one_pow, one_pow]
      rw [hpow1, map_one, one_mul]
    refine ⟨heps', homEval_inS h.hN_inS N_s_inS D_s_inS, homEval_inS h.hD_inS N_s_inS D_s_inS,
      polyInS_mul (homEval_inS h.hV_inS N_s_inS D_s_inS) V_s_inS, hN0', hD0', hV0', ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, hNdeg', hDdeg', hVdeg'⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hrevN', hrevD', hrevV'⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rw [homEval_aeval hNd N_s_aeval.1, homEval_aeval hDd' N_s_aeval.1,
          ← ps_rescale_aeval, ← ps_rescale_aeval, hevalN, map_mul, hresT]
        ring
      · rw [map_mul, homEval_aeval hVd N_s_aeval.1, homEval_aeval hDd' N_s_aeval.1,
          ← ps_rescale_aeval, ← ps_rescale_aeval]
        calc V_ps * (PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.V) *
              Polynomial.aeval T_ps D_s ^ (2 * d - 2) * Polynomial.aeval T_ps V_s)
            = (V_ps * Polynomial.aeval T_ps V_s) *
                PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.V) *
                Polynomial.aeval T_ps D_s ^ (2 * d - 2) := by ring
          _ = PowerSeries.rescale Quad7.s V_ps * Polynomial.aeval T_ps D_s ^ 2 *
                PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.V) *
                Polynomial.aeval T_ps D_s ^ (2 * d - 2) := by rw [N_s_aeval.2]
          _ = PowerSeries.rescale Quad7.s (V_ps * Polynomial.aeval T_ps pt.V) *
                (Polynomial.aeval T_ps D_s ^ 2 * Polynomial.aeval T_ps D_s ^ (2 * d - 2)) := by
                rw [map_mul]; ring
          _ = PowerSeries.rescale Quad7.s (PowerSeries.rescale γ V_ps * Polynomial.aeval T_ps pt.D ^ 2) *
                Polynomial.aeval T_ps D_s ^ (2 * d) := by
                rw [hevalV, ← pow_add, show 2 + (2 * d - 2) = 2 * d by omega]
          _ = PowerSeries.rescale (γ * Quad7.s) V_ps *
                (PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.D) *
                  Polynomial.aeval T_ps D_s ^ d) ^ 2 := by
                rw [map_mul, map_pow, hresV, mul_pow, ← pow_mul, mul_comm d 2]; ring
  · -- Even `pt`
    have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, ↓reduceIte] at hdeg hrev heval
    obtain ⟨hd4, hdEven, hDd, hNd, hVd⟩ := hdeg
    obtain ⟨hrevD, hrevN, hrevV⟩ := hrev
    obtain ⟨hevalN, hevalV⟩ := heval
    obtain ⟨m, hm⟩ := hdEven
    have hcomp : composeWithS d pt =
        ⟨true, homEval pt.N N_s D_s (d - 2) * V_s, homEval pt.D N_s D_s d,
          homEval pt.V N_s D_s (2 * d)⟩ := by simp [composeWithS, htyp]
    rw [hcomp]
    have hpow_d : (-1 : K) ^ d = 1 := by rw [hm, ← two_mul, pow_mul, neg_sq, one_pow, one_pow]
    have hpow_d2 : (-1 : K) ^ (d - 2) = 1 := by
      rw [show d - 2 = 2 * (m - 1) by omega, pow_mul, neg_sq, one_pow, one_pow]
    have hpow_2d : (-1 : K) ^ (2 * d) = 1 := by rw [pow_mul, neg_sq, one_pow, one_pow]
    refine ⟨h.heps,
      polyInS_mul (homEval_inS h.hN_inS N_s_inS D_s_inS) V_s_inS,
      homEval_inS h.hD_inS N_s_inS D_s_inS,
      homEval_inS h.hV_inS N_s_inS D_s_inS,
      by rw [Polynomial.eval_mul, homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hN0, zero_mul],
      by rw [homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hD0],
      by rw [homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hV0],
      ?_, ?_, ?_⟩
    · simp only [↓reduceIte]
      refine ⟨by omega, ⟨7 * m, by omega⟩,
        by rw [mul_comm 7 d]; exact homEval_natDegree_le N_s_natDegree_le hDs7,
        ?_,
        by rw [show 2 * (7 * d) = (2 * d) * 7 by omega]; exact homEval_natDegree_le N_s_natDegree_le hDs7⟩
      calc (homEval pt.N N_s D_s (d - 2) * V_s).natDegree
          ≤ (homEval pt.N N_s D_s (d - 2)).natDegree + V_s.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (d - 2) * 7 + 12 := Nat.add_le_add (homEval_natDegree_le N_s_natDegree_le hDs7) V_s_natDegree_le
        _ = 7 * d - 2 := by omega
    · simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_comm 7 d, homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hpow_d, map_one,
          one_mul, hrevD, homEval_C_mul]
      · rw [show 7 * d - 2 = (d - 2) * 7 + 12 by omega,
          revDeg_mul (homEval_natDegree_le N_s_natDegree_le hDs7) V_s_natDegree_le,
          homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hpow_d2, map_one, one_mul,
          hrevN, homEval_C_mul, revDeg_V_s, mul_assoc]
      · rw [show 2 * (7 * d) = (2 * d) * 7 by omega,
          homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hpow_2d, map_one, one_mul, hrevV]
    · simp only [↓reduceIte]
      constructor
      · rw [map_mul, homEval_aeval hNd N_s_aeval.1, homEval_aeval hDd N_s_aeval.1,
          ← ps_rescale_aeval, ← ps_rescale_aeval]
        calc V_ps * (PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.N) *
              Polynomial.aeval T_ps D_s ^ (d - 2) * Polynomial.aeval T_ps V_s)
            = (V_ps * Polynomial.aeval T_ps V_s) *
                PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.N) *
                Polynomial.aeval T_ps D_s ^ (d - 2) := by ring
          _ = PowerSeries.rescale Quad7.s (V_ps * Polynomial.aeval T_ps pt.N) *
                (Polynomial.aeval T_ps D_s ^ 2 * Polynomial.aeval T_ps D_s ^ (d - 2)) := by
                rw [N_s_aeval.2, map_mul]; ring
          _ = PowerSeries.rescale Quad7.s (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps pt.D) *
                Polynomial.aeval T_ps D_s ^ d := by
                rw [hevalN, ← pow_add, show 2 + (d - 2) = d by omega]
          _ = PowerSeries.rescale (γ * Quad7.s) T_ps *
                (PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.D) *
                  Polynomial.aeval T_ps D_s ^ d) := by rw [map_mul, hresT]; ring
      · rw [homEval_aeval hVd N_s_aeval.1, homEval_aeval hDd N_s_aeval.1,
          ← ps_rescale_aeval, ← ps_rescale_aeval, hevalV, map_mul, map_pow, hresV]
        rw [mul_pow, ← pow_mul, mul_comm d 2]; ring

/- ### 3.6 Reduction to Coprime Palindromic `(N, D)` in `S[X]` and Degree Product Bound -/

/-- A reduced endomorphism `(N, D)` for `γ ∈ S` on the Jacobi quartic `C_1`. -/
structure ReducedEndo (γ : K) where
  N : K[X]
  D : K[X]
  hcop : IsCoprime N D
  hN_inS : ∀ i, N.coeff i ∈ S
  hD_inS : ∀ i, D.coeff i ∈ S
  hN0 : N.eval 0 = 0
  hD0 : D.eval 0 = 1
  hN1 : N.coeff 1 = γ
  hdeg_lt : D.natDegree < N.natDegree
  hlc_sq : N.leadingCoeff ^ 2 = 1
  haeval : Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D
  hdiff : (Polynomial.derivative N * D - N * Polynomial.derivative D) ^ 2 * P_K =
    C (γ ^ 2) * (D ^ 4 - C (2 * x1K) * N ^ 2 * D ^ 2 + N ^ 4)

lemma reduce_from_addMixed {γ1 γ2 : K} {d1 d2 : ℕ} {eps1 eps2 : K} {p1 p2 : JPoint}
    (h1 : ValidJPoint γ1 d1 eps1 p1) (h2 : ValidJPoint γ2 d2 eps2 p2)
    (ht1 : p1.typ = false) (ht2 : p2.typ = true)
    (hγ_ne : γ1 + γ2 ≠ 0) :
    Nonempty (ReducedEndo (γ1 + γ2)) := by
  classical
  have hp := addMixed_props h1 h2 ht1 ht2
  obtain ⟨hNinS, hDinS, _, hNt0, hDt0, _, hNtdeg, hDtdeg, _, hpal, haeval_t, _, _⟩ := hp
  set Nt := (addMixed p1 p2).N
  set Dt := (addMixed p1 p2).D
  set M := 2 * (d1 + d2)
  -- Take `g0 = gcd Nt Dt`, normalize so `g.eval 0 = 1`.
  set g0 := EuclideanDomain.gcd Nt Dt
  have hg0_dvd_N : g0 ∣ Nt := EuclideanDomain.gcd_dvd_left Nt Dt
  have hg0_dvd_D : g0 ∣ Dt := EuclideanDomain.gcd_dvd_right Nt Dt
  have hg0_eval_ne : g0.eval 0 ≠ 0 := by
    obtain ⟨q, hq⟩ := hg0_dvd_D
    intro h0
    have := congr_arg (Polynomial.eval 0) hq
    rw [hDt0, Polynomial.eval_mul, h0, zero_mul] at this
    exact one_ne_zero this
  set c0 := (g0.eval 0)⁻¹
  set g := C c0 * g0
  have hg0 : g.eval 0 = 1 := by simp [g, c0, inv_mul_cancel₀ hg0_eval_ne]
  have hg_ne : g ≠ 0 := by
    intro h; have := congr_arg (Polynomial.eval 0) h; rw [hg0, Polynomial.eval_zero] at this
    exact one_ne_zero this
  have hg_dvd_N : g ∣ Nt := by
    obtain ⟨q, hq⟩ := hg0_dvd_N
    refine ⟨C (g0.eval 0) * q, ?_⟩
    calc Nt = g0 * q := hq
      _ = C (c0 * g0.eval 0) * (g0 * q) := by
          rw [show c0 * g0.eval 0 = 1 from inv_mul_cancel₀ hg0_eval_ne, map_one, one_mul]
      _ = C c0 * g0 * (C (g0.eval 0) * q) := by rw [map_mul]; ring
  have hg_dvd_D : g ∣ Dt := by
    obtain ⟨q, hq⟩ := hg0_dvd_D
    refine ⟨C (g0.eval 0) * q, ?_⟩
    calc Dt = g0 * q := hq
      _ = C (c0 * g0.eval 0) * (g0 * q) := by
          rw [show c0 * g0.eval 0 = 1 from inv_mul_cancel₀ hg0_eval_ne, map_one, one_mul]
      _ = C c0 * g0 * (C (g0.eval 0) * q) := by rw [map_mul]; ring
  obtain ⟨N, hNt_eq⟩ := hg_dvd_N
  obtain ⟨D, hDt_eq⟩ := hg_dvd_D
  -- `N` and `D` are coprime (from Bézout for `g0 = gcd Nt Dt`).
  have hcop : IsCoprime N D := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab Nt Dt
    refine ⟨C c0 * EuclideanDomain.gcdA Nt Dt, C c0 * EuclideanDomain.gcdB Nt Dt, ?_⟩
    have hmul : g * (C c0 * EuclideanDomain.gcdA Nt Dt * N + C c0 * EuclideanDomain.gcdB Nt Dt * D) = g * 1 := by
      calc g * (C c0 * EuclideanDomain.gcdA Nt Dt * N + C c0 * EuclideanDomain.gcdB Nt Dt * D)
          = C c0 * ((g * N) * EuclideanDomain.gcdA Nt Dt + (g * D) * EuclideanDomain.gcdB Nt Dt) := by ring
        _ = C c0 * (Nt * EuclideanDomain.gcdA Nt Dt + Dt * EuclideanDomain.gcdB Nt Dt) := by
              rw [← hNt_eq, ← hDt_eq]
        _ = C c0 * g0 := by rw [← hbez]
        _ = g * 1 := by simp [g]
    exact mul_left_cancel₀ hg_ne hmul
  -- `N.eval 0 = 0`, `D.eval 0 = 1`
  have hN0 : N.eval 0 = 0 := by
    have h := congr_arg (Polynomial.eval 0) hNt_eq
    rw [hNt0, Polynomial.eval_mul, hg0, one_mul] at h; exact h.symm
  have hD0 : D.eval 0 = 1 := by
    have h := congr_arg (Polynomial.eval 0) hDt_eq
    rw [hDt0, Polynomial.eval_mul, hg0, one_mul] at h; exact h.symm
  have hD_ne : D ≠ 0 := by
    intro h; rw [h, Polynomial.eval_zero] at hD0; exact zero_ne_one hD0
  -- `S`-integrality via `gauss_mul_inS` and `gauss_div_inS`!
  have hD_g_inS : (∀ i, g.coeff i ∈ S) ∧ (∀ i, D.coeff i ∈ S) := by
    refine gauss_mul_inS ?_ hg0 hD0
    rw [← hDt_eq]; exact hDinS
  have hN_inS : ∀ i, N.coeff i ∈ S := by
    refine gauss_div_inS ?_ hD_g_inS.1 hg0
    rw [mul_comm, ← hNt_eq]; exact hNinS
  -- PowerSeries relation for `(N, D)`
  have haeval : Polynomial.aeval T_ps N = PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps D := by
    have hg_ps_ne : Polynomial.aeval T_ps g ≠ 0 := by
      intro h0
      have := congr_arg PowerSeries.constantCoeff h0
      rw [aeval_T_ps_constantCoeff, hg0, map_zero] at this
      exact one_ne_zero this
    have hmul : Polynomial.aeval T_ps g * Polynomial.aeval T_ps N =
        Polynomial.aeval T_ps g * (PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps D) := by
      calc Polynomial.aeval T_ps g * Polynomial.aeval T_ps N
          = Polynomial.aeval T_ps (g * N) := (map_mul _ g N).symm
        _ = Polynomial.aeval T_ps Nt := by rw [← hNt_eq]
        _ = PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps Dt := haeval_t
        _ = PowerSeries.rescale (γ1 + γ2) T_ps * (Polynomial.aeval T_ps g * Polynomial.aeval T_ps D) := by
              rw [hDt_eq, map_mul]
        _ = Polynomial.aeval T_ps g * (PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps D) := by ring
    exact mul_left_cancel₀ hg_ps_ne hmul
  have hN1 : N.coeff 1 = γ1 + γ2 := poly_coeff_one_of_aeval_eq haeval hD0
  have hN_ne : N ≠ 0 := by
    intro h; rw [h, Polynomial.coeff_zero] at hN1; exact hγ_ne hN1.symm
  -- Palindromic reduction: `revDeg d N * N = revDeg d D * D` where `d = max N.natDegree D.natDegree`
  set k := g.natDegree
  set d := max N.natDegree D.natDegree
  have hN_le_d : N.natDegree ≤ d := le_max_left _ _
  have hD_le_d : D.natDegree ≤ d := le_max_right _ _
  have hdk_le_M : d + k ≤ M := by
    have hNt_deg : Nt.natDegree = k + N.natDegree := by
      rw [hNt_eq, Polynomial.natDegree_mul hg_ne hN_ne]
    have hDt_deg : Dt.natDegree = k + D.natDegree := by
      rw [hDt_eq, Polynomial.natDegree_mul hg_ne hD_ne]
    omega
  set r := M - (d + k)
  have hM_eq : M = (d + k) + r := by omega
  have hrev_Nt : revDeg M Nt = X ^ r * (revDeg k g * revDeg d N) := by
    have hNt_le : Nt.natDegree ≤ d + k := by
      rw [hNt_eq, Polynomial.natDegree_mul hg_ne hN_ne]; omega
    rw [hM_eq, revDeg_shift hNt_le, hNt_eq, add_comm d k, revDeg_mul (le_refl k) hN_le_d]
  have hrev_Dt : revDeg M Dt = X ^ r * (revDeg k g * revDeg d D) := by
    have hDt_le : Dt.natDegree ≤ d + k := by
      rw [hDt_eq, Polynomial.natDegree_mul hg_ne hD_ne]; omega
    rw [hM_eq, revDeg_shift hDt_le, hDt_eq, add_comm d k, revDeg_mul (le_refl k) hD_le_d]
  have hrev_g_ne : revDeg k g ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : K[X] => p.coeff k) h0
    rw [revDeg_coeff, if_pos (le_refl k), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, hg0,
      Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hpal_red : revDeg d N * N = revDeg d D * D := by
    rw [hrev_Nt, hrev_Dt, hNt_eq, hDt_eq] at hpal
    have hfac_ne : X ^ r * revDeg k g * g ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hrev_g_ne) hg_ne
    have hmul : (X ^ r * revDeg k g * g) * (revDeg d N * N) =
        (X ^ r * revDeg k g * g) * (revDeg d D * D) := by linear_combination hpal
    exact mul_left_cancel₀ hfac_ne hmul
  -- Deduce `revDeg d N = C c * D`, `revDeg d D = C c * N`, `D.natDegree < N.natDegree`, `c^2 = 1`!
  have hD_dvd_revN : D ∣ revDeg d N := by
    have hdiv : D ∣ revDeg d N * N := ⟨revDeg d D, by linear_combination hpal_red⟩
    exact hcop.symm.dvd_of_dvd_mul_right hdiv
  obtain ⟨q, hq⟩ := hD_dvd_revN
  have hrevD_eq : revDeg d D = N * q := by
    have hmul : D * (revDeg d D) = D * (N * q) := by
      calc D * revDeg d D = revDeg d D * D := mul_comm _ _
        _ = revDeg d N * N := hpal_red.symm
        _ = (D * q) * N := by rw [hq]
        _ = D * (N * q) := by ring
    exact mul_left_cancel₀ hD_ne hmul
  have hrevN_ne : revDeg d N ≠ 0 := by
    intro h0
    have := congr_arg (revDeg d) h0
    rw [revDeg_revDeg hN_le_d, revDeg_zero] at this
    exact hN_ne this
  have hrevD_ne : revDeg d D ≠ 0 := by
    intro h0
    have := congr_arg (revDeg d) h0
    rw [revDeg_revDeg hD_le_d, revDeg_zero] at this
    exact hD_ne this
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hrevN_ne hq
  have hd_pos : 1 ≤ d := by
    have hNdeg_pos : 1 ≤ N.natDegree := by
      by_contra h0
      have h0' : N.natDegree = 0 := by omega
      have hN1' : N.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hN1] at hN1'; exact hγ_ne hN1'
    omega
  -- Prove `D.natDegree < d` by contradiction!
  have hD_lt_d : D.natDegree < d := by
    by_contra hnot
    have hDd_eq : D.natDegree = d := by omega
    have hq_deg0 : q.natDegree = 0 := by
      have h1 := revDeg_natDegree_le d N
      rw [hq, Polynomial.natDegree_mul hD_ne hq_ne, hDd_eq] at h1
      omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hq_deg0
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, map_zero] at hc; exact hq_ne hc.symm
    rw [← hc] at hrevD_eq
    have hDcoeff_d : D.coeff d = 0 := by
      have h0 := congr_arg (fun p : K[X] => p.coeff 0) hrevD_eq
      rw [revDeg_coeff, if_pos (Nat.zero_le d), Nat.sub_zero, Polynomial.coeff_mul_C,
        Polynomial.coeff_zero_eq_eval_zero, hN0, zero_mul] at h0
      exact h0
    have hlead := Polynomial.leadingCoeff_ne_zero.mpr hD_ne
    rw [Polynomial.leadingCoeff, hDd_eq, hDcoeff_d] at hlead
    exact hlead rfl
  have hNd_eq : N.natDegree = d := by omega
  have hq_deg0 : q.natDegree = 0 := by
    have h1 := revDeg_natDegree_le d D
    rw [hrevD_eq, Polynomial.natDegree_mul hN_ne hq_ne, hNd_eq] at h1
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hq_deg0
  rw [← hc] at hq hrevD_eq
  have hc_eq_lc : c = N.leadingCoeff := by
    have h0 := congr_arg (fun p : K[X] => p.coeff 0) hq
    rw [revDeg_coeff, if_pos (Nat.zero_le d), Nat.sub_zero, Polynomial.coeff_mul_C,
      Polynomial.coeff_zero_eq_eval_zero, hD0, one_mul] at h0
    rw [Polynomial.leadingCoeff, hNd_eq, h0]
  have hlc_sq : N.leadingCoeff ^ 2 = 1 := by
    have hd_eq := congr_arg (fun p : K[X] => p.coeff d) hrevD_eq
    rw [revDeg_coeff, if_pos (le_refl d), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, hD0,
      Polynomial.coeff_mul_C, ← hNd_eq, ← Polynomial.leadingCoeff, hc_eq_lc] at hd_eq
    calc N.leadingCoeff ^ 2 = N.leadingCoeff * N.leadingCoeff := sq _
      _ = 1 := hd_eq.symm
  exact ⟨⟨N, D, hcop, hN_inS, hD_g_inS.2, hN0, hD0, hN1, by omega, hlc_sq, haeval,
    poly_diff_curve_of_aeval_eq haeval⟩⟩

/-- For any split prime `p = a^2 + 7*b^2` (`a, b ≥ 1`, `a + b` odd), construct BOTH reduced
endomorphisms `e_plus` (for `a + b*s`) and `e_minus` (for `a - b*s`), with degree product
`e_plus.N.natDegree * e_minus.N.natDegree ≤ p^2`! -/
lemma exists_split_reduced_endos {p a b : ℕ}
    (hp_eq : p = a ^ 2 + 7 * b ^ 2) (ha : 1 ≤ a) (hb : 1 ≤ b) (hpar : (a + b) % 2 = 1) :
    ∃ (ep : ReducedEndo ((a : K) + (b : K) * Quad7.s))
      (em : ReducedEndo ((a : K) - (b : K) * Quad7.s)),
      ep.N.natDegree * em.N.natDegree ≤ p ^ 2 := by
  obtain ⟨eps_a, pt_a, htyp_a, hval_a⟩ := exists_validJPoint_nat a ha
  obtain ⟨eps_b, pt_b, htyp_b, hval_b⟩ := exists_validJPoint_nat b hb
  let pt_bs := composeWithS (b ^ 2) pt_b
  have hval_bs := valid_composeWithS hval_b
  let pt_neg_bs := negJPoint pt_bs
  have hval_neg_bs := valid_negJPoint hval_bs
  have hpi_ne : (a : K) + (b : K) * Quad7.s ≠ 0 := by
    intro h0
    have hre := congr_arg Quad7.re h0
    simp [Quad7.s] at hre
    omega
  have hpibar_ne : (a : K) - (b : K) * Quad7.s ≠ 0 := by
    intro h0
    have hre := congr_arg Quad7.re h0
    simp [Quad7.s] at hre
    omega
  have htyp_bs : pt_bs.typ = pt_b.typ := by
    simp only [pt_bs, composeWithS]; cases pt_b.typ <;> rfl
  have htyp_neg_bs : pt_neg_bs.typ = pt_b.typ := by
    simp only [pt_neg_bs, negJPoint, htyp_bs]
  -- Either `a` is odd and `b` is even, or `a` is even and `b` is odd.
  have hbuild : Nonempty (ReducedEndo ((a : K) + (b : K) * Quad7.s)) ∧
      Nonempty (ReducedEndo ((a : K) - (b : K) * Quad7.s)) := by
    by_cases ha_even : a % 2 = 0
    · have hb_odd : b % 2 ≠ 0 := by omega
      have hta : pt_a.typ = true := by rw [htyp_a]; simp [ha_even]
      have htb : pt_bs.typ = false := by rw [htyp_bs, htyp_b]; simp only [beq_eq_false_iff_ne]; exact hb_odd
      have htb' : pt_neg_bs.typ = false := by rw [htyp_neg_bs, htyp_b]; simp only [beq_eq_false_iff_ne]; exact hb_odd
      constructor
      · have h := reduce_from_addMixed hval_bs hval_a htb hta (by rw [add_comm]; exact hpi_ne)
        rwa [add_comm] at h
      · have h := reduce_from_addMixed hval_neg_bs hval_a htb' hta
          (by rw [show -((b : K) * Quad7.s) + (a : K) = (a : K) - (b : K) * Quad7.s by ring]; exact hpibar_ne)
        rwa [show -((b : K) * Quad7.s) + (a : K) = (a : K) - (b : K) * Quad7.s by ring] at h
    · have hb_even : b % 2 = 0 := by omega
      have hta : pt_a.typ = false := by rw [htyp_a]; simp only [beq_eq_false_iff_ne]; exact ha_even
      have htb : pt_bs.typ = true := by rw [htyp_bs, htyp_b]; simp [hb_even]
      have htb' : pt_neg_bs.typ = true := by rw [htyp_neg_bs, htyp_b]; simp [hb_even]
      constructor
      · exact reduce_from_addMixed hval_a hval_bs hta htb hpi_ne
      · have h := reduce_from_addMixed hval_a hval_neg_bs hta htb'
          (by rw [← sub_eq_add_neg]; exact hpibar_ne)
        rwa [← sub_eq_add_neg] at h
  obtain ⟨⟨ep⟩, ⟨em⟩⟩ := hbuild
  -- Prove `ep.N.natDegree * em.N.natDegree ≤ p ^ 2` by composing `em` with `ep` and comparing to `[p]`!
  let π : K := (a : K) + (b : K) * Quad7.s
  let πbar : K := (a : K) - (b : K) * Quad7.s
  have hprod : π * πbar = (p : K) := by
    have hp_cast : (p : K) = (a : K) ^ 2 + 7 * (b : K) ^ 2 := by rw [hp_eq]; push_cast; ring
    have hs2 : (Quad7.s : K) ^ 2 = -7 := by
      rw [Quad7.s_sq]; ext <;> simp [Quad7.ofBase]
    calc π * πbar = (a : K) ^ 2 - (b : K) ^ 2 * (Quad7.s : K) ^ 2 := by simp only [π, πbar]; ring
      _ = (a : K) ^ 2 + 7 * (b : K) ^ 2 := by rw [hs2]; ring
      _ = (p : K) := hp_cast.symm
  have hp_ge1 : 1 ≤ p := by nlinarith
  have hp_odd : p % 2 = 1 := by
    rw [hp_eq]
    have h1 : (a ^ 2 + 7 * b ^ 2) % 2 = (a + b) % 2 := by
      have ha2 : a ^ 2 % 2 = a % 2 := by
        rw [sq, Nat.mul_mod]; cases Nat.mod_two_eq_zero_or_one a with | inl h => simp [h] | inr h => simp [h]
      have hb2 : b ^ 2 % 2 = b % 2 := by
        rw [sq, Nat.mul_mod]; cases Nat.mod_two_eq_zero_or_one b with | inl h => simp [h] | inr h => simp [h]
      omega
    omega
  obtain ⟨eps_p, pt_p, htyp_p, hval_p⟩ := exists_validJPoint_nat p hp_ge1
  have ht_p : pt_p.typ = false := by
    rw [htyp_p]; simp only [beq_eq_false_iff_ne]; omega
  have hdeg_p := hval_p.hdeg; have heval_p := hval_p.heval
  simp only [ht_p, Bool.false_eq_true, ↓reduceIte] at hdeg_p heval_p
  set dm := em.N.natDegree
  set dp := ep.N.natDegree
  set Nc := homEval em.N ep.N ep.D dm
  set Dc := homEval em.D ep.N ep.D dm
  have hem_ne : em.N ≠ 0 := by
    intro h0; have := em.hlc_sq; rw [h0, Polynomial.leadingCoeff_zero, zero_pow two_ne_zero] at this
    exact zero_ne_one this
  have hNc_deg : Nc.natDegree = dm * dp :=
    homEval_natDegree_exact rfl hem_ne rfl ep.hdeg_lt
  have hNc_cop : IsCoprime Nc Dc :=
    homEval_coprime em.hcop ep.hcop rfl hem_ne (le_of_lt em.hdeg_lt)
  have haeval_comp : Polynomial.aeval T_ps Nc =
      PowerSeries.rescale (p : K) T_ps * Polynomial.aeval T_ps Dc := by
    rw [homEval_aeval (le_refl dm) ep.haeval, homEval_aeval (le_of_lt em.hdeg_lt) ep.haeval,
      ← ps_rescale_aeval, ← ps_rescale_aeval, em.haeval, map_mul, ps_rescale_mul, hprod]
    ring
  have hcross : Nc * pt_p.D = pt_p.N * Dc := by
    apply aeval_T_ps_injective
    simp only [map_mul]
    calc Polynomial.aeval T_ps Nc * Polynomial.aeval T_ps pt_p.D
        = PowerSeries.rescale (p : K) T_ps * Polynomial.aeval T_ps Dc * Polynomial.aeval T_ps pt_p.D := by
            rw [haeval_comp]
      _ = (PowerSeries.rescale (p : K) T_ps * Polynomial.aeval T_ps pt_p.D) * Polynomial.aeval T_ps Dc := by
            ring
      _ = Polynomial.aeval T_ps pt_p.N * Polynomial.aeval T_ps Dc := by rw [← heval_p.1]
  have hNc_dvd : Nc ∣ pt_p.N :=
    hNc_cop.dvd_of_dvd_mul_right ⟨pt_p.D, hcross.symm⟩
  have hNp_ne : pt_p.N ≠ 0 := by
    intro h0
    have h1 := poly_coeff_one_of_aeval_eq heval_p.1 hval_p.hD0
    rw [h0, Polynomial.coeff_zero] at h1
    have hp_ne : (p : K) ≠ 0 := by rw [Nat.cast_ne_zero]; omega
    exact hp_ne h1.symm
  have hle : Nc.natDegree ≤ pt_p.N.natDegree := Polynomial.natDegree_le_of_dvd hNc_dvd hNp_ne
  rw [hNc_deg, mul_comm dm dp] at hle
  exact ⟨ep, em, le_trans hle hdeg_p.2.1⟩

end Module3

end SplitCase

end Conjecture1Proof

end OeisA190969
