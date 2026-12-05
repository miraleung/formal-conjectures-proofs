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
public import Erdos308.Ws53ClearingCore
public import Erdos308.Ws53Chebyshev30
public import Erdos308.Ws53SmallLoss
public import Erdos308.Ws53DyadicFourier
public import Erdos308.Ws53DyadicFamily
public import Erdos308.Ws53SkipBound

/-!
# Erdős Problem 308: Dyadic Prime-Chain Budget Assembly (`N ≥ 2 ^ 35`)

Combines the abstract clearing engine (`Ws53ClearingCore`), the 30-factorial Chebyshev bounds
(`Ws53Chebyshev30`), the small-prime and forbidden-power loss bounds (`Ws53SmallLoss`), the
dyadic prime-chain Fourier covering certificates (`Ws53DyadicFourier`), the concrete dyadic
`ClearingFamily` (`Ws53DyadicFamily`), and the skipped-prime harmonic loss bounds
(`Ws53SkipBound`) to prove representability for all `N ≥ 2 ^ 35` and `1 ≤ k ≤ H_N - 11/4`.
-/

@[expose] public section

namespace Erdos308Ws53DyadicBudget

open Erdos308Ws53ClearingCore
open Erdos308Ws53Chebyshev30
open Erdos308Ws53SmallLoss
open Erdos308Ws53DyadicFourier
open Erdos308Ws53DyadicFamily
open Erdos308Ws53SkipBound

/-! ### Section 1: Padé, Logarithm, Chebyshev, and Small-Loss Helpers -/

/-- Rational Padé upper bound for `log (1 + u)` on `u ≥ 0`. -/
private noncomputable def pade (u : ℝ) : ℝ := u * (6 + u) / (6 + 4 * u)

private lemma log_one_add_le_pade {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ pade u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [pade]
  let f : ℝ → ℝ := fun t => t * (6 + t) / (6 + 4 * t) - Real.log (1 + t)
  let f' : ℝ → ℝ := fun t => 4 * t ^ 3 / ((6 + 4 * t) ^ 2 * (1 + t))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (f' t) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 6 + 4 * t := by linarith [ht.1]
    have hnum : HasDerivAt (fun x : ℝ => x * (6 + x)) (1 * (6 + t) + t * (0 + 1)) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_const t (6 : ℝ)).add (hasDerivAt_id t))
    have hden : HasDerivAt (fun x : ℝ => 6 + 4 * x) (0 + 4 * 1) t :=
      (hasDerivAt_const t (6 : ℝ)).add ((hasDerivAt_id t).const_mul 4)
    have hquot : HasDerivAt (fun x : ℝ => x * (6 + x) / (6 + 4 * x))
        (((1 * (6 + t) + t * (0 + 1)) * (6 + 4 * t) - t * (6 + t) * (0 + 4 * 1)) /
          (6 + 4 * t) ^ 2) t :=
      hnum.div hden h2.ne'
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((0 + 1) / (1 + t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1.ne'
    have hsub := hquot.sub hlog
    have hf'_eq :
        ((1 * (6 + t) + t * (0 + 1)) * (6 + 4 * t) - t * (6 + t) * (0 + 4 * 1)) /
            (6 + 4 * t) ^ 2 - (0 + 1) / (1 + t) = f' t := by
      dsimp [f']
      rw [div_sub_div _ _ (pow_ne_zero 2 h2.ne') h1.ne']
      congr 1
      ring
    rw [hf'_eq] at hsub
    exact hsub
  have hcont : ContinuousOn f (Set.Icc 0 u) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope f f' hpos hcont
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩) with ⟨ξ, hξ, hslope⟩
  have hf'nn : 0 ≤ f' ξ := by
    dsimp [f']
    have hξ0 : 0 < ξ := hξ.1
    positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hfu_nn : 0 ≤ f u := by
    rw [hf0, sub_zero, sub_zero] at hslope
    have hmul : 0 ≤ f u / u := hslope ▸ hf'nn
    have := mul_nonneg hmul hpos.le
    rwa [div_mul_cancel₀ _ hpos.ne'] at this
  simp only [f, pade] at hfu_nn ⊢
  linarith

private lemma pade_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    pade u ≤ pade v := by
  unfold pade
  have hv : 0 ≤ v := le_trans hu huv
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hdiff :
      v * (6 + v) * (6 + 4 * u) - u * (6 + u) * (6 + 4 * v) =
        (v - u) * (36 + 6 * u + 6 * v + 4 * u * v) := by ring
  have hnn : 0 ≤ (v - u) * (36 + 6 * u + 6 * v + 4 * u * v) :=
    mul_nonneg (sub_nonneg.mpr huv) (by positivity)
  linarith

private lemma skipF_tail_le_pade {logN ly Δ : ℝ} (hly : 0 < ly)
    (hc : 0 ≤ Δ - Real.log 4) (hlogN : logN = ly + Δ) :
    (skipF logN Δ - skipF logN (Real.log 4)) - (Δ - Real.log 4) * Real.log ly ≤
      (Δ - Real.log 4) ^ 2 * (3 * ly + (Δ - Real.log 4)) /
        (ly * (6 * ly + 4 * (Δ - Real.log 4))) := by
  set c : ℝ := Δ - Real.log 4
  have hlyc : 0 < ly + c := by linarith
  have hsub1 : logN - Δ = ly := by linarith
  have hsub2 : logN - Real.log 4 = ly + c := by linarith
  have hlhs :
      (skipF logN Δ - skipF logN (Real.log 4)) - c * Real.log ly =
        (ly + c) * Real.log (1 + c / ly) - c := by
    unfold skipF
    rw [hsub1, hsub2]
    have hdiv : 1 + c / ly = (ly + c) / ly := by field_simp [hly.ne']
    rw [hdiv, Real.log_div hlyc.ne' hly.ne']
    ring
  rw [hlhs]
  have hpade := log_one_add_le_pade (div_nonneg hc hly.le)
  have hpade_eq : pade (c / ly) = c * (6 * ly + c) / (ly * (6 * ly + 4 * c)) := by
    unfold pade
    have hden : 6 * ly + 4 * c ≠ 0 := by linarith
    field_simp [hly.ne', hden]
  rw [hpade_eq] at hpade
  have hmul := mul_le_mul_of_nonneg_left hpade hlyc.le
  have hden_pos : 0 < ly * (6 * ly + 4 * c) := by positivity
  have hident :
      (ly + c) * (c * (6 * ly + c) / (ly * (6 * ly + 4 * c))) - c =
        c ^ 2 * (3 * ly + c) / (ly * (6 * ly + 4 * c)) := by
    field_simp [hden_pos.ne']
    ring
  linarith

private lemma skipF_tail_mono {c₁ c₂ ly₁ ly₂ : ℝ} (hc1 : 0 ≤ c₁) (hc12 : c₁ ≤ c₂)
    (hly1 : 0 < ly₁) (hly12 : ly₁ ≤ ly₂) :
    c₁ ^ 2 * (3 * ly₂ + c₁) / (ly₂ * (6 * ly₂ + 4 * c₁)) ≤
      c₂ ^ 2 * (3 * ly₁ + c₂) / (ly₁ * (6 * ly₁ + 4 * c₂)) := by
  have hc2 : 0 ≤ c₂ := le_trans hc1 hc12
  have hly2 : 0 < ly₂ := lt_of_lt_of_le hly1 hly12
  have hstep1 :
      c₁ ^ 2 * (3 * ly₂ + c₁) / (ly₂ * (6 * ly₂ + 4 * c₁)) ≤
        c₂ ^ 2 * (3 * ly₂ + c₂) / (ly₂ * (6 * ly₂ + 4 * c₂)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        c₂ ^ 2 * (3 * ly₂ + c₂) * (ly₂ * (6 * ly₂ + 4 * c₁)) -
          c₁ ^ 2 * (3 * ly₂ + c₁) * (ly₂ * (6 * ly₂ + 4 * c₂)) =
        ly₂ * (c₂ - c₁) * (18 * ly₂ ^ 2 * (c₁ + c₂) +
          6 * ly₂ * (c₁ ^ 2 + 3 * c₁ * c₂ + c₂ ^ 2) + 4 * c₁ * c₂ * (c₁ + c₂)) := by ring
    have hnn : 0 ≤ ly₂ * (c₂ - c₁) * (18 * ly₂ ^ 2 * (c₁ + c₂) +
        6 * ly₂ * (c₁ ^ 2 + 3 * c₁ * c₂ + c₂ ^ 2) + 4 * c₁ * c₂ * (c₁ + c₂)) := by
      have h1 : 0 ≤ c₂ - c₁ := sub_nonneg.mpr hc12
      have h2 : 0 ≤ 18 * ly₂ ^ 2 * (c₁ + c₂) +
          6 * ly₂ * (c₁ ^ 2 + 3 * c₁ * c₂ + c₂ ^ 2) + 4 * c₁ * c₂ * (c₁ + c₂) := by positivity
      positivity
    linarith
  have hstep2 :
      c₂ ^ 2 * (3 * ly₂ + c₂) / (ly₂ * (6 * ly₂ + 4 * c₂)) ≤
        c₂ ^ 2 * (3 * ly₁ + c₂) / (ly₁ * (6 * ly₁ + 4 * c₂)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        c₂ ^ 2 * (3 * ly₁ + c₂) * (ly₂ * (6 * ly₂ + 4 * c₂)) -
          c₂ ^ 2 * (3 * ly₂ + c₂) * (ly₁ * (6 * ly₁ + 4 * c₂)) =
        c₂ ^ 2 * (ly₂ - ly₁) * (18 * ly₁ * ly₂ + 6 * c₂ * (ly₁ + ly₂) + 4 * c₂ ^ 2) := by ring
    have hnn : 0 ≤ c₂ ^ 2 * (ly₂ - ly₁) *
        (18 * ly₁ * ly₂ + 6 * c₂ * (ly₁ + ly₂) + 4 * c₂ ^ 2) := by
      have h1 : 0 ≤ ly₂ - ly₁ := sub_nonneg.mpr hly12
      have h2 : 0 ≤ 18 * ly₁ * ly₂ + 6 * c₂ * (ly₁ + ly₂) + 4 * c₂ ^ 2 := by positivity
      positivity
    linarith
  exact le_trans hstep1 hstep2

private lemma log_three_ge : (1.097 : ℝ) ≤ Real.log 3 := by
  have hpow : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12 := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 19) < Real.log ((3 : ℝ) ^ 12) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [Real.log_two_gt_d9]

private lemma log_four_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  norm_num

private lemma log_le_four_rpow_qroot {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  set u : ℝ := x ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx _
  have hu4 : u ^ 4 = x := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hlogx : Real.log x = 4 * Real.log u := by
    conv_lhs => rw [← hu4]
    rw [Real.log_pow]
    norm_num
  have h1 := Real.log_le_sub_one_of_pos hu_pos
  linarith

private lemma theta_upper_1081 {x : ℝ} (hx : (6000000 : ℝ) ≤ x) :
    Chebyshev.theta x ≤ (1.081 : ℝ) * x := by
  have hboot := theta_upper_boot_sqrt x (by linarith)
  have hC : (90 / 77 : ℝ) * A_cheb ≤ 1.07685 := by linarith [A_cheb_bounds.2]
  have hsq : Real.sqrt x ≤ x / 2449 := by
    have h1 : (2449 : ℝ) ≤ Real.sqrt x := by
      have : (2449 : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg x) this
    have hmul := Real.mul_self_sqrt (show 0 ≤ x by linarith)
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  nlinarith

private lemma theta_upper_1105 {x : ℝ} (hx : (131072 : ℝ) ≤ x) :
    Chebyshev.theta x ≤ (1.105 : ℝ) * x := by
  have hboot := theta_upper_boot_sqrt x (by linarith)
  have hC : (90 / 77 : ℝ) * A_cheb ≤ 1.07685 := by linarith [A_cheb_bounds.2]
  have hsq : Real.sqrt x ≤ x / 362 := by
    have h1 : (362 : ℝ) ≤ Real.sqrt x := by
      have : (362 : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg x) this
    have hmul := Real.mul_self_sqrt (show 0 ≤ x by linarith)
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  nlinarith

private lemma theta_upper_140 {x : ℝ} (hx : (1023 : ℝ) ≤ x) :
    Chebyshev.theta x ≤ (1.40 : ℝ) * x := by
  have hboot := theta_upper_boot_sqrt x (by linarith)
  have hC : (90 / 77 : ℝ) * A_cheb ≤ 1.07685 := by linarith [A_cheb_bounds.2]
  have hsq : Real.sqrt x ≤ x / 31 := by
    have h1 : (31 : ℝ) ≤ Real.sqrt x := by
      have : (31 : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg x) this
    have hmul := Real.mul_self_sqrt (show 0 ≤ x by linarith)
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  nlinarith

private lemma theta_lower_0920 {x : ℝ} (hx : (6000000 : ℝ) ≤ x) :
    (0.920 : ℝ) * x ≤ Chebyshev.theta x := by
  have hlo := theta_lower x (by linarith)
  have hA : (0.92129 : ℝ) ≤ A_cheb := le_of_lt A_cheb_bounds.1
  have hx_pos : 0 < x := by linarith
  set u : ℝ := x ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
  have hu4 : u ^ 4 = x := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hu_ge : (49 : ℝ) ≤ u := by
    have : (49 : ℝ) ^ 4 ≤ u ^ 4 := by rw [hu4]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hu_pos.le this
  have hsq : Real.sqrt x ≤ x / 2449 := by
    have h1 : (2449 : ℝ) ≤ Real.sqrt x := by
      have : (2449 : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
        rw [Real.sq_sqrt hx_pos.le]
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg x) this
    have hmul := Real.mul_self_sqrt hx_pos.le
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hlog : Real.log x ≤ 4 * u := log_le_four_rpow_qroot hx_pos
  have hu_le : u ≤ x / (49 ^ 3 : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]
    have hu2 : (49 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
    have hu3 : (49 : ℝ) ^ 3 ≤ u ^ 3 := by nlinarith
    have : u * u ^ 3 = x := by rw [← hu4]; ring
    nlinarith
  nlinarith

private lemma theta_lower_089 {x : ℝ} (hx : (16383 : ℝ) ≤ x) :
    (0.89 : ℝ) * x ≤ Chebyshev.theta x := by
  have hlo := theta_lower x (by linarith)
  have hA : (0.92129 : ℝ) ≤ A_cheb := le_of_lt A_cheb_bounds.1
  have hx_pos : 0 < x := by linarith
  set u : ℝ := x ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
  have hu4 : u ^ 4 = x := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hu_ge : (11 : ℝ) ≤ u := by
    have : (11 : ℝ) ^ 4 ≤ u ^ 4 := by rw [hu4]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hu_pos.le this
  have hsq : Real.sqrt x ≤ x / 127 := by
    have h1 : (127 : ℝ) ≤ Real.sqrt x := by
      have : (127 : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
        rw [Real.sq_sqrt hx_pos.le]
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg x) this
    have hmul := Real.mul_self_sqrt hx_pos.le
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hlog : Real.log x ≤ 4 * u := log_le_four_rpow_qroot hx_pos
  have hu_le : u ≤ x / (11 ^ 3 : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]
    have hu2 : (11 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
    have hu3 : (11 : ℝ) ^ 3 ≤ u ^ 3 := by nlinarith
    have : u * u ^ 3 = x := by rw [← hu4]; ring
    nlinarith
  nlinarith

private lemma rsmall_le_0005 {N : ℕ} (hN : 2 ^ 35 ≤ N) :
    (2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (0.005 : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hN_pos _
  have hu4 : u ^ 4 = (N : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hu_ge : (400 : ℝ) ≤ u := by
    have h4 : (400 : ℝ) ^ 4 ≤ u ^ 4 := by
      have hNR : ((2 ^ 35 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [hu4]
      norm_num at hNR ⊢
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hu_pos.le h4
  rw [div_le_iff₀ hu_pos]
  linarith

private lemma forbiddenPowSet_sum_le_0002 {N y : ℕ} (hN : 2 ^ 35 ≤ N) (hy : y ≤ N) :
    ∑ n ∈ forbiddenPowSet N y, (1 : ℝ) / n ≤ (0.002 : ℝ) := by
  classical
  have hsub :
      forbiddenPowSet N y ⊆
        (Finset.Icc 1 N).filter (fun n => ∃ q f, q.Prime ∧ 3 ≤ q ∧ q ≤ y ∧ 2 ≤ f ∧
          q ^ f ≤ N ∧ N < q ^ (f + 1) ∧ q ^ f ∣ n) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hne⟩
    rcases hne with ⟨⟨q, f⟩, hqf⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hqf
    refine Finset.mem_filter.mpr ⟨hnIcc, q, f, hqf.1.1.2, hqf.1.1.1.1, hqf.1.1.1.2,
      hqf.1.2.1, hqf.2.1, hqf.2.2.1, hqf.2.2.2⟩
  have h1 :
      ∑ n ∈ forbiddenPowSet N y, (1 : ℝ) / n ≤
        (Real.log (N : ℝ) / 3 + 1) / (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) +
          (Real.log (N : ℝ) / 4 + 1) / (N : ℝ) ^ ((5 : ℝ) / 12) := by
    calc ∑ n ∈ forbiddenPowSet N y, (1 : ℝ) / n
        ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∃ q f, q.Prime ∧ 3 ≤ q ∧ q ≤ y ∧ 2 ≤ f ∧
            q ^ f ≤ N ∧ N < q ^ (f + 1) ∧ q ^ f ∣ n), (1 : ℝ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := sum_forbiddenPowSet_le N y (by omega) hy
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set w : ℝ := (N : ℝ) ^ ((1 : ℝ) / 12)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hN_pos _
  have hw12 : w ^ 12 = (N : ℝ) := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hw4 : w ^ 4 = (N : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hw5 : w ^ 5 = (N : ℝ) ^ ((5 : ℝ) / 12) := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hw_ge : (7.55 : ℝ) ≤ w := by
    have h12 : (7.55 : ℝ) ^ 12 ≤ w ^ 12 := by
      have hNR : (34359738368 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 34359738368 ≤ N by omega)
      have h755 : (7.55 : ℝ) ^ 12 ≤ 34359738368 := by norm_num
      rw [hw12]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hw_pos.le h12
  have hlogw : Real.log w ≤ w / 8 + 3 * Real.log 2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := w / 8) (by positivity)
    rw [Real.log_div hw_pos.ne' (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith
  have hlogN : Real.log (N : ℝ) ≤ 1.5 * w + 13 := by
    have hEq : Real.log (N : ℝ) = 12 * Real.log w := by
      conv_lhs => rw [← hw12]
      rw [Real.log_pow]
      norm_num
    linarith [Real.log_two_lt_d9]
  have hw3_ge : (430 : ℝ) ≤ w ^ 3 := by
    have : (7.55 : ℝ) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hw_ge 3
    norm_num at this
    linarith
  have hw4_ge : (3246 : ℝ) ≤ w ^ 4 := by
    have : (7.55 : ℝ) ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ (by norm_num) hw_ge 4
    norm_num at this
    linarith
  have ht1 : (Real.log (N : ℝ) / 3 + 1) / (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (0.001 : ℝ) := by
    rw [← hw4, div_le_iff₀ (by positivity)]
    have hnum : Real.log (N : ℝ) / 3 + 1 ≤ 1.21 * w := by linarith
    have hmul : 1.21 * w ≤ 0.001 * (3 * w ^ 4) := by
      have : w ^ 4 = w * w ^ 3 := by ring
      nlinarith
    linarith
  have ht2 : (Real.log (N : ℝ) / 4 + 1) / (N : ℝ) ^ ((5 : ℝ) / 12) ≤ (0.001 : ℝ) := by
    rw [← hw5, div_le_iff₀ (by positivity)]
    have hnum : Real.log (N : ℝ) / 4 + 1 ≤ 0.94 * w := by linarith
    have hmul : 0.94 * w ≤ 0.001 * w ^ 5 := by
      have : w ^ 5 = w * w ^ 4 := by ring
      nlinarith
    linarith
  linarith

private lemma log_nat_le_of_pow10 {K m : ℕ} (hK : 1 ≤ K) (hpow : K ^ 10 ≤ 2 ^ m) :
    Real.log (K : ℝ) ≤ ((m : ℝ) / 10) * 0.6931471808 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR : (K : ℝ) ^ 10 ≤ (2 : ℝ) ^ m := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have h2 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (Nat.cast_nonneg m)
  linarith

private lemma sqrt_ge_two_pow_half {N lo : ℕ} (hN : 2 ^ lo ≤ N) :
    2 ^ (lo / 2) ≤ Nat.sqrt N := by
  apply Nat.le_sqrt.mpr
  calc 2 ^ (lo / 2) * 2 ^ (lo / 2) = 2 ^ (lo / 2 + lo / 2) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ lo := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ N := hN

private lemma log_div_le_of_div {N L₀ : ℕ} (hL0 : 1 ≤ L₀) (hL0_sq : L₀ * L₀ < N) :
    Real.log ((N : ℝ) / ((N / L₀ : ℕ) : ℝ)) ≤ Real.log ((L₀ + 1 : ℕ) : ℝ) := by
  set y : ℕ := N / L₀
  have hL0_pos : 0 < L₀ := by omega
  have hy_ge_L0 : L₀ ≤ y := (Nat.le_div_iff_mul_le hL0_pos).mpr (le_of_lt hL0_sq)
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by
    have : 1 ≤ L₀ * L₀ := Nat.mul_pos hL0_pos hL0_pos
    omega)
  have hN_lt : N < (y + 1) * L₀ := by
    have h := Nat.lt_mul_div_succ N hL0_pos
    change N < L₀ * (y + 1) at h
    nlinarith
  have hN_le : N ≤ y * (L₀ + 1) := by
    have : (y + 1) * L₀ = y * L₀ + L₀ := by ring
    have : y * (L₀ + 1) = y * L₀ + y := by ring
    omega
  have hdiv_le : (N : ℝ) / (y : ℝ) ≤ ((L₀ + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hy_pos]
    exact_mod_cast (by linarith : N ≤ (L₀ + 1) * y)
  exact Real.log_le_log (div_pos hN_pos hy_pos) hdiv_le

private lemma log_two_pow_le {N k : ℕ} (h : 2 ^ k ≤ N) :
    (k : ℝ) * 0.6931471803 ≤ Real.log (N : ℝ) := by
  have hR : (2 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_pow] at hlog
  have h2 : (k : ℝ) * 0.6931471803 ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_gt_d9) (Nat.cast_nonneg k)
  linarith

private lemma large_prime_ratio_le {N y : ℕ}
    (hsqrt_lo : 131072 ≤ Nat.sqrt N) (hsqrt_le_y : Nat.sqrt N ≤ y)
    {ly_lo lsq_lo : ℝ} (hly_pos : 0 < ly_lo) (hlsq_pos : 0 < lsq_lo)
    (hly_le : ly_lo ≤ Real.log (y : ℝ)) (hlsq_le : lsq_lo ≤ Real.log (Nat.sqrt N : ℝ)) :
    ((((Finset.Ioc (Nat.sqrt N) y).filter Nat.Prime).card : ℝ) / (y : ℝ)) ≤
      (1.105 : ℝ) / ly_lo + (1.105 : ℝ) / lsq_lo ^ 2 := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi := prime_count_Ioc_le (y := Nat.sqrt N) (X := y) (c_hi := 1.105) (c_lo := 0)
    (by omega) hsqrt_le_y (by norm_num)
    (fun n hn => theta_upper_1105 (by
      have h1 : 131072 ≤ n := le_trans hsqrt_lo (Finset.mem_Icc.mp hn).1
      exact_mod_cast h1))
    (by
      rw [zero_mul]
      exact Chebyshev.theta_nonneg _)
  rw [zero_mul, zero_div, sub_zero] at hpi
  have hpi_le :
      (((Finset.Ioc (Nat.sqrt N) y).filter Nat.Prime).card : ℝ) ≤
        1.105 * (y : ℝ) / Real.log (y : ℝ) +
          1.105 * (y : ℝ) / (Real.log (Nat.sqrt N : ℝ)) ^ 2 := by
    have hsub : (y : ℝ) - (Nat.sqrt N : ℝ) ≤ (y : ℝ) := by
      have : (0 : ℝ) ≤ (Nat.sqrt N : ℝ) := Nat.cast_nonneg _
      linarith
    have hdiv :
        1.105 * ((y : ℝ) - (Nat.sqrt N : ℝ)) / (Real.log (Nat.sqrt N : ℝ)) ^ 2 ≤
          1.105 * (y : ℝ) / (Real.log (Nat.sqrt N : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hdiv_y := div_le_div_of_nonneg_right hpi_le hy_pos.le
  have hrhs :
      (1.105 * (y : ℝ) / Real.log (y : ℝ) +
          1.105 * (y : ℝ) / (Real.log (Nat.sqrt N : ℝ)) ^ 2) / (y : ℝ) =
        1.105 / Real.log (y : ℝ) + 1.105 / (Real.log (Nat.sqrt N : ℝ)) ^ 2 := by
    field_simp [hy_pos.ne']
  rw [hrhs] at hdiv_y
  have h1 : 1.105 / Real.log (y : ℝ) ≤ 1.105 / ly_lo :=
    div_le_div_of_nonneg_left (by norm_num) hly_pos hly_le
  have h2 : 1.105 / (Real.log (Nat.sqrt N : ℝ)) ^ 2 ≤ 1.105 / lsq_lo ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hlsq_pos)
      (pow_le_pow_left₀ hlsq_pos.le hlsq_le 2)
  linarith

/-! ### Section 2: Finite Certificate Intervals (`2 ^ 35 ≤ N ≤ 2 ^ 333`) -/

private lemma pow_two_ge_sq_of_le {L₀ k lo : ℕ} (h1 : L₀ < 2 ^ k) (h2 : 2 * k ≤ lo) :
    L₀ * L₀ < 2 ^ lo := by
  calc L₀ * L₀ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_lt_of_lt h1 h1
    _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
    _ ≤ 2 ^ lo := Nat.pow_le_pow_right (by norm_num) h2

private lemma pow_two_ge_6e6_mul_of_le {L₀ k lo : ℕ} (h1 : L₀ ≤ 2 ^ k) (h2 : 23 + k ≤ lo) :
    6000000 * L₀ ≤ 2 ^ lo := by
  calc 6000000 * L₀ ≤ 2 ^ 23 * 2 ^ k := Nat.mul_le_mul (by norm_num) h1
    _ = 2 ^ (23 + k) := (pow_add 2 23 k).symm
    _ ≤ 2 ^ lo := Nat.pow_le_pow_right (by norm_num) h2

/-- Generic representability theorem on a dyadic certificate interval `[2 ^ lo, 2 ^ hi]`. -/
private theorem dyadic_interval_representable
    {lo hi M_min M a H_num m10 N k : ℕ}
    (hlo : 35 ≤ lo)
    (hMmin : 3 ≤ M_min) (hM : M_min < M) (ha : 2 ≤ a)
    (hN_lo : 2 ^ lo ≤ N) (hN_hi : N ≤ 2 ^ hi)
    (hL0_sq : (2 ^ a * M) * (2 ^ a * M) < 2 ^ lo)
    (hy_min : 6000000 * (2 ^ a * M) ≤ 2 ^ lo)
    (hm10 : (2 ^ a * M + 1) ^ 10 ≤ 2 ^ m10)
    (hcert : IntervalCertValid hi M_min M a H_num)
    (hly_pos : (0 : ℝ) < (lo : ℝ) * 0.6931471803 - ((m10 : ℝ) / 10) * 0.6931471808)
    (hR_lt :
      let D : ℝ := ((m10 : ℝ) / 10) * 0.6931471808
      let ly : ℝ := (lo : ℝ) * 0.6931471803 - D
      let lsq : ℝ := ((lo / 2 : ℕ) : ℝ) * 0.6931471803
      (0.005 : ℝ) + 2 * ((H_num : ℝ) / 1000) * (1.105 / ly + 1.105 / lsq ^ 2) < 2 / 3)
    (hTot_le :
      let D : ℝ := ((m10 : ℝ) / 10) * 0.6931471808
      let ly : ℝ := (lo : ℝ) * 0.6931471803 - D
      let lsq : ℝ := ((lo / 2 : ℕ) : ℝ) * 0.6931471803
      let c : ℝ := D - 2 * 0.6931471803
      (1.081 : ℝ) * (pade (D / ly) + pade ((D - 0.6931471803) / ly) / 2 +
          pade ((D - 1.097) / ly) / 3 + pade (c / ly) / 4 +
          c ^ 2 * (3 * ly + c) / (ly * (6 * ly + 4 * c))) +
        (1.081 - 0.920) * (D + 0.65) / ly +
        2 * ((H_num : ℝ) / 1000) * (1.105 / ly + 1.105 / lsq ^ 2) + 0.007 ≤ 11 / 4)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  set L₀ : ℕ := 2 ^ a * M
  set y : ℕ := N / L₀
  have hN35 : 2 ^ 35 ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) hlo) hN_lo
  have hN70k : 70000 ≤ N := by omega
  have hL0_ge16 : 16 ≤ L₀ := by
    have h2a : 4 ≤ 2 ^ a := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) ha)
    have hM4 : 4 ≤ M := by omega
    exact Nat.mul_le_mul h2a hM4
  have hL0_pos : 0 < L₀ := by omega
  have hL0_sqN : L₀ * L₀ < N := lt_of_lt_of_le hL0_sq hN_lo
  have hy_ge : 6000000 ≤ y := (Nat.le_div_iff_mul_le hL0_pos).mpr (le_trans hy_min hN_lo)
  have hy_le_N : y ≤ N := Nat.div_le_self N L₀
  have hsqrt_lo : 131072 ≤ Nat.sqrt N := by
    have h1 : 2 ^ (lo / 2) ≤ Nat.sqrt N := sqrt_ge_two_pow_half hN_lo
    have h2 : 2 ^ 17 ≤ 2 ^ (lo / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by norm_num) (le_trans h2 h1)
  have hsqrt_le_y : Nat.sqrt N ≤ y := by
    apply (Nat.le_div_iff_mul_le hL0_pos).mpr
    have hL0_le_sq : L₀ ≤ Nat.sqrt N := Nat.le_sqrt.mpr (le_of_lt hL0_sqN)
    calc Nat.sqrt N * L₀ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul_left _ hL0_le_sq
      _ ≤ N := Nat.sqrt_le N
  -- Construct `dyadicFamily` using `hcert`.
  have hcov : ∀ p s, p.Prime → Nat.sqrt N < p → p ≤ y →
      ∀ r : ZMod p,
        ∃ S : Finset ℕ, S ⊆ (dyadicSet M_min M a).image (fun m => 2 ^ s * m) ∧
          ∑ m ∈ S, ((m : ZMod p)⁻¹) = r := by
    intro p s hp hp_gt hp_le r
    have : Fact p.Prime := ⟨hp⟩
    have hMp : L₀ < p := lt_of_le_of_lt (Nat.le_sqrt.mpr (le_of_lt hL0_sqN)) hp_gt
    have hpN : p * L₀ ≤ N := (Nat.le_div_iff_mul_le hL0_pos).mp hp_le
    have hdp : ¬ p ∣ 2 ^ s := by
      intro hdvd
      have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
      have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      omega
    exact hcert.covers_of_le (by omega) hN_hi hMp hpN (by positivity) hdp r
  set F := dyadicFamily N M_min M a hN70k hMmin hM ha hL0_sqN hcov
  -- Logarithmic bounds.
  set D : ℝ := ((m10 : ℝ) / 10) * 0.6931471808
  set ly_lo : ℝ := (lo : ℝ) * 0.6931471803 - D
  set lsq_lo : ℝ := ((lo / 2 : ℕ) : ℝ) * 0.6931471803
  have hlsq_pos : 0 < lsq_lo := by
    have : 1 ≤ lo / 2 := by omega
    have : (1 : ℝ) ≤ ((lo / 2 : ℕ) : ℝ) := by exact_mod_cast this
    dsimp [lsq_lo]
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  set Δ : ℝ := Real.log ((N : ℝ) / (y : ℝ))
  set ly : ℝ := Real.log (y : ℝ)
  have hΔ_le_D : Δ ≤ D :=
    le_trans (log_div_le_of_div (by omega) hL0_sqN) (log_nat_le_of_pow10 (by omega) hm10)
  have hΔ_ge_log4 : Real.log 4 ≤ Δ := by
    have h4_le_div : (4 : ℝ) ≤ (N : ℝ) / (y : ℝ) := by
      rw [le_div_iff₀ hy_pos]
      have h1 : y * L₀ ≤ N := Nat.div_mul_le_self N L₀
      have h2 : 4 * y ≤ y * L₀ := by nlinarith
      exact_mod_cast le_trans h2 h1
    exact Real.log_le_log (by norm_num) h4_le_div
  have hlogN_eq : Real.log (N : ℝ) = ly + Δ := by
    dsimp [ly, Δ]
    rw [Real.log_div hN_pos.ne' hy_pos.ne']
    ring
  have hly_ge : ly_lo ≤ ly := by
    have hlogN_ge : (lo : ℝ) * 0.6931471803 ≤ Real.log (N : ℝ) := log_two_pow_le hN_lo
    dsimp [ly_lo]
    linarith
  have hly_pos' : 0 < ly := lt_of_lt_of_le hly_pos hly_ge
  have hlsq_ge : lsq_lo ≤ Real.log (Nat.sqrt N : ℝ) :=
    log_two_pow_le (sqrt_ge_two_pow_half hN_lo)
  -- Reservoir harmonic sum bound.
  have hpi_rat :
      ((((Finset.Ioc (Nat.sqrt N) y).filter Nat.Prime).card : ℝ) / (y : ℝ)) ≤
        (1.105 : ℝ) / ly_lo + (1.105 : ℝ) / lsq_lo ^ 2 :=
    large_prime_ratio_le hsqrt_lo hsqrt_le_y hly_pos hlsq_pos hly_ge hlsq_ge
  have hRes_raw := dyadicFamily_reservoirUnion_sum_le N M_min M a hN70k hMmin hM ha hL0_sqN hcov
  have hHD_nn : 0 ≤ ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hR_large_le :
      2 * (∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m) *
          ((((Finset.Ioc (Nat.sqrt N) y).filter Nat.Prime).card : ℝ) / (y : ℝ)) ≤
        2 * ((H_num : ℝ) / 1000) * (1.105 / ly_lo + 1.105 / lsq_lo ^ 2) := by
    have hH_le : ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m ≤ (H_num : ℝ) / 1000 := hcert.2
    have hpi_nn : 0 ≤ (((Finset.Ioc (Nat.sqrt N) y).filter Nat.Prime).card : ℝ) / (y : ℝ) := by
      positivity
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by norm_num : (0 : ℝ) ≤ 2))
      hpi_rat hpi_nn (by positivity)
    exact h1
  have hR_tot_le :
      ∑ n ∈ reservoirUnion F, (1 : ℝ) / n ≤
        (0.005 : ℝ) + 2 * ((H_num : ℝ) / 1000) * (1.105 / ly_lo + 1.105 / lsq_lo ^ 2) := by
    have hrsm := rsmall_le_0005 hN35
    linarith
  have hR_bound : ∑ n ∈ reservoirUnion F, (1 : ℝ) / n < 2 / 3 := lt_of_le_of_lt hR_tot_le hR_lt
  -- Skipped-prime harmonic sum bound (`M_cut = 4`).
  have hL10 : 10 ≤ N / (y + 1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos y)).mpr
    have h1 : y * L₀ ≤ N := Nat.div_mul_le_self N L₀
    nlinarith
  have hskip_raw := sum_skippedSet_le_explicit (N := N) (y := y) (M_cut := 4)
    (c_hi := 1.081) (c_lo := 0.920) hN70k (by omega) (by omega) (by omega) hL10
    (by norm_num) (by norm_num)
    (fun n hn => theta_upper_1081 (by
      have : 6000000 ≤ n := le_trans hy_ge (Finset.mem_Icc.mp hn).1
      exact_mod_cast this))
    (theta_lower_0920 (by exact_mod_cast hy_ge))
  have hIcc4 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hsum4_eq :
      ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / Real.log (y : ℝ)) =
        Real.log (Real.log ((N : ℝ) / (1 : ℕ)) / ly) +
        (1 / 2 : ℝ) * Real.log (Real.log ((N : ℝ) / (2 : ℕ)) / ly) +
        (1 / 3 : ℝ) * Real.log (Real.log ((N : ℝ) / (3 : ℕ)) / ly) +
        (1 / 4 : ℝ) * Real.log (Real.log ((N : ℝ) / (4 : ℕ)) / ly) := by
    rw [hIcc4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      Nat.cast_one, div_one, one_mul, Nat.cast_ofNat]
    dsimp [ly]
    ring
  have hterm_m : ∀ (m : ℕ) (lm_lo : ℝ), 1 ≤ m → m ≤ 4 → lm_lo ≤ Real.log (m : ℝ) →
      Real.log (Real.log ((N : ℝ) / (m : ℕ)) / ly) ≤ pade ((D - lm_lo) / ly_lo) := by
    intro m lm_lo hm1 hm4 hlm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogm_le4 : Real.log (m : ℝ) ≤ Real.log 4 :=
      Real.log_le_log hm_pos (by exact_mod_cast hm4)
    have harg : Real.log ((N : ℝ) / (m : ℕ)) / ly = 1 + (Δ - Real.log (m : ℝ)) / ly := by
      rw [Real.log_div hN_pos.ne' hm_pos.ne', hlogN_eq]
      field_simp [hly_pos'.ne']
      ring
    rw [harg]
    have hnum_nn : 0 ≤ Δ - Real.log (m : ℝ) := by linarith
    have hrat_le : (Δ - Real.log (m : ℝ)) / ly ≤ (D - lm_lo) / ly_lo := by
      calc (Δ - Real.log (m : ℝ)) / ly ≤ (D - lm_lo) / ly :=
            div_le_div_of_nonneg_right (by linarith) hly_pos'.le
        _ ≤ (D - lm_lo) / ly_lo :=
            div_le_div_of_nonneg_left (by linarith) hly_pos hly_ge
    exact le_trans (log_one_add_le_pade (div_nonneg hnum_nn hly_pos'.le))
      (pade_mono (div_nonneg hnum_nn hly_pos'.le) hrat_le)
  have hm1 := hterm_m 1 0 (by omega) (by omega) (by simp)
  have hm2 := hterm_m 2 0.6931471803 (by omega) (by omega) (by
    push_cast; exact le_of_lt Real.log_two_gt_d9)
  have hm3 := hterm_m 3 1.097 (by omega) (by omega) (by
    push_cast; exact log_three_ge)
  have hm4 := hterm_m 4 (2 * 0.6931471803) (by omega) (by omega) (by
    push_cast; rw [log_four_eq]; linarith [Real.log_two_gt_d9])
  simp only [sub_zero] at hm1
  have htail_le :
      (skipF (Real.log (N : ℝ)) Δ - skipF (Real.log (N : ℝ)) (Real.log ((4 : ℕ) : ℝ))) -
          (Δ - Real.log ((4 : ℕ) : ℝ)) * Real.log ly ≤
        (D - 2 * 0.6931471803) ^ 2 * (3 * ly_lo + (D - 2 * 0.6931471803)) /
          (ly_lo * (6 * ly_lo + 4 * (D - 2 * 0.6931471803))) := by
    push_cast
    have h1 := skipF_tail_le_pade hly_pos' (sub_nonneg.mpr hΔ_ge_log4) hlogN_eq
    have h2 := skipF_tail_mono (c₁ := Δ - Real.log 4) (c₂ := D - 2 * 0.6931471803)
      (ly₁ := ly_lo) (ly₂ := ly) (sub_nonneg.mpr hΔ_ge_log4)
      (by rw [log_four_eq]; linarith [Real.log_two_gt_d9]) hly_pos hly_ge
    exact le_trans h1 h2
  have herr_le :
      (1.081 - 0.920 : ℝ) * (Δ + 65 / 100) / ly ≤
        (1.081 - 0.920 : ℝ) * (D + 0.65) / ly_lo := by
    have hΔ_nn : 0 ≤ Δ := le_trans (Real.log_nonneg (by norm_num)) hΔ_ge_log4
    calc (1.081 - 0.920 : ℝ) * (Δ + 65 / 100) / ly
        ≤ (1.081 - 0.920 : ℝ) * (D + 0.65) / ly :=
          div_le_div_of_nonneg_right (by linarith) hly_pos'.le
      _ ≤ (1.081 - 0.920 : ℝ) * (D + 0.65) / ly_lo :=
          div_le_div_of_nonneg_left (by linarith) hly_pos hly_ge
  have hskip_le :
      ∑ n ∈ skippedSet N y, (1 : ℝ) / n ≤
        (1.081 : ℝ) * (pade (D / ly_lo) + pade ((D - 0.6931471803) / ly_lo) / 2 +
            pade ((D - 1.097) / ly_lo) / 3 + pade ((D - 2 * 0.6931471803) / ly_lo) / 4 +
            (D - 2 * 0.6931471803) ^ 2 * (3 * ly_lo + (D - 2 * 0.6931471803)) /
              (ly_lo * (6 * ly_lo + 4 * (D - 2 * 0.6931471803)))) +
          (1.081 - 0.920) * (D + 0.65) / ly_lo := by
    rw [hsum4_eq] at hskip_raw
    have hlin :
        Real.log (Real.log ((N : ℝ) / (1 : ℕ)) / ly) +
          (1 / 2 : ℝ) * Real.log (Real.log ((N : ℝ) / (2 : ℕ)) / ly) +
          (1 / 3 : ℝ) * Real.log (Real.log ((N : ℝ) / (3 : ℕ)) / ly) +
          (1 / 4 : ℝ) * Real.log (Real.log ((N : ℝ) / (4 : ℕ)) / ly) +
          (skipF (Real.log (N : ℝ)) Δ - skipF (Real.log (N : ℝ)) (Real.log ((4 : ℕ) : ℝ))) -
          (Δ - Real.log ((4 : ℕ) : ℝ)) * Real.log ly ≤
        pade (D / ly_lo) + pade ((D - 0.6931471803) / ly_lo) / 2 +
          pade ((D - 1.097) / ly_lo) / 3 + pade ((D - 2 * 0.6931471803) / ly_lo) / 4 +
          (D - 2 * 0.6931471803) ^ 2 * (3 * ly_lo + (D - 2 * 0.6931471803)) /
            (ly_lo * (6 * ly_lo + 4 * (D - 2 * 0.6931471803))) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlin (by norm_num : (0 : ℝ) ≤ 1.081)
    linarith
  have hforb := forbiddenPowSet_sum_le_0002 hN35 hy_le_N
  dsimp only at hR_lt hTot_le
  dsimp only [ly_lo] at hskip_le hR_tot_le
  have hbudget :
      (k : ℝ) ≤ (harmonic N : ℝ) -
        (∑ n ∈ skippedSet N y, (1 : ℝ) / n +
         ∑ n ∈ forbiddenPowSet N y, (1 : ℝ) / n +
         ∑ n ∈ reservoirUnion F, (1 : ℝ) / n) := by
    linarith
  exact representable_of_clearingFamily (by omega) hy_le_N hk1 F hR_bound hbudget

/-- Covers the entire finite certificate range `2 ^ 35 ≤ N ≤ 2 ^ 333` via 16 dyadic intervals. -/
private theorem dyadic_finite_range_representable (N k : ℕ)
    (hN_lo : 2 ^ 35 ≤ N) (hN_hi : N ≤ 2 ^ 333) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  by_cases h36 : N ≤ 2 ^ 36
  · exact dyadic_interval_representable (lo := 35) (hi := 36) (m10 := 123)
      (by omega) (by omega) (by omega) (by omega) hN_lo h36 (by norm_num) (by norm_num)
      (by norm_num) cert_35_36 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h37 : N ≤ 2 ^ 37
  · exact dyadic_interval_representable (lo := 36) (hi := 37) (m10 := 123)
      (by omega) (by omega) (by omega) (by omega) (by omega) h37 (by norm_num) (by norm_num)
      (by norm_num) cert_36_37 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h38 : N ≤ 2 ^ 38
  · exact dyadic_interval_representable (lo := 37) (hi := 38) (m10 := 124)
      (by omega) (by omega) (by omega) (by omega) (by omega) h38 (by norm_num) (by norm_num)
      (by norm_num) cert_37_38 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h40 : N ≤ 2 ^ 40
  · exact dyadic_interval_representable (lo := 38) (hi := 40) (m10 := 128)
      (by omega) (by omega) (by omega) (by omega) (by omega) h40 (by norm_num) (by norm_num)
      (by norm_num) cert_38_40 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h43 : N ≤ 2 ^ 43
  · exact dyadic_interval_representable (lo := 40) (hi := 43) (m10 := 130)
      (by omega) (by omega) (by omega) (by omega) (by omega) h43 (by norm_num) (by norm_num)
      (by norm_num) cert_40_43 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h47 : N ≤ 2 ^ 47
  · exact dyadic_interval_representable (lo := 43) (hi := 47) (m10 := 134)
      (by omega) (by omega) (by omega) (by omega) (by omega) h47 (by norm_num) (by norm_num)
      (by norm_num) cert_43_47 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h52 : N ≤ 2 ^ 52
  · exact dyadic_interval_representable (lo := 47) (hi := 52) (m10 := 140)
      (by omega) (by omega) (by omega) (by omega) (by omega) h52
      (pow_two_ge_sq_of_le (k := 14) (by norm_num) (by omega))
      (pow_two_ge_6e6_mul_of_le (k := 14) (by norm_num) (by omega))
      (by norm_num) cert_47_52 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h58 : N ≤ 2 ^ 58
  · exact dyadic_interval_representable (lo := 52) (hi := 58) (m10 := 145)
      (by omega) (by omega) (by omega) (by omega) (by omega) h58
      (pow_two_ge_sq_of_le (k := 15) (by norm_num) (by omega))
      (pow_two_ge_6e6_mul_of_le (k := 15) (by norm_num) (by omega))
      (by norm_num) cert_52_58 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h66 : N ≤ 2 ^ 66
  · exact dyadic_interval_representable (lo := 58) (hi := 66) (m10 := 150)
      (by omega) (by omega) (by omega) (by omega) (by omega) h66
      (pow_two_ge_sq_of_le (k := 15) (by norm_num) (by omega))
      (pow_two_ge_6e6_mul_of_le (k := 15) (by norm_num) (by omega))
      (by norm_num) cert_58_66 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h76 : N ≤ 2 ^ 76
  · exact dyadic_interval_representable (lo := 66) (hi := 76) (m10 := 155)
      (by omega) (by omega) (by omega) (by omega) (by omega) h76
      (pow_two_ge_sq_of_le (k := 16) (by norm_num) (by omega))
      (pow_two_ge_6e6_mul_of_le (k := 16) (by norm_num) (by omega))
      (by norm_num) cert_66_76 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h90 : N ≤ 2 ^ 90
  · exact dyadic_interval_representable (lo := 76) (hi := 90) (m10 := 159)
      (by omega) (by omega) (by omega) (by omega) (by omega) h90
      (pow_two_ge_sq_of_le (k := 16) (by norm_num) (by omega))
      (pow_two_ge_6e6_mul_of_le (k := 16) (by norm_num) (by omega))
      (by norm_num) cert_76_90 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h110 : N ≤ 2 ^ 110
  · exact dyadic_interval_representable (lo := 90) (hi := 110) (m10 := 166)
      (by omega) (by omega) (by omega) (by omega) (by omega) h110
      (pow_two_ge_sq_of_le (k := 17) (by norm_num) (by omega))
      (pow_two_ge_6e6_mul_of_le (k := 17) (by norm_num) (by omega))
      (by norm_num) cert_90_110 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h140 : N ≤ 2 ^ 140
  · exact dyadic_interval_representable (lo := 110) (hi := 140) (m10 := 175)
      (by omega) (by omega) (by omega) (by omega) (by omega) h140
      (pow_two_ge_sq_of_le (k := 18) (by norm_num) (by omega))
      (pow_two_ge_6e6_mul_of_le (k := 18) (by norm_num) (by omega))
      (by norm_num) cert_110_140 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h180 : N ≤ 2 ^ 180
  · exact dyadic_interval_representable (lo := 140) (hi := 180) (m10 := 183)
      (by omega) (by omega) (by omega) (by omega) (by omega) h180
      (pow_two_ge_sq_of_le (k := 19) (by norm_num) (by omega))
      (pow_two_ge_6e6_mul_of_le (k := 19) (by norm_num) (by omega))
      (by norm_num) cert_140_180 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  by_cases h240 : N ≤ 2 ^ 240
  · exact dyadic_interval_representable (lo := 180) (hi := 240) (m10 := 193)
      (by omega) (by omega) (by omega) (by omega) (by omega) h240
      (pow_two_ge_sq_of_le (k := 20) (by norm_num) (by omega))
      (pow_two_ge_6e6_mul_of_le (k := 20) (by norm_num) (by omega))
      (by norm_num) cert_180_240 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk
  · exact dyadic_interval_representable (lo := 240) (hi := 333) (m10 := 203)
      (by omega) (by omega) (by omega) (by omega) (by omega) hN_hi
      (pow_two_ge_sq_of_le (k := 21) (by norm_num) (by omega))
      (pow_two_ge_6e6_mul_of_le (k := 21) (by norm_num) (by omega))
      (by norm_num) cert_240_333 (by norm_num) (by norm_num) (by norm_num [pade]) hk1 hk

/-! ### Section 3: Asymptotic Dyadic Prime-Chain Regime (`N ≥ 2 ^ 333`) -/

private lemma three_sq_le_two_pow {k : ℕ} (hk : 11 ≤ k) :
    3 * (2 * k + 3) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : 3 * (2 * (n + 1) + 3) ^ 2 ≤ 2 * (3 * (2 * n + 3) ^ 2) := by nlinarith
    calc 3 * (2 * (n + 1) + 3) ^ 2 ≤ 2 * (3 * (2 * n + 3) ^ 2) := hstep
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ']

private lemma dyadicSet_harm_le_32 {M a : ℕ} (hM : 32 ≤ M) :
    ∑ m ∈ dyadicSet (M / 16) M a, (1 : ℝ) / m ≤ 32 := by
  have hMmin : 2 ≤ M / 16 := by omega
  have h1 := dyadicSet_harm_le (a := a) hMmin (M := M)
  have hsum :
      ∑ q ∈ primeInterval (M / 16) M, (1 : ℝ) / q ≤ 16 := by
    have hcard : (primeInterval (M / 16) M).card ≤ M := by
      calc (primeInterval (M / 16) M).card
          ≤ (Finset.Ioc (M / 16) M).card := Finset.card_filter_le _ _
        _ = M - M / 16 := Nat.card_Ioc _ _
        _ ≤ M := Nat.sub_le _ _
    have hterm : ∀ q ∈ primeInterval (M / 16) M,
        (1 : ℝ) / (q : ℝ) ≤ (1 : ℝ) / ((M / 16 + 1 : ℕ) : ℝ) := by
      intro q hq
      have hq_lo : M / 16 + 1 ≤ q := (mem_primeInterval.mp hq).1
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq_lo)
    calc ∑ q ∈ primeInterval (M / 16) M, (1 : ℝ) / q
        ≤ ∑ _q ∈ primeInterval (M / 16) M, (1 : ℝ) / ((M / 16 + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((primeInterval (M / 16) M).card : ℝ) / ((M / 16 + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (M : ℝ) / ((M / 16 + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ 16 := by
          rw [div_le_iff₀ (by positivity)]
          have hnat : M ≤ 16 * (M / 16 + 1) := by omega
          exact_mod_cast hnat
  linarith

private lemma asymp_budget_step
    {N y k : ℕ} {F : ClearingFamily N y} {Δ ly D_hi ly_lo lsq_lo : ℝ}
    (hN4 : 4 ≤ N) (hy_le_N : y ≤ N) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) ≤ (harmonic N : ℝ) - 11 / 4)
    (hΔ_nn : 0 ≤ Δ) (hly_pos : 0 < ly)
    (hly_lo_pos : 0 < ly_lo)
    (hD_hi : Δ ≤ D_hi) (hly_lo : ly_lo ≤ ly)
    (hskip_raw : ∑ n ∈ skippedSet N y, (1 : ℝ) / n ≤
      1.081 * (Δ + 1) * (Δ / ly) + (1.081 - 0.920) * (Δ + 1) / ly)
    (hRes_le : ∑ n ∈ reservoirUnion F, (1 : ℝ) / n ≤
      0.005 + 64 * (1.105 / ly_lo + 1.105 / lsq_lo ^ 2))
    (hforb : ∑ n ∈ forbiddenPowSet N y, (1 : ℝ) / n ≤ 0.002)
    (hR_ok : (0.005 : ℝ) + 64 * (1.105 / ly_lo + 1.105 / lsq_lo ^ 2) < 2 / 3)
    (hTot_ok :
      (1.081 : ℝ) * (D_hi + 1) * (D_hi / ly_lo) + (1.081 - 0.920) * (D_hi + 1) / ly_lo +
        64 * (1.105 / ly_lo + 1.105 / lsq_lo ^ 2) + 0.007 ≤ 11 / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  have hD_nn : 0 ≤ D_hi := le_trans hΔ_nn hD_hi
  have hR_bound : ∑ n ∈ reservoirUnion F, (1 : ℝ) / n < 2 / 3 := lt_of_le_of_lt hRes_le hR_ok
  have hrat : Δ / ly ≤ D_hi / ly_lo :=
    le_trans (div_le_div_of_nonneg_right hD_hi hly_pos.le)
      (div_le_div_of_nonneg_left hD_nn hly_lo_pos hly_lo)
  have hskip_term1 : (Δ + 1) * (Δ / ly) ≤ (D_hi + 1) * (D_hi / ly_lo) :=
    mul_le_mul (by linarith) hrat (div_nonneg hΔ_nn hly_pos.le) (by linarith)
  have hskip_term2 :
      (1.081 - 0.920 : ℝ) * (Δ + 1) / ly ≤ (1.081 - 0.920 : ℝ) * (D_hi + 1) / ly_lo :=
    le_trans (div_le_div_of_nonneg_right (by linarith) hly_pos.le)
      (div_le_div_of_nonneg_left (by linarith) hly_lo_pos hly_lo)
  have hmul1 := mul_le_mul_of_nonneg_left hskip_term1 (by norm_num : (0 : ℝ) ≤ 1.081)
  have hskip_bound :
      ∑ n ∈ skippedSet N y, (1 : ℝ) / n ≤
        (1.081 : ℝ) * (D_hi + 1) * (D_hi / ly_lo) + (1.081 - 0.920) * (D_hi + 1) / ly_lo := by
    linarith only [hskip_raw, hmul1, hskip_term2]
  have hbudget :
      (k : ℝ) ≤ (harmonic N : ℝ) -
        (∑ n ∈ skippedSet N y, (1 : ℝ) / n +
         ∑ n ∈ forbiddenPowSet N y, (1 : ℝ) / n +
         ∑ n ∈ reservoirUnion F, (1 : ℝ) / n) := by
    linarith only [hk, hskip_bound, hforb, hRes_le, hTot_ok]
  exact representable_of_clearingFamily hN4 hy_le_N hk1 F hR_bound hbudget

/-- Asymptotic representability for all `N` with `333 ≤ Nat.log 2 N` (i.e., `N ≥ 2 ^ 333`). -/
private theorem dyadic_asymptotic_representable (N k : ℕ)
    (hB333 : 333 ≤ Nat.log 2 N) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  set B : ℕ := Nat.log 2 N
  have hN_ne0 : N ≠ 0 := by
    intro h0
    subst h0
    simp [B] at hB333
  have h2B_le : 2 ^ B ≤ N := Nat.pow_log_le_self 2 hN_ne0
  have hN35 : 2 ^ 35 ≤ N :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : 35 ≤ B)) h2B_le
  have hN70k : 70000 ≤ N := le_trans (by norm_num : 70000 ≤ 2 ^ 35) hN35
  set lB : ℕ := Nat.log 2 B
  have hlB8 : 8 ≤ lB := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2lB_le : 2 ^ lB ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hBlB_ge : 2048 ≤ B * lB := by nlinarith
  set a : ℕ := Nat.log 2 (B * lB) + 3
  have ha14 : 14 ≤ a := by
    have : 11 ≤ Nat.log 2 (B * lB) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have ha_le_two_lB : a ≤ 2 * lB + 3 := by
    have hB_lt : B < 2 ^ (lB + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
    have hlB_lt : lB < 2 ^ lB := Nat.lt_two_pow_self
    have hprod_lt : B * lB < 2 ^ (2 * lB + 1) := by
      calc B * lB < 2 ^ (lB + 1) * 2 ^ lB := Nat.mul_lt_mul_of_lt_of_lt hB_lt hlB_lt
        _ = 2 ^ (2 * lB + 1) := by rw [← pow_add, show lB + 1 + lB = 2 * lB + 1 by ring]
    have hlog_lt : Nat.log 2 (B * lB) < 2 * lB + 1 :=
      Nat.log_lt_of_lt_pow (by nlinarith) hprod_lt
    omega
  have h4a_le_B : 4 * a ≤ B := by
    by_cases h512 : B < 512
    · have hlB_le8 : lB ≤ 8 := by
        have : lB < 9 := Nat.log_lt_of_lt_pow (by omega) (by omega : B < 2 ^ 9)
        omega
      have hprod_lt : B * lB < 2 ^ 12 := by nlinarith
      have hlog_lt : Nat.log 2 (B * lB) < 12 := Nat.log_lt_of_lt_pow (by nlinarith) hprod_lt
      omega
    · by_cases h2048 : B < 2048
      · have hlB_le10 : lB ≤ 10 := by
          have : lB < 11 := Nat.log_lt_of_lt_pow (by omega) (by omega : B < 2 ^ 11)
          omega
        have hprod_lt : B * lB < 2 ^ 15 := by nlinarith
        have hlog_lt : Nat.log 2 (B * lB) < 15 := Nat.log_lt_of_lt_pow (by nlinarith) hprod_lt
        omega
      · have hlB11 : 11 ≤ lB := Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hsq : 3 * a ^ 2 ≤ B :=
          le_trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ha_le_two_lB 2))
            (le_trans (three_sq_le_two_pow hlB11) h2lB_le)
        nlinarith
  set M : ℕ := 2 ^ a - 1
  set M_min : ℕ := M / 16
  have h2a_ge : 16384 ≤ 2 ^ a :=
    le_trans (by norm_num : 16384 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) ha14)
  have hM_ge16383 : 16383 ≤ M := by omega
  have hM_lt : M < 2 ^ a := by omega
  have hMmin_ge : 1023 ≤ M_min := by omega
  have hMmin_lt : M_min < M := by omega
  have hM_ge_4BlB : 4 * B * lB ≤ M := by
    have hlt : B * lB < 2 ^ (Nat.log 2 (B * lB) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (B * lB)
    have hpow : 2 ^ a = 4 * 2 ^ (Nat.log 2 (B * lB) + 1) := by
      dsimp [a]
      rw [show Nat.log 2 (B * lB) + 3 = (Nat.log 2 (B * lB) + 1) + 2 by ring, pow_add]
      ring
    have hassoc : 4 * B * lB = 4 * (B * lB) := by ring
    omega
  set L₀ : ℕ := 2 ^ a * M
  have hL0_lt : L₀ < 2 ^ (2 * a) := by
    calc L₀ = 2 ^ a * M := rfl
      _ < 2 ^ a * 2 ^ a := Nat.mul_lt_mul_of_pos_left hM_lt (by positivity)
      _ = 2 ^ (2 * a) := by rw [← pow_add, two_mul]
  have hL0_pos : 0 < L₀ := Nat.mul_pos (by positivity) (by omega)
  have hL0_sqN : L₀ * L₀ < N := by
    calc L₀ * L₀ < 2 ^ (2 * a) * 2 ^ (2 * a) := Nat.mul_lt_mul_of_lt_of_lt hL0_lt hL0_lt
      _ = 2 ^ (4 * a) := by rw [← pow_add, show 2 * a + 2 * a = 4 * a by ring]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) h4a_le_B
      _ ≤ N := h2B_le
  set y : ℕ := N / L₀
  have hy_ge_pow : 2 ^ (B - 2 * a) ≤ y := by
    apply (Nat.le_div_iff_mul_le hL0_pos).mpr
    calc 2 ^ (B - 2 * a) * L₀ ≤ 2 ^ (B - 2 * a) * 2 ^ (2 * a) :=
          Nat.mul_le_mul_left _ (le_of_lt hL0_lt)
      _ = 2 ^ B := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ N := h2B_le
  have hy_ge_6e6 : 6000000 ≤ y := by
    have h1 : 2 ^ 23 ≤ 2 ^ (B - 2 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by norm_num) (le_trans h1 hy_ge_pow)
  have hy_le_N : y ≤ N := Nat.div_le_self N L₀
  have hsqrt_ge_pow : 2 ^ (B / 2) ≤ Nat.sqrt N := sqrt_ge_two_pow_half h2B_le
  have hsqrt_lo : 131072 ≤ Nat.sqrt N := by
    have h1 : 2 ^ 17 ≤ 2 ^ (B / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by norm_num) (le_trans h1 hsqrt_ge_pow)
  have hsqrt_le_y : Nat.sqrt N ≤ y := by
    apply (Nat.le_div_iff_mul_le hL0_pos).mpr
    have hL0_le_sq : L₀ ≤ Nat.sqrt N := Nat.le_sqrt.mpr (le_of_lt hL0_sqN)
    calc Nat.sqrt N * L₀ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul_left _ hL0_le_sq
      _ ≤ N := Nat.sqrt_le N
  -- Prime count lower bound: `B + 1 ≤ (primeInterval M_min M).card`.
  have hP_card : B + 1 ≤ (primeInterval M_min M).card := by
    have hge := prime_count_Ioc_ge (a := M_min) (b := M) (by omega) (by omega)
    have hthM : (0.89 : ℝ) * (M : ℝ) ≤ Chebyshev.theta (M : ℝ) :=
      theta_lower_089 (by exact_mod_cast hM_ge16383)
    have hthMm : Chebyshev.theta (M_min : ℝ) ≤ (1.40 : ℝ) * (M_min : ℝ) :=
      theta_upper_140 (by exact_mod_cast hMmin_ge)
    have hMm_le : (M_min : ℝ) ≤ (M : ℝ) / 16 := by
      rw [le_div_iff₀ (by norm_num)]
      have : M_min * 16 ≤ M := Nat.div_mul_le_self M 16
      exact_mod_cast this
    have hdiff_ge : (0.80 : ℝ) * (M : ℝ) ≤ Chebyshev.theta (M : ℝ) - Chebyshev.theta (M_min : ℝ) := by
      linarith only [hthM, hthMm, hMm_le]
    have hlogM_pos : 0 < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hlogM_le : Real.log (M : ℝ) ≤ (0.7 : ℝ) * (a : ℝ) := by
      have hM_le_2a : (M : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast le_of_lt hM_lt
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hM_le_2a
      rw [Real.log_pow] at h1
      have h2 : (a : ℝ) * Real.log 2 ≤ (a : ℝ) * 0.7 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg a)
      linarith only [h1, h2]
    have hB_R : (333 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB333
    have hlB_R : (8 : ℝ) ≤ (lB : ℝ) := by exact_mod_cast hlB8
    have ha_R : (a : ℝ) ≤ 2 * (lB : ℝ) + 3 := by exact_mod_cast ha_le_two_lB
    have hM_R : 4 * (B : ℝ) * (lB : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_4BlB
    have hmul_le : ((B + 1 : ℕ) : ℝ) * Real.log (M : ℝ) ≤
        Chebyshev.theta (M : ℝ) - Chebyshev.theta (M_min : ℝ) := by
      have h1 : ((B + 1 : ℕ) : ℝ) * Real.log (M : ℝ) ≤ ((B : ℝ) + 1) * (0.7 * (2 * (lB : ℝ) + 3)) := by
        push_cast
        have hB1_nn : (0 : ℝ) ≤ (B : ℝ) + 1 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith only [hlogM_le, ha_R]) hB1_nn
      have h2 : ((B : ℝ) + 1) * (0.7 * (2 * (lB : ℝ) + 3)) ≤ 3.2 * (B : ℝ) * (lB : ℝ) := by
        nlinarith only [hB_R, hlB_R]
      linarith only [h1, h2, hM_R, hdiff_ge]
    have hR_le : ((B + 1 : ℕ) : ℝ) ≤ ((primeInterval M_min M).card : ℝ) := by
      have hdiv : ((B + 1 : ℕ) : ℝ) ≤
          (Chebyshev.theta (M : ℝ) - Chebyshev.theta (M_min : ℝ)) / Real.log (M : ℝ) :=
        (le_div_iff₀ hlogM_pos).mpr hmul_le
      exact le_trans hdiv hge
    exact_mod_cast hR_le
  -- Construct `dyadicFamily` via `dyadicSet_asymptotic_covers_zmod`.
  have hcov : ∀ p s, p.Prime → Nat.sqrt N < p → p ≤ y →
      ∀ r : ZMod p,
        ∃ S : Finset ℕ, S ⊆ (dyadicSet M_min M a).image (fun m => 2 ^ s * m) ∧
          ∑ m ∈ S, ((m : ZMod p)⁻¹) = r := by
    intro p s hp hp_gt hp_le r
    have : Fact p.Prime := ⟨hp⟩
    have hMp : L₀ < p := lt_of_le_of_lt (Nat.le_sqrt.mpr (le_of_lt hL0_sqN)) hp_gt
    have hdp : ¬ p ∣ 2 ^ s := by
      intro hdvd
      have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hdvd)
      omega
    have hlogp_le : Nat.log 2 p ≤ B := Nat.log_mono_right (le_trans hp_le hy_le_N)
    exact dyadicSet_asymptotic_covers_zmod (by omega) (by omega) hM_lt hMp
      (by positivity) hdp (by omega) r
  set F := dyadicFamily N M_min M a hN70k (by omega) hMmin_lt (by omega) hL0_sqN hcov
  -- Universal skipped-prime and reservoir bounds in terms of `(B, a)`.
  set Δ : ℝ := Real.log ((N : ℝ) / (y : ℝ))
  set ly : ℝ := Real.log (y : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_nn : 0 ≤ Δ :=
    Real.log_nonneg ((one_le_div hy_pos).mpr (by exact_mod_cast hy_le_N))
  have hΔ_le : Δ ≤ (2 * a : ℝ) * 0.6931471808 := by
    have h1 := log_div_le_of_div (by omega) hL0_sqN
    push_cast at h1
    have h2 : ((L₀ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * a) := by
      have : L₀ + 1 ≤ 2 ^ (2 * a) := hL0_lt
      exact_mod_cast this
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    push_cast at h3
    have h4 : (2 * (a : ℝ)) * Real.log 2 ≤ (2 * (a : ℝ)) * 0.6931471808 :=
      mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (by positivity)
    change Real.log ((N : ℝ) / (y : ℝ)) ≤ Real.log ((L₀ : ℝ) + 1) at h1
    linarith only [h1, h3, h4]
  have hly_ge : ((B - 2 * a : ℕ) : ℝ) * 0.6931471803 ≤ ly := log_two_pow_le hy_ge_pow
  have hlsq_ge : ((B / 2 : ℕ) : ℝ) * 0.6931471803 ≤ Real.log (Nat.sqrt N : ℝ) :=
    log_two_pow_le hsqrt_ge_pow
  have hly_pos : 0 < ly := by
    have h1 : 1 ≤ B - 2 * a := by omega
    have h2 : (1 : ℝ) ≤ ((B - 2 * a : ℕ) : ℝ) := by exact_mod_cast h1
    linarith only [h2, hly_ge]
  have hskip_raw := sum_skippedSet_le_crude (N := N) (y := y) (c_hi := 1.081) (c_lo := 0.920)
    (by omega) hy_le_N (by norm_num) (by norm_num)
    (fun n hn => theta_upper_1081 (by
      have : 6000000 ≤ n := le_trans hy_ge_6e6 (Finset.mem_Icc.mp hn).1
      exact_mod_cast this))
    (theta_lower_0920 (by exact_mod_cast hy_ge_6e6))
  have hRes_raw := dyadicFamily_reservoirUnion_sum_le N M_min M a hN70k (by omega) hMmin_lt
    (by omega) hL0_sqN hcov
  have hH32 : ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m ≤ 32 := dyadicSet_harm_le_32 (by omega)
  have hforb := forbiddenPowSet_sum_le_0002 hN35 hy_le_N
  have hrsm := rsmall_le_0005 hN35
  have hRes_of :
      ∀ {ly_lo lsq_lo : ℝ}, 0 < ly_lo → 0 < lsq_lo → ly_lo ≤ ly →
        lsq_lo ≤ Real.log (Nat.sqrt N : ℝ) →
        ∑ n ∈ reservoirUnion F, (1 : ℝ) / n ≤
          0.005 + 64 * (1.105 / ly_lo + 1.105 / lsq_lo ^ 2) := by
    intro ly_lo lsq_lo hly_lo_pos hlsq_lo_pos hly_lo hlsq_lo
    have hpi_rat := large_prime_ratio_le hsqrt_lo hsqrt_le_y hly_lo_pos hlsq_lo_pos hly_lo hlsq_lo
    have hpi_nn : 0 ≤ (((Finset.Ioc (Nat.sqrt N) y).filter Nat.Prime).card : ℝ) / (y : ℝ) := by
      positivity
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hH32 (by norm_num : (0 : ℝ) ≤ 2))
      hpi_rat hpi_nn (by positivity)
    linarith only [hRes_raw, hrsm, h1]
  have hN4 : 4 ≤ N := by omega
  by_cases h512 : B < 512
  · have hlB_le8 : lB ≤ 8 := by
      have : lB < 9 := Nat.log_lt_of_lt_pow (by omega) (by omega : B < 2 ^ 9)
      omega
    have ha_le14 : a ≤ 14 := by
      have hprod_lt : B * lB < 2 ^ 12 := by nlinarith only [h512, hlB_le8]
      have hlog_lt : Nat.log 2 (B * lB) < 12 :=
        Nat.log_lt_of_lt_pow (by omega : B * lB ≠ 0) hprod_lt
      omega
    have hD_le : Δ ≤ 28 * 0.6931471808 := by
      have haR : (a : ℝ) ≤ 14 := by exact_mod_cast ha_le14
      linarith only [hΔ_le, haR]
    have hly_lo : 305 * 0.6931471803 ≤ ly := by
      have hB2a : (305 : ℝ) ≤ ((B - 2 * a : ℕ) : ℝ) := by exact_mod_cast (by omega : 305 ≤ B - 2 * a)
      linarith only [hly_ge, hB2a]
    have hlsq_lo : 166 * 0.6931471803 ≤ Real.log (Nat.sqrt N : ℝ) := by
      have hB2 : (166 : ℝ) ≤ ((B / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 166 ≤ B / 2)
      linarith only [hlsq_ge, hB2]
    exact asymp_budget_step hN4 hy_le_N hk1 hk hΔ_nn hly_pos (by norm_num)
      hD_le hly_lo hskip_raw (hRes_of (by norm_num) (by norm_num) hly_lo hlsq_lo)
      hforb (by norm_num) (by norm_num)
  · by_cases h2048 : B < 2048
    · have hlB_le10 : lB ≤ 10 := by
        have : lB < 11 := Nat.log_lt_of_lt_pow (by omega) (by omega : B < 2 ^ 11)
        omega
      have ha_le17 : a ≤ 17 := by
        have hprod_lt : B * lB < 2 ^ 15 := by nlinarith only [h2048, hlB_le10]
        have hlog_lt : Nat.log 2 (B * lB) < 15 :=
          Nat.log_lt_of_lt_pow (by omega : B * lB ≠ 0) hprod_lt
        omega
      have hD_le : Δ ≤ 34 * 0.6931471808 := by
        have haR : (a : ℝ) ≤ 17 := by exact_mod_cast ha_le17
        linarith only [hΔ_le, haR]
      have hly_lo : 478 * 0.6931471803 ≤ ly := by
        have hB2a : (478 : ℝ) ≤ ((B - 2 * a : ℕ) : ℝ) := by exact_mod_cast (by omega : 478 ≤ B - 2 * a)
        linarith only [hly_ge, hB2a]
      have hlsq_lo : 256 * 0.6931471803 ≤ Real.log (Nat.sqrt N : ℝ) := by
        have hB2 : (256 : ℝ) ≤ ((B / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 256 ≤ B / 2)
        linarith only [hlsq_ge, hB2]
      exact asymp_budget_step hN4 hy_le_N hk1 hk hΔ_nn hly_pos (by norm_num)
        hD_le hly_lo hskip_raw (hRes_of (by norm_num) (by norm_num) hly_lo hlsq_lo)
        hforb (by norm_num) (by norm_num)
    · have hlB11 : 11 ≤ lB := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have h3a2_le_B : 3 * a ^ 2 ≤ B :=
        le_trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ha_le_two_lB 2))
          (le_trans (three_sq_le_two_pow hlB11) h2lB_le)
      have h42a_le_B : 42 * a ≤ B := by nlinarith only [ha14, h3a2_le_B]
      have hB_R : (2048 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 2048 ≤ B)
      have ha_R : (14 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha14
      have h3a2_R : 3 * (a : ℝ) ^ 2 ≤ (B : ℝ) := by exact_mod_cast h3a2_le_B
      have h42a_R : 42 * (a : ℝ) ≤ (B : ℝ) := by exact_mod_cast h42a_le_B
      have hD_le : Δ ≤ 1.4 * (a : ℝ) := by linarith only [hΔ_le, ha_R]
      have hly_lo : 0.65 * (B : ℝ) ≤ ly := by
        have hsub : ((B - 2 * a : ℕ) : ℝ) = (B : ℝ) - 2 * (a : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          rfl
        rw [hsub] at hly_ge
        linarith only [hly_ge, h42a_R]
      have hlsq_lo : (696 : ℝ) ≤ Real.log (Nat.sqrt N : ℝ) := by
        have hB2 : (1024 : ℝ) ≤ ((B / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1024 ≤ B / 2)
        linarith only [hlsq_ge, hB2]
      have hR_ok : (0.005 : ℝ) + 64 * (1.105 / (0.65 * (B : ℝ)) + 1.105 / 696 ^ 2) < 2 / 3 := by
        have h1 : 1.105 / (0.65 * (B : ℝ)) ≤ 1.105 / (0.65 * 2048) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hB_R])
        linarith only [h1]
      have hTot_ok :
          (1.081 : ℝ) * (1.4 * (a : ℝ) + 1) * (1.4 * (a : ℝ) / (0.65 * (B : ℝ))) +
            (1.081 - 0.920) * (1.4 * (a : ℝ) + 1) / (0.65 * (B : ℝ)) +
            64 * (1.105 / (0.65 * (B : ℝ)) + 1.105 / 696 ^ 2) + 0.007 ≤ 11 / 4 := by
        have h1 : 1.4 * (a : ℝ) + 1 ≤ 1.5 * (a : ℝ) := by linarith only [ha_R]
        have hterm1 :
            (1.4 * (a : ℝ) + 1) * (1.4 * (a : ℝ) / (0.65 * (B : ℝ))) ≤ 2.1 / (0.65 * 3) := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have hnum : (1.4 * (a : ℝ) + 1) * (1.4 * (a : ℝ)) ≤ 2.1 * (a : ℝ) ^ 2 := by
            nlinarith only [h1, ha_R]
          have hrhs : 2.1 / (0.65 * 3) * (0.65 * (B : ℝ)) = 0.7 * (B : ℝ) := by ring
          linarith only [hnum, h3a2_R, hrhs]
        have hterm2 :
            (1.4 * (a : ℝ) + 1) / (0.65 * (B : ℝ)) ≤ 1.5 / (0.65 * 42) := by
          rw [div_le_iff₀ (by positivity)]
          have hrhs : 1.5 / (0.65 * 42) * (0.65 * (B : ℝ)) = (1.5 / 42) * (B : ℝ) := by ring
          linarith only [h1, h42a_R, hrhs]
        have hterm3 : 1.105 / (0.65 * (B : ℝ)) ≤ 1.105 / (0.65 * 2048) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hB_R])
        have hm1 := mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 1.081)
        have hm2 := mul_le_mul_of_nonneg_left hterm2 (by norm_num : (0 : ℝ) ≤ 1.081 - 0.920)
        rw [← mul_assoc] at hm1
        rw [← mul_div_assoc] at hm2
        linarith only [hm1, hm2, hterm3]
      exact asymp_budget_step hN4 hy_le_N hk1 hk hΔ_nn hly_pos (by positivity)
        hD_le hly_lo hskip_raw (hRes_of (by positivity) (by norm_num) hly_lo hlsq_lo)
        hforb hR_ok hTot_ok

/-! ### Section 4: Top-Level Dyadic Regime Theorem (`N ≥ 2 ^ 35`) -/

private lemma le_two_pow_of_log_lt {N K : ℕ} (hlt : Nat.log 2 N < K) : N ≤ 2 ^ K :=
  le_trans (le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two N))
    (Nat.pow_le_pow_right Nat.zero_lt_two hlt)

/-- **Dyadic Prime-Chain Regime (`N ≥ 2 ^ 35`):**
For every `N ≥ 2 ^ 35` and every integer `1 ≤ k ≤ H_N - 11/4`, there exists
`A ⊆ Finset.Icc 1 N` with `∑ n ∈ A, (1 : ℚ) / n = k`. -/
theorem dyadic_regime_representable (N k : ℕ) (hN : 2 ^ 35 ≤ N) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  rcases lt_or_ge (Nat.log 2 N) 333 with hlt | hge
  · exact dyadic_finite_range_representable N k hN (le_two_pow_of_log_lt hlt) hk1 hk
  · exact dyadic_asymptotic_representable N k hge hk1 hk

end Erdos308Ws53DyadicBudget
