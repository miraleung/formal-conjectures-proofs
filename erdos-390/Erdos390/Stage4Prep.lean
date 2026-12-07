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
public import Erdos390.PNT
public import Erdos390.Stage4Stride

/-!
# Stage 4.2 Prep Utilities: Reciprocal Prime Sums, Strict Cutoffs, Two-Way Splits, and Shell Profiles

This file provides four plug-and-play utilities for `Erdos390Stage4Pack`:
1. `eventually_microPrimes_inv_sum_bounds`: PNT-based `±0.3%` estimate for
   `∑ p ∈ microPrimes s, 1 / p` on `s ∈ [⌊0.05 T_0⌋, ⌊0.66 T_0⌋]`, obtained by splitting each
   micro-shell `[2^{s/20}, 2^{(s+1)/20})` into `20` geometric sub-intervals of ratio `2^{1/400}`.
2. `strictShellCutoff`: exact integer separator between shells `< j` and shell `j` for
   `Erdos390Stage4Stride.master_realize_U1_seeded`.
3. `splitPoolTwoWay`: exact 2-way `Finsupp` proportional slicing wrapper for `(midPool s, finPool s)`.
4. `eventually_microShell_profile_from_prime_bounds`: aggregates per-prime 3-band multiplicity
   bounds into the micro-shell profile `R s = (∑ p ∈ microPrimes s, e p) / t` and localizes
   `k_split = microShell (n / Y)` and `microShell Y`.
-/

@[expose] public section

open scoped Nat
open Finset Filter Asymptotics Topology Erdos390Stage4Stride

namespace Erdos390Stage4Prep

/-! ### Section 1: Strict Micro-Shell Cutoff -/

/-- Exact integer cutoff separating all `x ≥ 1` with `microShell x < j` from all primes in
`microPrimes j`. -/
noncomputable def strictShellCutoff (j : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((j : ℝ) / 20)⌉₊ - 1

lemma strictShellCutoff_ge_of_microShell_lt {x j : ℕ} (hx : 1 ≤ x)
    (h : Erdos390Stage4Stride.microShell x < j) : x ≤ strictShellCutoff j := by
  have hx_lt : (x : ℝ) < (2 : ℝ) ^ ((j : ℝ) / 20) := by
    have hsh := (Erdos390Stage4Stride.microShell_real_bounds hx rfl).2
    have hle : (((Erdos390Stage4Stride.microShell x : ℝ) + 1) / 20) ≤ (j : ℝ) / 20 := by
      have hj : (Erdos390Stage4Stride.microShell x : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
      linarith
    exact lt_of_lt_of_le hsh (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle)
  have hlt_ceil : x < ⌈(2 : ℝ) ^ ((j : ℝ) / 20)⌉₊ := Nat.lt_ceil.mpr hx_lt
  unfold strictShellCutoff
  omega

lemma strictShellCutoff_ge_of_lt {s j p : ℕ} (hs : s < j)
    (hp : p ∈ Erdos390Stage4Stride.microPrimes s) : p ≤ strictShellCutoff j := by
  have ⟨hpr, hsh⟩ := Erdos390Stage4Stride.mem_microPrimes_iff.mp hp
  exact strictShellCutoff_ge_of_microShell_lt hpr.one_lt.le (hsh.symm ▸ hs)

lemma strictShellCutoff_lt_of_mem {j q : ℕ}
    (hq : q ∈ Erdos390Stage4Stride.microPrimes j) : strictShellCutoff j < q := by
  have ⟨hpr, hsh⟩ := Erdos390Stage4Stride.mem_microPrimes_iff.mp hq
  have hge : (2 : ℝ) ^ ((j : ℝ) / 20) ≤ (q : ℝ) :=
    (Erdos390Stage4Stride.microShell_real_bounds hpr.one_lt.le hsh).1
  have hceil_le : ⌈(2 : ℝ) ^ ((j : ℝ) / 20)⌉₊ ≤ q := Nat.ceil_le.mpr hge
  have hceil_pos : 0 < ⌈(2 : ℝ) ^ ((j : ℝ) / 20)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  unfold strictShellCutoff
  omega

/-! ### Section 2: Exact Two-Way Proportional Pool Slicing -/

/-- Exact 2-way `proportional_slice` wrapper splitting a `Finsupp` pool into `(midP, finP)` with
prescribed totals `N_mid + N_fin = pool.sum (fun _ c => c)`. -/
theorem splitPoolTwoWay (pool : ℕ →₀ ℕ) (N_mid N_fin : ℕ)
    (hsum : N_mid + N_fin = pool.sum fun _ c => c) :
    ∃ midP finP : ℕ →₀ ℕ,
      midP + finP = pool ∧
      (midP.sum fun _ c => c) = N_mid ∧
      (finP.sum fun _ c => c) = N_fin ∧
      (∀ x, midP x ≤ 48 * N_mid * pool x / (pool.sum fun _ c => c) + 4) ∧
      (∀ x, finP x ≤ 48 * N_fin * pool x / (pool.sum fun _ c => c) + 4) := by
  let M : ℕ → ℕ := fun k => if k = 0 then N_mid else N_fin
  have hMsum : ∑ k ∈ ({0, 1} : Finset ℕ), M k = pool.sum fun _ c => c := by
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simpa [M] using hsum
  obtain ⟨slice, hadd, htot, hmul⟩ :=
    Erdos390Stage4Stride.proportional_slice ({0, 1} : Finset ℕ) pool M hMsum
  refine ⟨slice 0, slice 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    exact hadd
  · simpa [M] using htot 0 (by simp)
  · simpa [M] using htot 1 (by simp)
  · intro x
    simpa [M] using hmul 0 (by simp) x
  · intro x
    simpa [M] using hmul 1 (by simp) x

/-! ### Section 3: Reciprocal Prime Sum over Micro-Shells via PNT -/

private lemma T0_real_bounds_local {n : ℕ} (hn : 2 ≤ n) :
    20 * Real.log (n : ℝ) / Real.log 2 ≤ (Erdos390Stage4Stride.T0 n : ℝ) ∧
    (Erdos390Stage4Stride.T0 n : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 + 1 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h1 : (2 : ℝ) ^ Nat.log 2 (n ^ 20) ≤ (n : ℝ) ^ (20 : ℕ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ^ 20 ≠ 0 by positivity)
  have h2 : (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (Nat.log 2 (n ^ 20) + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 20)
  have hlog1 : (Nat.log 2 (n ^ 20) : ℝ) * Real.log 2 ≤ 20 * Real.log (n : ℝ) := by
    have := Real.log_le_log (by positivity) h1
    simpa [Real.log_pow] using this
  have hlog2 : 20 * Real.log (n : ℝ) < ((Nat.log 2 (n ^ 20) + 1 : ℕ) : ℝ) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) h2
    simpa [Real.log_pow] using this
  have hT0_cast : (Erdos390Stage4Stride.T0 n : ℝ) = (Nat.log 2 (n ^ 20) : ℝ) + 1 := by
    unfold Erdos390Stage4Stride.T0 Erdos390Stage4Base.targetShell
    push_cast
    rfl
  constructor
  · rw [div_le_iff₀ hlog2_pos, hT0_cast]
    push_cast at hlog2
    linarith
  · rw [hT0_cast]
    have : (Nat.log 2 (n ^ 20) : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog1
    linarith

private lemma prime_ne_two_rpow_div20 {p m : ℕ} (hp : p.Prime) (hm : 40 ≤ m) :
    (p : ℝ) ≠ (2 : ℝ) ^ ((m : ℝ) / 20) := by
  intro heq
  have hpowR : ((p : ℝ) ^ (20 : ℕ)) = (2 : ℝ) ^ m := by
    rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpowN : p ^ 20 = 2 ^ m := by exact_mod_cast hpowR
  have hdvd : p ∣ 2 ^ m := by
    rw [← hpowN]
    exact dvd_pow_self p (by decide)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
  subst hp2
  have hm20 : 20 = m := Nat.pow_right_injective (by decide : 1 < 2) hpowN
  omega

private lemma microPrimes_eq_Ioc_filter {s : ℕ} (hs : 40 ≤ s) :
    Erdos390Stage4Stride.microPrimes s =
      (Finset.Ioc ⌊(2 : ℝ) ^ ((s : ℝ) / 20)⌋₊ ⌊(2 : ℝ) ^ (((s : ℝ) + 1) / 20)⌋₊).filter
        Nat.Prime := by
  ext p
  rw [Erdos390Stage4Stride.mem_microPrimes_iff, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hp, hsh⟩
    have ⟨h1, h2⟩ := Erdos390Stage4Stride.microShell_real_bounds hp.one_lt.le hsh
    have hne := prime_ne_two_rpow_div20 hp hs
    refine ⟨⟨(Nat.floor_lt (by positivity)).mpr (lt_of_le_of_ne h1 hne.symm),
      Nat.le_floor h2.le⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have hgtR : (2 : ℝ) ^ ((s : ℝ) / 20) < (p : ℝ) := (Nat.floor_lt (by positivity)).mp h1
    have hleR : (p : ℝ) ≤ (2 : ℝ) ^ (((s : ℝ) + 1) / 20) :=
      le_trans (by exact_mod_cast h2) (Nat.floor_le (by positivity))
    have hne2 : (p : ℝ) ≠ (2 : ℝ) ^ (((s : ℝ) + 1) / 20) := by
      have h' := prime_ne_two_rpow_div20 hp (show 40 ≤ s + 1 by omega)
      simpa [Nat.cast_add, Nat.cast_one] using h'
    have hltR : (p : ℝ) < (2 : ℝ) ^ (((s : ℝ) + 1) / 20) := lt_of_le_of_ne hleR hne2
    refine ⟨hp, (Erdos390Stage4Stride.microShell_eq_iff hp.one_lt.le).mpr ⟨?_, ?_⟩⟩
    · have hpow1 : (2 : ℝ) ^ s ≤ (p : ℝ) ^ (20 : ℕ) := by
        have hEq : ((2 : ℝ) ^ ((s : ℝ) / 20)) ^ (20 : ℕ) = (2 : ℝ) ^ s := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [← hEq]
        exact pow_le_pow_left₀ (by positivity) hgtR.le 20
      exact_mod_cast hpow1
    · have hpow2 : (p : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (s + 1) := by
        have hEq : ((2 : ℝ) ^ (((s : ℝ) + 1) / 20)) ^ (20 : ℕ) = (2 : ℝ) ^ (s + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hdiv : (((s : ℝ) + 1) / 20) * ((20 : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hdiv, Real.rpow_natCast]
        rw [← hEq]
        exact pow_lt_pow_left₀ hltR (Nat.cast_nonneg p) (by decide)
      exact_mod_cast hpow2

private lemma card_filter_prime_Ioc {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hpc : ∀ m : ℕ, Nat.primeCounting m = ((Finset.Icc 0 m).filter Nat.Prime).card := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  rw [hpc b, hpc a]
  have hdisj : Disjoint ((Finset.Icc 0 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hunion : ((Finset.Icc 0 a).filter Nat.Prime) ∪ ((Finset.Ioc a b).filter Nat.Prime) =
      (Finset.Icc 0 b).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le,
      true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
      · exact ⟨le_trans h1 hab, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x ≤ a
      · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hadd
  omega

private lemma Ioc_eq_biUnion_range {a : ℕ → ℕ} (hmono : Monotone a) (K : ℕ) :
    Finset.Ioc (a 0) (a K) = (Finset.range K).biUnion (fun i => Finset.Ioc (a i) (a (i + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext x
    simp only [Finset.mem_union, Finset.mem_Ioc]
    have h0K : a 0 ≤ a K := hmono (Nat.zero_le K)
    have hKS : a K ≤ a (K + 1) := hmono (Nat.le_succ K)
    omega

private lemma two_rpow_inv400_bounds :
    1 + Real.log 2 / 400 ≤ (2 : ℝ) ^ ((1 : ℝ) / 400) ∧
    (2 : ℝ) ^ ((1 : ℝ) / 400) ≤ 1 / (1 - Real.log 2 / 400) := by
  set u : ℝ := Real.log 2 / 400
  have hu_lt1 : u < 1 := by
    have h2 := Real.log_two_lt_d9
    dsimp only [u]; linarith
  have hpow_eq : (2 : ℝ) ^ ((1 : ℝ) / 400) = Real.exp u := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp only [u]; ring
  rw [hpow_eq]
  constructor
  · linarith [Real.add_one_le_exp u]
  · rw [le_div_iff₀ (by linarith : 0 < 1 - u)]
    have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul

/-- PNT-based `±0.3%` estimate for the reciprocal prime sum over any micro-shell
`s ∈ [⌊0.05 T_0(n)⌋, ⌊0.66 T_0(n)⌋]`. -/
theorem eventually_microPrimes_inv_sum_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ s : ℕ, 5 * Erdos390Stage4Stride.T0 n / 100 ≤ s → s ≤ 66 * Erdos390Stage4Stride.T0 n / 100 →
        (997 / 1000 : ℝ) / (s : ℝ) ≤ ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ)) ∧
        ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ)) ≤ (1003 / 1000 : ℝ) / (s : ℝ) := by
  have hPNT_ev : ∀ᶠ x : ℝ in atTop,
      (1 - (1 : ℝ) / 10000000) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + (1 : ℝ) / 10000000) * (x / Real.log x) := by
    have hb := Erdos390PNT.primeCounting_real_isEquivalent.bound (c := (1 : ℝ) / 10000000) (by norm_num)
    filter_upwards [eventually_gt_atTop (2 : ℝ), hb] with x hx hbx
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hdiv_pos : 0 < x / Real.log x := div_pos (by linarith) hlog_pos
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hdiv_pos.le, abs_le] at hbx
    dsimp only [Pi.sub_apply] at hbx
    constructor <;> linarith
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hPNT_ev
  have hT0_big : ∀ᶠ n : ℕ in atTop,
      200000000 ≤ Erdos390Stage4Stride.T0 n ∧
      max X0 1000 < (2 : ℝ) ^ (((5 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) / 20) := by
    have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpow_inf : Tendsto (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 100)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 10000,
      hlog_inf.eventually (eventually_ge_atTop (200000000 * Real.log 2 / 20)),
      hpow_inf.eventually (eventually_gt_atTop (2 * max X0 1000))] with n hn hlogb hpowb
    have hT0_lo := (T0_real_bounds_local (show 2 ≤ n by omega)).1
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hT0_ge : 200000000 ≤ Erdos390Stage4Stride.T0 n := by
      have hR : (200000000 : ℝ) ≤ (Erdos390Stage4Stride.T0 n : ℝ) := by
        have : (200000000 : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos]; linarith
        linarith
      exact_mod_cast hR
    refine ⟨hT0_ge, ?_⟩
    have hdiv_ge : 5 * (Erdos390Stage4Stride.T0 n : ℝ) / 100 - 1 ≤
        ((5 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) := by
      have h1 : 5 * Erdos390Stage4Stride.T0 n < 100 * (5 * Erdos390Stage4Stride.T0 n / 100 + 1) := by omega
      have h1R : (5 * (Erdos390Stage4Stride.T0 n : ℝ)) <
          100 * (((5 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hexp : (4 / 100 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1 ≤
        ((5 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) / 20 := by
      have h1 : (5 / 100 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1 / 20 ≤
          ((5 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) / 20 := by
        have hrew : (5 * (20 * Real.log (n : ℝ) / Real.log 2) / 100 - 1) / 20 =
            (5 / 100 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1 / 20 := by ring
        linarith
      have hdiff : (0 : ℝ) ≤ (1 / 100 : ℝ) * Real.log (n : ℝ) / Real.log 2 := by positivity
      have hsub : (5 / 100 : ℝ) * Real.log (n : ℝ) / Real.log 2 -
          (4 / 100 : ℝ) * Real.log (n : ℝ) / Real.log 2 =
          (1 / 100 : ℝ) * Real.log (n : ℝ) / Real.log 2 := by ring
      linarith only [h1, hdiff, hsub]
    have hpow_le : (n : ℝ) ^ ((4 : ℝ) / 100) / 2 ≤
        (2 : ℝ) ^ (((5 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) / 20) := by
      have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      have heq : (2 : ℝ) ^ ((4 / 100 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1) =
          (n : ℝ) ^ ((4 : ℝ) / 100) / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        congr 1
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]
        congr 1
        field_simp [hlog2_pos.ne']
      linarith
    linarith
  filter_upwards [hT0_big] with n ⟨hT0_ge, hX_gt⟩
  intro s hs_lo _
  have hs_big : 1000000 ≤ s := by omega
  have hs40 : 40 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_lo : (693147 / 1000000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2_hi : Real.log 2 < (693148 / 1000000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 400)
  have hr_pos : 0 < r := by positivity
  have ⟨hr_lo, hr_hi⟩ := two_rpow_inv400_bounds
  set x : ℕ → ℝ := fun i => (2 : ℝ) ^ (((20 * s + i : ℕ) : ℝ) / 400)
  have hx_mono : Monotone x := by
    intro i j hij
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : ((20 * s + i : ℕ) : ℝ) ≤ ((20 * s + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 * s + i ≤ 20 * s + j)
    linarith
  have hx_step : ∀ i : ℕ, x (i + 1) = x i * r := by
    intro i
    dsimp only [x, r]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have hx0_eq : x 0 = (2 : ℝ) ^ ((s : ℝ) / 20) := by
    dsimp only [x]; congr 1; push_cast; ring
  have hx20_eq : x 20 = (2 : ℝ) ^ (((s : ℝ) + 1) / 20) := by
    dsimp only [x]; congr 1; push_cast; ring
  have hx0_gt : max X0 1000 < x 0 := by
    rw [hx0_eq]
    refine lt_of_lt_of_le hX_gt (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have : ((5 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_lo
    linarith
  have hx_ge_X0 : ∀ i : ℕ, X0 ≤ x i := fun i =>
    le_trans (le_trans (le_max_left _ _) hx0_gt.le) (hx_mono (Nat.zero_le i))
  have hx_pos : ∀ i : ℕ, 0 < x i := fun i => by dsimp only [x]; positivity
  have hlogx : ∀ i : ℕ, Real.log (x i) = (((20 * s + i : ℕ) : ℝ) / 400) * Real.log 2 := by
    intro i; dsimp only [x]; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  -- Partition `microPrimes s` into 20 disjoint sub-intervals `P i`.
  set a : ℕ → ℕ := fun i => ⌊x i⌋₊
  have ha_mono : Monotone a := fun i j hij => Nat.floor_mono (hx_mono hij)
  set P : ℕ → Finset ℕ := fun i => (Finset.Ioc (a i) (a (i + 1))).filter Nat.Prime
  have hpart : Erdos390Stage4Stride.microPrimes s = (Finset.range 20).biUnion P := by
    rw [microPrimes_eq_Ioc_filter hs40, ← hx0_eq, ← hx20_eq]
    change (Finset.Ioc (a 0) (a 20)).filter Nat.Prime = _
    rw [Ioc_eq_biUnion_range ha_mono 20, Finset.filter_biUnion]
  have hdisj : Set.PairwiseDisjoint (Finset.range 20 : Set ℕ) P := by
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : a (i + 1) ≤ a j := ha_mono (by omega)
      omega
    · have : a (j + 1) ≤ a i := ha_mono (by omega)
      omega
  have hsum_eq : ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ)) =
      ∑ i ∈ Finset.range 20, ∑ p ∈ P i, (1 / (p : ℝ)) := by
    rw [hpart, Finset.sum_biUnion hdisj]
  -- Uniform per-subinterval bounds.
  have hsub_bounds : ∀ i ∈ Finset.range 20,
      ((997 / 1000 : ℝ) / 20) / (s : ℝ) ≤ ∑ p ∈ P i, (1 / (p : ℝ)) ∧
      ∑ p ∈ P i, (1 / (p : ℝ)) ≤ ((1003 / 1000 : ℝ) / 20) / (s : ℝ) := by
    intro i hi
    have hi20 : i < 20 := Finset.mem_range.mp hi
    have hcard_nat : (P i).card = Nat.primeCounting (a (i + 1)) - Nat.primeCounting (a i) :=
      card_filter_prime_Ioc (ha_mono (Nat.le_succ i))
    have hpc_le : Nat.primeCounting (a i) ≤ Nat.primeCounting (a (i + 1)) :=
      Nat.monotone_primeCounting (ha_mono (Nat.le_succ i))
    have hcard_R : ((P i).card : ℝ) =
        (Nat.primeCounting ⌊x (i + 1)⌋₊ : ℝ) - (Nat.primeCounting ⌊x i⌋₊ : ℝ) := by
      rw [hcard_nat, Nat.cast_sub hpc_le]
    have hsum_lo : ((P i).card : ℝ) / x (i + 1) ≤ ∑ p ∈ P i, (1 / (p : ℝ)) := by
      have h1 : ∑ _p ∈ P i, (1 / x (i + 1)) ≤ ∑ p ∈ P i, (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
        have hp_le : (p : ℝ) ≤ x (i + 1) :=
          le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le (hx_pos _).le)
        exact one_div_le_one_div_of_le hp_pos hp_le
      simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using h1
    have hsum_hi : ∑ p ∈ P i, (1 / (p : ℝ)) ≤ ((P i).card : ℝ) / x i := by
      have h1 : ∑ p ∈ P i, (1 / (p : ℝ)) ≤ ∑ _p ∈ P i, (1 / x i) := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hxi_lt : x i < (p : ℝ) := (Nat.floor_lt (hx_pos i).le).mp hp.1.1
        exact one_div_le_one_div_of_le (hx_pos i) hxi_lt.le
      simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using h1
    have hpi_i := hX0 (x i) (hx_ge_X0 i)
    have hpi_i1 := hX0 (x (i + 1)) (hx_ge_X0 (i + 1))
    have hlogi_pos : 0 < Real.log (x i) := by rw [hlogx i]; positivity
    have hlogi1_pos : 0 < Real.log (x (i + 1)) := by rw [hlogx (i + 1)]; positivity
    have hlogi_ge : ((s : ℝ) / 20) * Real.log 2 ≤ Real.log (x i) := by
      rw [hlogx i]
      have h20 : (20 * (s : ℝ)) ≤ ((20 * s + i : ℕ) : ℝ) := by push_cast; linarith
      nlinarith only [h20, hlog2_pos]
    have hlogi_le : Real.log (x i) ≤ (((s : ℝ) + 1) / 20) * Real.log 2 := by
      rw [hlogx i]
      have h20 : ((20 * s + i : ℕ) : ℝ) ≤ 20 * ((s : ℝ) + 1) := by
        have : 20 * s + i ≤ 20 * (s + 1) := by omega
        exact_mod_cast this
      nlinarith only [h20, hlog2_pos]
    have hlogi_le_i1 : Real.log (x i) ≤ Real.log (x (i + 1)) :=
      Real.log_le_log (hx_pos i) (hx_mono (Nat.le_succ i))
    have hlogi1_le_mul : Real.log (x (i + 1)) ≤ (1 + 1 / (20000000 : ℝ)) * Real.log (x i) := by
      rw [hlogx i, hlogx (i + 1)]
      have hm : (20000000 : ℝ) ≤ ((20 * s + i : ℕ) : ℝ) := by
        have : 20000000 ≤ 20 * s + i := by omega
        exact_mod_cast this
      have hstep : (((20 * s + (i + 1) : ℕ) : ℝ) / 400) ≤
          (1 + 1 / (20000000 : ℝ)) * (((20 * s + i : ℕ) : ℝ) / 400) := by
        push_cast at hm ⊢
        nlinarith only [hm]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hstep hlog2_pos.le
    set δ : ℝ := (1 : ℝ) / 10000000
    have hu_pos : 0 < Real.log 2 / 400 := by positivity
    constructor
    · -- Lower bound
      have hnum : ((1 - δ) / (1 + 1 / (20000000 : ℝ)) - (1 + δ) / r) / Real.log (x i) ≤
          ((P i).card : ℝ) / x (i + 1) := by
        rw [hcard_R, hx_step i]
        have h1 : (1 - δ) * (x i * r / Real.log (x (i + 1))) - (1 + δ) * (x i / Real.log (x i)) ≤
            (Nat.primeCounting ⌊x i * r⌋₊ : ℝ) - (Nat.primeCounting ⌊x i⌋₊ : ℝ) := by
          rw [← hx_step i]; linarith [hpi_i1.1, hpi_i.2]
        have h2 : ((1 - δ) * (x i * r / Real.log (x (i + 1))) - (1 + δ) * (x i / Real.log (x i))) /
            (x i * r) ≤ ((Nat.primeCounting ⌊x i * r⌋₊ : ℝ) - (Nat.primeCounting ⌊x i⌋₊ : ℝ)) /
            (x i * r) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        have hsimp : ((1 - δ) * (x i * r / Real.log (x (i + 1))) - (1 + δ) * (x i / Real.log (x i))) /
            (x i * r) = (1 - δ) / Real.log (x (i + 1)) - (1 + δ) / (r * Real.log (x i)) := by
          have hxi : x i ≠ 0 := (hx_pos i).ne'
          have hr0 : r ≠ 0 := hr_pos.ne'
          field_simp [hxi, hr0, hlogi_pos.ne', hlogi1_pos.ne']
        have h3 : (1 - δ) / ((1 + 1 / (20000000 : ℝ)) * Real.log (x i)) ≤
            (1 - δ) / Real.log (x (i + 1)) :=
          div_le_div_of_nonneg_left (by dsimp only [δ]; norm_num) hlogi1_pos hlogi1_le_mul
        have hrew : ((1 - δ) / (1 + 1 / (20000000 : ℝ)) - (1 + δ) / r) / Real.log (x i) =
            (1 - δ) / ((1 + 1 / (20000000 : ℝ)) * Real.log (x i)) -
              (1 + δ) / (r * Real.log (x i)) := by
          field_simp [hr_pos.ne', hlogi_pos.ne']
        linarith only [h2, hsimp, h3, hrew]
      have hcoeff_lo : (997 / 1000 : ℝ) * (Real.log 2 / 400) * (((s : ℝ) + 1) / (s : ℝ)) ≤
          (1 - δ) / (1 + 1 / (20000000 : ℝ)) - (1 + δ) / r := by
        have hinv_r : (1 + δ) / r ≤ (1 + δ) / (1 + Real.log 2 / 400) :=
          div_le_div_of_nonneg_left (by dsimp only [δ]; norm_num) (by positivity) hr_lo
        have hsr : (((s : ℝ) + 1) / (s : ℝ)) ≤ 1000001 / 1000000 := by
          rw [div_le_iff₀ hs_pos]
          have hsR : (1000000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_big
          linarith
        have hgoal1 : (997 / 1000 : ℝ) * (Real.log 2 / 400) * (1000001 / 1000000 : ℝ) ≤
            (1 - δ) / (1 + 1 / (20000000 : ℝ)) - (1 + δ) / (1 + Real.log 2 / 400) := by
          have hden_pos : 0 < 1 + Real.log 2 / 400 := by positivity
          have hsub_ge : (Real.log 2 / 400) / (1 + Real.log 2 / 400) =
              1 - 1 / (1 + Real.log 2 / 400) := by
            field_simp [hden_pos.ne']; ring
          have h1 : (1 + δ) / (1 + Real.log 2 / 400) =
              1 + δ - (1 + δ) * ((Real.log 2 / 400) / (1 + Real.log 2 / 400)) := by
            field_simp [hden_pos.ne']; ring
          have hfrac_ge : (Real.log 2 / 400) * (400000000 / 400693148 : ℝ) ≤
              (Real.log 2 / 400) / (1 + Real.log 2 / 400) := by
            calc (Real.log 2 / 400) * (400000000 / 400693148 : ℝ)
                = (Real.log 2 / 400) / (1 + (693148 / 1000000 : ℝ) / 400) := by ring
              _ ≤ (Real.log 2 / 400) / (1 + Real.log 2 / 400) :=
                  div_le_div_of_nonneg_left hu_pos.le hden_pos (by linarith)
          rw [h1]
          dsimp only [δ]
          linarith only [hlog2_lo, hlog2_hi, hfrac_ge]
        have hmul_sr : (997 / 1000 : ℝ) * (Real.log 2 / 400) * (((s : ℝ) + 1) / (s : ℝ)) ≤
            (997 / 1000 : ℝ) * (Real.log 2 / 400) * (1000001 / 1000000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsr (by positivity)
        linarith only [hinv_r, hgoal1, hmul_sr]
      have hdiv_step : ((997 / 1000 : ℝ) / 20) / (s : ℝ) ≤
          ((1 - δ) / (1 + 1 / (20000000 : ℝ)) - (1 + δ) / r) / Real.log (x i) := by
        have hpos_num : 0 ≤ (997 / 1000 : ℝ) * (Real.log 2 / 400) * (((s : ℝ) + 1) / (s : ℝ)) := by
          positivity
        calc ((997 / 1000 : ℝ) / 20) / (s : ℝ)
            = ((997 / 1000 : ℝ) * (Real.log 2 / 400) * (((s : ℝ) + 1) / (s : ℝ))) /
                ((((s : ℝ) + 1) / 20) * Real.log 2) := by
              have hs1 : (s : ℝ) + 1 ≠ 0 := by linarith
              field_simp [hs_pos.ne', hlog2_pos.ne', hs1]; ring
          _ ≤ ((997 / 1000 : ℝ) * (Real.log 2 / 400) * (((s : ℝ) + 1) / (s : ℝ))) /
                Real.log (x i) :=
              div_le_div_of_nonneg_left hpos_num hlogi_pos hlogi_le
          _ ≤ ((1 - δ) / (1 + 1 / (20000000 : ℝ)) - (1 + δ) / r) / Real.log (x i) :=
              div_le_div_of_nonneg_right hcoeff_lo hlogi_pos.le
      linarith only [hsum_lo, hnum, hdiv_step]
    · -- Upper bound
      have hnum : ((P i).card : ℝ) / x i ≤ ((1 + δ) * r - (1 - δ)) / Real.log (x i) := by
        rw [hcard_R, hx_step i]
        have h1 : (Nat.primeCounting ⌊x i * r⌋₊ : ℝ) - (Nat.primeCounting ⌊x i⌋₊ : ℝ) ≤
            (1 + δ) * (x i * r / Real.log (x (i + 1))) - (1 - δ) * (x i / Real.log (x i)) := by
          rw [← hx_step i]; linarith [hpi_i1.2, hpi_i.1]
        have h2 : (x i * r / Real.log (x (i + 1))) ≤ x i * r / Real.log (x i) :=
          div_le_div_of_nonneg_left (by positivity) hlogi_pos hlogi_le_i1
        have h3 : (Nat.primeCounting ⌊x i * r⌋₊ : ℝ) - (Nat.primeCounting ⌊x i⌋₊ : ℝ) ≤
            ((1 + δ) * r - (1 - δ)) * (x i / Real.log (x i)) := by
          have h1d : (0 : ℝ) ≤ 1 + δ := by dsimp only [δ]; norm_num
          have hmul := mul_le_mul_of_nonneg_left h2 h1d
          have hrew : (1 + δ) * (x i * r / Real.log (x i)) - (1 - δ) * (x i / Real.log (x i)) =
              ((1 + δ) * r - (1 - δ)) * (x i / Real.log (x i)) := by ring
          linarith only [h1, hmul, hrew]
        have h4 := div_le_div_of_nonneg_right h3 (hx_pos i).le
        have hrew2 : (((1 + δ) * r - (1 - δ)) * (x i / Real.log (x i))) / x i =
            ((1 + δ) * r - (1 - δ)) / Real.log (x i) := by
          field_simp [(hx_pos i).ne', hlogi_pos.ne']
        linarith only [h4, hrew2]
      have hcoeff_hi : (1 + δ) * r - (1 - δ) ≤ (1003 / 1000 : ℝ) * (Real.log 2 / 400) := by
        have h1u_pos : 0 < 1 - Real.log 2 / 400 := by linarith
        have hr_le_lin : r ≤ 1 + (Real.log 2 / 400) * (400000000 / 399306852 : ℝ) := by
          have hEq : 1 / (1 - Real.log 2 / 400) =
              1 + (Real.log 2 / 400) / (1 - Real.log 2 / 400) := by
            rw [one_add_div h1u_pos.ne']; ring
          have hdiv : (Real.log 2 / 400) / (1 - Real.log 2 / 400) ≤
              (Real.log 2 / 400) * (400000000 / 399306852 : ℝ) := by
            calc (Real.log 2 / 400) / (1 - Real.log 2 / 400)
                ≤ (Real.log 2 / 400) / (1 - (693148 / 1000000 : ℝ) / 400) :=
                  div_le_div_of_nonneg_left hu_pos.le (by norm_num) (by linarith)
              _ = (Real.log 2 / 400) * (400000000 / 399306852 : ℝ) := by ring
          linarith only [hr_hi, hEq, hdiv]
        dsimp only [δ]
        linarith only [hr_le_lin, hlog2_lo, hlog2_hi]
      have hcoeff_nn : 0 ≤ (1003 / 1000 : ℝ) * (Real.log 2 / 400) := by positivity
      have hdiv_step : ((1 + δ) * r - (1 - δ)) / Real.log (x i) ≤
          ((1003 / 1000 : ℝ) / 20) / (s : ℝ) := by
        calc ((1 + δ) * r - (1 - δ)) / Real.log (x i)
            ≤ ((1003 / 1000 : ℝ) * (Real.log 2 / 400)) / Real.log (x i) :=
              div_le_div_of_nonneg_right hcoeff_hi hlogi_pos.le
          _ ≤ ((1003 / 1000 : ℝ) * (Real.log 2 / 400)) / (((s : ℝ) / 20) * Real.log 2) :=
              div_le_div_of_nonneg_left hcoeff_nn (by positivity) hlogi_ge
          _ = ((1003 / 1000 : ℝ) / 20) / (s : ℝ) := by
              field_simp [hs_pos.ne', hlog2_pos.ne']; ring
      linarith only [hsum_hi, hnum, hdiv_step]
  rw [hsum_eq]
  constructor
  · calc (997 / 1000 : ℝ) / (s : ℝ)
        = ∑ _i ∈ Finset.range 20, ((997 / 1000 : ℝ) / 20) / (s : ℝ) := by
          simp [Finset.sum_const]; ring
      _ ≤ ∑ i ∈ Finset.range 20, ∑ p ∈ P i, (1 / (p : ℝ)) :=
          Finset.sum_le_sum fun i hi => (hsub_bounds i hi).1
  · calc ∑ i ∈ Finset.range 20, ∑ p ∈ P i, (1 / (p : ℝ))
        ≤ ∑ _i ∈ Finset.range 20, ((1003 / 1000 : ℝ) / 20) / (s : ℝ) :=
          Finset.sum_le_sum fun i hi => (hsub_bounds i hi).2
      _ = (1003 / 1000 : ℝ) / (s : ℝ) := by
          simp [Finset.sum_const]; ring

/-! ### Section 4: Micro-Shell Profile Aggregation and Cutoff Localization -/

private lemma log_microShell_bounds {x : ℕ} (hx : 1 ≤ x) :
    ((Erdos390Stage4Stride.microShell x : ℝ) / 20) * Real.log 2 ≤ Real.log (x : ℝ) ∧
    Real.log (x : ℝ) < (((Erdos390Stage4Stride.microShell x : ℝ) + 1) / 20) * Real.log 2 := by
  have ⟨h1, h2⟩ := Erdos390Stage4Stride.microShell_real_bounds hx rfl
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · have := Real.log_le_log (by positivity) h1
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at this
  · have := Real.log_lt_log hx_pos h2
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at this

private lemma eventually_shell_cutoffs_localized :
    ∀ᶠ n : ℕ in Filter.atTop,
      let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
      let k_split := Erdos390Stage4Stride.microShell (n / Y)
      let B2 := ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊
      100000 ≤ Erdos390Stage4Stride.T0 n ∧
      1 ≤ Y ∧ 1 ≤ n / Y ∧
      35 * Erdos390Stage4Stride.T0 n / 100 - 2 ≤ k_split ∧
      k_split ≤ 35 * Erdos390Stage4Stride.T0 n / 100 + 2 ∧
      Erdos390Stage4Stride.microShell B2 ≤ k_split + 7 ∧
      65 * Erdos390Stage4Stride.T0 n / 100 - 1 ≤ Erdos390Stage4Stride.microShell Y ∧
      Erdos390Stage4Stride.microShell Y ≤ 65 * Erdos390Stage4Stride.T0 n / 100 := by
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow7 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((7 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp tendsto_natCast_atTop_atTop
  have hpow13 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((13 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 20)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1000,
    hlog_inf.eventually (eventually_ge_atTop (100000 * Real.log 2 / 20)),
    hpow7.eventually (eventually_ge_atTop (1000 : ℝ)),
    hpow13.eventually (eventually_ge_atTop (1000 : ℝ))] with n hn hlogb hp7 hp13
  intro Y k_split B2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have ⟨hT0_lo, hT0_hi⟩ := T0_real_bounds_local (show 2 ≤ n by omega)
  have hT0_big : 100000 ≤ Erdos390Stage4Stride.T0 n := by
    have : (100000 : ℝ) ≤ (Erdos390Stage4Stride.T0 n : ℝ) := by
      have h1 : (100000 : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]; linarith
      linarith
    exact_mod_cast this
  have hY_le : (Y : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := Nat.floor_le (by positivity)
  have hY_gt : (n : ℝ) ^ ((13 : ℝ) / 20) - 1 < (Y : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ ((13 : ℝ) / 20))
    linarith
  have hY_ge999 : (999 / 1000 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) ≤ (Y : ℝ) := by linarith
  have hY_pos : 1 ≤ Y := Nat.le_floor (by linarith)
  have hY_posR : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul_pow : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hdivR_lo : (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (n : ℝ) / (Y : ℝ) := by
    rw [le_div_iff₀ hY_posR]
    calc (n : ℝ) ^ ((7 : ℝ) / 20) * (Y : ℝ)
        ≤ (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_left hY_le (by positivity)
      _ = (n : ℝ) := hmul_pow
  have hdivR_hi : (n : ℝ) / (Y : ℝ) ≤ (1000 / 999 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) := by
    rw [div_le_iff₀ hY_posR]
    have : (n : ℝ) = (1000 / 999 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) *
        ((999 / 1000 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) := by
      have : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) = (n : ℝ) := hmul_pow
      nlinarith only [this]
    have hmul := mul_le_mul_of_nonneg_left hY_ge999
      (show (0 : ℝ) ≤ (1000 / 999 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) by positivity)
    linarith only [this, hmul]
  have hdivN_le : ((n / Y : ℕ) : ℝ) ≤ (n : ℝ) / (Y : ℝ) := by
    rw [le_div_iff₀ hY_posR]
    exact_mod_cast Nat.div_mul_le_self n Y
  have hdivN_gt : (n : ℝ) / (Y : ℝ) - 1 < ((n / Y : ℕ) : ℝ) := by
    have hlt : n < (n / Y + 1) * Y := by
      have := Nat.div_add_mod n Y
      have := Nat.mod_lt n (show 0 < Y by omega)
      rw [add_mul, one_mul, mul_comm (n / Y)]; omega
    have hltR : (n : ℝ) < (((n / Y : ℕ) : ℝ) + 1) * (Y : ℝ) := by exact_mod_cast hlt
    have h1 : (n : ℝ) / (Y : ℝ) < ((n / Y : ℕ) : ℝ) + 1 := (div_lt_iff₀ hY_posR).mpr hltR
    linarith
  have hdivN_ge999 : (999 / 1000 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤ ((n / Y : ℕ) : ℝ) := by linarith
  have hdivN_ge100 : (100 : ℝ) ≤ ((n / Y : ℕ) : ℝ) := by linarith
  have hdivN_pos : 1 ≤ n / Y := by
    have : (1 : ℝ) ≤ ((n / Y : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  -- Log bounds for `999/1000` and `1000/999`.
  have hlog_999 : -(1 / 500 : ℝ) ≤ Real.log (999 / 1000 : ℝ) := by
    have h1 := Real.add_one_le_exp (-(1 / 500 : ℝ))
    have h2 : Real.exp (-(1 / 500 : ℝ)) ≤ (999 / 1000 : ℝ) := by
      have hinv := Real.add_one_le_exp (1 / 500 : ℝ)
      have hmul := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (-(1 / 500 : ℝ))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  have hlog_1000 : Real.log (1000 / 999 : ℝ) ≤ (1 / 500 : ℝ) := by
    have h1 : (1000 / 999 : ℝ) ≤ Real.exp (1 / 500 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 500 : ℝ)]
    have := Real.log_le_log (by norm_num) h1
    rwa [Real.log_exp] at this
  -- Localize `k_split = microShell (n / Y)`.
  have hk_log := log_microShell_bounds hdivN_pos
  have hlog_divN_lo : -(1 / 500 : ℝ) + (7 / 20 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n / Y : ℕ) : ℝ) := by
    have h := Real.log_le_log (by positivity) hdivN_ge999
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos] at h
    linarith only [h, hlog_999]
  have hlog_divN_hi : Real.log ((n / Y : ℕ) : ℝ) ≤ (1 / 500 : ℝ) + (7 / 20 : ℝ) * Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) (le_trans hdivN_le hdivR_hi)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos] at h
    linarith only [h, hlog_1000]
  have hT0_mul_lo : ((Erdos390Stage4Stride.T0 n : ℝ) - 1) * Real.log 2 ≤ 20 * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hlog2_pos).mp (show 20 * Real.log (n : ℝ) / Real.log 2 ≤ (Erdos390Stage4Stride.T0 n : ℝ) from hT0_lo)
    have h2 : (Erdos390Stage4Stride.T0 n : ℝ) - 1 ≤ 20 * Real.log (n : ℝ) / Real.log 2 := by linarith
    exact (le_div_iff₀ hlog2_pos).mp h2
  have hT0_mul_hi : 20 * Real.log (n : ℝ) ≤ (Erdos390Stage4Stride.T0 n : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp hT0_lo
  have hk_lo : 35 * Erdos390Stage4Stride.T0 n / 100 - 2 ≤ k_split := by
    have h1 : (7 / 20 : ℝ) * ((Erdos390Stage4Stride.T0 n : ℝ) - 1) * Real.log 2 - (1 / 500 : ℝ) * 20 <
        ((k_split : ℝ) + 1) * Real.log 2 := by
      have h2 : -(1 / 500 : ℝ) * 20 + (7 / 20 : ℝ) * (20 * Real.log (n : ℝ)) <
          ((k_split : ℝ) + 1) * Real.log 2 := by linarith only [hk_log.2, hlog_divN_lo]
      nlinarith only [h2, hT0_mul_lo]
    have hR : (35 * (Erdos390Stage4Stride.T0 n : ℝ) / 100 - 2 : ℝ) < (k_split : ℝ) := by
      nlinarith only [h1, hlog2_lo]
    have hdiv_le : ((35 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) ≤
        35 * (Erdos390Stage4Stride.T0 n : ℝ) / 100 := by
      have hnat : 100 * (35 * Erdos390Stage4Stride.T0 n / 100) ≤ 35 * Erdos390Stage4Stride.T0 n :=
        Nat.mul_div_le _ _
      have hR' : (100 : ℝ) * ((35 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) ≤
          35 * (Erdos390Stage4Stride.T0 n : ℝ) := by exact_mod_cast hnat
      linarith
    have hlt : ((35 * Erdos390Stage4Stride.T0 n / 100 - 2 : ℕ) : ℝ) < (k_split : ℝ) := by
      have h2le : 2 ≤ 35 * Erdos390Stage4Stride.T0 n / 100 := by omega
      rw [Nat.cast_sub h2le]; push_cast; linarith
    have : 35 * Erdos390Stage4Stride.T0 n / 100 - 2 < k_split := by exact_mod_cast hlt
    omega
  have hk_hi : k_split ≤ 35 * Erdos390Stage4Stride.T0 n / 100 + 2 := by
    have h1 : (k_split : ℝ) * Real.log 2 ≤
        (7 / 20 : ℝ) * (Erdos390Stage4Stride.T0 n : ℝ) * Real.log 2 + (1 / 500 : ℝ) * 20 := by
      have h2 : (k_split : ℝ) * Real.log 2 ≤
          (1 / 500 : ℝ) * 20 + (7 / 20 : ℝ) * (20 * Real.log (n : ℝ)) := by
        linarith only [hk_log.1, hlog_divN_hi]
      nlinarith only [h2, hT0_mul_hi]
    have hR : (k_split : ℝ) < 35 * (Erdos390Stage4Stride.T0 n : ℝ) / 100 + 1 := by
      nlinarith only [h1, hlog2_lo]
    have hdiv_gt : 35 * (Erdos390Stage4Stride.T0 n : ℝ) / 100 - 1 <
        ((35 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) := by
      have hnat : 35 * Erdos390Stage4Stride.T0 n < 100 * (35 * Erdos390Stage4Stride.T0 n / 100 + 1) := by
        omega
      have hR' : 35 * (Erdos390Stage4Stride.T0 n : ℝ) <
          100 * (((35 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
      linarith
    have hlt : (k_split : ℝ) < ((35 * Erdos390Stage4Stride.T0 n / 100 + 2 : ℕ) : ℝ) := by
      push_cast; linarith
    have : k_split < 35 * Erdos390Stage4Stride.T0 n / 100 + 2 := by exact_mod_cast hlt
    omega
  -- Localize `B2`: `B2 ≤ (61 / 50) * (n / Y)` so `B2^20 < 2^(k_split + 7)`.
  have hB2_sh : Erdos390Stage4Stride.microShell B2 ≤ k_split + 7 := by
    by_cases hB2_0 : B2 = 0
    · rw [hB2_0]; simp [Erdos390Stage4Stride.microShell, Erdos390Stage4Base.logShell]
    · have hB2_le : (B2 : ℝ) ≤ (61 / 50 : ℝ) * ((n / Y : ℕ) : ℝ) := by
        have h1 : (B2 : ℝ) ≤ (121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ)) := Nat.floor_le (by positivity)
        have h2 : (n : ℝ) / (Y : ℝ) ≤ ((n / Y : ℕ) : ℝ) + 1 := by linarith
        linarith
      have h61 : ((61 / 50 : ℝ) ^ (20 : ℕ)) < 64 := by norm_num
      have hpow_divN : (((n / Y : ℕ) : ℝ) ^ (20 : ℕ)) < (2 : ℝ) ^ (k_split + 1) := by
        exact_mod_cast ((Erdos390Stage4Stride.microShell_eq_iff hdivN_pos).mp rfl).2
      have hB2_pow : (B2 : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (k_split + 7) := by
        calc (B2 : ℝ) ^ (20 : ℕ)
            ≤ ((61 / 50 : ℝ) * ((n / Y : ℕ) : ℝ)) ^ (20 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hB2_le 20
          _ = (61 / 50 : ℝ) ^ (20 : ℕ) * ((n / Y : ℕ) : ℝ) ^ (20 : ℕ) := mul_pow _ _ _
          _ < 64 * (2 : ℝ) ^ (k_split + 1) :=
              mul_lt_mul'' h61 hpow_divN (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (k_split + 7) := by
              rw [show k_split + 7 = (k_split + 1) + 6 by omega, pow_add]; ring
      have hB2_powN : B2 ^ 20 < 2 ^ (k_split + 7) := by exact_mod_cast hB2_pow
      by_contra hgt
      push Not at hgt
      have hge := ((Erdos390Stage4Stride.microShell_eq_iff (show 1 ≤ B2 by omega)).mp rfl).1
      have hpow_le := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show k_split + 7 ≤ Erdos390Stage4Stride.microShell B2 by omega)
      omega
  -- Localize `microShell Y ∈ [65 * T0 / 100 - 1, 65 * T0 / 100]`.
  have hY_log := log_microShell_bounds hY_pos
  have hlogY_lo : -(1 / 500 : ℝ) + (13 / 20 : ℝ) * Real.log (n : ℝ) ≤ Real.log (Y : ℝ) := by
    have h := Real.log_le_log (by positivity) hY_ge999
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos] at h
    linarith only [h, hlog_999]
  have hlogY_hi : Real.log (Y : ℝ) ≤ (13 / 20 : ℝ) * Real.log (n : ℝ) := by
    have h := Real.log_le_log hY_posR hY_le
    rwa [Real.log_rpow hn_pos] at h
  have hYsh_lo : 65 * Erdos390Stage4Stride.T0 n / 100 - 1 ≤ Erdos390Stage4Stride.microShell Y := by
    have h1 : (13 / 20 : ℝ) * ((Erdos390Stage4Stride.T0 n : ℝ) - 1) * Real.log 2 - (1 / 500 : ℝ) * 20 <
        ((Erdos390Stage4Stride.microShell Y : ℝ) + 1) * Real.log 2 := by
      have h2 : -(1 / 500 : ℝ) * 20 + (13 / 20 : ℝ) * (20 * Real.log (n : ℝ)) <
          ((Erdos390Stage4Stride.microShell Y : ℝ) + 1) * Real.log 2 := by
        linarith only [hY_log.2, hlogY_lo]
      nlinarith only [h2, hT0_mul_lo]
    have hR : 65 * (Erdos390Stage4Stride.T0 n : ℝ) / 100 - 2 < (Erdos390Stage4Stride.microShell Y : ℝ) := by
      nlinarith only [h1, hlog2_lo]
    have hdiv_le : ((65 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) ≤
        65 * (Erdos390Stage4Stride.T0 n : ℝ) / 100 := by
      have hnat : 100 * (65 * Erdos390Stage4Stride.T0 n / 100) ≤ 65 * Erdos390Stage4Stride.T0 n :=
        Nat.mul_div_le _ _
      have hR' : (100 : ℝ) * ((65 * Erdos390Stage4Stride.T0 n / 100 : ℕ) : ℝ) ≤
          65 * (Erdos390Stage4Stride.T0 n : ℝ) := by exact_mod_cast hnat
      linarith
    have h1le : 1 ≤ 65 * Erdos390Stage4Stride.T0 n / 100 := by omega
    have h2le : 2 ≤ 65 * Erdos390Stage4Stride.T0 n / 100 := by omega
    have hlt : ((65 * Erdos390Stage4Stride.T0 n / 100 - 2 : ℕ) : ℝ) <
        (Erdos390Stage4Stride.microShell Y : ℝ) := by
      rw [Nat.cast_sub h2le]; push_cast; linarith
    have : 65 * Erdos390Stage4Stride.T0 n / 100 - 2 < Erdos390Stage4Stride.microShell Y := by exact_mod_cast hlt
    omega
  have hYsh_hi : Erdos390Stage4Stride.microShell Y ≤ 65 * Erdos390Stage4Stride.T0 n / 100 := by
    have h1 : (Erdos390Stage4Stride.microShell Y : ℝ) * Real.log 2 <
        (13 / 20 : ℝ) * (Erdos390Stage4Stride.T0 n : ℝ) * Real.log 2 := by
      have hstrict : 20 * Real.log (n : ℝ) < (Erdos390Stage4Stride.T0 n : ℝ) * Real.log 2 := by
        have hlt2 : (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (Erdos390Stage4Stride.T0 n) := by
          change (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (Nat.log 2 (n ^ 20) + 1)
          exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 20)
        have := Real.log_lt_log (by positivity) hlt2
        simpa [Real.log_pow] using this
      have h2 : (Erdos390Stage4Stride.microShell Y : ℝ) * Real.log 2 ≤
          (13 / 20 : ℝ) * (20 * Real.log (n : ℝ)) := by linarith only [hY_log.1, hlogY_hi]
      nlinarith only [h2, hstrict]
    have hR : (Erdos390Stage4Stride.microShell Y : ℝ) < 65 * (Erdos390Stage4Stride.T0 n : ℝ) / 100 := by
      nlinarith only [h1, hlog2_pos]
    have hdiv_gt : 65 * (Erdos390Stage4Stride.T0 n : ℝ) / 100 <
        ((65 * Erdos390Stage4Stride.T0 n / 100 + 1 : ℕ) : ℝ) := by
      have hnat : 65 * Erdos390Stage4Stride.T0 n < 100 * (65 * Erdos390Stage4Stride.T0 n / 100 + 1) := by
        omega
      have hR' : 65 * (Erdos390Stage4Stride.T0 n : ℝ) <
          100 * ((65 * Erdos390Stage4Stride.T0 n / 100 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hlt : Erdos390Stage4Stride.microShell Y < 65 * Erdos390Stage4Stride.T0 n / 100 + 1 := by
      exact_mod_cast lt_trans hR hdiv_gt
    omega
  exact ⟨hT0_big, hY_pos, hdivN_pos, hk_lo, hk_hi, hB2_sh, hYsh_lo, hYsh_hi⟩

private lemma eventually_card_error_tiny :
    ∀ᶠ n : ℕ in Filter.atTop,
      2 * (Erdos390Stage4Stride.T0 n : ℝ) * (2 * (n : ℝ) ^ ((13 : ℝ) / 20)) /
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (1 / 10000 : ℝ) := by
  have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x ^ ((7 : ℝ) / 20)) atTop (𝓝 0) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < (7 : ℝ) / 60 by norm_num)
    have h3 : (fun x : ℝ => (Real.log x) ^ 3) =o[atTop] (fun x : ℝ => x ^ ((7 : ℝ) / 20)) := by
      have hm := (h1.mul h1).mul h1
      refine hm.congr' (Eventually.of_forall fun x => by ring) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1; norm_num
    exact h3.tendsto_div_nhds_zero
  have hlimN : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((7 : ℝ) / 20))
      atTop (𝓝 0) := hlim.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1000,
    hlimN.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (1600000 : ℝ) by positivity))] with n hn hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he := Real.exp_one_lt_d9
    have hnR : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ (n : ℝ))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hT0_le : (Erdos390Stage4Stride.T0 n : ℝ) ≤ 40 * Real.log (n : ℝ) := by
    have h2 := (T0_real_bounds_local (show 2 ≤ n by omega)).2
    have hdiv : 20 * Real.log (n : ℝ) / Real.log 2 ≤ 30 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
      nlinarith only [hlog2_lo, hlogn_pos]
    linarith only [h2, hdiv, hlogn_ge1]
  have hmul_pow : (n : ℝ) ^ ((13 : ℝ) / 20) * (n : ℝ) ^ ((7 : ℝ) / 20) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hrew : 2 * (40 * Real.log (n : ℝ)) * (2 * (n : ℝ) ^ ((13 : ℝ) / 20)) /
      ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
      160 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((7 : ℝ) / 20)) := by
    have h7p : (0 : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 20) := by positivity
    have h13p : (0 : ℝ) < (n : ℝ) ^ ((13 : ℝ) / 20) := by positivity
    calc 2 * (40 * Real.log (n : ℝ)) * (2 * (n : ℝ) ^ ((13 : ℝ) / 20)) /
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)
        = (160 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ ((13 : ℝ) / 20)) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
      _ = (160 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ ((13 : ℝ) / 20)) /
          ((n : ℝ) ^ ((13 : ℝ) / 20) * (n : ℝ) ^ ((7 : ℝ) / 20)) := by
          congr 1; exact hmul_pow.symm
      _ = 160 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((7 : ℝ) / 20)) := by
          field_simp [h7p.ne', h13p.ne']
  have hmono : 2 * (Erdos390Stage4Stride.T0 n : ℝ) * (2 * (n : ℝ) ^ ((13 : ℝ) / 20)) /
      ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤
      2 * (40 * Real.log (n : ℝ)) * (2 * (n : ℝ) ^ ((13 : ℝ) / 20)) /
      ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith only [hmono, hrew, hlt]

private lemma log_ratio_bounds_at {n k_split s p : ℕ} (hn : 1000 ≤ n)
    (hT0_big : 100000 ≤ Erdos390Stage4Stride.T0 n)
    (hk_hi : k_split ≤ 35 * Erdos390Stage4Stride.T0 n / 100 + 2)
    (hs_le : s ≤ k_split + 7) (hp : p ∈ Erdos390Stage4Stride.microPrimes s) :
    let b := (s : ℝ) / (Erdos390Stage4Stride.T0 n : ℝ)
    0 ≤ b ∧ b ≤ 36 / 100 ∧
    b / (1 - b) ≤ Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) ∧
    Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) ≤ b / (1 - b) + (1 / 10000 : ℝ) := by
  intro b
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hT0_pos : (0 : ℝ) < (Erdos390Stage4Stride.T0 n : ℝ) := by
    exact_mod_cast (show 0 < Erdos390Stage4Stride.T0 n by omega)
  have ⟨hT0_lo, hT0_hi⟩ := T0_real_bounds_local (show 2 ≤ n by omega)
  have ⟨hpr, hsh⟩ := Erdos390Stage4Stride.mem_microPrimes_iff.mp hp
  have hb_nn : 0 ≤ b := by positivity
  have hs_le36 : (s : ℝ) ≤ (36 / 100 : ℝ) * (Erdos390Stage4Stride.T0 n : ℝ) := by
    have : 100 * s ≤ 36 * Erdos390Stage4Stride.T0 n := by omega
    have hR : (100 : ℝ) * (s : ℝ) ≤ 36 * (Erdos390Stage4Stride.T0 n : ℝ) := by exact_mod_cast this
    linarith
  have hb_le36 : b ≤ 36 / 100 := (div_le_iff₀ hT0_pos).mpr hs_le36
  have ⟨hlogp_lo, hlogp_hi⟩ := log_microShell_bounds hpr.one_lt.le
  rw [hsh] at hlogp_lo hlogp_hi
  have hlogn_lo : (((Erdos390Stage4Stride.T0 n : ℝ) - 1) / 20) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h2 : (Erdos390Stage4Stride.T0 n : ℝ) - 1 ≤ 20 * Real.log (n : ℝ) / Real.log 2 := by linarith
    have := (le_div_iff₀ hlog2_pos).mp h2
    linarith
  have hlogn_hi : Real.log (n : ℝ) ≤ ((Erdos390Stage4Stride.T0 n : ℝ) / 20) * Real.log 2 := by
    have := (div_le_iff₀ hlog2_pos).mp hT0_lo
    linarith
  set u := Real.log (p : ℝ) / Real.log (n : ℝ)
  have hb_le_u : b ≤ u := by
    dsimp only [b, u]
    calc (s : ℝ) / (Erdos390Stage4Stride.T0 n : ℝ)
        = (((s : ℝ) / 20) * Real.log 2) / (((Erdos390Stage4Stride.T0 n : ℝ) / 20) * Real.log 2) := by
          field_simp [hT0_pos.ne', hlog2_pos.ne']
      _ ≤ (((s : ℝ) / 20) * Real.log 2) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogn_pos hlogn_hi
      _ ≤ Real.log (p : ℝ) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlogp_lo hlogn_pos.le
  have hT0m1_pos : (0 : ℝ) < (Erdos390Stage4Stride.T0 n : ℝ) - 1 := by
    have : (100000 : ℝ) ≤ (Erdos390Stage4Stride.T0 n : ℝ) := by exact_mod_cast hT0_big
    linarith
  have hu_le : u ≤ ((s : ℝ) + 1) / ((Erdos390Stage4Stride.T0 n : ℝ) - 1) := by
    dsimp only [u]
    calc Real.log (p : ℝ) / Real.log (n : ℝ)
        ≤ ((((s : ℝ) + 1) / 20) * Real.log 2) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlogp_hi.le hlogn_pos.le
      _ ≤ ((((s : ℝ) + 1) / 20) * Real.log 2) /
            ((((Erdos390Stage4Stride.T0 n : ℝ) - 1) / 20) * Real.log 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogn_lo
      _ = ((s : ℝ) + 1) / ((Erdos390Stage4Stride.T0 n : ℝ) - 1) := by
          field_simp [hT0m1_pos.ne', hlog2_pos.ne']
  have hu_sub_b : u - b ≤ (2 : ℝ) / ((Erdos390Stage4Stride.T0 n : ℝ) - 1) := by
    have hdiff : ((s : ℝ) + 1) / ((Erdos390Stage4Stride.T0 n : ℝ) - 1) -
        (s : ℝ) / (Erdos390Stage4Stride.T0 n : ℝ) =
        ((Erdos390Stage4Stride.T0 n : ℝ) + (s : ℝ)) /
          ((Erdos390Stage4Stride.T0 n : ℝ) * ((Erdos390Stage4Stride.T0 n : ℝ) - 1)) := by
      field_simp [hT0_pos.ne', hT0m1_pos.ne']; ring
    have hnum_le : (Erdos390Stage4Stride.T0 n : ℝ) + (s : ℝ) ≤ 2 * (Erdos390Stage4Stride.T0 n : ℝ) := by
      linarith
    have hfrac : ((Erdos390Stage4Stride.T0 n : ℝ) + (s : ℝ)) /
        ((Erdos390Stage4Stride.T0 n : ℝ) * ((Erdos390Stage4Stride.T0 n : ℝ) - 1)) ≤
        (2 : ℝ) / ((Erdos390Stage4Stride.T0 n : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by positivity) hT0m1_pos]
      nlinarith only [hnum_le, hT0m1_pos]
    linarith only [hu_le, hdiff, hfrac]
  have hT0m1_big : (99999 : ℝ) ≤ (Erdos390Stage4Stride.T0 n : ℝ) - 1 := by
    have : (100000 : ℝ) ≤ (Erdos390Stage4Stride.T0 n : ℝ) := by exact_mod_cast hT0_big
    linarith
  have hu_sub_tiny : u - b ≤ (3 / 100000 : ℝ) := by
    have h1 : (2 : ℝ) / ((Erdos390Stage4Stride.T0 n : ℝ) - 1) ≤ (2 : ℝ) / 99999 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT0m1_big
    linarith only [hu_sub_b, h1]
  have hu_lt37 : u ≤ 37 / 100 := by linarith only [hb_le36, hu_sub_tiny]
  have hratio_eq : Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) = u / (1 - u) := by
    dsimp only [u]
    have h1u : 1 - Real.log (p : ℝ) / Real.log (n : ℝ) ≠ 0 := by linarith
    have hsub : Real.log (n : ℝ) - Real.log (p : ℝ) ≠ 0 := by
      have : Real.log (p : ℝ) < Real.log (n : ℝ) := by
        have : Real.log (p : ℝ) / Real.log (n : ℝ) < 1 := by linarith
        exact (div_lt_one hlogn_pos).mp this
      linarith
    field_simp [hlogn_pos.ne', h1u, hsub]
  rw [hratio_eq]
  have h1u_pos : 0 < 1 - u := by linarith
  have h1b_pos : 0 < 1 - b := by linarith
  refine ⟨hb_nn, hb_le36, ?_, ?_⟩
  · rw [div_le_div_iff₀ h1b_pos h1u_pos]
    nlinarith only [hb_le_u]
  · have hdiff : u / (1 - u) - b / (1 - b) = (u - b) / ((1 - u) * (1 - b)) := by
      field_simp [h1u_pos.ne', h1b_pos.ne']; ring
    have hden_ge : (36 / 100 : ℝ) ≤ (1 - u) * (1 - b) := by nlinarith only [hu_lt37, hb_le36]
    have hbound : (u - b) / ((1 - u) * (1 - b)) ≤ (3 / 100000 : ℝ) / (36 / 100 : ℝ) := by
      calc (u - b) / ((1 - u) * (1 - b))
          ≤ (3 / 100000 : ℝ) / ((1 - u) * (1 - b)) :=
            div_le_div_of_nonneg_right hu_sub_tiny (by positivity)
        _ ≤ (3 / 100000 : ℝ) / (36 / 100 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
    linarith only [hdiff, hbound]

private lemma shell_agg_bounds_at {n Y t s : ℕ} {e : ℕ → ℕ} {c_lo c_hi : ℝ}
    (hn : 1000 ≤ n) (hT0_big : 100000 ≤ Erdos390Stage4Stride.T0 n)
    (hY_le : (Y : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20))
    (hYsh_hi : Erdos390Stage4Stride.microShell Y ≤ 65 * Erdos390Stage4Stride.T0 n / 100)
    (herr : 2 * (Erdos390Stage4Stride.T0 n : ℝ) * (2 * (n : ℝ) ^ ((13 : ℝ) / 20)) /
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (1 / 10000 : ℝ))
    (hinv : ∀ s' : ℕ, 5 * Erdos390Stage4Stride.T0 n / 100 ≤ s' → s' ≤ 66 * Erdos390Stage4Stride.T0 n / 100 →
      (997 / 1000 : ℝ) / (s' : ℝ) ≤ ∑ p ∈ Erdos390Stage4Stride.microPrimes s', (1 / (p : ℝ)) ∧
      ∑ p ∈ Erdos390Stage4Stride.microPrimes s', (1 / (p : ℝ)) ≤ (1003 / 1000 : ℝ) / (s' : ℝ))
    (ht_lo : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (t : ℝ))
    (hs5 : 5 * Erdos390Stage4Stride.T0 n / 100 ≤ s) (hsY : s < Erdos390Stage4Stride.microShell Y)
    (hclo : 0 ≤ c_lo) (hchi : 0 ≤ c_hi)
    (hpe : ∀ p ∈ Erdos390Stage4Stride.microPrimes s,
      c_lo * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
      (e p : ℝ) ≤ c_hi * ((t : ℝ) / (p : ℝ)) + 2) :
    (997 / 1000 : ℝ) * c_lo - (1 / 10000 : ℝ) ≤
      (s : ℝ) * ((∑ p ∈ Erdos390Stage4Stride.microPrimes s, (e p : ℝ)) / (t : ℝ)) ∧
    (s : ℝ) * ((∑ p ∈ Erdos390Stage4Stride.microPrimes s, (e p : ℝ)) / (t : ℝ)) ≤
      (1003 / 1000 : ℝ) * c_hi + (1 / 10000 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht_lo
  have hT0_pos : (0 : ℝ) < (Erdos390Stage4Stride.T0 n : ℝ) := by
    exact_mod_cast (show 0 < Erdos390Stage4Stride.T0 n by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hinv_s := hinv s hs5 (by omega)
  have hs_inv_lo : (997 / 1000 : ℝ) ≤
      (s : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hinv_s.1 hs_pos.le
    rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
  have hs_inv_hi : (s : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ)) ≤
      (1003 / 1000 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hinv_s.2 hs_pos.le
    rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
  have hce : (s : ℝ) * (2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)) / (t : ℝ) ≤
      (1 / 10000 : ℝ) := by
    have hsub : Erdos390Stage4Stride.microPrimes s ⊆ Finset.Icc 1 Y := by
      intro p hp
      have ⟨hpr, hsh⟩ := Erdos390Stage4Stride.mem_microPrimes_iff.mp hp
      have hp_lt_Y : p < Y := Erdos390Stage4Stride.microShell_lt_imp_lt (hsh.symm ▸ hsY)
      exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hp_lt_Y.le⟩
    have hcard_le_Y : ((Erdos390Stage4Stride.microPrimes s).card : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := by
      have h1 : (Erdos390Stage4Stride.microPrimes s).card ≤ Y := by
        calc (Erdos390Stage4Stride.microPrimes s).card
            ≤ (Finset.Icc 1 Y).card := Finset.card_le_card hsub
          _ = Y := by simp
      exact le_trans (by exact_mod_cast h1) hY_le
    have hs_le_T0 : (s : ℝ) ≤ (Erdos390Stage4Stride.T0 n : ℝ) := by
      exact_mod_cast (show s ≤ Erdos390Stage4Stride.T0 n by omega)
    have h13_nn : (0 : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := by positivity
    have hnum_le : (s : ℝ) * (2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)) ≤
        2 * (Erdos390Stage4Stride.T0 n : ℝ) * (2 * (n : ℝ) ^ ((13 : ℝ) / 20)) := by
      have h1 : (s : ℝ) * (2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)) ≤
          (Erdos390Stage4Stride.T0 n : ℝ) * (2 * (n : ℝ) ^ ((13 : ℝ) / 20)) :=
        mul_le_mul hs_le_T0 (by linarith) (by positivity) hT0_pos.le
      nlinarith only [h1, hT0_pos, h13_nn]
    calc (s : ℝ) * (2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)) / (t : ℝ)
        ≤ (2 * (Erdos390Stage4Stride.T0 n : ℝ) * (2 * (n : ℝ) ^ ((13 : ℝ) / 20))) / (t : ℝ) :=
          div_le_div_of_nonneg_right hnum_le ht_pos.le
      _ ≤ (2 * (Erdos390Stage4Stride.T0 n : ℝ) * (2 * (n : ℝ) ^ ((13 : ℝ) / 20))) /
            ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) ht_lo
      _ ≤ (1 / 10000 : ℝ) := herr
  have hsum_inv_eq : ∑ p ∈ Erdos390Stage4Stride.microPrimes s, ((t : ℝ) / (p : ℝ)) =
      (t : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  constructor
  · have hsum_lo : c_lo * ((t : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ))) -
        2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ) ≤
        ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (e p : ℝ) := by
      calc c_lo * ((t : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ))) -
            2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)
          = ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (c_lo * ((t : ℝ) / (p : ℝ)) - 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_inv_eq, Finset.sum_const,
              nsmul_eq_mul, mul_comm _ (2 : ℝ)]
        _ ≤ ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (e p : ℝ) :=
            Finset.sum_le_sum fun p hp => (hpe p hp).1
    have hdiv : c_lo * ((s : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ))) -
        (s : ℝ) * (2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)) / (t : ℝ) ≤
        (s : ℝ) * ((∑ p ∈ Erdos390Stage4Stride.microPrimes s, (e p : ℝ)) / (t : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_lo ht_pos.le) hs_pos.le
      have hrew : (s : ℝ) * ((c_lo * ((t : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ))) -
          2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)) / (t : ℝ)) =
          c_lo * ((s : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ))) -
          (s : ℝ) * (2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)) / (t : ℝ) := by
        field_simp [ht_pos.ne']
      linarith only [h1, hrew]
    nlinarith only [hdiv, hs_inv_lo, hclo, hce]
  · have hsum_hi : ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (e p : ℝ) ≤
        c_hi * ((t : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ))) +
        2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ) := by
      calc ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (e p : ℝ)
          ≤ ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (c_hi * ((t : ℝ) / (p : ℝ)) + 2) :=
            Finset.sum_le_sum fun p hp => (hpe p hp).2
        _ = c_hi * ((t : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ))) +
            2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inv_eq, Finset.sum_const,
              nsmul_eq_mul, mul_comm _ (2 : ℝ)]
    have hdiv : (s : ℝ) * ((∑ p ∈ Erdos390Stage4Stride.microPrimes s, (e p : ℝ)) / (t : ℝ)) ≤
        c_hi * ((s : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ))) +
        (s : ℝ) * (2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)) / (t : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_hi ht_pos.le) hs_pos.le
      have hrew : (s : ℝ) * ((c_hi * ((t : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ))) +
          2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)) / (t : ℝ)) =
          c_hi * ((s : ℝ) * ∑ p ∈ Erdos390Stage4Stride.microPrimes s, (1 / (p : ℝ))) +
          (s : ℝ) * (2 * ((Erdos390Stage4Stride.microPrimes s).card : ℝ)) / (t : ℝ) := by
        field_simp [ht_pos.ne']
      linarith only [h1, hrew]
    nlinarith only [hdiv, hs_inv_hi, hchi, hce]

/-- Aggregates per-prime 3-band multiplicity bounds into sharp micro-shell profile bounds on
`R s = (∑ p ∈ microPrimes s, (e p : ℝ)) / (t : ℝ)`, together with exact localization of
`k_split = microShell (n / Y)`, `microShell ⌊(121/100) * (n / Y)⌋₊`, and `microShell Y`.
Note that `s < microShell Y` strictly guarantees `∀ p ∈ microPrimes s, p < Y` (and automatically
includes every `s ≤ 65 * T0 n / 100 - 2` via `65 * T0 n / 100 - 1 ≤ microShell Y`). -/
theorem eventually_microShell_profile_from_prime_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
      let k_split := Erdos390Stage4Stride.microShell (n / Y)
      35 * Erdos390Stage4Stride.T0 n / 100 - 2 ≤ k_split ∧
      k_split ≤ 35 * Erdos390Stage4Stride.T0 n / 100 + 2 ∧
      Erdos390Stage4Stride.microShell ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ ≤ k_split + 7 ∧
      65 * Erdos390Stage4Stride.T0 n / 100 - 1 ≤ Erdos390Stage4Stride.microShell Y ∧
      Erdos390Stage4Stride.microShell Y ≤ 65 * Erdos390Stage4Stride.T0 n / 100 ∧
      ∀ (t : ℕ), (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (t : ℝ) →
        ∀ (e : ℕ → ℕ),
          (∀ p, p.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ p → p ≤ n / Y →
            (1 - (1053 / 1000 : ℝ) *
                (Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)))) *
                ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
            (e p : ℝ) ≤ (1001 / 1000 - (949 / 1000 : ℝ) *
                (Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)))) *
                ((t : ℝ) / (p : ℝ)) + 2) →
          (∀ p, p.Prime → n / Y < p → p ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ →
            (37 / 100 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
            (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2) →
          (∀ p, p.Prime → ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ < p → p ≤ Y →
            (974 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
            (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2) →
          let R : ℕ → ℝ := fun s =>
            (∑ p ∈ Erdos390Stage4Stride.microPrimes s, (e p : ℝ)) / (t : ℝ)
          (∀ s, 6 * Erdos390Stage4Stride.T0 n / 100 < s → s < k_split →
            let b := (s : ℝ) / (Erdos390Stage4Stride.T0 n : ℝ)
            |(s : ℝ) * R s - (1 - b / (1 - b))| ≤
              (55 / 1000 : ℝ) * (b / (1 - b)) + (6 / 1000 : ℝ)) ∧
          (∀ s, k_split ≤ s → s ≤ k_split + 7 →
            (35 / 100 : ℝ) ≤ (s : ℝ) * R s ∧ (s : ℝ) * R s ≤ (101 / 100 : ℝ)) ∧
          (∀ s, k_split + 7 < s → s < Erdos390Stage4Stride.microShell Y →
            |(s : ℝ) * R s - (9875 / 10000 : ℝ)| ≤ (18 / 1000 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 1000, eventually_microPrimes_inv_sum_bounds,
    Erdos390Stage4Stride.eventually_microShell_Y_cutoffs, eventually_shell_cutoffs_localized,
    eventually_card_error_tiny] with n hn hinv hYcut hloc herr
  dsimp only
  rcases hloc with ⟨hT0_big, _, _, hk_lo, hk_hi, hB2_sh, hYsh_lo, hYsh_hi⟩
  rcases hYcut with ⟨_, _, _, _, hZ_rough⟩
  refine ⟨hk_lo, hk_hi, hB2_sh, hYsh_lo, hYsh_hi, ?_⟩
  intro t ht_lo e he1 he2 he3
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht_lo
  have hT0_pos : (0 : ℝ) < (Erdos390Stage4Stride.T0 n : ℝ) := by
    exact_mod_cast (show 0 < Erdos390Stage4Stride.T0 n by omega)
  have hY_le : ((⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) :=
    Nat.floor_le (by positivity)
  have hZ_ge_4 : ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ ⌊(n : ℝ) ^ ((6 : ℝ) / 100)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
      (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · -- Band 1: `6 * T0 / 100 < s < k_split`
    intro s hs_lo hs_hi
    have hs5 : 5 * Erdos390Stage4Stride.T0 n / 100 ≤ s := by omega
    have hsY : s < Erdos390Stage4Stride.microShell ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊ := by omega
    set b : ℝ := (s : ℝ) / (Erdos390Stage4Stride.T0 n : ℝ)
    have hb_nn : 0 ≤ b := by positivity
    have hs_le36 : (s : ℝ) ≤ (36 / 100 : ℝ) * (Erdos390Stage4Stride.T0 n : ℝ) := by
      have : 100 * s ≤ 36 * Erdos390Stage4Stride.T0 n := by omega
      have hR : (100 : ℝ) * (s : ℝ) ≤ 36 * (Erdos390Stage4Stride.T0 n : ℝ) := by exact_mod_cast this
      linarith
    have hb_le36 : b ≤ 36 / 100 := (div_le_iff₀ hT0_pos).mpr hs_le36
    set x : ℝ := b / (1 - b)
    have hx_nn : 0 ≤ x := div_nonneg hb_nn (by linarith)
    have hx_le : x ≤ 6 / 10 := by
      dsimp only [x]
      rw [div_le_iff₀ (by linarith : 0 < 1 - b)]
      linarith
    have hclo_nn : 0 ≤ 1 - (1053 / 1000 : ℝ) * (x + 1 / 10000) := by linarith
    have hchi_nn : 0 ≤ 1001 / 1000 - (949 / 1000 : ℝ) * x := by linarith
    have hpe : ∀ p ∈ Erdos390Stage4Stride.microPrimes s,
        (1 - (1053 / 1000 : ℝ) * (x + 1 / 10000)) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
        (e p : ℝ) ≤ (1001 / 1000 - (949 / 1000 : ℝ) * x) * ((t : ℝ) / (p : ℝ)) + 2 := by
      intro p hp
      have ⟨hpr, hsh⟩ := Erdos390Stage4Stride.mem_microPrimes_iff.mp hp
      have hp_lo : ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ p :=
        le_trans hZ_ge_4 (le_of_lt (hZ_rough p (hsh.symm ▸ hs_lo)))
      have hp_hi : p ≤ n / ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊ :=
        le_of_lt (Erdos390Stage4Stride.microShell_lt_imp_lt (hsh.symm ▸ hs_hi))
      have ⟨h1, h2⟩ := he1 p hpr hp_lo hp_hi
      have ⟨_, _, hrat_lo, hrat_hi⟩ := log_ratio_bounds_at hn hT0_big hk_hi (by omega) hp
      have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := div_nonneg ht_pos.le (Nat.cast_nonneg p)
      constructor
      · nlinarith only [h1, hrat_hi, htp_nn]
      · nlinarith only [h2, hrat_lo, htp_nn]
    have ⟨hR_lo, hR_hi⟩ :=
      shell_agg_bounds_at hn hT0_big hY_le hYsh_hi herr hinv ht_lo hs5 hsY hclo_nn hchi_nn hpe
    rw [abs_le]
    constructor <;> linarith only [hR_lo, hR_hi, hx_nn]
  · -- Band 2: `k_split ≤ s ≤ k_split + 7`
    intro s hs_lo hs_hi
    have hs5 : 5 * Erdos390Stage4Stride.T0 n / 100 ≤ s := by omega
    have hsY : s < Erdos390Stage4Stride.microShell ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊ := by omega
    have hpe : ∀ p ∈ Erdos390Stage4Stride.microPrimes s,
        (37 / 100 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
        (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2 := by
      intro p hp
      have ⟨hpr, hsh⟩ := Erdos390Stage4Stride.mem_microPrimes_iff.mp hp
      have hp_lo : ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ p :=
        le_trans hZ_ge_4 (le_of_lt (hZ_rough p (by omega)))
      have hp_Y : p ≤ ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊ :=
        le_of_lt (Erdos390Stage4Stride.microShell_lt_imp_lt (hsh.symm ▸ hsY))
      have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := div_nonneg ht_pos.le (Nat.cast_nonneg p)
      by_cases h1 : p ≤ n / ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
      · have ⟨hl, hu⟩ := he1 p hpr hp_lo h1
        have ⟨hb_nn, hb_le36, hrat_lo, hrat_hi⟩ := log_ratio_bounds_at hn hT0_big hk_hi hs_hi hp
        set b := (s : ℝ) / (Erdos390Stage4Stride.T0 n : ℝ)
        have hxb_nn : 0 ≤ b / (1 - b) := div_nonneg hb_nn (by linarith)
        have hxb_le : b / (1 - b) ≤ 57 / 100 := by
          rw [div_le_iff₀ (by linarith : 0 < 1 - b)]; linarith
        have hrat_nn : 0 ≤ Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) :=
          le_trans hxb_nn hrat_lo
        have hrat_le58 : Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) ≤ 58 / 100 := by
          linarith only [hrat_hi, hxb_le]
        constructor
        · nlinarith only [hl, hrat_le58, htp_nn]
        · nlinarith only [hu, hrat_nn, htp_nn]
      · by_cases h2 : p ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊ : ℝ))⌋₊
        · exact he2 p hpr (by omega) h2
        · have ⟨hl, hu⟩ := he3 p hpr (by omega) hp_Y
          constructor
          · nlinarith only [hl, htp_nn]
          · exact hu
    have ⟨hR_lo, hR_hi⟩ := shell_agg_bounds_at hn hT0_big hY_le hYsh_hi herr hinv ht_lo hs5 hsY
      (by norm_num) (by norm_num) hpe
    constructor <;> linarith only [hR_lo, hR_hi]
  · -- Band 3: `k_split + 7 < s < microShell Y`
    intro s hs_lo hs_hi
    have hs5 : 5 * Erdos390Stage4Stride.T0 n / 100 ≤ s := by omega
    have hpe : ∀ p ∈ Erdos390Stage4Stride.microPrimes s,
        (974 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
        (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2 := by
      intro p hp
      have ⟨hpr, hsh⟩ := Erdos390Stage4Stride.mem_microPrimes_iff.mp hp
      have hp_lo : ⌊(121 / 100 : ℝ) * ((n : ℝ) / (⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊ : ℝ))⌋₊ < p :=
        Erdos390Stage4Stride.microShell_lt_imp_lt (by omega)
      have hp_hi : p ≤ ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊ :=
        le_of_lt (Erdos390Stage4Stride.microShell_lt_imp_lt (hsh.symm ▸ hs_hi))
      exact he3 p hpr hp_lo hp_hi
    have ⟨hR_lo, hR_hi⟩ := shell_agg_bounds_at hn hT0_big hY_le hYsh_hi herr hinv ht_lo hs5 hs_hi
      (by norm_num) (by norm_num) hpe
    rw [abs_le]
    constructor <;> linarith only [hR_lo, hR_hi]

end Erdos390Stage4Prep
