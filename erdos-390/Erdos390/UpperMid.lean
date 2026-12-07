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

/-!
# Stage 3 Middle-Prime Matching for Erdős Problem 390

This file constructs the middle-prime semiprime set `T_mid ⊆ Finset.Ioc n (2 * n)`
canceling every prime `p ∈ (Y n, n / 14]` (where `Y n = ⌊(n : ℝ) ^ (13 / 20)⌋₊`)
in `Nat.choose (2 * n) n * ∏ u ∈ U n, u` while leaving at least
`⌊(1 / 5 : ℝ) * (t n : ℝ) / (q : ℝ)⌋₊` spare valuation on every prime `q ∈ [29, Y n]`
and zero valuation on all primes `≤ 23`, `> n / 14`, and in `(2 * (n / Y n), Y n]`.
-/

@[expose] public section

open scoped Nat
open Filter Asymptotics Topology

namespace Erdos390UpperMid

/-! ### Section 1: Constants and PNT Interval Bounds -/

/-- The exact asymptotic constant `C0 = 4029639598 / 25970038185` for Erdős Problem 390. -/
noncomputable def C0 : ℝ := (4029639598 : ℝ) / 25970038185

/-- Smoothness cutoff `Y n = ⌊n^(13/20)⌋₊`. -/
noncomputable def Y (n : ℕ) : ℕ := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊

private lemma C0_pos : 0 < C0 := by
  unfold C0
  norm_num

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]
    norm_num
  linarith

private lemma primeCounting_eq_card_Icc (m : ℕ) :
    Nat.primeCounting m = ((Finset.Icc 0 m).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext x
  simp [Finset.mem_range, Finset.mem_Icc]

private lemma card_primes_Ioc_eq_sub {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  rw [primeCounting_eq_card_Icc, primeCounting_eq_card_Icc]
  have hunion : (Finset.Icc 0 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime =
      (Finset.Icc 0 b).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨_, hx⟩, hp⟩ | ⟨⟨_, hx⟩, hp⟩) <;> exact ⟨⟨Nat.zero_le _, by omega⟩, hp⟩
    · rintro ⟨⟨_, hx⟩, hp⟩
      by_cases hxa : x ≤ a
      · exact Or.inl ⟨⟨Nat.zero_le _, hxa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hx⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 0 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  omega

lemma exists_M0 :
    ∃ M : ℕ, 4 * 10 ^ 8 ≤ M ∧ Real.exp 20 ≤ (M : ℝ) ∧
      ∀ x : ℝ, (M : ℝ) ≤ x →
        (999 / 1000 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
        (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1001 / 1000 : ℝ) * (x / Real.log x) := by
  have hpnt : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact (div_pos (by linarith) (Real.log_pos hx)).ne')).mp
      Erdos390PNT.primeCounting_real_isEquivalent
  have h1 : ∀ᶠ x : ℝ in atTop,
      (999 / 1000 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < (1001 / 1000 : ℝ) :=
    (hpnt.eventually (lt_mem_nhds (by norm_num : (999 / 1000 : ℝ) < 1))).and
      (hpnt.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 1001 / 1000)))
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp h1
  obtain ⟨M, hM⟩ := exists_nat_ge (max (max X0 (4 * 10 ^ 8 : ℝ)) (Real.exp 20))
  refine ⟨M, ?_, ?_, ?_⟩
  · have h : (4 * 10 ^ 8 : ℝ) ≤ (M : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    exact_mod_cast h
  · exact le_trans (le_max_right _ _) hM
  · intro x hx
    have hX : X0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hM.trans hx)
    have hx4 : (4 * 10 ^ 8 : ℝ) ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hM.trans hx)
    have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos (by linarith))
    have ⟨hlo, hhi⟩ := hX0 x hX
    rw [lt_div_iff₀ hpos] at hlo
    rw [div_lt_iff₀ hpos] at hhi
    exact ⟨hlo.le, hhi.le⟩

/-- PNT threshold `M0` where `π(⌊x⌋₊) ∈ [0.999, 1.001] * x / log x` for all `x ≥ M0`. -/
noncomputable def M0 : ℕ := Classical.choose exists_M0

private lemma M0_spec :
    4 * 10 ^ 8 ≤ M0 ∧ Real.exp 20 ≤ (M0 : ℝ) ∧
      ∀ x : ℝ, (M0 : ℝ) ≤ x →
        (999 / 1000 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
        (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1001 / 1000 : ℝ) * (x / Real.log x) :=
  Classical.choose_spec exists_M0

/-- Fixed cutoff separating Stage 3a (`p > n / M_cut`) from Stage 3b (`p ≤ n / M_cut`). -/
noncomputable def M_cut : ℕ := 2 * M0

theorem M_cut_ge : 1000 ≤ M_cut := by
  have h := M0_spec.1
  unfold M_cut
  omega

private lemma log_ge_twenty_of_ge_M0 {x : ℝ} (hx : (M0 : ℝ) ≤ x) : 20 ≤ Real.log x := by
  have hexp : Real.exp 20 ≤ x := M0_spec.2.1.trans hx
  calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 20) hexp

private lemma sqrt_ge_20000_of_ge_M0 {x : ℝ} (hx : (M0 : ℝ) ≤ x) : 20000 ≤ Real.sqrt x := by
  have h4 : (4 * 10 ^ 8 : ℝ) ≤ x := le_trans (by exact_mod_cast M0_spec.1) hx
  rw [Real.le_sqrt (by norm_num) (by linarith)]
  nlinarith

private lemma log_div_self_le_of_ge_M0 {x : ℝ} (hx : (M0 : ℝ) ≤ x) :
    Real.log x / x ≤ 1 / 10000 := by
  have h4 : (4 * 10 ^ 8 : ℝ) ≤ x := le_trans (by exact_mod_cast M0_spec.1) hx
  have hxpos : 0 < x := by linarith
  have hsq : 20000 ≤ Real.sqrt x := sqrt_ge_20000_of_ge_M0 hx
  have hlog : Real.log x ≤ 2 * Real.sqrt x := log_le_two_mul_sqrt hxpos
  have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
  rw [div_le_div_iff₀ hxpos (by norm_num)]
  nlinarith

private lemma card_primes_Ioc_ratio_bounds {x : ℝ} (hx : (M0 : ℝ) ≤ x) :
    (92 / 1000 : ℝ) * (x / Real.log x) ≤
      (((Finset.Ioc ⌊x⌋₊ ⌊(11 / 10 : ℝ) * x⌋₊).filter Nat.Prime).card : ℝ) ∧
    (((Finset.Ioc ⌊x⌋₊ ⌊(11 / 10 : ℝ) * x⌋₊).filter Nat.Prime).card : ℝ) ≤
      (103 / 1000 : ℝ) * (x / Real.log x) := by
  have hx4 : (4 * 10 ^ 8 : ℝ) ≤ x := le_trans (by exact_mod_cast M0_spec.1) hx
  have hxpos : 0 < x := by linarith
  have hrx : (M0 : ℝ) ≤ (11 / 10 : ℝ) * x := by linarith
  have hfl : ⌊x⌋₊ ≤ ⌊(11 / 10 : ℝ) * x⌋₊ := Nat.floor_mono (by linarith)
  have hpc_mono : Nat.primeCounting ⌊x⌋₊ ≤ Nat.primeCounting ⌊(11 / 10 : ℝ) * x⌋₊ :=
    Nat.monotone_primeCounting hfl
  rw [card_primes_Ioc_eq_sub hfl, Nat.cast_sub hpc_mono]
  have ⟨hlo1, hhi1⟩ := M0_spec.2.2 x hx
  have ⟨hlo2, hhi2⟩ := M0_spec.2.2 ((11 / 10 : ℝ) * x) hrx
  have hlog20 : 20 ≤ Real.log x := log_ge_twenty_of_ge_M0 hx
  have hlogpos : 0 < Real.log x := by linarith
  have hlogr : Real.log ((11 / 10 : ℝ) * x) ≤ (201 / 200 : ℝ) * Real.log x := by
    rw [Real.log_mul (by norm_num) hxpos.ne']
    have h11 : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
      linarith
    linarith
  have hlog_ge : Real.log x ≤ Real.log ((11 / 10 : ℝ) * x) :=
    Real.log_le_log hxpos (by linarith)
  have hlogr_pos : 0 < Real.log ((11 / 10 : ℝ) * x) := lt_of_lt_of_le hlogpos hlog_ge
  have hdiv_ge : (11 / 10 : ℝ) * x / ((201 / 200 : ℝ) * Real.log x) ≤
      (11 / 10 : ℝ) * x / Real.log ((11 / 10 : ℝ) * x) :=
    div_le_div_of_nonneg_left (by linarith) hlogr_pos hlogr
  have hdiv_le : (11 / 10 : ℝ) * x / Real.log ((11 / 10 : ℝ) * x) ≤
      (11 / 10 : ℝ) * x / Real.log x :=
    div_le_div_of_nonneg_left (by linarith) hlogpos hlog_ge
  have hqpos : 0 < x / Real.log x := div_pos hxpos hlogpos
  have hrew : (11 / 10 : ℝ) * x / ((201 / 200 : ℝ) * Real.log x) =
      (220 / 201 : ℝ) * (x / Real.log x) := by ring
  have hrew2 : (11 / 10 : ℝ) * x / Real.log x = (11 / 10 : ℝ) * (x / Real.log x) := by ring
  rw [hrew] at hdiv_ge
  rw [hrew2] at hdiv_le
  constructor <;> nlinarith

private lemma card_primes_Ioc_ratio_ge_100 {x : ℝ} (hx : (M0 : ℝ) ≤ x) :
    100 ≤ ((Finset.Ioc ⌊x⌋₊ ⌊(11 / 10 : ℝ) * x⌋₊).filter Nat.Prime).card := by
  have hlo := (card_primes_Ioc_ratio_bounds hx).1
  have hrat := log_div_self_le_of_ge_M0 hx
  have h4 : (4 * 10 ^ 8 : ℝ) ≤ x := le_trans (by exact_mod_cast M0_spec.1) hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le (by norm_num) (log_ge_twenty_of_ge_M0 hx)
  have hge : 10000 ≤ x / Real.log x := by
    rw [le_div_iff₀ hlogpos]
    rw [div_le_div_iff₀ hxpos (by norm_num)] at hrat
    linarith
  have h100 : (100 : ℝ) ≤
      (((Finset.Ioc ⌊x⌋₊ ⌊(11 / 10 : ℝ) * x⌋₊).filter Nat.Prime).card : ℝ) := by linarith
  exact_mod_cast h100

private lemma card_primes_Icc_ge_100_of_ge_M0 {k : ℕ} (hk : M0 ≤ k) :
    100 ≤ ((Finset.Icc (k + 1) (2 * k + 1)).filter Nat.Prime).card := by
  have hsub : (Finset.Ioc k (2 * k)).filter Nat.Prime ⊆
      (Finset.Icc (k + 1) (2 * k + 1)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  refine le_trans ?_ (Finset.card_le_card hsub)
  have hsub2 : (Finset.Ioc ⌊(k : ℝ)⌋₊ ⌊(11 / 10 : ℝ) * (k : ℝ)⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc k (2 * k)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    have hfl : ⌊(11 / 10 : ℝ) * (k : ℝ)⌋₊ ≤ 2 * k :=
      Nat.floor_le_of_le (by push_cast; linarith)
    omega
  exact le_trans (card_primes_Ioc_ratio_ge_100 (by exact_mod_cast hk))
    (Finset.card_le_card hsub2)

/-! ### Section 2: Effective 8-Prime Lower Bound for `k ≥ 51` -/

private lemma centralBinom_le_mul_primes_Ioc (k : ℕ) (hk : 2 < k) :
    Nat.centralBinom k ≤
      (2 * k) ^ (Nat.sqrt (2 * k) + ((Finset.Ioc k (2 * k)).filter Nat.Prime).card) *
        4 ^ (2 * k / 3) := by
  have hk_pos : 0 < k := by omega
  have h2k_pos : 1 ≤ 2 * k := by omega
  let f : ℕ → ℕ := fun x => x ^ (Nat.centralBinom k).factorization x
  have hprod_all := k.prod_pow_factorization_centralBinom.symm
  have hfilter :
      ∏ x ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, f x =
        ∏ x ∈ Finset.range (2 * k + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime (Nat.centralBinom k) h, pow_zero]
  rw [hprod_all, ← hfilter]
  let S := (Finset.range (2 * k + 1)).filter Nat.Prime
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ 2 * k / 3)]
  have hpart1 : ∏ x ∈ S.filter (· ≤ 2 * k / 3), f x ≤
      (2 * k) ^ Nat.sqrt (2 * k) * 4 ^ (2 * k / 3) := by
    let S1 := S.filter (· ≤ 2 * k / 3)
    rw [← Finset.prod_filter_mul_prod_filter_not S1 (· ≤ Nat.sqrt (2 * k))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * k)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      rw [Finset.prod_const]
      have hcard_Icc : (Finset.Icc 1 (Nat.sqrt (2 * k))).card = Nat.sqrt (2 * k) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine pow_right_mono₀ h2k_pos ((Finset.card_le_card fun x hx => ?_).trans hcard_Icc.le)
      simp only [S1, S, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1.1.2.one_lt.le, hx.2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * k / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · simp only [S1, S, Finset.mem_filter] at hp
        refine (pow_right_mono₀ hp.1.1.2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp.2))
      have hsub : S1.filter (fun x => ¬ x ≤ Nat.sqrt (2 * k)) ⊆
          (Finset.range (2 * k / 3 + 1)).filter Nat.Prime := by
        intro x hx
        simp only [S1, S, Finset.mem_filter, Finset.mem_range] at hx ⊢
        exact ⟨by omega, hx.1.1.2⟩
      exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
        (Finset.mem_filter.mp hp).2.one_lt.le
  have hpart2 : ∏ x ∈ S.filter (fun x => ¬ x ≤ 2 * k / 3), f x ≤
      (2 * k) ^ ((Finset.Ioc k (2 * k)).filter Nat.Prime).card := by
    have hsplit : ∏ x ∈ S.filter (fun x => ¬ x ≤ 2 * k / 3), f x =
        ∏ x ∈ (Finset.Ioc k (2 * k)).filter Nat.Prime, f x := by
      refine (Finset.prod_subset ?_ ?_).symm
      · intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hx ⊢
        exact ⟨⟨by omega, hx.2⟩, by omega⟩
      · intro x hx hnot
        simp only [S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hx hnot
        have hxk : x ≤ k := by
          by_contra h
          exact hnot ⟨⟨by omega, by omega⟩, hx.1.2⟩
        have h3 : 2 * k < 3 * x := by
          have := Nat.div_add_mod (2 * k) 3
          have := Nat.mod_lt (2 * k) (by omega : 0 < 3)
          omega
        dsimp only [f]
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hk hxk h3, pow_zero]
    rw [hsplit]
    refine (Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le (by omega)).trans ?_
    rw [Finset.prod_const]
  calc (∏ x ∈ S.filter (· ≤ 2 * k / 3), f x) *
          (∏ x ∈ S.filter (fun x => ¬ x ≤ 2 * k / 3), f x)
    _ ≤ ((2 * k) ^ Nat.sqrt (2 * k) * 4 ^ (2 * k / 3)) *
          (2 * k) ^ ((Finset.Ioc k (2 * k)).filter Nat.Prime).card :=
        mul_le_mul' hpart1 hpart2
    _ = (2 * k) ^ (Nat.sqrt (2 * k) + ((Finset.Ioc k (2 * k)).filter Nat.Prime).card) *
          4 ^ (2 * k / 3) := by rw [pow_add]; ring

private lemma card_primes_Ioc_ge_eight_large {k : ℕ} (hk : 28663 ≤ k) :
    8 ≤ ((Finset.Ioc k (2 * k)).filter Nat.Prime).card := by
  by_contra hlt
  have hle7 : ((Finset.Ioc k (2 * k)).filter Nat.Prime).card ≤ 7 := by omega
  have hlow : 4 ^ k < k * Nat.centralBinom k :=
    Nat.four_pow_lt_mul_centralBinom k (by omega)
  have hcb : Nat.centralBinom k ≤ (2 * k) ^ (Nat.sqrt (2 * k) + 7) * 4 ^ (2 * k / 3) := by
    refine (centralBinom_le_mul_primes_Ioc k (by omega)).trans ?_
    gcongr
  have hbad : 4 ^ k < k * ((2 * k) ^ (Nat.sqrt (2 * k) + 7) * 4 ^ (2 * k / 3)) :=
    lt_of_lt_of_le hlow (Nat.mul_le_mul_left k hcb)
  have hbadR : (4 : ℝ) ^ k < (k : ℝ) * ((2 * (k : ℝ)) ^ (Nat.sqrt (2 * k) + 7) *
      (4 : ℝ) ^ (2 * k / 3)) := by exact_mod_cast hbad
  have hx : (28663 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hxpos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2xpos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  let u : ℝ := (2 * (k : ℝ)) ^ ((1 : ℝ) / 6)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos h2xpos _
  have hu6 : u ^ 6 = 2 * (k : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2xpos.le]
    norm_num
  have hu_ge6 : 6 ≤ u := by
    by_contra hlt6
    have h1 : u < 6 := not_le.mp hlt6
    have h2 : u ^ 6 < 6 ^ 6 := pow_lt_pow_left₀ h1 hu_pos.le (by norm_num)
    linarith
  have hu3 : Real.sqrt (2 * (k : ℝ)) = u ^ 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq h2xpos.le (by positivity)]
    linarith [show u ^ 3 * u ^ 3 = u ^ 6 by ring]
  have hlog2k : Real.log (2 * (k : ℝ)) ≤ 6 * u := by
    have h1 : Real.log (u ^ 6) = 6 * Real.log u := by rw [Real.log_pow]; ring
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    rw [← hu6, h1]
    linarith
  have hlogk : Real.log (k : ℝ) ≤ 6 * u :=
    (Real.log_le_log hxpos (by linarith)).trans hlog2k
  have hlog2k_nonneg : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith)
  have hsqrt_le : (Nat.sqrt (2 * k) : ℝ) ≤ u ^ 3 := by
    rw [← hu3]
    exact_mod_cast Real.nat_sqrt_le_real_sqrt
  have hlog4 : (138 / 100 : ℝ) ≤ Real.log 4 := by
    have h2 := Real.log_two_gt_d9
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; ring
    linarith
  have hLHS : Real.log (k : ℝ) + ((Nat.sqrt (2 * k) : ℝ) + 7) * Real.log (2 * (k : ℝ)) ≤
      (Real.log 4 / 3) * (k : ℝ) := by
    have hstep1 : ((Nat.sqrt (2 * k) : ℝ) + 7) * Real.log (2 * (k : ℝ)) ≤
        (u ^ 3 + 7) * (6 * u) := by
      nlinarith
    have hstep2 : 6 * u + (u ^ 3 + 7) * (6 * u) = 6 * u ^ 4 + 48 * u := by ring
    have hu2 : 36 ≤ u ^ 2 := by nlinarith
    have hu4_bound : 36 * u ^ 4 ≤ u ^ 6 := by nlinarith [pow_nonneg hu_pos.le 4]
    have hu5 : 7776 ≤ u ^ 5 := by
      calc (7776 : ℝ) = 6 ^ 5 := by norm_num
        _ ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) hu_ge6 5
    have hu1_bound : 7776 * u ≤ u ^ 6 := by nlinarith
    have hpoly : 6 * u ^ 4 + 48 * u ≤ (23 / 100 : ℝ) * u ^ 6 := by linarith
    have hrhs : (23 / 100 : ℝ) * u ^ 6 ≤ (Real.log 4 / 3) * (k : ℝ) := by
      have : (Real.log 4 / 3) * (k : ℝ) = (Real.log 4 / 6) * u ^ 6 := by rw [hu6]; ring
      rw [this]
      nlinarith [pow_nonneg hu_pos.le 6]
    linarith
  have hdiv3 : ((2 * k / 3 : ℕ) : ℝ) ≤ 2 * (k : ℝ) / 3 := by
    have h := Nat.mul_div_le (2 * k) 3
    have hR : (3 : ℝ) * ((2 * k / 3 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h
    linarith
  have hlog_bad : Real.log ((4 : ℝ) ^ k) <
      Real.log ((k : ℝ) * ((2 * (k : ℝ)) ^ (Nat.sqrt (2 * k) + 7) * (4 : ℝ) ^ (2 * k / 3))) :=
    Real.log_lt_log (by positivity) hbadR
  rw [Real.log_pow, Real.log_mul hxpos.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_bad
  push_cast at hlog_bad
  have hlog4_pos : 0 < Real.log (4 : ℝ) := by linarith
  nlinarith

private lemma card_primes_Icc_of_block {k : ℕ} (a b : ℕ) (ps : Finset ℕ)
    (hka : a ≤ k) (hkb : k ≤ b) (hcard : ps.card = 8)
    (hmem : ∀ p ∈ ps, p.Prime ∧ b + 1 ≤ p ∧ p ≤ 2 * a + 1) :
    8 ≤ ((Finset.Icc (k + 1) (2 * k + 1)).filter Nat.Prime).card := by
  rw [← hcard]
  refine Finset.card_le_card fun p hp => ?_
  have ⟨hpr, hlo, hhi⟩ := hmem p hp
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, hpr⟩

private lemma card_primes_Icc_ge_eight {k : ℕ} (hk : 51 ≤ k) :
    8 ≤ ((Finset.Icc (k + 1) (2 * k + 1)).filter Nat.Prime).card := by
  by_cases h1 : k ≤ 70
  · exact card_primes_Icc_of_block 51 70 {71, 73, 79, 83, 89, 97, 101, 103}
      hk h1 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  by_cases h2 : k ≤ 102
  · exact card_primes_Icc_of_block 71 102 {103, 107, 109, 113, 127, 131, 137, 139}
      (by omega) h2 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  by_cases h3 : k ≤ 166
  · exact card_primes_Icc_of_block 103 166 {167, 173, 179, 181, 191, 193, 197, 199}
      (by omega) h3 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  by_cases h4 : k ≤ 280
  · exact card_primes_Icc_of_block 167 280 {281, 283, 293, 307, 311, 313, 317, 331}
      (by omega) h4 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  by_cases h5 : k ≤ 502
  · exact card_primes_Icc_of_block 281 502 {503, 509, 521, 523, 541, 547, 557, 563}
      (by omega) h5 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  by_cases h6 : k ≤ 946
  · exact card_primes_Icc_of_block 503 946 {947, 953, 967, 971, 977, 983, 991, 997}
      (by omega) h6 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  by_cases h7 : k ≤ 1846
  · exact card_primes_Icc_of_block 947 1846 {1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889}
      (by omega) h7 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  by_cases h8 : k ≤ 3630
  · exact card_primes_Icc_of_block 1847 3630 {3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691}
      (by omega) h8 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  by_cases h9 : k ≤ 7210
  · exact card_primes_Icc_of_block 3631 7210 {7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253}
      (by omega) h9 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  by_cases h10 : k ≤ 14368
  · exact card_primes_Icc_of_block 7211 14368 {14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423}
      (by omega) h10 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  by_cases h11 : k ≤ 28662
  · exact card_primes_Icc_of_block 14369 28662 {28663, 28669, 28687, 28697, 28703, 28711, 28723, 28729}
      (by omega) h11 (by decide) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · have hsub : (Finset.Ioc k (2 * k)).filter Nat.Prime ⊆
        (Finset.Icc (k + 1) (2 * k + 1)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
    exact (card_primes_Ioc_ge_eight_large (by omega)).trans (Finset.card_le_card hsub)

/-! ### Section 3: Small-k Assignment (`14 ≤ k ≤ 50`) and Telescoping Bound (`k ≥ 51`) -/

/-- Explicit prime assignment for `k ∈ [14, 50]` mapping each `k` to a prime `q ∈ [k + 1, 2k + 1]`
with `q ≥ 29`. -/
private def smallAssign (k : ℕ) : ℕ :=
  match k with
  | 14 => 29 | 15 => 31 | 16 => 31 | 17 => 29 | 18 => 37 | 19 => 37 | 20 => 41
  | 21 => 43 | 22 => 43 | 23 => 47 | 24 => 47 | 25 => 41 | 26 => 53 | 27 => 41
  | 28 => 47 | 29 => 59 | 30 => 61 | 31 => 43 | 32 => 37 | 33 => 67 | 34 => 41
  | 35 => 71 | 36 => 73 | 37 => 73 | 38 => 71 | 39 => 79 | 40 => 79 | 41 => 83
  | 42 => 83 | 43 => 67 | 44 => 89 | 45 => 89 | 46 => 61 | 47 => 59 | 48 => 97
  | 49 => 97 | 50 => 101 | _ => 29

private lemma smallAssign_spec :
    ∀ k ∈ Finset.Icc 14 50,
      (smallAssign k).Prime ∧ 29 ≤ smallAssign k ∧
        k + 1 ≤ smallAssign k ∧ smallAssign k ≤ 2 * k + 1 := by
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
  interval_cases k <;> norm_num [smallAssign]

private def smallCoeff (q : ℕ) : ℚ :=
  ∑ k ∈ (Finset.Icc 14 50).filter (fun k => smallAssign k = q),
    (1 : ℚ) / (((k : ℚ) + 1) * (2 * (k : ℚ) + 1))

private lemma smallCoeff_eq_zero_of_gt {q : ℕ} (hq : 101 < q) : smallCoeff q = 0 := by
  unfold smallCoeff
  refine Finset.sum_eq_zero fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  have hle : smallAssign k ≤ 101 := by
    have ⟨_, _, _, h2⟩ := smallAssign_spec k (Finset.mem_Icc.mpr hk.1)
    omega
  omega

private lemma smallCoeff_le_rat_le47 :
    ∀ q ∈ ({29, 31, 37, 41, 43, 47} : Finset ℕ),
      smallCoeff q ≤ (77 / 100 : ℚ) * (4029639598 / 25970038185) / ((q : ℚ) - 1) := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 29) = {14, 17} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 31) = {15, 16} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 37) = {18, 19, 32} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 41) = {20, 25, 27, 34} := by
      decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 43) = {21, 22, 31} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 47) = {23, 24, 28} := by decide
    rw [smallCoeff, hS]; norm_num

private lemma smallCoeff_le_bound_le47 {q : ℕ} (hq29 : 29 ≤ q) (hq : q ≤ 47) :
    (smallCoeff q : ℝ) ≤ (77 / 100 : ℝ) * C0 / ((q : ℝ) - 1) := by
  by_cases hmem : q ∈ ({29, 31, 37, 41, 43, 47} : Finset ℕ)
  · have hrat := smallCoeff_le_rat_le47 q hmem
    have hR : (smallCoeff q : ℝ) ≤
        (((77 / 100 : ℚ) * (4029639598 / 25970038185) / ((q : ℚ) - 1) : ℚ) : ℝ) := by
      exact_mod_cast hrat
    simpa [C0] using hR
  · have hzero : smallCoeff q = 0 := by
      unfold smallCoeff
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      exfalso
      have hk1 := hk.1.1
      have hk2 := hk.1.2
      have hkeq := hk.2
      interval_cases k <;> simp [smallAssign] at hkeq <;> subst hkeq <;> simp at hmem hq
    rw [hzero]
    simp only [Rat.cast_zero]
    have : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq29
      linarith
    exact div_nonneg (mul_nonneg (by norm_num) C0_pos.le) this.le

private lemma smallCoeff_le_rat_ge53 :
    ∀ q ∈ ({53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101} : Finset ℕ),
      smallCoeff q ≤ (35 / 100 : ℚ) * (4029639598 / 25970038185) / ((q : ℚ) - 1) := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 53) = {26} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 59) = {29, 47} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 61) = {30, 46} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 67) = {33, 43} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 71) = {35, 38} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 73) = {36, 37} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 79) = {39, 40} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 83) = {41, 42} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 89) = {44, 45} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 97) = {48, 49} := by decide
    rw [smallCoeff, hS]; norm_num
  · have hS : (Finset.Icc 14 50).filter (fun k => smallAssign k = 101) = {50} := by decide
    rw [smallCoeff, hS]; norm_num

private lemma smallCoeff_le_bound_ge53 {q : ℕ} (hq : 53 ≤ q) :
    (smallCoeff q : ℝ) ≤ (35 / 100 : ℝ) * C0 / ((q : ℝ) - 1) := by
  by_cases hmem : q ∈ ({53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101} : Finset ℕ)
  · have hrat := smallCoeff_le_rat_ge53 q hmem
    have hR : (smallCoeff q : ℝ) ≤
        (((35 / 100 : ℚ) * (4029639598 / 25970038185) / ((q : ℚ) - 1) : ℚ) : ℝ) := by
      exact_mod_cast hrat
    simpa [C0] using hR
  · have hzero : smallCoeff q = 0 := by
      unfold smallCoeff
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      exfalso
      have hk1 := hk.1.1
      have hk2 := hk.1.2
      have hkeq := hk.2
      interval_cases k <;> simp [smallAssign] at hkeq <;> subst hkeq <;> simp at hmem hq
    rw [hzero]
    simp only [Rat.cast_zero]
    have : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    exact div_nonneg (mul_nonneg (by norm_num) C0_pos.le) this.le

private lemma sum_telescope_Icc (a b : ℕ) (_ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) =
      (1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((b : ℝ) + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private lemma sum_inv_k_term_le {q : ℕ} (hq : q.Prime) (hq53 : 53 ≤ q) (S : Finset ℕ)
    (hS : ∀ k ∈ S, k + 1 ≤ q ∧ q ≤ 2 * k + 1) :
    ∑ k ∈ S, (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ≤
      (51 / 100 : ℝ) / ((q : ℝ) - 1) := by
  have hodd : q % 2 = 1 := by
    have := hq.eq_two_or_odd
    omega
  let a := (q - 1) / 2
  let b := q - 1
  have ha1 : 1 ≤ a := by omega
  have hab : a ≤ b := by omega
  have hsub : S ⊆ Finset.Icc a b := by
    intro k hk
    have ⟨h1, h2⟩ := hS k hk
    simp only [Finset.mem_Icc]
    omega
  calc ∑ k ∈ S, (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))
    _ ≤ ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.Icc a b, (1 / 2 : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := le_trans ha1 (Finset.mem_Icc.mp hk).1
        have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hrew : (1 / 2 : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) =
            (1 : ℝ) / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp
          ring
        rw [hrew]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
    _ = (1 / 2 : ℝ) * ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((b : ℝ) + 1)) := by
        rw [← Finset.mul_sum, sum_telescope_Icc a b ha1 hab]
    _ ≤ (51 / 100 : ℝ) / ((q : ℝ) - 1) := by
        have haR : 2 * (a : ℝ) = (q : ℝ) - 1 := by
          have : 2 * a = q - 1 := by omega
          have h1 : (2 * a : ℝ) = ((q - 1 : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by omega)] at h1
          push_cast at h1 ⊢
          linarith
        have hbR : (b : ℝ) + 1 = (q : ℝ) := by
          have h1 : b + 1 = q := by omega
          exact_mod_cast h1
        have hqR : (53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq53
        have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
        have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
        rw [hbR]
        have hinv : (1 : ℝ) / (a : ℝ) = 2 / ((q : ℝ) - 1) := by
          rw [div_eq_div_iff ha_pos.ne' hqm1.ne']
          linarith
        rw [hinv]
        have hdiff : (1 / 2 : ℝ) * (2 / ((q : ℝ) - 1) - 1 / (q : ℝ)) =
            ((q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) - 1)) := by
          field_simp
          ring
        rw [hdiff, div_le_div_iff₀ (by positivity) hqm1]
        nlinarith

/-! ### Section 4: Cyclic Pairing and Semiprime Product Factorization -/

private lemma flatMap_replicate_mem {α : Type*} (l : List α) (e : α → ℕ) {x : α} :
    x ∈ l.flatMap (fun a => List.replicate (e a) a) → x ∈ l := by
  intro hx
  rw [List.mem_flatMap] at hx
  obtain ⟨a, ha, hrep⟩ := hx
  rw [List.mem_replicate] at hrep
  rwa [hrep.2]

private lemma flatMap_replicate_count {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (e : α → ℕ) (x : α) :
    (l.flatMap (fun a => List.replicate (e a) a)).count x = if x ∈ l then e x else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
    by_cases hxa : x = a
    · subst hxa
      simp [hl.1]
    · have hne : a ≠ x := Ne.symm hxa
      simp [hxa, hne]

private lemma flatMap_replicate_index_sub_lt {α : Type*}
    (l : List α) (hl : l.Nodup) (e : α → ℕ)
    (i j : ℕ) (hi : i < (l.flatMap (fun a => List.replicate (e a) a)).length)
    (hj : j < (l.flatMap (fun a => List.replicate (e a) a)).length)
    (hij : i ≤ j)
    (heq : (l.flatMap (fun a => List.replicate (e a) a))[i] =
      (l.flatMap (fun a => List.replicate (e a) a))[j]) :
    j - i < e ((l.flatMap (fun a => List.replicate (e a) a))[i]) := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons] at hi hj heq ⊢
    by_cases hi1 : i < (List.replicate (e a) a).length
    · have hLi : (List.replicate (e a) a ++ t.flatMap (fun b => List.replicate (e b) b))[i] = a := by
        rw [List.getElem_append_left hi1, List.getElem_replicate]
      rw [hLi] at heq ⊢
      by_cases hj1 : j < (List.replicate (e a) a).length
      · rw [List.length_replicate] at hj1
        omega
      · exfalso
        have hLj : (List.replicate (e a) a ++ t.flatMap (fun b => List.replicate (e b) b))[j] =
            (t.flatMap (fun b => List.replicate (e b) b))[j - (List.replicate (e a) a).length]'(by
              rw [List.length_append] at hj; omega) :=
          List.getElem_append_right (Nat.le_of_not_lt hj1)
        rw [hLj] at heq
        have hmem : a ∈ t.flatMap (fun b => List.replicate (e b) b) := by
          rw [heq]
          exact List.getElem_mem _
        exact hl.1 (flatMap_replicate_mem t e hmem)
    · have hle_i : (List.replicate (e a) a).length ≤ i := Nat.le_of_not_lt hi1
      have hle_j : (List.replicate (e a) a).length ≤ j := le_trans hle_i hij
      rw [List.length_append] at hi hj
      have hi' : i - (List.replicate (e a) a).length <
          (t.flatMap (fun b => List.replicate (e b) b)).length := by omega
      have hj' : j - (List.replicate (e a) a).length <
          (t.flatMap (fun b => List.replicate (e b) b)).length := by omega
      have hLi : (List.replicate (e a) a ++ t.flatMap (fun b => List.replicate (e b) b))[i] =
          (t.flatMap (fun b => List.replicate (e b) b))[i - (List.replicate (e a) a).length]'hi' :=
        List.getElem_append_right hle_i
      have hLj : (List.replicate (e a) a ++ t.flatMap (fun b => List.replicate (e b) b))[j] =
          (t.flatMap (fun b => List.replicate (e b) b))[j - (List.replicate (e a) a).length]'hj' :=
        List.getElem_append_right hle_j
      rw [hLi, hLj] at heq
      rw [hLi]
      have hrec := ih hl.2 (i - (List.replicate (e a) a).length)
        (j - (List.replicate (e a) a).length) hi' hj' (by omega) heq
      omega

private lemma flatMap_replicate_length (B : Finset ℕ) (e : ℕ → ℕ) :
    (B.toList.flatMap (fun p => List.replicate (e p) p)).length = ∑ p ∈ B, e p := by
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  have hnodup : B.toList.Nodup := Finset.nodup_toList B
  have h1 : (B.toList.map e).sum = ∑ p ∈ B.toList.toFinset, e p :=
    (List.sum_toFinset e hnodup).symm
  rw [h1, Finset.toList_toFinset]

/-- Cyclic pairing of `B` (with multiplicity `e p`) against `A` when `∀ p ∈ B, e p ≤ A.card`. -/
private noncomputable def cyclicPairing (A B : Finset ℕ) (e : ℕ → ℕ) (hA : 0 < A.card) :
    Finset (ℕ × ℕ) :=
  let Al := A.toList
  let L := B.toList.flatMap (fun p => List.replicate (e p) p)
  have hAl : 0 < Al.length := by simpa [Al] using hA
  (Finset.univ : Finset (Fin L.length)).image fun i =>
    (Al[i.1 % Al.length]'(Nat.mod_lt _ hAl), L[i.1]'i.2)

private lemma cyclicPairing_mem {A B : Finset ℕ} {e : ℕ → ℕ} {hA : 0 < A.card}
    {qp : ℕ × ℕ} (hqp : qp ∈ cyclicPairing A B e hA) :
    qp.1 ∈ A ∧ qp.2 ∈ B := by
  unfold cyclicPairing at hqp
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hqp
  obtain ⟨i, rfl⟩ := hqp
  constructor
  · exact (Finset.mem_toList).mp (List.getElem_mem _)
  · exact (Finset.mem_toList).mp (flatMap_replicate_mem B.toList e (List.getElem_mem _))

private lemma cyclicPairing_card_snd {A B : Finset ℕ} {e : ℕ → ℕ} (hA : 0 < A.card)
    (he : ∀ p ∈ B, e p ≤ A.card) (p : ℕ) :
    ((cyclicPairing A B e hA).filter (fun qp => qp.2 = p)).card = if p ∈ B then e p else 0 := by
  let Al := A.toList
  let L := B.toList.flatMap (fun x => List.replicate (e x) x)
  have hAl_len : Al.length = A.card := Finset.length_toList A
  have hAl : 0 < Al.length := by omega
  let f : Fin L.length → ℕ × ℕ := fun i =>
    (Al[i.1 % Al.length]'(Nat.mod_lt _ hAl), L[i.1]'i.2)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : Al[i.1 % Al.length]'(Nat.mod_lt _ hAl) = Al[j.1 % Al.length]'(Nat.mod_lt _ hAl) :=
      congrArg Prod.fst hij
    have h2 : L[i.1]'i.2 = L[j.1]'j.2 := congrArg Prod.snd hij
    have hmod : i.1 % Al.length = j.1 % Al.length :=
      (List.Nodup.getElem_inj_iff (Finset.nodup_toList A)).mp h1
    have hmem : L[i.1]'i.2 ∈ B :=
      (Finset.mem_toList).mp (flatMap_replicate_mem B.toList e (List.getElem_mem _))
    have hleA : e (L[i.1]'i.2) ≤ Al.length := by rw [hAl_len]; exact he _ hmem
    rcases le_total i.1 j.1 with hle | hle
    · have hdiff : j.1 - i.1 < e L[i.1] :=
        flatMap_replicate_index_sub_lt B.toList (Finset.nodup_toList B) e i.1 j.1 i.2 j.2 hle h2
      have hdiv_i := Nat.div_add_mod i.1 Al.length
      have hdiv_j := Nat.div_add_mod j.1 Al.length
      have hq : i.1 / Al.length = j.1 / Al.length := by
        by_contra hne
        have hlt : i.1 / Al.length + 1 ≤ j.1 / Al.length := by
          have : i.1 / Al.length ≤ j.1 / Al.length := Nat.div_le_div_right hle
          omega
        have hstep : Al.length * (i.1 / Al.length + 1) ≤ Al.length * (j.1 / Al.length) :=
          Nat.mul_le_mul_left Al.length hlt
        rw [Nat.mul_add, mul_one] at hstep
        omega
      ext
      rw [hq] at hdiv_i
      omega
    · have hdiff : i.1 - j.1 < e L[j.1] :=
        flatMap_replicate_index_sub_lt B.toList (Finset.nodup_toList B) e j.1 i.1 j.2 i.2 hle h2.symm
      rw [← h2] at hdiff
      have hdiv_i := Nat.div_add_mod i.1 Al.length
      have hdiv_j := Nat.div_add_mod j.1 Al.length
      have hq : j.1 / Al.length = i.1 / Al.length := by
        by_contra hne
        have hlt : j.1 / Al.length + 1 ≤ i.1 / Al.length := by
          have : j.1 / Al.length ≤ i.1 / Al.length := Nat.div_le_div_right hle
          omega
        have hstep : Al.length * (j.1 / Al.length + 1) ≤ Al.length * (i.1 / Al.length) :=
          Nat.mul_le_mul_left Al.length hlt
        rw [Nat.mul_add, mul_one] at hstep
        omega
      ext
      rw [hq] at hdiv_j
      omega
  have hfilt : (cyclicPairing A B e hA).filter (fun qp => qp.2 = p) =
      ((Finset.univ : Finset (Fin L.length)).filter (fun i => L[i.1]'i.2 = p)).image f := by
    unfold cyclicPairing
    ext qp
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨⟨i, rfl⟩, hp⟩
      exact ⟨i, hp, rfl⟩
    · rintro ⟨i, hp, rfl⟩
      exact ⟨⟨i, rfl⟩, hp⟩
  rw [hfilt, Finset.card_image_of_injective _ hf_inj]
  have hcount : ((Finset.univ : Finset (Fin L.length)).filter (fun i => L[i.1]'i.2 = p)).card =
      L.count p := by
    rw [List.count_eq_length_filter]
    have hbij : ((Finset.univ : Finset (Fin L.length)).filter (fun i => L[i.1]'i.2 = p)).card =
        ((List.finRange L.length).filter (fun i => decide (L[i.1]'i.2 = p))).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]
      congr 1
      ext i
      simp
    rw [hbij]
    have hmap : (L.filter (· == p)).length =
        ((List.finRange L.length).filter (fun i => decide (L[i.1]'i.2 = p))).length := by
      have hL : L = (List.finRange L.length).map (fun i => L[i.1]'i.2) := by
        refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp
      conv_lhs => rw [hL, List.filter_map, List.length_map]
      congr 2
    rw [← hmap]
  rw [hcount, flatMap_replicate_count B.toList (Finset.nodup_toList B) e p]
  simp [Finset.mem_toList]

private lemma cyclicPairing_card_fst_le {A B : Finset ℕ} {e : ℕ → ℕ} (hA : 0 < A.card)
    (_he : ∀ p ∈ B, e p ≤ A.card) (q : ℕ) :
    ((cyclicPairing A B e hA).filter (fun qp => qp.1 = q)).card ≤
      if q ∈ A then (∑ p ∈ B, e p) / A.card + 1 else 0 := by
  by_cases hqA : q ∈ A
  · simp only [hqA, ↓reduceIte]
    let Al := A.toList
    let L := B.toList.flatMap (fun x => List.replicate (e x) x)
    have hAl_len : Al.length = A.card := Finset.length_toList A
    have hAl : 0 < Al.length := by omega
    let f : Fin L.length → ℕ × ℕ := fun i =>
      (Al[i.1 % Al.length]'(Nat.mod_lt _ hAl), L[i.1]'i.2)
    have hfilt : (cyclicPairing A B e hA).filter (fun qp => qp.1 = q) ⊆
        ((Finset.univ : Finset (Fin L.length)).filter
          (fun i => Al[i.1 % Al.length]'(Nat.mod_lt _ hAl) = q)).image f := by
      intro qp hqp
      unfold cyclicPairing at hqp
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, f] at hqp ⊢
      obtain ⟨⟨i, rfl⟩, hq⟩ := hqp
      exact ⟨i, hq, rfl⟩
    refine (Finset.card_le_card hfilt).trans ((Finset.card_image_le).trans ?_)
    have hq_mem : q ∈ Al := (Finset.mem_toList).mpr hqA
    obtain ⟨r, hr, hAlr⟩ := List.getElem_of_mem hq_mem
    have hsub_mod :
        (Finset.univ : Finset (Fin L.length)).filter
          (fun i => Al[i.1 % Al.length]'(Nat.mod_lt _ hAl) = q) ⊆
        (Finset.univ : Finset (Fin L.length)).filter (fun i => i.1 % Al.length = r) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hAlr] at hi
      exact (List.Nodup.getElem_inj_iff (Finset.nodup_toList A)).mp hi
    refine (Finset.card_le_card hsub_mod).trans ?_
    have hinj_div : Set.InjOn (fun i : Fin L.length => i.1 / Al.length)
        (((Finset.univ : Finset (Fin L.length)).filter (fun i => i.1 % Al.length = r)) : Set _) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      dsimp only at hij
      have h1 := Nat.div_add_mod i.1 Al.length
      have h2 := Nat.div_add_mod j.1 Al.length
      ext
      rw [hij] at h1
      omega
    have himg_sub :
        (((Finset.univ : Finset (Fin L.length)).filter (fun i => i.1 % Al.length = r)).image
          (fun i : Fin L.length => i.1 / Al.length)) ⊆
        Finset.range (L.length / Al.length + 1) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hx ⊢
      obtain ⟨i, _, rfl⟩ := hx
      have : i.1 / Al.length ≤ L.length / Al.length := Nat.div_le_div_right i.2.le
      omega
    have hcard := Finset.card_image_of_injOn hinj_div
    rw [← hcard]
    refine (Finset.card_le_card himg_sub).trans ?_
    rw [Finset.card_range, hAl_len, flatMap_replicate_length]
  · simp only [hqA, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro qp hqp hq
    exact hqA (hq ▸ (cyclicPairing_mem hqp).1)

/-- Factorization of a product of distinct semiprimes `q * p` with `q < cut < p`. -/
private lemma semiprime_image_spec (E : Finset (ℕ × ℕ)) (cut : ℕ)
    (hE : ∀ qp ∈ E, qp.1.Prime ∧ qp.2.Prime ∧ qp.1 < cut ∧ cut < qp.2) :
    (∀ r : ℕ, r.Prime → cut < r →
      (∏ b ∈ E.image (fun qp : ℕ × ℕ => qp.1 * qp.2), b).factorization r =
        (E.filter (fun qp => qp.2 = r)).card) ∧
    (∀ r : ℕ, r.Prime → r < cut →
      (∏ b ∈ E.image (fun qp : ℕ × ℕ => qp.1 * qp.2), b).factorization r =
        (E.filter (fun qp => qp.1 = r)).card) ∧
    (∀ r : ℕ, r.Prime → r = cut →
      (∏ b ∈ E.image (fun qp : ℕ × ℕ => qp.1 * qp.2), b).factorization r = 0) := by
  have hinj : Set.InjOn (fun qp : ℕ × ℕ => qp.1 * qp.2) (E : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    dsimp only at hab
    have ⟨ha1, ha2, ha1c, ha2c⟩ := hE a ha
    have ⟨hb1, hb2, hb1c, hb2c⟩ := hE b hb
    have hdvd : a.2 ∣ b.1 * b.2 := by rw [← hab]; exact dvd_mul_left a.2 a.1
    rcases ha2.dvd_mul.mp hdvd with h1 | h2
    · exfalso
      have := Nat.le_of_dvd hb1.pos h1
      omega
    · have h2eq : a.2 = b.2 := (Nat.prime_dvd_prime_iff_eq ha2 hb2).mp h2
      have h1eq : a.1 = b.1 := Nat.eq_of_mul_eq_mul_right hb2.pos (by rw [h2eq] at hab; exact hab)
      exact Prod.ext h1eq h2eq
  have hprod_eq : ∀ r : ℕ, r.Prime →
      (∏ b ∈ E.image (fun qp : ℕ × ℕ => qp.1 * qp.2), b).factorization r =
        ∑ qp ∈ E, (qp.1 * qp.2).factorization r := by
    intro r _
    rw [Finset.prod_image hinj, Nat.factorization_prod]
    · simp
    · intro qp hqp
      have ⟨h1, h2, _, _⟩ := hE qp hqp
      exact mul_ne_zero h1.ne_zero h2.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hrc
    rw [hprod_eq r hr, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun qp hqp => ?_
    have ⟨h1, h2, h1c, _⟩ := hE qp hqp
    rw [Nat.factorization_mul h1.ne_zero h2.ne_zero, Finsupp.add_apply,
      h1.factorization, Finsupp.single_eq_of_ne (by omega), zero_add, h2.factorization]
    by_cases h : qp.2 = r
    · subst h; simp
    · simp [h]
  · intro r hr hrc
    rw [hprod_eq r hr, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun qp hqp => ?_
    have ⟨h1, h2, _, h2c⟩ := hE qp hqp
    rw [Nat.factorization_mul h1.ne_zero h2.ne_zero, Finsupp.add_apply,
      h2.factorization, Finsupp.single_eq_of_ne (by omega), add_zero, h1.factorization]
    by_cases h : qp.1 = r
    · subst h; simp
    · simp [h]
  · intro r hr hrc
    rw [hprod_eq r hr]
    refine Finset.sum_eq_zero fun qp hqp => ?_
    have ⟨h1, h2, h1c, h2c⟩ := hE qp hqp
    rw [Nat.factorization_mul h1.ne_zero h2.ne_zero, Finsupp.add_apply,
      h1.factorization, Finsupp.single_eq_of_ne (by omega),
      h2.factorization, Finsupp.single_eq_of_ne (by omega), add_zero]

/-! ### Section 5: Valuation Lemmas for `choose (2*n) n` and `∏ U` -/

private lemma factorization_factorial_of_lt_sq {m p : ℕ} (hp : p.Prime) (h : m < p ^ 2) :
    (m !).factorization p = m / p := by
  have hlog : Nat.log p m < 2 := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · exact Nat.log_lt_of_lt_pow hm0 h
  rw [Nat.factorization_factorial hp hlog]
  simp

private lemma factorization_centralBinom_of_lt_sq {n p : ℕ} (hp : p.Prime) (h : 2 * n < p ^ 2) :
    (Nat.choose (2 * n) n).factorization p = 2 * n / p - 2 * (n / p) := by
  have hmul : Nat.choose (2 * n) n * n ! * n ! = (2 * n) ! := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    simpa [show 2 * n - n = n by omega, mul_assoc] using this
  have hch_ne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hfac_ne : n ! ≠ 0 := Nat.factorial_ne_zero n
  have heq : (Nat.choose (2 * n) n).factorization p + (n !).factorization p + (n !).factorization p =
      ((2 * n) !).factorization p := by
    have := congrArg (fun x => x.factorization p) hmul
    rw [Nat.factorization_mul (mul_ne_zero hch_ne hfac_ne) hfac_ne,
      Nat.factorization_mul hch_ne hfac_ne] at this
    simpa [Finsupp.add_apply] using this
  rw [factorization_factorial_of_lt_sq hp h,
    factorization_factorial_of_lt_sq hp (by omega)] at heq
  omega

private lemma prod_Ioc_mul_factorial (a t : ℕ) :
    (∏ u ∈ Finset.Ioc a (a + t), u) * a ! = (a + t) ! := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    have hIoc : Finset.Ioc a (a + k + 1) = insert (a + k + 1) (Finset.Ioc a (a + k)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hIoc, Finset.prod_insert (by simp), mul_assoc, ih, Nat.factorial_succ]

private lemma factorization_prod_U_le {n t p : ℕ} {U : Finset ℕ}
    (hp : p.Prime) (hU : U ⊆ Finset.Ioc (2 * n) (2 * n + t)) (hsq : 2 * n + t < p ^ 2) :
    (∏ u ∈ U, u).factorization p ≤ t / p + 1 := by
  have hpos : ∀ u ∈ Finset.Ioc (2 * n) (2 * n + t), u ≠ 0 := by
    intro u hu; simp only [Finset.mem_Ioc] at hu; omega
  have hsub_le : (∏ u ∈ U, u).factorization p ≤
      (∏ u ∈ Finset.Ioc (2 * n) (2 * n + t), u).factorization p := by
    rw [Nat.factorization_prod (fun u hu => hpos u (hU hu)),
      Nat.factorization_prod hpos]
    simp only [Finsupp.finsetSum_apply]
    exact Finset.sum_le_sum_of_subset hU
  have hIoc_eq : (∏ u ∈ Finset.Ioc (2 * n) (2 * n + t), u).factorization p =
      (2 * n + t) / p - (2 * n) / p := by
    have hmul := prod_Ioc_mul_factorial (2 * n) t
    have hne1 : ∏ u ∈ Finset.Ioc (2 * n) (2 * n + t), u ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
    have hne2 : (2 * n) ! ≠ 0 := Nat.factorial_ne_zero _
    have heq := congrArg (fun x => x.factorization p) hmul
    rw [Nat.factorization_mul hne1 hne2, Finsupp.add_apply,
      factorization_factorial_of_lt_sq hp hsq,
      factorization_factorial_of_lt_sq hp (by omega)] at heq
    omega
  rw [hIoc_eq] at hsub_le
  have hdiv : (2 * n + t) / p ≤ (2 * n) / p + t / p + 1 := by
    have h1 := Nat.div_add_mod (2 * n) p
    have h2 := Nat.div_add_mod t p
    have hm1 := Nat.mod_lt (2 * n) hp.pos
    have hm2 := Nat.mod_lt t hp.pos
    have hlt : 2 * n + t < p * ((2 * n) / p + t / p + 2) := by nlinarith
    have := Nat.div_lt_of_lt_mul hlt
    omega
  have hmono : 2 * n / p ≤ (2 * n + t) / p := Nat.div_le_div_right (by omega)
  omega

private lemma factorization_prod_U_ge_large_q {n t q : ℕ} {U : Finset ℕ}
    (hq : q.Prime) (hq_lo : 4 * M_cut ≤ q) (hq_hi : q ≤ n / M_cut) (ht : t ≤ n)
    (hU_sub : U ⊆ Finset.Ioc (2 * n) (2 * n + t))
    (hU_mem : ∀ u ∈ Finset.Ioc (2 * n) (2 * n + t),
      (∀ p, p.Prime → p ∣ u → p ≤ n / M_cut) → u ∈ U) :
    t / q ≤ (∏ u ∈ U, u).factorization q := by
  let S := (Finset.Ioc (2 * n) (2 * n + t)).filter (fun u => q ∣ u)
  have hSU : S ⊆ U := by
    intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hu
    refine hU_mem u (Finset.mem_Ioc.mpr hu.1) fun p hp hpu => ?_
    by_cases hpq : p = q
    · exact hpq ▸ hq_hi
    · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
      have hmul_dvd : p * q ∣ u := hcop.mul_dvd_of_dvd_of_dvd hpu hu.2
      have hle_u : p * q ≤ u := Nat.le_of_dvd (by omega) hmul_dvd
      have hM : 0 < M_cut := by have := M_cut_ge; omega
      have hle_n : p * M_cut ≤ n := by nlinarith
      exact (Nat.le_div_iff_mul_le hM).mpr hle_n
  have hU_ne : ∀ u ∈ U, u ≠ 0 := by
    intro u hu
    have hmem := Finset.mem_Ioc.mp (hU_sub hu)
    omega
  rw [Nat.factorization_prod hU_ne, Finsupp.finsetSum_apply]
  have hcard_le : S.card ≤ ∑ u ∈ U, u.factorization q := by
    calc S.card = ∑ _u ∈ S, 1 := by simp
      _ ≤ ∑ u ∈ S, u.factorization q := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hmem := Finset.mem_filter.mp hu
          have hne : u ≠ 0 := hU_ne u (hSU hu)
          exact Nat.one_le_iff_ne_zero.mpr (hq.factorization_pos_of_dvd hne hmem.2).ne'
      _ ≤ ∑ u ∈ U, u.factorization q := Finset.sum_le_sum_of_subset hSU
  refine le_trans ?_ hcard_le
  have himg : (Finset.Ioc (2 * n / q) ((2 * n + t) / q)).image (fun m => m * q) ⊆ S := by
    intro u hu
    simp only [Finset.mem_image, Finset.mem_Ioc, S, Finset.mem_filter] at hu ⊢
    obtain ⟨m, ⟨hm1, hm2⟩, rfl⟩ := hu
    refine ⟨⟨?_, ?_⟩, dvd_mul_left q m⟩
    · have := Nat.div_add_mod (2 * n) q
      have := Nat.mod_lt (2 * n) hq.pos
      nlinarith
    · exact (Nat.le_div_iff_mul_le hq.pos).mp hm2
  have hinj : Set.InjOn (fun m => m * q) (Finset.Ioc (2 * n / q) ((2 * n + t) / q) : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h
  have hcard_Ioc : (2 * n + t) / q - (2 * n) / q ≤ S.card := by
    have h1 := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ioc] at h1
    exact h1
  have hdiv_ge : 2 * n / q + t / q ≤ (2 * n + t) / q := by
    refine (Nat.le_div_iff_mul_le hq.pos).mpr ?_
    have h1 := Nat.mul_div_le (2 * n) q
    have h2 := Nat.mul_div_le t q
    nlinarith
  omega

/-! ### Section 6: Stage 3a (`p ∈ (n / M_cut, n / 14]`) and Stage 3b (`p ∈ (Y n, n / M_cut]`) -/

private lemma tendsto_primeCounting_div_const (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (Nat.primeCounting (a * n / b) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 ((a : ℝ) / (b : ℝ))) := by
  have hc : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hdiv : Tendsto (fun n : ℕ => ((a * n / b : ℕ) : ℝ) / (n : ℝ)) atTop
      (𝓝 ((a : ℝ) / (b : ℝ))) := by
    have h1 : Tendsto (fun n : ℕ => (a : ℝ) / (b : ℝ) - 1 / (n : ℝ)) atTop
        (𝓝 ((a : ℝ) / (b : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      have hrem : a * n < b * (a * n / b + 1) := by
        have := Nat.div_add_mod (a * n) b
        have := Nat.mod_lt (a * n) hb
        nlinarith
      have hremR : (a : ℝ) * (n : ℝ) < (b : ℝ) * (((a * n / b : ℕ) : ℝ) + 1) := by
        exact_mod_cast hrem
      rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hbR hnR]
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      have hle : b * (a * n / b) ≤ a * n := Nat.mul_div_le (a * n) b
      have hleR : (b : ℝ) * ((a * n / b : ℕ) : ℝ) ≤ (a : ℝ) * (n : ℝ) := by exact_mod_cast hle
      rw [div_le_div_iff₀ hnR hbR]
      linarith
  have htop : Tendsto (fun n : ℕ => a * n / b) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨b * M, fun n hn => ?_⟩
    have : b * M ≤ a * n := by nlinarith
    exact (Nat.le_div_iff_mul_le hb).mpr (by linarith)
  have hpnt : Tendsto (fun m : ℕ => (Nat.primeCounting m : ℝ) / ((m : ℝ) / Real.log (m : ℝ)))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop 1] with m hm
      exact (div_pos (Nat.cast_pos.mpr (by omega))
        (Real.log_pos (by exact_mod_cast hm))).ne')).mp Erdos390PNT.primeCounting_isEquivalent
  have hlog_ratio : Tendsto (fun n : ℕ => Real.log ((a * n / b : ℕ) : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun n : ℕ => Real.log (((a * n / b : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 (Real.log ((a : ℝ) / (b : ℝ)))) :=
      (Real.continuousAt_log hc.ne').tendsto.comp hdiv
    have hlog_n : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hq := hlog_div.div_atTop hlog_n
    have hsum : Tendsto (fun n : ℕ =>
        Real.log (((a * n / b : ℕ) : ℝ) / (n : ℝ)) / Real.log (n : ℝ) + 1) atTop (𝓝 1) := by
      simpa using hq.add tendsto_const_nhds
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 1, htop.eventually (eventually_gt_atTop 0)] with n hn hm
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmR : (0 : ℝ) < ((a * n / b : ℕ) : ℝ) := Nat.cast_pos.mpr hm
    have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    rw [Real.log_div hmR.ne' hnR.ne', sub_div, div_self hln, sub_add_cancel]
  have hcomb : Tendsto (fun n : ℕ =>
      ((Nat.primeCounting (a * n / b) : ℝ) / (((a * n / b : ℕ) : ℝ) /
          Real.log ((a * n / b : ℕ) : ℝ))) *
        (((a * n / b : ℕ) : ℝ) / (n : ℝ)) /
        (Real.log ((a * n / b : ℕ) : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 ((a : ℝ) / (b : ℝ))) := by
    have h1 := (hpnt.comp htop).mul hdiv
    have h2 := h1.div hlog_ratio one_ne_zero
    have h3 : (1 : ℝ) * ((a : ℝ) / (b : ℝ)) / 1 = (a : ℝ) / (b : ℝ) := by ring
    rw [h3] at h2
    exact h2
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 1, htop.eventually (eventually_gt_atTop 1)] with n hn hm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmR : (0 : ℝ) < ((a * n / b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hlm : Real.log ((a * n / b : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
  field_simp [hnR.ne', hmR.ne', hln, hlm]

/-- Stage 3a prime block `B_k n k = (Ioc (n / (k + 1)) (2 * n / (2 * k + 1))).filter Prime`. -/
private def B_k (n k : ℕ) : Finset ℕ :=
  (Finset.Ioc (n / (k + 1)) (2 * n / (2 * k + 1))).filter Nat.Prime

/-- Stage 3a multiplier set `A_k k`. -/
private def A_k (k : ℕ) : Finset ℕ :=
  if k ≤ 50 then {smallAssign k} else (Finset.Icc (k + 1) (2 * k + 1)).filter Nat.Prime

private lemma A_k_card_pos {k : ℕ} (_hk : 14 ≤ k) : 0 < (A_k k).card := by
  unfold A_k
  split_ifs with h
  · simp
  · have := card_primes_Icc_ge_eight (show 51 ≤ k by omega)
    omega

private lemma A_k_mem_spec {k q : ℕ} (hk : 14 ≤ k) (hq : q ∈ A_k k) :
    q.Prime ∧ 29 ≤ q ∧ k + 1 ≤ q ∧ q ≤ 2 * k + 1 := by
  unfold A_k at hq
  split_ifs at hq with h
  · simp only [Finset.mem_singleton] at hq
    subst hq
    exact smallAssign_spec k (Finset.mem_Icc.mpr ⟨hk, h⟩)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨hq.2, by omega, hq.1.1, hq.1.2⟩

private lemma B_k_div_eq {n k p : ℕ} (hp : p ∈ B_k n k) : n / p = k := by
  simp only [B_k, Finset.mem_filter, Finset.mem_Ioc] at hp
  have hpos : 0 < p := hp.2.pos
  have h1 : n < (k + 1) * p := by
    have hdiv := Nat.div_add_mod n (k + 1)
    have hmod := Nat.mod_lt n (Nat.succ_pos k)
    nlinarith
  have h2 : p * (2 * k + 1) ≤ 2 * n :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k + 1)).mp hp.1.2
  have h3 : k * p ≤ n := by nlinarith
  have hge : k ≤ n / p := (Nat.le_div_iff_mul_le hpos).mpr h3
  have hlt : n / p < k + 1 := Nat.div_lt_of_lt_mul (by linarith)
  omega

private lemma tendsto_B_k_card (k : ℕ) :
    Tendsto (fun n : ℕ => ((B_k n k).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)))) := by
  have h1 := tendsto_primeCounting_div_const 2 (2 * k + 1) (by omega) (by omega)
  have h2 := tendsto_primeCounting_div_const 1 (k + 1) (by omega) (by omega)
  have hsub := h1.sub h2
  have hval : ((2 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) =
      (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hval] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n _
  have hle : n / (k + 1) ≤ 2 * n / (2 * k + 1) := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have hmul := Nat.mul_div_le n (k + 1)
    nlinarith
  have hpc_le : Nat.primeCounting (n / (k + 1)) ≤ Nat.primeCounting (2 * n / (2 * k + 1)) :=
    Nat.monotone_primeCounting hle
  unfold B_k
  rw [card_primes_Ioc_eq_sub hle, Nat.cast_sub hpc_le, sub_div]
  simp

/-- Stage 3a paired edges `E_k` for block `k`. -/
private noncomputable def E_k (n k : ℕ) (hk : 14 ≤ k) : Finset (ℕ × ℕ) :=
  cyclicPairing (A_k k) (B_k n k) (fun _ => 1) (A_k_card_pos hk)

/-- Full Stage 3a edge set `E_mid1 n`. -/
private noncomputable def E_mid1 (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 14 (M_cut - 1)).attach.biUnion fun k =>
    E_k n k.1 (Finset.mem_Icc.mp k.2).1

private lemma E_mid1_mem_spec {n : ℕ} {qp : ℕ × ℕ} (hqp : qp ∈ E_mid1 n) :
    qp.1.Prime ∧ qp.2.Prime ∧ 29 ≤ qp.1 ∧ qp.1 < 2 * M_cut ∧
      n / M_cut < qp.2 ∧ qp.2 ≤ n / 14 ∧ n < qp.1 * qp.2 ∧ qp.1 * qp.2 ≤ 2 * n := by
  unfold E_mid1 at hqp
  rw [Finset.mem_biUnion] at hqp
  obtain ⟨⟨k, hk⟩, _, hmem⟩ := hqp
  have hkIcc := Finset.mem_Icc.mp hk
  have ⟨hqA, hpB⟩ := cyclicPairing_mem hmem
  have ⟨hqPr, hq29, hqLo, hqHi⟩ := A_k_mem_spec hkIcc.1 hqA
  simp only [B_k, Finset.mem_filter, Finset.mem_Ioc] at hpB
  have hM : 1000 ≤ M_cut := M_cut_ge
  have hlo_M : n / M_cut ≤ n / (k + 1) := Nat.div_le_div_left (by omega) (by omega)
  have h2k_mul : qp.2 * (2 * k + 1) ≤ 2 * n :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k + 1)).mp hpB.1.2
  have hp_le14 : qp.2 ≤ n / 14 :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 14)).mpr (by nlinarith)
  have hmul_lo : n < (k + 1) * qp.2 := by
    have := Nat.div_add_mod n (k + 1)
    have := Nat.mod_lt n (Nat.succ_pos k)
    nlinarith
  refine ⟨hqPr, hpB.2, hq29, by omega, by omega, hp_le14, by nlinarith, by nlinarith⟩

private lemma E_mid1_card_snd {n p : ℕ} (hp : p.Prime)
    (hp_lo : n / M_cut < p) (hp_hi : p ≤ n / 14) (hsq : 2 * n < p ^ 2) :
    ((E_mid1 n).filter (fun qp => qp.2 = p)).card = (Nat.choose (2 * n) n).factorization p := by
  let k0 := n / p
  have hk0_ge : 14 ≤ k0 := (Nat.le_div_iff_mul_le hp.pos).mpr
    (by have := (Nat.le_div_iff_mul_le (by omega : 0 < 14)).mp hp_hi; linarith)
  have hk0_lt : k0 < M_cut := by
    by_contra hge
    have hle : M_cut * p ≤ n := (Nat.le_div_iff_mul_le hp.pos).mp (by omega)
    have hM : 0 < M_cut := by have := M_cut_ge; omega
    have : p ≤ n / M_cut := (Nat.le_div_iff_mul_le hM).mpr (by linarith)
    omega
  have hk0_mem : k0 ∈ Finset.Icc 14 (M_cut - 1) := Finset.mem_Icc.mpr ⟨hk0_ge, by omega⟩
  have hfilt_eq : (E_mid1 n).filter (fun qp => qp.2 = p) =
      (E_k n k0 hk0_ge).filter (fun qp => qp.2 = p) := by
    ext qp
    simp only [E_mid1, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨⟨k, hk, hmem⟩, rfl⟩
      have hdiv : n / qp.2 = k := B_k_div_eq (cyclicPairing_mem hmem).2
      have hk_eq : k = k0 := hdiv.symm
      subst hk_eq
      exact ⟨hmem, rfl⟩
    · rintro ⟨hmem, hpEq⟩
      exact ⟨⟨k0, hk0_mem, hmem⟩, hpEq⟩
  rw [hfilt_eq, E_k, cyclicPairing_card_snd (A_k_card_pos hk0_ge) (fun _ _ => A_k_card_pos hk0_ge),
    factorization_centralBinom_of_lt_sq hp hsq]
  have hmul_lo : k0 * p ≤ n := by
    dsimp only [k0]
    have := Nat.mul_div_le n p; linarith
  have hmul_hi : n < (k0 + 1) * p := by
    dsimp only [k0]
    have := Nat.div_add_mod n p
    have := Nat.mod_lt n hp.pos
    nlinarith
  have hdiv_lo : n / (k0 + 1) < p := Nat.div_lt_of_lt_mul (by linarith)
  have h2div_ge : 2 * k0 ≤ 2 * n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
  have h2div_lt : 2 * n / p < 2 * k0 + 2 := Nat.div_lt_of_lt_mul (by linarith)
  by_cases hmem : p ∈ B_k n k0
  · simp only [hmem, ↓reduceIte]
    simp only [B_k, Finset.mem_filter, Finset.mem_Ioc] at hmem
    have h2k : p * (2 * k0 + 1) ≤ 2 * n :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k0 + 1)).mp hmem.1.2
    have h2div_ge1 : 2 * k0 + 1 ≤ 2 * n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
    omega
  · simp only [hmem, ↓reduceIte]
    have hnot_le : ¬ p ≤ 2 * n / (2 * k0 + 1) := by
      intro hle
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hdiv_lo, hle⟩, hp⟩)
    have h2k_gt : 2 * n < (2 * k0 + 1) * p := by
      by_contra hle
      exact hnot_le ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * k0 + 1)).mpr (by linarith))
    have h2div_lt1 : 2 * n / p < 2 * k0 + 1 := Nat.div_lt_of_lt_mul (by linarith)
    omega

private lemma E_mid1_card_fst_le {n q : ℕ} (hq : q.Prime) (hq29 : 29 ≤ q)
    (hB : ∀ k ∈ Finset.Icc 14 (M_cut - 1),
      ((B_k n k).card : ℝ) ≤ (101 / 100 : ℝ) *
        ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) * ((n : ℝ) / Real.log (n : ℝ)))
    (hM_err : (M_cut : ℝ) ≤ (1 / 1000 : ℝ) * (C0 / (2 * (M_cut : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)))
    (hlog_pos : 0 < Real.log (n : ℝ)) :
    (q ≤ M_cut → (((E_mid1 n).filter (fun qp => qp.1 = q)).card : ℝ) ≤
      (78 / 100 : ℝ) * (C0 / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ))) ∧
    (M_cut < q → (((E_mid1 n).filter (fun qp => qp.1 = q)).card : ℝ) ≤
      (4 / 100 : ℝ) * (C0 / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ))) := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq29
    linarith
  have hden_nonneg : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := div_nonneg (Nat.cast_nonneg n) hlog_pos.le
  have hM : 1000 ≤ M_cut := M_cut_ge
  have hcard_sum : ((E_mid1 n).filter (fun qp => qp.1 = q)).card ≤
      ∑ k ∈ Finset.Icc 14 (M_cut - 1),
        if q ∈ A_k k then (B_k n k).card / (A_k k).card + 1 else 0 := by
    have hfilt_sub : (E_mid1 n).filter (fun qp => qp.1 = q) =
        (Finset.Icc 14 (M_cut - 1)).attach.biUnion
          (fun k => (E_k n k.1 (Finset.mem_Icc.mp k.2).1).filter (fun qp => qp.1 = q)) := by
      ext qp; simp [E_mid1, Finset.mem_biUnion]
    rw [hfilt_sub]
    refine (Finset.card_biUnion_le).trans ?_
    have hsum_attach :
        (∑ k ∈ (Finset.Icc 14 (M_cut - 1)).attach,
          ((E_k n k.1 (Finset.mem_Icc.mp k.2).1).filter (fun qp => qp.1 = q)).card) ≤
        ∑ k ∈ (Finset.Icc 14 (M_cut - 1)).attach,
          if q ∈ A_k k.1 then (B_k n k.1).card / (A_k k.1).card + 1 else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 := cyclicPairing_card_fst_le (B := B_k n k.1)
        (A_k_card_pos (Finset.mem_Icc.mp k.2).1)
        (fun _ _ => A_k_card_pos (Finset.mem_Icc.mp k.2).1) q
      simpa [E_k] using h1
    refine hsum_attach.trans ?_
    rw [Finset.sum_attach (Finset.Icc 14 (M_cut - 1))
      (fun k => if q ∈ A_k k then (B_k n k).card / (A_k k).card + 1 else 0)]
  have hcardR : (((E_mid1 n).filter (fun qp => qp.1 = q)).card : ℝ) ≤
      (∑ k ∈ (Finset.Icc 14 (M_cut - 1)).filter (fun k => q ∈ A_k k),
        ((B_k n k).card : ℝ) / ((A_k k).card : ℝ)) + (M_cut : ℝ) := by
    have h1 : (((E_mid1 n).filter (fun qp => qp.1 = q)).card : ℝ) ≤
        ∑ k ∈ Finset.Icc 14 (M_cut - 1),
          ((if q ∈ A_k k then (B_k n k).card / (A_k k).card + 1 else 0 : ℕ) : ℝ) := by
      exact_mod_cast hcard_sum
    refine h1.trans ?_
    have h2 : ∑ k ∈ Finset.Icc 14 (M_cut - 1),
          ((if q ∈ A_k k then (B_k n k).card / (A_k k).card + 1 else 0 : ℕ) : ℝ) =
        ∑ k ∈ (Finset.Icc 14 (M_cut - 1)).filter (fun k => q ∈ A_k k),
          (((B_k n k).card / (A_k k).card : ℕ) : ℝ) +
        (((Finset.Icc 14 (M_cut - 1)).filter (fun k => q ∈ A_k k)).card : ℝ) := by
      simp only [Nat.cast_ite, Nat.cast_zero]
      rw [← Finset.sum_filter]
      simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [h2]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun k _ => Nat.cast_div_le
    · have hle_card : ((Finset.Icc 14 (M_cut - 1)).filter (fun k => q ∈ A_k k)).card ≤ M_cut := by
        calc ((Finset.Icc 14 (M_cut - 1)).filter (fun k => q ∈ A_k k)).card
          _ ≤ (Finset.Icc 14 (M_cut - 1)).card := Finset.card_filter_le _ _
          _ ≤ M_cut := by rw [Nat.card_Icc]; omega
      exact_mod_cast hle_card
  have hM_le_q : q < 2 * M_cut →
      (M_cut : ℝ) ≤ (1 / 1000 : ℝ) * (C0 / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
    intro hq_lt
    have hdiv_le : C0 / (2 * (M_cut : ℝ)) ≤ C0 / ((q : ℝ) - 1) := by
      refine div_le_div_of_nonneg_left C0_pos.le hqR_pos ?_
      have : (q : ℝ) ≤ 2 * (M_cut : ℝ) := by exact_mod_cast hq_lt.le
      linarith
    calc (M_cut : ℝ) ≤ (1 / 1000 : ℝ) * (C0 / (2 * (M_cut : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)) := hM_err
      _ ≤ (1 / 1000 : ℝ) * (C0 / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
          gcongr
  constructor
  · intro hqM
    have hq_lt : q < 2 * M_cut := by omega
    have hMerr_q := hM_le_q hq_lt
    -- Split the filtered sum into `k ≤ 50` and `51 ≤ k`.
    let S := (Finset.Icc 14 (M_cut - 1)).filter (fun k => q ∈ A_k k)
    have hsplit : ∑ k ∈ S, ((B_k n k).card : ℝ) / ((A_k k).card : ℝ) =
        (∑ k ∈ S.filter (· ≤ 50), ((B_k n k).card : ℝ) / ((A_k k).card : ℝ)) +
        (∑ k ∈ S.filter (fun k => ¬ k ≤ 50), ((B_k n k).card : ℝ) / ((A_k k).card : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not S (· ≤ 50) _).symm
    have hpart_small : ∑ k ∈ S.filter (· ≤ 50), ((B_k n k).card : ℝ) / ((A_k k).card : ℝ) ≤
        (101 / 100 : ℝ) * (smallCoeff q : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
      have hset : S.filter (· ≤ 50) = (Finset.Icc 14 50).filter (fun k => smallAssign k = q) := by
        ext k
        dsimp only [S]
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨h1, _⟩, hmem⟩, h50⟩
          simp only [A_k, h50, ↓reduceIte, Finset.mem_singleton] at hmem
          exact ⟨⟨h1, h50⟩, hmem.symm⟩
        · rintro ⟨⟨h1, h50⟩, heq⟩
          refine ⟨⟨⟨h1, by omega⟩, ?_⟩, h50⟩
          simp [A_k, h50, heq]
      rw [hset]
      have hcast_coeff : (smallCoeff q : ℝ) =
          ∑ k ∈ (Finset.Icc 14 50).filter (fun k => smallAssign k = q),
            (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
        unfold smallCoeff
        push_cast
        rfl
      rw [hcast_coeff, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      have hA1 : (A_k k).card = 1 := by simp [A_k, hk.1.2]
      rw [hA1]
      simp only [Nat.cast_one, div_one]
      exact hB k (Finset.mem_Icc.mpr ⟨hk.1.1, by omega⟩)
    by_cases hq47 : q ≤ 47
    · have hempty : S.filter (fun k => ¬ k ≤ 50) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk hnot
        have hkIcc := (Finset.mem_filter.mp hk).1
        have hqA := (Finset.mem_filter.mp hk).2
        have ⟨_, _, hlo, _⟩ := A_k_mem_spec (Finset.mem_Icc.mp hkIcc).1 hqA
        omega
      rw [hsplit, hempty, Finset.sum_empty, add_zero] at hcardR
      have hsc := smallCoeff_le_bound_le47 hq29 hq47
      have hstep : (101 / 100 : ℝ) * (smallCoeff q : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
          (101 / 100 : ℝ) * ((77 / 100 : ℝ) * C0 / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
        gcongr
      have hconst : (101 / 100 : ℝ) * ((77 / 100 : ℝ) * C0 / ((q : ℝ) - 1)) +
          (1 / 1000 : ℝ) * (C0 / ((q : ℝ) - 1)) ≤ (78 / 100 : ℝ) * (C0 / ((q : ℝ) - 1)) := by
        have hpos : 0 ≤ C0 / ((q : ℝ) - 1) := div_nonneg C0_pos.le hqR_pos.le
        have : (101 / 100 : ℝ) * ((77 / 100 : ℝ) * C0 / ((q : ℝ) - 1)) =
            (7777 / 10000 : ℝ) * (C0 / ((q : ℝ) - 1)) := by ring
        linarith
      nlinarith
    · have hq53 : 53 ≤ q := by
        by_contra hlt
        interval_cases q <;> norm_num at hq
      have hpart_big :
          ∑ k ∈ S.filter (fun k => ¬ k ≤ 50), ((B_k n k).card : ℝ) / ((A_k k).card : ℝ) ≤
            (101 / 100 : ℝ) * ((51 / 800 : ℝ) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
        have hterm : ∀ k ∈ S.filter (fun k => ¬ k ≤ 50),
            ((B_k n k).card : ℝ) / ((A_k k).card : ℝ) ≤
              ((101 / 100 : ℝ) / 8 * ((n : ℝ) / Real.log (n : ℝ))) *
                ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) := by
          intro k hk
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
          have hA8 : (8 : ℝ) ≤ ((A_k k).card : ℝ) := by
            have : A_k k = (Finset.Icc (k + 1) (2 * k + 1)).filter Nat.Prime := by
              simp [A_k, hk.2]
            rw [this]
            exact_mod_cast card_primes_Icc_ge_eight (by omega)
          have hBk := hB k (Finset.mem_Icc.mpr hk.1.1)
          have hdiv8 : ((B_k n k).card : ℝ) / ((A_k k).card : ℝ) ≤ ((B_k n k).card : ℝ) / 8 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hA8
          have hrew : (101 / 100 : ℝ) * ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) *
              ((n : ℝ) / Real.log (n : ℝ)) / 8 =
              ((101 / 100 : ℝ) / 8 * ((n : ℝ) / Real.log (n : ℝ))) *
                ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) := by ring
          linarith [div_le_div_of_nonneg_right hBk (by norm_num : (0 : ℝ) ≤ 8)]
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        have hsum_le := sum_inv_k_term_le hq hq53 (S.filter (fun k => ¬ k ≤ 50)) fun k hk => by
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
          have ⟨_, _, h1, h2⟩ := A_k_mem_spec hk.1.1.1 hk.1.2
          exact ⟨h1, h2⟩
        have hcoef_nonneg : 0 ≤ (101 / 100 : ℝ) / 8 * ((n : ℝ) / Real.log (n : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsum_le hcoef_nonneg
        have hrew : (101 / 100 : ℝ) / 8 * ((n : ℝ) / Real.log (n : ℝ)) *
            ((51 / 100 : ℝ) / ((q : ℝ) - 1)) =
            (101 / 100 : ℝ) * ((51 / 800 : ℝ) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
          ring
        linarith
      rw [hsplit] at hcardR
      have hsc := smallCoeff_le_bound_ge53 hq53
      have hconst : (101 / 100 : ℝ) * ((35 / 100 : ℝ) * C0 / ((q : ℝ) - 1)) +
          (101 / 100 : ℝ) * ((51 / 800 : ℝ) / ((q : ℝ) - 1)) +
          (1 / 1000 : ℝ) * (C0 / ((q : ℝ) - 1)) ≤
          (78 / 100 : ℝ) * (C0 / ((q : ℝ) - 1)) := by
        have hnum : (101 / 100 : ℝ) * ((35 / 100 : ℝ) * C0) + (101 / 100 : ℝ) * (51 / 800 : ℝ) +
            (1 / 1000 : ℝ) * C0 ≤ (78 / 100 : ℝ) * C0 := by
          unfold C0; norm_num
        have hdiv := div_le_div_of_nonneg_right hnum hqR_pos.le
        linarith [show ((101 / 100 : ℝ) * ((35 / 100 : ℝ) * C0) +
            (101 / 100 : ℝ) * (51 / 800 : ℝ) + (1 / 1000 : ℝ) * C0) / ((q : ℝ) - 1) =
            (101 / 100 : ℝ) * ((35 / 100 : ℝ) * C0 / ((q : ℝ) - 1)) +
            (101 / 100 : ℝ) * ((51 / 800 : ℝ) / ((q : ℝ) - 1)) +
            (1 / 1000 : ℝ) * (C0 / ((q : ℝ) - 1)) by ring,
          show (78 / 100 : ℝ) * C0 / ((q : ℝ) - 1) = (78 / 100 : ℝ) * (C0 / ((q : ℝ) - 1)) by ring]
      have hstep1 : (101 / 100 : ℝ) * (smallCoeff q : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
          (101 / 100 : ℝ) * ((35 / 100 : ℝ) * C0 / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
        gcongr
      nlinarith
  · intro hqM
    by_cases hq2M : q < 2 * M_cut
    · have hMerr_q := hM_le_q hq2M
      let S := (Finset.Icc 14 (M_cut - 1)).filter (fun k => q ∈ A_k k)
      have hq53 : 53 ≤ q := by omega
      have hterm : ∀ k ∈ S,
          ((B_k n k).card : ℝ) / ((A_k k).card : ℝ) ≤
            ((101 / 100 : ℝ) / 100 * ((n : ℝ) / Real.log (n : ℝ))) *
              ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) := by
        intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
        have ⟨_, _, _, hq_le⟩ := A_k_mem_spec hk.1.1 hk.2
        have hk_ge_M0 : M0 ≤ k := by
          unfold M_cut at hqM; omega
        have hk_gt50 : ¬ k ≤ 50 := by
          have := M0_spec.1; omega
        have hA100 : (100 : ℝ) ≤ ((A_k k).card : ℝ) := by
          have : A_k k = (Finset.Icc (k + 1) (2 * k + 1)).filter Nat.Prime := by
            simp [A_k, hk_gt50]
          rw [this]
          exact_mod_cast card_primes_Icc_ge_100_of_ge_M0 hk_ge_M0
        have hBk := hB k (Finset.mem_Icc.mpr hk.1)
        have hdiv100 : ((B_k n k).card : ℝ) / ((A_k k).card : ℝ) ≤ ((B_k n k).card : ℝ) / 100 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hA100
        have hrew : (101 / 100 : ℝ) * ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) *
            ((n : ℝ) / Real.log (n : ℝ)) / 100 =
            ((101 / 100 : ℝ) / 100 * ((n : ℝ) / Real.log (n : ℝ))) *
              ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) := by ring
        linarith [div_le_div_of_nonneg_right hBk (by norm_num : (0 : ℝ) ≤ 100)]
      have hsum_bound : ∑ k ∈ S, ((B_k n k).card : ℝ) / ((A_k k).card : ℝ) ≤
          (101 / 100 : ℝ) * ((51 / 10000 : ℝ) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        have hsum_le := sum_inv_k_term_le hq hq53 S fun k hk => by
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
          have ⟨_, _, h1, h2⟩ := A_k_mem_spec hk.1.1 hk.2
          exact ⟨h1, h2⟩
        have hcoef_nonneg : 0 ≤ (101 / 100 : ℝ) / 100 * ((n : ℝ) / Real.log (n : ℝ)) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_left hsum_le hcoef_nonneg
        have hrew : (101 / 100 : ℝ) / 100 * ((n : ℝ) / Real.log (n : ℝ)) *
            ((51 / 100 : ℝ) / ((q : ℝ) - 1)) =
            (101 / 100 : ℝ) * ((51 / 10000 : ℝ) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
          ring
        linarith
      have hconst : (101 / 100 : ℝ) * ((51 / 10000 : ℝ) / ((q : ℝ) - 1)) +
          (1 / 1000 : ℝ) * (C0 / ((q : ℝ) - 1)) ≤
          (4 / 100 : ℝ) * (C0 / ((q : ℝ) - 1)) := by
        have hnum : (101 / 100 : ℝ) * (51 / 10000 : ℝ) + (1 / 1000 : ℝ) * C0 ≤
            (4 / 100 : ℝ) * C0 := by
          unfold C0; norm_num
        have hdiv := div_le_div_of_nonneg_right hnum hqR_pos.le
        linarith [show ((101 / 100 : ℝ) * (51 / 10000 : ℝ) + (1 / 1000 : ℝ) * C0) / ((q : ℝ) - 1) =
            (101 / 100 : ℝ) * ((51 / 10000 : ℝ) / ((q : ℝ) - 1)) +
            (1 / 1000 : ℝ) * (C0 / ((q : ℝ) - 1)) by ring,
          show (4 / 100 : ℝ) * C0 / ((q : ℝ) - 1) = (4 / 100 : ℝ) * (C0 / ((q : ℝ) - 1)) by ring]
      nlinarith
    · have hempty : (E_mid1 n).filter (fun qp => qp.1 = q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro qp hqp heq
        have hlt := (E_mid1_mem_spec hqp).2.2.2.1
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg C0_pos.le hqR_pos.le)) hden_nonneg

/-! ### Section 7: Stage 3b (`p ∈ (Y n, n / M_cut]`) -/

/-- Geometric grid `X j = M_cut * (11 / 10) ^ j`. -/
private noncomputable def X (j : ℕ) : ℝ := (M_cut : ℝ) * (11 / 10 : ℝ) ^ j

private lemma X_ge_M_cut (j : ℕ) : (M_cut : ℝ) ≤ X j := by
  unfold X
  have h1 : (1 : ℝ) ≤ (11 / 10 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hM : (0 : ℝ) ≤ (M_cut : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma X_ge_M0 (j : ℕ) : (M0 : ℝ) ≤ X j := by
  have h1 := X_ge_M_cut j
  have h2 : (M0 : ℝ) ≤ (M_cut : ℝ) := by
    unfold M_cut; push_cast; linarith [Nat.cast_nonneg (α := ℝ) M0]
  linarith

private lemma X_pos (j : ℕ) : 0 < X j := by
  have hM : (1000 : ℝ) ≤ (M_cut : ℝ) := by exact_mod_cast M_cut_ge
  linarith [X_ge_M_cut j]

private lemma X_succ (j : ℕ) : X (j + 1) = (11 / 10 : ℝ) * X j := by
  unfold X
  rw [pow_succ]
  ring

private lemma X_mono : Monotone X := by
  intro a b hab
  unfold X
  have hpow : (11 / 10 : ℝ) ^ a ≤ (11 / 10 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)

private lemma exists_J (n : ℕ) : ∃ j : ℕ, (n : ℝ) / (Y n : ℝ) ≤ X j := by
  have ht : Tendsto (fun j : ℕ => (11 / 10 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hM1000 : (1000 : ℝ) ≤ (M_cut : ℝ) := by exact_mod_cast M_cut_ge
  have hM : (0 : ℝ) < (M_cut : ℝ) := by linarith
  have hX : Tendsto X atTop atTop := by
    unfold X
    exact ht.const_mul_atTop hM
  obtain ⟨j, hj⟩ := (tendsto_atTop.mp hX ((n : ℝ) / (Y n : ℝ))).exists
  exact ⟨j, hj⟩

/-- Number of geometric buckets in Stage 3b. -/
private noncomputable def J (n : ℕ) : ℕ := Classical.choose (exists_J n)

private lemma J_spec_ge (n : ℕ) : (n : ℝ) / (Y n : ℝ) ≤ X (J n) :=
  Classical.choose_spec (exists_J n)

/-- Least `j` such that `(n : ℝ) / (Y n : ℝ) ≤ X j`. -/
private noncomputable def J_min (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_J n)

private lemma J_min_ge (n : ℕ) : (n : ℝ) / (Y n : ℝ) ≤ X (J_min n) := by
  classical
  exact Nat.find_spec (exists_J n)

private lemma lt_J_min_imp {n j : ℕ} (hj : j < J_min n) : X j < (n : ℝ) / (Y n : ℝ) := by
  classical
  exact not_le.mp (Nat.find_min (exists_J n) hj)

/-- Stage 3b multiplier block `A_j j = (Ioc ⌊X (j + 1)⌋₊ ⌊X (j + 2)⌋₊).filter Prime`. -/
private noncomputable def A_j (j : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊X (j + 1)⌋₊ ⌊X (j + 2)⌋₊).filter Nat.Prime

private lemma A_j_card_ge_100 (j : ℕ) : 100 ≤ (A_j j).card := by
  unfold A_j
  rw [X_succ (j + 1)]
  exact card_primes_Ioc_ratio_ge_100 (X_ge_M0 (j + 1))

private lemma A_j_card_pos (j : ℕ) : 0 < (A_j j).card := by
  have := A_j_card_ge_100 j
  omega

private lemma A_j_card_bounds (j : ℕ) :
    (92 / 1000 : ℝ) * (X (j + 1) / Real.log (X (j + 1))) ≤ ((A_j j).card : ℝ) ∧
    ((A_j j).card : ℝ) ≤ (103 / 1000 : ℝ) * (X (j + 1) / Real.log (X (j + 1))) := by
  unfold A_j
  rw [X_succ (j + 1)]
  exact card_primes_Ioc_ratio_bounds (X_ge_M0 (j + 1))

private lemma A_j_disjoint {j₁ j₂ : ℕ} (h : j₁ ≠ j₂) : Disjoint (A_j j₁) (A_j j₂) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  simp only [A_j, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle : ⌊X (j₁ + 2)⌋₊ ≤ ⌊X (j₂ + 1)⌋₊ := Nat.floor_mono (X_mono (by omega))
    omega
  · have hle : ⌊X (j₂ + 2)⌋₊ ≤ ⌊X (j₁ + 1)⌋₊ := Nat.floor_mono (X_mono (by omega))
    omega

/-- Stage 3b prime block `B_j n j`. -/
private noncomputable def B_j (n j : ℕ) : Finset ℕ :=
  (Finset.Ioc (max (Y n) ⌊(n : ℝ) / X (j + 1)⌋₊) (max (Y n) ⌊(n : ℝ) / X j⌋₊)).filter Nat.Prime

private lemma B_j_disjoint {n j₁ j₂ : ℕ} (h : j₁ ≠ j₂) : Disjoint (B_j n j₁) (B_j n j₂) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [B_j, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hdiv : (n : ℝ) / X j₂ ≤ (n : ℝ) / X (j₁ + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (X_pos _) (X_mono (by omega))
    have hfl : ⌊(n : ℝ) / X j₂⌋₊ ≤ ⌊(n : ℝ) / X (j₁ + 1)⌋₊ := Nat.floor_mono hdiv
    omega
  · have hdiv : (n : ℝ) / X j₁ ≤ (n : ℝ) / X (j₂ + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (X_pos _) (X_mono (by omega))
    have hfl : ⌊(n : ℝ) / X j₁⌋₊ ≤ ⌊(n : ℝ) / X (j₂ + 1)⌋₊ := Nat.floor_mono hdiv
    omega

private lemma B_j_subset_raw (n j : ℕ) :
    B_j n j ⊆ (Finset.Ioc ⌊(n : ℝ) / X (j + 1)⌋₊ ⌊(n : ℝ) / X j⌋₊).filter Nat.Prime := by
  intro p hp
  simp only [B_j, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  refine ⟨⟨?_, ?_⟩, hp.2⟩
  · exact lt_of_le_of_lt (le_max_right _ _) hp.1.1
  · have hY : Y n < p := lt_of_le_of_lt (le_max_left _ _) hp.1.1
    omega

private lemma B_j_biUnion_eq {n : ℕ} (hY_pos : 0 < Y n) (_hY_le : Y n ≤ n / M_cut) :
    (Finset.range (J_min n)).biUnion (B_j n) =
      (Finset.Ioc (Y n) (n / M_cut)).filter Nat.Prime := by
  have hX0 : ⌊(n : ℝ) / X 0⌋₊ = n / M_cut := by
    simp only [X, pow_zero, mul_one]
    have hMpos : 0 < M_cut := by have := M_cut_ge; omega
    have hMposR : (0 : ℝ) < (M_cut : ℝ) := Nat.cast_pos.mpr hMpos
    rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hMposR.le)]
    constructor
    · rw [le_div_iff₀ hMposR]
      exact_mod_cast Nat.div_mul_le_self n M_cut
    · rw [div_lt_iff₀ hMposR]
      have hlt : n < (n / M_cut + 1) * M_cut := by
        have := Nat.div_add_mod n M_cut
        have := Nat.mod_lt n hMpos
        nlinarith
      exact_mod_cast hlt
  have hXJ : ⌊(n : ℝ) / X (J_min n)⌋₊ ≤ Y n := by
    refine Nat.floor_le_of_le ?_
    have hYposR : (0 : ℝ) < (Y n : ℝ) := Nat.cast_pos.mpr hY_pos
    have hge := J_min_ge n
    rw [div_le_iff₀ (X_pos _)]
    rw [div_le_iff₀ hYposR] at hge
    linarith
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_range, B_j, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨j, _, ⟨h1, h2⟩, hp⟩
    have hlo : Y n < p := lt_of_le_of_lt (le_max_left _ _) h1
    have hX0_ge : ⌊(n : ℝ) / X j⌋₊ ≤ ⌊(n : ℝ) / X 0⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (X_pos 0) (X_mono (Nat.zero_le j)))
    rw [hX0] at hX0_ge
    exact ⟨⟨hlo, by omega⟩, hp⟩
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    have hex : ∃ m : ℕ, ⌊(n : ℝ) / X m⌋₊ < p := ⟨J_min n, by omega⟩
    classical
    let m := Nat.find hex
    have hm_lt : ⌊(n : ℝ) / X m⌋₊ < p := Nat.find_spec hex
    have hm_le_J : m ≤ J_min n := Nat.find_min' hex (by omega)
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, hX0] at hm_lt
      omega
    refine ⟨m - 1, by omega, ⟨?_, ?_⟩, hp⟩
    · rw [show m - 1 + 1 = m by omega]
      omega
    · have hge : p ≤ ⌊(n : ℝ) / X (m - 1)⌋₊ :=
        not_lt.mp (Nat.find_min hex (show m - 1 < m by omega))
      omega

/-- Stage 3b paired edges `E_j n U j`. -/
private noncomputable def E_j (n : ℕ) (U : Finset ℕ) (j : ℕ) : Finset (ℕ × ℕ) :=
  cyclicPairing (A_j j) (B_j n j)
    (fun p => (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p) (A_j_card_pos j)

/-- Full Stage 3b edge set `E_mid2 n U`. -/
private noncomputable def E_mid2 (n : ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (J_min n)).biUnion (E_j n U)

private lemma E_mid2_mem_spec {n : ℕ} {U : Finset ℕ} {qp : ℕ × ℕ}
    (hY_pos : 0 < Y n) (hY_le : Y n ≤ n / M_cut) (h2nY : 2 ≤ n / Y n)
    (hqp : qp ∈ E_mid2 n U) :
    qp.1.Prime ∧ qp.2.Prime ∧ M_cut < qp.1 ∧ qp.1 ≤ 2 * (n / Y n) ∧
      Y n < qp.2 ∧ qp.2 ≤ n / M_cut ∧ n < qp.1 * qp.2 ∧ qp.1 * qp.2 ≤ 2 * n := by
  unfold E_mid2 at hqp
  rw [Finset.mem_biUnion] at hqp
  obtain ⟨j, hj, hmem⟩ := hqp
  rw [Finset.mem_range] at hj
  have ⟨hqA, hpB⟩ := cyclicPairing_mem hmem
  have hpRaw := B_j_subset_raw n j hpB
  simp only [A_j, Finset.mem_filter, Finset.mem_Ioc] at hqA
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hpRaw
  have hp_in_union : qp.2 ∈ (Finset.Ioc (Y n) (n / M_cut)).filter Nat.Prime := by
    rw [← B_j_biUnion_eq hY_pos hY_le]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hpB⟩
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp_in_union
  have hq_gt_X1 : X (j + 1) < (qp.1 : ℝ) := by
    have h1 : (⌊X (j + 1)⌋₊ : ℝ) + 1 ≤ (qp.1 : ℝ) := by exact_mod_cast hqA.1.1
    linarith [Nat.lt_floor_add_one (X (j + 1))]
  have hq_le_X2 : (qp.1 : ℝ) ≤ X (j + 2) :=
    le_trans (by exact_mod_cast hqA.1.2) (Nat.floor_le (X_pos _).le)
  have hp_gt : (n : ℝ) / X (j + 1) < (qp.2 : ℝ) := by
    have h1 : (⌊(n : ℝ) / X (j + 1)⌋₊ : ℝ) + 1 ≤ (qp.2 : ℝ) := by exact_mod_cast hpRaw.1.1
    linarith [Nat.lt_floor_add_one ((n : ℝ) / X (j + 1))]
  have hp_le : (qp.2 : ℝ) ≤ (n : ℝ) / X j :=
    le_trans (by exact_mod_cast hpRaw.1.2) (Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (X_pos j).le))
  have hq_gt_M : M_cut < qp.1 := by
    have h1 : (M_cut : ℝ) < (qp.1 : ℝ) := lt_of_le_of_lt (X_ge_M_cut (j + 1)) hq_gt_X1
    exact_mod_cast h1
  have hq_le_2 : qp.1 ≤ 2 * (n / Y n) := by
    have hXj_lt : X j < (n : ℝ) / (Y n : ℝ) := lt_J_min_imp hj
    have hX2 : X (j + 2) = (121 / 100 : ℝ) * X j := by
      rw [X_succ (j + 1), X_succ j]; ring
    have hdiv_le : (n : ℝ) / (Y n : ℝ) < ((n / Y n : ℕ) : ℝ) + 1 := by
      have hYposR : (0 : ℝ) < (Y n : ℝ) := Nat.cast_pos.mpr hY_pos
      rw [div_lt_iff₀ hYposR]
      have hrem : n < Y n * (n / Y n + 1) := by
        have := Nat.div_add_mod n (Y n)
        have := Nat.mod_lt n hY_pos
        nlinarith
      have hremR : (n : ℝ) < (Y n : ℝ) * (((n / Y n : ℕ) : ℝ) + 1) := by exact_mod_cast hrem
      linarith
    have h2R : (2 : ℝ) ≤ ((n / Y n : ℕ) : ℝ) := by exact_mod_cast h2nY
    have hqR : (qp.1 : ℝ) ≤ 2 * ((n / Y n : ℕ) : ℝ) := by nlinarith
    exact_mod_cast hqR
  have hmul_lo : n < qp.1 * qp.2 := by
    have hpos1 : 0 < X (j + 1) := X_pos (j + 1)
    have hpos2 : 0 ≤ (n : ℝ) / X (j + 1) := div_nonneg (Nat.cast_nonneg n) hpos1.le
    have hprod : (n : ℝ) < (qp.1 : ℝ) * (qp.2 : ℝ) := by
      have hcancel : X (j + 1) * ((n : ℝ) / X (j + 1)) = (n : ℝ) :=
        mul_div_cancel₀ _ hpos1.ne'
      nlinarith
    exact_mod_cast hprod
  have hmul_hi : qp.1 * qp.2 ≤ 2 * n := by
    have hX2 : X (j + 2) = (121 / 100 : ℝ) * X j := by
      rw [X_succ (j + 1), X_succ j]; ring
    have hpos : 0 < X j := X_pos j
    have hcancel : X j * ((n : ℝ) / X j) = (n : ℝ) := mul_div_cancel₀ _ hpos.ne'
    have hprod : (qp.1 : ℝ) * (qp.2 : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : (qp.1 : ℝ) * (qp.2 : ℝ) ≤ X (j + 2) * ((n : ℝ) / X j) :=
        mul_le_mul hq_le_X2 hp_le (Nat.cast_nonneg _) (X_pos _).le
      rw [hX2, mul_assoc, hcancel] at h1
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hprod
  exact ⟨hqA.2, hpRaw.2, hq_gt_M, hq_le_2, hp_in_union.1.1, hp_in_union.1.2, hmul_lo, hmul_hi⟩

private lemma E_mid2_multiplicity_le_card {n t j p : ℕ} {U : Finset ℕ}
    (hj : j < J_min n) (hpB : p ∈ B_j n j)
    (hU_sub : U ⊆ Finset.Ioc (2 * n) (2 * n + t))
    (hsq : 2 * n + t < (Y n) ^ 2)
    (ht_ub : (t : ℝ) ≤ (18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))
    (hX_pow : (11 / 10 : ℝ) * ((n : ℝ) / (Y n : ℝ)) ≤ (n : ℝ) ^ ((36 : ℝ) / 100))
    (hn1 : 1 < n) :
    (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p ≤ (A_j j).card := by
  have hpRaw := B_j_subset_raw n j hpB
  simp only [B_j, Finset.mem_filter, Finset.mem_Ioc] at hpB
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hpRaw
  have hp : p.Prime := hpRaw.2
  have hYp : Y n < p := lt_of_le_of_lt (le_max_left _ _) hpB.1.1
  have hpsq : 2 * n + t < p ^ 2 := lt_of_lt_of_le hsq (Nat.pow_le_pow_left hYp.le 2)
  have hch_ne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hU_ne : ∏ u ∈ U, u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu => by
    have := Finset.mem_Ioc.mp (hU_sub hu); omega
  have hval_le : (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p ≤ t / p + 2 := by
    rw [Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply]
    have h1 : (Nat.choose (2 * n) n).factorization p ≤ 1 :=
      Nat.factorization_choose_le_one (by omega)
    have h2 : (∏ u ∈ U, u).factorization p ≤ t / p + 1 :=
      factorization_prod_U_le hp hU_sub hpsq
    omega
  have hA100 : (100 : ℝ) ≤ ((A_j j).card : ℝ) := by exact_mod_cast A_j_card_ge_100 j
  have hA_lo := (A_j_card_bounds j).1
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX1_le : X (j + 1) ≤ (n : ℝ) ^ ((36 : ℝ) / 100) := by
    rw [X_succ j]
    have hlt := lt_J_min_imp hj
    linarith
  have hlogX1_le : Real.log (X (j + 1)) ≤ (36 / 100 : ℝ) * Real.log (n : ℝ) := by
    calc Real.log (X (j + 1)) ≤ Real.log ((n : ℝ) ^ ((36 : ℝ) / 100)) :=
          Real.log_le_log (X_pos _) hX1_le
      _ = (36 / 100 : ℝ) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  have hlogX1_pos : 0 < Real.log (X (j + 1)) :=
    lt_of_lt_of_le (by norm_num) (log_ge_twenty_of_ge_M0 (X_ge_M0 (j + 1)))
  have hX1_div : (100 / 36 : ℝ) * (X (j + 1) / Real.log (n : ℝ)) ≤
      X (j + 1) / Real.log (X (j + 1)) := by
    have h1 := div_le_div_of_nonneg_left (X_pos (j + 1)).le hlogX1_pos hlogX1_le
    have h2 : X (j + 1) / ((36 / 100 : ℝ) * Real.log (n : ℝ)) =
        (100 / 36 : ℝ) * (X (j + 1) / Real.log (n : ℝ)) := by ring
    linarith
  have hp_gt : (n : ℝ) / X (j + 1) < (p : ℝ) := by
    have h1 : (⌊(n : ℝ) / X (j + 1)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpRaw.1.1
    linarith [Nat.lt_floor_add_one ((n : ℝ) / X (j + 1))]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have htp_le : ((t / p : ℕ) : ℝ) ≤ (18 / 100 : ℝ) * (X (j + 1) / Real.log (n : ℝ)) := by
    have h1 : ((t / p : ℕ) : ℝ) ≤ (t : ℝ) / (p : ℝ) := Nat.cast_div_le
    have h2 : (t : ℝ) / (p : ℝ) ≤ (t : ℝ) / ((n : ℝ) / X (j + 1)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg t) (div_pos hn_pos (X_pos _)) hp_gt.le
    have h3 : (t : ℝ) / ((n : ℝ) / X (j + 1)) = (t : ℝ) * X (j + 1) / (n : ℝ) := by
      field_simp [(X_pos (j + 1)).ne']
    have h4 : (t : ℝ) * X (j + 1) / (n : ℝ) ≤
        ((18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) * X (j + 1) / (n : ℝ) := by
      have hXpos := (X_pos (j + 1)).le
      gcongr
    have h5 : ((18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) * X (j + 1) / (n : ℝ) =
        (18 / 100 : ℝ) * (X (j + 1) / Real.log (n : ℝ)) := by
      field_simp [hn_pos.ne']
    linarith
  have hvalR : ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ≤ ((A_j j).card : ℝ) := by
    have hcast : ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ≤
        ((t / p : ℕ) : ℝ) + 2 := by exact_mod_cast hval_le
    have h45 : (4 / 5 : ℝ) * ((A_j j).card : ℝ) ≥
        (4 / 5 : ℝ) * ((92 / 1000 : ℝ) * ((100 / 36 : ℝ) * (X (j + 1) / Real.log (n : ℝ)))) := by
      nlinarith
    have hpos_term : 0 ≤ X (j + 1) / Real.log (n : ℝ) := div_nonneg (X_pos _).le hlogn.le
    nlinarith
  exact_mod_cast hvalR

private lemma E_mid2_card_snd {n t p : ℕ} {U : Finset ℕ}
    (hp : p.Prime) (hp_lo : Y n < p) (hp_hi : p ≤ n / M_cut)
    (hY_pos : 0 < Y n) (hY_le : Y n ≤ n / M_cut)
    (hU_sub : U ⊆ Finset.Ioc (2 * n) (2 * n + t))
    (hsq : 2 * n + t < (Y n) ^ 2)
    (ht_ub : (t : ℝ) ≤ (18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))
    (hX_pow : (11 / 10 : ℝ) * ((n : ℝ) / (Y n : ℝ)) ≤ (n : ℝ) ^ ((36 : ℝ) / 100))
    (hn1 : 1 < n) :
    ((E_mid2 n U).filter (fun qp => qp.2 = p)).card =
      (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p := by
  have hp_mem : p ∈ (Finset.range (J_min n)).biUnion (B_j n) := by
    rw [B_j_biUnion_eq hY_pos hY_le]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_lo, hp_hi⟩, hp⟩
  rw [Finset.mem_biUnion] at hp_mem
  obtain ⟨j0, hj0_mem, hpB0⟩ := hp_mem
  have hj0 : j0 < J_min n := Finset.mem_range.mp hj0_mem
  have hfilt : (E_mid2 n U).filter (fun qp => qp.2 = p) =
      (E_j n U j0).filter (fun qp => qp.2 = p) := by
    ext qp
    simp only [E_mid2, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, _, hmem⟩, rfl⟩
      have hpBj := (cyclicPairing_mem hmem).2
      have hjeq : j = j0 := by
        by_contra hne
        exact Finset.disjoint_left.mp (B_j_disjoint hne) hpBj hpB0
      subst hjeq
      exact ⟨hmem, rfl⟩
    · rintro ⟨hmem, rfl⟩
      exact ⟨⟨j0, hj0, hmem⟩, rfl⟩
  rw [hfilt, E_j, cyclicPairing_card_snd (A_j_card_pos j0)]
  · simp [hpB0]
  · intro p' hp'
    exact E_mid2_multiplicity_le_card hj0 hp' hU_sub hsq ht_ub hX_pow hn1

private lemma E_mid2_card_fst_le {n t q : ℕ} {U : Finset ℕ}
    (hq : q.Prime) (hq_hi : q ≤ Y n)
    (hY_pos : 0 < Y n) (hU_sub : U ⊆ Finset.Ioc (2 * n) (2 * n + t))
    (hsq : 2 * n + t < (Y n) ^ 2)
    (ht_lb : (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t : ℝ))
    (ht_ub : (t : ℝ) ≤ (18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))
    (ht_div_Y : (100 : ℝ) ≤ (t : ℝ) / (Y n : ℝ))
    (hX_pow : (11 / 10 : ℝ) * ((n : ℝ) / (Y n : ℝ)) ≤ (n : ℝ) ^ ((36 : ℝ) / 100))
    (hY_M0 : (M0 : ℝ) ≤ (Y n : ℝ) / (11 / 10 : ℝ))
    (hn1 : 1 < n) :
    (((E_mid2 n U).filter (fun qp => qp.1 = q)).card : ℝ) ≤
      (71 / 100 : ℝ) * ((t : ℝ) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have htq_nonneg : 0 ≤ (t : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg t) hq_pos.le
  by_cases hex : ∃ j < J_min n, q ∈ A_j j
  · obtain ⟨j0, hj0, hqA0⟩ := hex
    have hfilt : (E_mid2 n U).filter (fun qp => qp.1 = q) =
        (E_j n U j0).filter (fun qp => qp.1 = q) := by
      ext qp
      simp only [E_mid2, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨j, _, hmem⟩, rfl⟩
        have hqAj := (cyclicPairing_mem hmem).1
        have hjeq : j = j0 := by
          by_contra hne
          exact Finset.disjoint_left.mp (A_j_disjoint hne) hqAj hqA0
        subst hjeq
        exact ⟨hmem, rfl⟩
      · rintro ⟨hmem, rfl⟩
        exact ⟨⟨j0, hj0, hmem⟩, rfl⟩
    rw [hfilt, E_j]
    have hcard_le := cyclicPairing_card_fst_le (A_j_card_pos j0)
      (fun p' hp' => E_mid2_multiplicity_le_card hj0 hp' hU_sub hsq ht_ub hX_pow hn1) q
    simp only [hqA0, ↓reduceIte] at hcard_le
    -- Bound `∑ p ∈ B_j n j0, e p`
    have hch_ne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hU_ne : ∏ u ∈ U, u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu => by
      have := Finset.mem_Ioc.mp (hU_sub hu); omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hsum_bound : ((∑ p ∈ B_j n j0,
        (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) ≤
        ((B_j n j0).card : ℝ) * ((t : ℝ) * X (j0 + 1) / (n : ℝ) + 2) := by
      rw [Nat.cast_sum]
      calc ∑ p ∈ B_j n j0, ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ)
        _ ≤ ∑ _p ∈ B_j n j0, ((t : ℝ) * X (j0 + 1) / (n : ℝ) + 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpRaw := B_j_subset_raw n j0 hp
            simp only [B_j, Finset.mem_filter, Finset.mem_Ioc] at hp
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hpRaw
            have hYp : Y n < p := lt_of_le_of_lt (le_max_left _ _) hp.1.1
            have hpsq : 2 * n + t < p ^ 2 := lt_of_lt_of_le hsq (Nat.pow_le_pow_left hYp.le 2)
            have hv : (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p ≤ t / p + 2 := by
              rw [Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply]
              have h1 : (Nat.choose (2 * n) n).factorization p ≤ 1 :=
                Nat.factorization_choose_le_one (by omega)
              have h2 := factorization_prod_U_le hpRaw.2 hU_sub hpsq
              omega
            have hp_gt : (n : ℝ) / X (j0 + 1) < (p : ℝ) := by
              have h1 : (⌊(n : ℝ) / X (j0 + 1)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpRaw.1.1
              linarith [Nat.lt_floor_add_one ((n : ℝ) / X (j0 + 1))]
            have hvR : ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ≤
                ((t / p : ℕ) : ℝ) + 2 := by exact_mod_cast hv
            have hdiv1 : ((t / p : ℕ) : ℝ) ≤ (t : ℝ) / (p : ℝ) := Nat.cast_div_le
            have hdiv2 : (t : ℝ) / (p : ℝ) ≤ (t : ℝ) / ((n : ℝ) / X (j0 + 1)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg t) (div_pos hn_pos (X_pos _)) hp_gt.le
            have hdiv3 : (t : ℝ) / ((n : ℝ) / X (j0 + 1)) = (t : ℝ) * X (j0 + 1) / (n : ℝ) := by
              field_simp [(X_pos (j0 + 1)).ne']
            linarith
        _ = ((B_j n j0).card : ℝ) * ((t : ℝ) * X (j0 + 1) / (n : ℝ) + 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    -- Bound `|B_j| / |A_j|`
    let y : ℝ := (n : ℝ) / X (j0 + 1)
    have hy_ge_M0 : (M0 : ℝ) ≤ y := by
      have hXj_lt : X j0 < (n : ℝ) / (Y n : ℝ) := lt_J_min_imp hj0
      have hYposR : (0 : ℝ) < (Y n : ℝ) := Nat.cast_pos.mpr hY_pos
      have h1 : (Y n : ℝ) < (n : ℝ) / X j0 := by
        rw [lt_div_iff₀ (X_pos j0)]
        rw [lt_div_iff₀ hYposR] at hXj_lt
        linarith
      have hy_eq : y = ((n : ℝ) / X j0) / (11 / 10 : ℝ) := by
        dsimp only [y]; rw [X_succ j0]; ring
      rw [hy_eq]
      have : (Y n : ℝ) / (11 / 10 : ℝ) ≤ ((n : ℝ) / X j0) / (11 / 10 : ℝ) := by linarith
      linarith
    have hB_ub : ((B_j n j0).card : ℝ) ≤ (103 / 1000 : ℝ) * (y / Real.log y) := by
      have hcard_sub : (B_j n j0).card ≤
          ((Finset.Ioc ⌊y⌋₊ ⌊(11 / 10 : ℝ) * y⌋₊).filter Nat.Prime).card := by
        have hrew : (11 / 10 : ℝ) * y = (n : ℝ) / X j0 := by
          dsimp only [y]; rw [X_succ j0]; field_simp [(X_pos j0).ne']
        rw [hrew]
        exact Finset.card_le_card (B_j_subset_raw n j0)
      exact le_trans (by exact_mod_cast hcard_sub) (card_primes_Ioc_ratio_bounds hy_ge_M0).2
    have hA_lo := (A_j_card_bounds j0).1
    have hA_pos : (0 : ℝ) < ((A_j j0).card : ℝ) := Nat.cast_pos.mpr (A_j_card_pos j0)
    have hX1_pos : 0 < X (j0 + 1) := X_pos (j0 + 1)
    have hlogX1_pos : 0 < Real.log (X (j0 + 1)) :=
      lt_of_lt_of_le (by norm_num) (log_ge_twenty_of_ge_M0 (X_ge_M0 (j0 + 1)))
    have hlogy_pos : 0 < Real.log y :=
      lt_of_lt_of_le (by norm_num) (log_ge_twenty_of_ge_M0 hy_ge_M0)
    have hX1_le : X (j0 + 1) ≤ (n : ℝ) ^ ((36 : ℝ) / 100) := by
      rw [X_succ j0]; linarith [lt_J_min_imp hj0]
    have hlogX1_le : Real.log (X (j0 + 1)) ≤ (36 / 100 : ℝ) * Real.log (n : ℝ) := by
      calc Real.log (X (j0 + 1)) ≤ Real.log ((n : ℝ) ^ ((36 : ℝ) / 100)) :=
            Real.log_le_log hX1_pos hX1_le
        _ = (36 / 100 : ℝ) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
    have hlogy_ge : (64 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log y := by
      dsimp only [y]
      rw [Real.log_div hn_pos.ne' hX1_pos.ne']
      linarith
    have hq_le_X2 : (q : ℝ) ≤ (11 / 10 : ℝ) * X (j0 + 1) := by
      simp only [A_j, Finset.mem_filter, Finset.mem_Ioc] at hqA0
      rw [← X_succ (j0 + 1)]
      exact le_trans (by exact_mod_cast hqA0.1.2) (Nat.floor_le (X_pos _).le)
    have hinv_X1 : 1 / X (j0 + 1) ≤ (11 / 10 : ℝ) / (q : ℝ) := by
      rw [div_le_div_iff₀ hX1_pos hq_pos]
      linarith
    have hratio_BA : ((B_j n j0).card : ℝ) / ((A_j j0).card : ℝ) ≤
        (103 / 92 : ℝ) * ((n : ℝ) / (X (j0 + 1) ^ 2)) * (Real.log (X (j0 + 1)) / Real.log y) := by
      have hden_pos : 0 < (92 / 1000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1))) := by positivity
      have h1 : ((B_j n j0).card : ℝ) / ((A_j j0).card : ℝ) ≤
          ((103 / 1000 : ℝ) * (y / Real.log y)) /
            ((92 / 1000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1)))) :=
        div_le_div₀ (by positivity) hB_ub hden_pos hA_lo
      have h2 : ((103 / 1000 : ℝ) * (y / Real.log y)) /
            ((92 / 1000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1)))) =
          (103 / 92 : ℝ) * ((n : ℝ) / (X (j0 + 1) ^ 2)) * (Real.log (X (j0 + 1)) / Real.log y) := by
        dsimp only [y]
        field_simp [hX1_pos.ne', hlogX1_pos.ne', hlogy_pos.ne']
      linarith
    -- Term 1: `(B_j / A_j) * (t * X1 / n) ≤ (103/92) * (11/10) * (9/16) * (t / q)`
    have hterm1 : (((B_j n j0).card : ℝ) / ((A_j j0).card : ℝ)) * ((t : ℝ) * X (j0 + 1) / (n : ℝ)) ≤
        (695 / 1000 : ℝ) * ((t : ℝ) / (q : ℝ)) := by
      have hlog_rat : Real.log (X (j0 + 1)) / Real.log y ≤ 9 / 16 := by
        rw [div_le_div_iff₀ hlogy_pos (by norm_num)]
        linarith
      have hstep1 : (((B_j n j0).card : ℝ) / ((A_j j0).card : ℝ)) * ((t : ℝ) * X (j0 + 1) / (n : ℝ)) ≤
          ((103 / 92 : ℝ) * ((n : ℝ) / (X (j0 + 1) ^ 2)) * (Real.log (X (j0 + 1)) / Real.log y)) *
            ((t : ℝ) * X (j0 + 1) / (n : ℝ)) := by
        gcongr
      have hsimp : ((103 / 92 : ℝ) * ((n : ℝ) / (X (j0 + 1) ^ 2)) *
            (Real.log (X (j0 + 1)) / Real.log y)) * ((t : ℝ) * X (j0 + 1) / (n : ℝ)) =
          (103 / 92 : ℝ) * (Real.log (X (j0 + 1)) / Real.log y) * (t : ℝ) * (1 / X (j0 + 1)) := by
        field_simp [hn_pos.ne', hX1_pos.ne']
      rw [hsimp] at hstep1
      have hstep2 : (103 / 92 : ℝ) * (Real.log (X (j0 + 1)) / Real.log y) * (t : ℝ) * (1 / X (j0 + 1)) ≤
          (103 / 92 : ℝ) * (9 / 16 : ℝ) * (t : ℝ) * ((11 / 10 : ℝ) / (q : ℝ)) := by
        gcongr
      have hrew : (103 / 92 : ℝ) * (9 / 16 : ℝ) * (t : ℝ) * ((11 / 10 : ℝ) / (q : ℝ)) =
          (10197 / 14720 : ℝ) * ((t : ℝ) / (q : ℝ)) := by ring
      linarith
    -- Term 2: `2 * (B_j / A_j) ≤ (1 / 200) * (t / q)`
    have hterm2 : 2 * (((B_j n j0).card : ℝ) / ((A_j j0).card : ℝ)) ≤
        (1 / 200 : ℝ) * ((t : ℝ) / (q : ℝ)) := by
      have hlog_self : Real.log (X (j0 + 1)) / X (j0 + 1) ≤ 1 / 10000 :=
        log_div_self_le_of_ge_M0 (X_ge_M0 (j0 + 1))
      have hny : (n : ℝ) / Real.log y ≤ (100 / 64 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
        have h1 := div_le_div_of_nonneg_left hn_pos.le (by positivity) hlogy_ge
        have h2 : (n : ℝ) / ((64 / 100 : ℝ) * Real.log (n : ℝ)) =
            (100 / 64 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
        linarith
      have hnl_t : (n : ℝ) / Real.log (n : ℝ) ≤ 7 * (t : ℝ) := by linarith
      have hrew : 2 * ((103 / 92 : ℝ) * ((n : ℝ) / (X (j0 + 1) ^ 2)) *
            (Real.log (X (j0 + 1)) / Real.log y)) =
          (206 / 92 : ℝ) * ((n : ℝ) / Real.log y) *
            (Real.log (X (j0 + 1)) / X (j0 + 1)) * (1 / X (j0 + 1)) := by
        field_simp [hX1_pos.ne', hlogy_pos.ne']
        ring
      have hstep : 2 * (((B_j n j0).card : ℝ) / ((A_j j0).card : ℝ)) ≤
          (206 / 92 : ℝ) * ((n : ℝ) / Real.log y) *
            (Real.log (X (j0 + 1)) / X (j0 + 1)) * (1 / X (j0 + 1)) := by
        linarith
      have hstep2 : (206 / 92 : ℝ) * ((n : ℝ) / Real.log y) *
            (Real.log (X (j0 + 1)) / X (j0 + 1)) * (1 / X (j0 + 1)) ≤
          (206 / 92 : ℝ) * ((100 / 64 : ℝ) * (7 * (t : ℝ))) * (1 / 10000 : ℝ) *
            ((11 / 10 : ℝ) / (q : ℝ)) := by
        have hny_t : (n : ℝ) / Real.log y ≤ (100 / 64 : ℝ) * (7 * (t : ℝ)) := by linarith
        gcongr
      have hrew2 : (206 / 92 : ℝ) * ((100 / 64 : ℝ) * (7 * (t : ℝ))) * (1 / 10000 : ℝ) *
            ((11 / 10 : ℝ) / (q : ℝ)) =
          (15862 / 5888000 : ℝ) * ((t : ℝ) / (q : ℝ)) := by ring
      linarith
    -- Term 3: `1 ≤ (1 / 200) * (t / q)`? Actually `1 ≤ (1 / 100) * (t / q)` since `t / Y ≥ 100`
    have hterm3 : (1 : ℝ) ≤ (1 / 200 : ℝ) * ((t : ℝ) / (q : ℝ)) + (1 / 200 : ℝ) * ((t : ℝ) / (q : ℝ)) := by
      have hqY : (q : ℝ) ≤ (Y n : ℝ) := by exact_mod_cast hq_hi
      have htq_ge : (100 : ℝ) ≤ (t : ℝ) / (q : ℝ) :=
        le_trans ht_div_Y (div_le_div_of_nonneg_left (Nat.cast_nonneg t) hq_pos hqY)
      linarith
    have hcard_R : (((cyclicPairing (A_j j0) (B_j n j0)
        (fun p => (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p)
        (A_j_card_pos j0)).filter (fun qp => qp.1 = q)).card : ℝ) ≤
        ((∑ p ∈ B_j n j0,
          (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) / ((A_j j0).card : ℝ) + 1 := by
      have h1 : (((cyclicPairing (A_j j0) (B_j n j0)
          (fun p => (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p)
          (A_j_card_pos j0)).filter (fun qp => qp.1 = q)).card : ℝ) ≤
          (((∑ p ∈ B_j n j0,
            (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p) / (A_j j0).card : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcard_le
      linarith [Nat.cast_div_le (m := ∑ p ∈ B_j n j0,
        (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p) (n := (A_j j0).card) (α := ℝ)]
    have hdiv_sum : ((∑ p ∈ B_j n j0,
        (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) / ((A_j j0).card : ℝ) ≤
        (((B_j n j0).card : ℝ) / ((A_j j0).card : ℝ)) * ((t : ℝ) * X (j0 + 1) / (n : ℝ)) +
        2 * (((B_j n j0).card : ℝ) / ((A_j j0).card : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right hsum_bound hA_pos.le
      linarith [show ((B_j n j0).card : ℝ) * ((t : ℝ) * X (j0 + 1) / (n : ℝ) + 2) / ((A_j j0).card : ℝ) =
        (((B_j n j0).card : ℝ) / ((A_j j0).card : ℝ)) * ((t : ℝ) * X (j0 + 1) / (n : ℝ)) +
        2 * (((B_j n j0).card : ℝ) / ((A_j j0).card : ℝ)) by ring]
    linarith
  · have hempty : (E_mid2 n U).filter (fun qp => qp.1 = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro qp hqp heq
      unfold E_mid2 at hqp
      rw [Finset.mem_biUnion] at hqp
      obtain ⟨j, hj, hmem⟩ := hqp
      exact hex ⟨j, Finset.mem_range.mp hj, heq ▸ (cyclicPairing_mem hmem).1⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### Section 8: Main Stage 3 Theorem (`exists_T_mid`) -/

private lemma tendsto_rpow_div_log (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ α / Real.log (n : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x ^ α := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) α)
  have hinv : Tendsto (fun x : ℝ => (Real.log x / x ^ α)⁻¹) atTop atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
  have hcomp := hinv.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n _
  simp [Function.comp_apply, inv_div]

private lemma eventually_Y_bounds :
    ∀ᶠ n : ℕ in atTop,
      100 ≤ n ∧ 0 < Y n ∧ 2 * M_cut < Y n ∧ (M0 : ℝ) ≤ (Y n : ℝ) / (11 / 10 : ℝ) ∧
      Y n ≤ n / M_cut ∧ 3 * n < (Y n) ^ 2 ∧ 2 * (n / Y n) < Y n ∧
      2 * M_cut ≤ 2 * (n / Y n) ∧ 2 ≤ n / Y n ∧
      (11 / 10 : ℝ) * ((n : ℝ) / (Y n : ℝ)) ≤ (n : ℝ) ^ ((36 : ℝ) / 100) := by
  have hY_rpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ((13 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 20)).comp tendsto_natCast_atTop_atTop
  have hY_ge_half : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) ≤ (Y n : ℝ) := by
    filter_upwards [hY_rpow.eventually (eventually_ge_atTop (2 : ℝ))] with n hn
    have hfl : (n : ℝ) ^ ((13 : ℝ) / 20) - 1 < (Y n : ℝ) := by
      unfold Y; linarith [Nat.lt_floor_add_one ((n : ℝ) ^ ((13 : ℝ) / 20))]
    linarith
  have hY_le_rpow : ∀ n : ℕ, (Y n : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := fun n =>
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hY_top : Tendsto (fun n : ℕ => (Y n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hY_ge_half (hY_rpow.const_mul_atTop (by norm_num))
  have h1 : ∀ᶠ n : ℕ in atTop,
      100 ≤ n ∧ 0 < Y n ∧ 2 * M_cut < Y n ∧ (M0 : ℝ) ≤ (Y n : ℝ) / (11 / 10 : ℝ) := by
    filter_upwards [eventually_ge_atTop 100,
      hY_top.eventually (eventually_gt_atTop (max (2 * (M_cut : ℝ) + 1) (2 * (M0 : ℝ) + 1)))]
      with n hn hY
    have hY1 : 2 * (M_cut : ℝ) + 1 < (Y n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hY
    have hY2 : 2 * (M0 : ℝ) + 1 < (Y n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hY
    refine ⟨hn, ?_, ?_, ?_⟩
    · have h1Y : 1 < Y n := by
        have : (1 : ℝ) < (Y n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M_cut]
        exact_mod_cast this
      omega
    · have : (2 * M_cut : ℝ) < (Y n : ℝ) := by linarith
      exact_mod_cast this
    · linarith
  have hp_035 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((7 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp tendsto_natCast_atTop_atTop
  have hp_030 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp tendsto_natCast_atTop_atTop
  have hp_001 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1, hY_ge_half,
    hp_035.eventually (eventually_gt_atTop (4 * (M_cut : ℝ) + 10)),
    hp_030.eventually (eventually_gt_atTop (20 : ℝ)),
    hp_001.eventually (eventually_gt_atTop (3 : ℝ))] with n hn1 hYh h35 h30 h01
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY_posR : (0 : ℝ) < (Y n : ℝ) := Nat.cast_pos.mpr hn1.2.1
  have hY_le := hY_le_rpow n
  have hmul_035 : (n : ℝ) ^ ((13 : ℝ) / 20) * (n : ℝ) ^ ((7 : ℝ) / 20) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hmul_030 : (n : ℝ) ^ ((13 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) =
      (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
    congr 1; norm_num
  have hmul_036 : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 100) =
      (n : ℝ) ^ ((36 : ℝ) / 100) := by
    rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hmul_065 : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((3 : ℝ) / 10) =
      (n : ℝ) ^ ((13 : ℝ) / 20) := by
    rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hdiv_Y_le : (n : ℝ) / (Y n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 20) := by
    rw [div_le_iff₀ hY_posR]
    have : (1 / 2 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) * (2 * (n : ℝ) ^ ((7 : ℝ) / 20)) = (n : ℝ) := by
      linarith
    nlinarith [Real.rpow_nonneg hn_pos.le ((7 : ℝ) / 20)]
  have hdiv_Y_ge : (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (n : ℝ) / (Y n : ℝ) := by
    rw [le_div_iff₀ hY_posR]
    nlinarith [Real.rpow_nonneg hn_pos.le ((7 : ℝ) / 20)]
  have hM_pos : 0 < M_cut := by have := M_cut_ge; omega
  refine ⟨hn1.1, hn1.2.1, hn1.2.2.1, hn1.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Nat.le_div_iff_mul_le hM_pos).mpr ?_
    have hR : (Y n : ℝ) * (M_cut : ℝ) ≤ (n : ℝ) := by
      have : (n : ℝ) ^ ((13 : ℝ) / 20) * (M_cut : ℝ) ≤
          (n : ℝ) ^ ((13 : ℝ) / 20) * (n : ℝ) ^ ((7 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hn_pos.le _)
      have : (Y n : ℝ) * (M_cut : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) * (M_cut : ℝ) :=
        mul_le_mul_of_nonneg_right hY_le (Nat.cast_nonneg _)
      linarith
    exact_mod_cast hR
  · have hsqR : 3 * (n : ℝ) < ((Y n : ℝ)) ^ 2 := by
      have hsq1 : (1 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10)) ≤ (Y n : ℝ) ^ 2 := by
        nlinarith [Real.rpow_nonneg hn_pos.le ((13 : ℝ) / 20)]
      nlinarith
    exact_mod_cast hsqR
  · have hR : 2 * ((n / Y n : ℕ) : ℝ) < (Y n : ℝ) := by
      have hcast : ((n / Y n : ℕ) : ℝ) ≤ (n : ℝ) / (Y n : ℝ) := Nat.cast_div_le
      have hstep : 4 * (n : ℝ) ^ ((7 : ℝ) / 20) < (1 / 2 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) := by
        have : (n : ℝ) ^ ((7 : ℝ) / 20) * 20 < (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((3 : ℝ) / 10) :=
          mul_lt_mul_of_pos_left h30 (Real.rpow_pos_of_pos hn_pos _)
        linarith
      linarith
    exact_mod_cast hR
  · have hge_R : (M_cut : ℝ) ≤ ((n / Y n : ℕ) : ℝ) := by
      have hrem : (n : ℝ) / (Y n : ℝ) - 1 < ((n / Y n : ℕ) : ℝ) := by
        have h1 : n < Y n * (n / Y n + 1) := by
          have := Nat.div_add_mod n (Y n); have := Nat.mod_lt n hn1.2.1; nlinarith
        have h1R : (n : ℝ) < (Y n : ℝ) * (((n / Y n : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hY_posR]; linarith
      linarith
    have hge_nat : M_cut ≤ n / Y n := by exact_mod_cast hge_R
    omega
  · have hge_R : (2 : ℝ) ≤ ((n / Y n : ℕ) : ℝ) := by
      have hrem : (n : ℝ) / (Y n : ℝ) - 1 < ((n / Y n : ℕ) : ℝ) := by
        have h1 : n < Y n * (n / Y n + 1) := by
          have := Nat.div_add_mod n (Y n); have := Nat.mod_lt n hn1.2.1; nlinarith
        have h1R : (n : ℝ) < (Y n : ℝ) * (((n / Y n : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hY_posR]; linarith
      linarith [Nat.cast_nonneg (α := ℝ) M_cut]
    exact_mod_cast hge_R
  · have h1 : (11 / 10 : ℝ) * ((n : ℝ) / (Y n : ℝ)) ≤ (22 / 10 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) := by
      linarith
    have h2 : (22 / 10 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤
        (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 100) := by
      nlinarith [Real.rpow_nonneg hn_pos.le ((7 : ℝ) / 20)]
    linarith

private lemma eventually_t_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 100)
    (t : ℕ → ℕ)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 (C0 + ε))) :
    ∀ᶠ n : ℕ in atTop,
      (99 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) ∧
      (t n : ℝ) ≤ (101 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) ∧
      (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) ∧
      (t n : ℝ) ≤ (18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ∧
      t n ≤ n ∧
      (100 : ℝ) ≤ (t n : ℝ) / (Y n : ℝ) ∧
      (M_cut : ℝ) ≤ (1 / 1000 : ℝ) * (C0 / (2 * (M_cut : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)) := by
  have ht_lo := ht.eventually (lt_mem_nhds (by linarith [C0_pos] :
    (99 / 100 : ℝ) * (C0 + ε) < C0 + ε))
  have ht_hi := ht.eventually (gt_mem_nhds (by linarith [C0_pos] :
    C0 + ε < (101 / 100 : ℝ) * (C0 + ε)))
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hn_log : Tendsto (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    simpa using tendsto_rpow_div_log 1 zero_lt_one
  have h035_log : Tendsto (fun n : ℕ => (n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ)) atTop atTop :=
    tendsto_rpow_div_log (7 / 20) (by norm_num)
  filter_upwards [eventually_Y_bounds, ht_lo, ht_hi,
    hlog_top.eventually (eventually_ge_atTop (1 : ℝ)),
    hn_log.eventually (eventually_ge_atTop (2000 * (M_cut : ℝ) ^ 2 / C0 + 1)),
    h035_log.eventually (eventually_ge_atTop (700 : ℝ))] with n hYb hlo hhi hlog1 hnl h35l
  have hn100 : 100 ≤ n := hYb.1
  have hY_pos : 0 < Y n := hYb.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
  rw [lt_div_iff₀ hden_pos] at hlo
  rw [div_lt_iff₀ hden_pos] at hhi
  have hC0_lo : (1 / 7 : ℝ) ≤ (99 / 100 : ℝ) * (C0 + ε) := by
    unfold C0; linarith
  have hC0_hi : (101 / 100 : ℝ) * (C0 + ε) ≤ 18 / 100 := by
    unfold C0; linarith
  have ht17 : (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) := by nlinarith
  have ht18 : (t n : ℝ) ≤ (18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by nlinarith
  have htn : t n ≤ n := by
    have hdiv_le : (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) := div_le_self hn_pos.le hlog1
    have hR : (t n : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hR
  have htY : (100 : ℝ) ≤ (t n : ℝ) / (Y n : ℝ) := by
    have hY_posR : (0 : ℝ) < (Y n : ℝ) := Nat.cast_pos.mpr hY_pos
    have hY_le : (Y n : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hmul : (n : ℝ) ^ ((13 : ℝ) / 20) * (n : ℝ) ^ ((7 : ℝ) / 20) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h1 : (n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ) ≤
        ((n : ℝ) / Real.log (n : ℝ)) / (Y n : ℝ) := by
      rw [le_div_iff₀ hY_posR]
      have hstep : (n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ) * (Y n : ℝ) ≤
          (n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_left hY_le (div_nonneg (Real.rpow_nonneg hn_pos.le _) hlog_pos.le)
      have hrew : (n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) =
          (n : ℝ) / Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, mul_comm, hmul]
      linarith
    have h2 := div_le_div_of_nonneg_right ht17 hY_posR.le
    rw [mul_div_assoc] at h2
    linarith
  have hMerr : (M_cut : ℝ) ≤
      (1 / 1000 : ℝ) * (C0 / (2 * (M_cut : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)) := by
    have hM1000 : (1000 : ℝ) ≤ (M_cut : ℝ) := by exact_mod_cast M_cut_ge
    have hM_pos : (0 : ℝ) < (M_cut : ℝ) := by linarith
    have hpos_coeff : 0 < (1 / 1000 : ℝ) * (C0 / (2 * (M_cut : ℝ))) := by positivity [C0_pos]
    have hstep : (1 / 1000 : ℝ) * (C0 / (2 * (M_cut : ℝ))) * (2000 * (M_cut : ℝ) ^ 2 / C0) =
        (M_cut : ℝ) := by
      field_simp [hM_pos.ne', C0_pos.ne']
      ring
    nlinarith
  exact ⟨hlo.le, hhi.le, ht17, ht18, htn, htY, hMerr⟩

private lemma exists_T_mid_at_margin {ε : ℝ} {n tn q : ℕ} {Un : Finset ℕ}
    (hε0 : 0 < ε) (hq : q.Prime) (hq29 : 29 ≤ q) (hqY : q ≤ Y n)
    (hU_sub : Un ⊆ Finset.Ioc (2 * n) (2 * n + tn))
    (hU_mem : ∀ u ∈ Finset.Ioc (2 * n) (2 * n + tn),
      (∀ p, p.Prime → p ∣ u → p ≤ n / M_cut) → u ∈ Un)
    (hn100 : 100 ≤ n) (hY_pos : 0 < Y n)
    (hY_M0 : (M0 : ℝ) ≤ (Y n : ℝ) / (11 / 10 : ℝ))
    (hY_le_div : Y n ≤ n / M_cut) (h3n_sq : 3 * n < (Y n) ^ 2)
    (h2nY_ge2 : 2 ≤ n / Y n)
    (hX_pow : (11 / 10 : ℝ) * ((n : ℝ) / (Y n : ℝ)) ≤ (n : ℝ) ^ ((36 : ℝ) / 100))
    (ht_lo : (99 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (tn : ℝ))
    (ht_hi : (tn : ℝ) ≤ (101 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)))
    (ht17 : (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (tn : ℝ))
    (ht18 : (tn : ℝ) ≤ (18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))
    (htn : tn ≤ n) (htY : (100 : ℝ) ≤ (tn : ℝ) / (Y n : ℝ))
    (hMerr : (M_cut : ℝ) ≤ (1 / 1000 : ℝ) * (C0 / (2 * (M_cut : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)))
    (hBk : ∀ k ∈ Finset.Icc 14 (M_cut - 1),
      ((B_k n k).card : ℝ) ≤ (101 / 100 : ℝ) *
        ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) * ((n : ℝ) / Real.log (n : ℝ)))
    (hUq : ∀ q ∈ (Finset.Icc 29 (4 * M_cut)).filter Nat.Prime,
      (99 / 100 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        ((∏ u ∈ Un, u).factorization q : ℝ)) :
    (((E_mid1 n).filter (fun qp => qp.1 = q)).card : ℝ) +
      (((E_mid2 n Un).filter (fun qp => qp.1 = q)).card : ℝ) +
      (1 / 5 : ℝ) * (tn : ℝ) / (q : ℝ) ≤ ((∏ u ∈ Un, u).factorization q : ℝ) := by
  have hn1 : 1 < n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hsq : 2 * n + tn < (Y n) ^ 2 := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hqm1_posR : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq29
    linarith
  have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hlog_pos
  have hE1_bounds := E_mid1_card_fst_le hq hq29 hBk hMerr hlog_pos
  have hE2_bound := E_mid2_card_fst_le hq hqY hY_pos hU_sub hsq ht17 ht18 htY hX_pow hY_M0 hn1
  by_cases hqM : q ≤ M_cut
  · have hE2_zero : (E_mid2 n Un).filter (fun qp => qp.1 = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro qp hqp heq
      have := (E_mid2_mem_spec hY_pos hY_le_div h2nY_ge2 hqp).2.2.1
      omega
    have hE1 := hE1_bounds.1 hqM
    have hsup := hUq q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq29, by omega⟩, hq⟩)
    have hC0_le : C0 / ((q : ℝ) - 1) ≤ (C0 + ε) / ((q : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hqm1_posR.le
    have htq_le : (1 / 5 : ℝ) * (tn : ℝ) / (q : ℝ) ≤
        (202 / 1000 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
      have h1 : (tn : ℝ) / (q : ℝ) ≤ (tn : ℝ) / ((q : ℝ) - 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hqm1_posR (by linarith)
      have h2 : (tn : ℝ) / ((q : ℝ) - 1) ≤
          (101 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) / ((q : ℝ) - 1) :=
        div_le_div_of_nonneg_right ht_hi hqm1_posR.le
      have h3 : (1 / 5 : ℝ) * ((101 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) /
            ((q : ℝ) - 1)) =
          (202 / 1000 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
        ring
      have h4 : (1 / 5 : ℝ) * (tn : ℝ) / (q : ℝ) = (1 / 5 : ℝ) * ((tn : ℝ) / (q : ℝ)) := by ring
      linarith
    have hE1_le : (((E_mid1 n).filter (fun qp => qp.1 = q)).card : ℝ) ≤
        (78 / 100 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
      refine le_trans hE1 ?_
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC0_le (by norm_num : (0 : ℝ) ≤ 78 / 100)) hden_pos.le
      linarith
    have hnonneg : 0 ≤ ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
      positivity [C0_pos]
    rw [hE2_zero, Finset.card_empty, Nat.cast_zero, add_zero]
    linarith
  · by_cases hq4M : q ≤ 4 * M_cut
    · have hE1 := hE1_bounds.2 (by omega)
      have hsup := hUq q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq29, hq4M⟩, hq⟩)
      have hq_ratio : ((q : ℝ) / ((q : ℝ) - 1)) ≤ 1000 / 999 := by
        have hM : (1000 : ℝ) ≤ (M_cut : ℝ) := by exact_mod_cast M_cut_ge
        have hq1000 : (1000 : ℝ) ≤ (q : ℝ) := by
          have : (M_cut : ℝ) < (q : ℝ) := by exact_mod_cast (show M_cut < q by omega)
          linarith
        rw [div_le_div_iff₀ hqm1_posR (by norm_num)]
        linarith
      have hsup_tq : (98 / 100 : ℝ) * ((tn : ℝ) / (q : ℝ)) ≤
          ((∏ u ∈ Un, u).factorization q : ℝ) := by
        have h1 : (tn : ℝ) / (q : ℝ) ≤
            (101 / 100 : ℝ) * ((C0 + ε) / (q : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) := by
          have := div_le_div_of_nonneg_right ht_hi hq_posR.le
          linarith [show (101 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) / (q : ℝ) =
            (101 / 100 : ℝ) * ((C0 + ε) / (q : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) by ring]
        have h2 : (C0 + ε) / (q : ℝ) ≤ (C0 + ε) / ((q : ℝ) - 1) :=
          div_le_div_of_nonneg_left (by linarith [C0_pos]) hqm1_posR (by linarith)
        have h2' : (101 / 100 : ℝ) * ((C0 + ε) / (q : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ≤
            (101 / 100 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 101 / 100)) hden_pos.le
        have hnn : 0 ≤ ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
          positivity [C0_pos]
        linarith
      have hE1_tq : (((E_mid1 n).filter (fun qp => qp.1 = q)).card : ℝ) ≤
          (5 / 100 : ℝ) * ((tn : ℝ) / (q : ℝ)) := by
        have h1 : (C0 / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) ≤
            ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) := by
          have := div_le_div_of_nonneg_right (by linarith : C0 ≤ C0 + ε) hqm1_posR.le
          gcongr
        have h2 : ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) =
            ((q : ℝ) / ((q : ℝ) - 1)) * ((C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) / (q : ℝ)) := by
          field_simp [hq_posR.ne', hqm1_posR.ne']
        have h3 : (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) / (q : ℝ) ≤
            (100 / 99 : ℝ) * ((tn : ℝ) / (q : ℝ)) := by
          have := div_le_div_of_nonneg_right ht_lo hq_posR.le
          linarith [show (99 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) / (q : ℝ) =
            (99 / 100 : ℝ) * ((C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) / (q : ℝ)) by ring]
        have h4 : ((q : ℝ) / ((q : ℝ) - 1)) * ((C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) / (q : ℝ)) ≤
            (1000 / 999 : ℝ) * ((100 / 99 : ℝ) * ((tn : ℝ) / (q : ℝ))) := by
          have hnn : 0 ≤ (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) / (q : ℝ) := by
            positivity [C0_pos]
          exact mul_le_mul hq_ratio h3 hnn (by norm_num)
        have hnn_tq : 0 ≤ (tn : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hq_posR.le
        linarith
      have hrew : (1 / 5 : ℝ) * (tn : ℝ) / (q : ℝ) = (20 / 100 : ℝ) * ((tn : ℝ) / (q : ℝ)) := by
        ring
      have hnn_tq : 0 ≤ (tn : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hq_posR.le
      linarith
    · have hE1_zero : (E_mid1 n).filter (fun qp => qp.1 = q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro qp hqp heq
        have := (E_mid1_mem_spec hqp).2.2.2.1
        omega
      have hsup_nat : tn / q ≤ (∏ u ∈ Un, u).factorization q :=
        factorization_prod_U_ge_large_q hq (by omega) (le_trans hqY hY_le_div) htn
          hU_sub hU_mem
      have hsup_R : (99 / 100 : ℝ) * ((tn : ℝ) / (q : ℝ)) ≤
          ((∏ u ∈ Un, u).factorization q : ℝ) := by
        have h1 : (tn : ℝ) / (q : ℝ) - 1 < ((tn / q : ℕ) : ℝ) := by
          have hrem : tn < q * (tn / q + 1) := by
            have := Nat.div_add_mod tn q; have := Nat.mod_lt tn hq.pos; nlinarith
          have hremR : (tn : ℝ) < (q : ℝ) * (((tn / q : ℕ) : ℝ) + 1) := by exact_mod_cast hrem
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hq_posR]; linarith
        have hqY_R : (q : ℝ) ≤ (Y n : ℝ) := by exact_mod_cast hqY
        have htq100 : (100 : ℝ) ≤ (tn : ℝ) / (q : ℝ) :=
          le_trans htY (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq_posR hqY_R)
        have h2 : ((tn / q : ℕ) : ℝ) ≤ ((∏ u ∈ Un, u).factorization q : ℝ) := by
          exact_mod_cast hsup_nat
        linarith
      rw [hE1_zero, Finset.card_empty, Nat.cast_zero, zero_add]
      have hrew : (1 / 5 : ℝ) * (tn : ℝ) / (q : ℝ) = (20 / 100 : ℝ) * ((tn : ℝ) / (q : ℝ)) := by
        ring
      have hnn_tq : 0 ≤ (tn : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hq_posR.le
      linarith

private lemma exists_T_mid_at {ε : ℝ} {n tn : ℕ} {Un : Finset ℕ}
    (hε0 : 0 < ε)
    (hU_sub : Un ⊆ Finset.Ioc (2 * n) (2 * n + tn))
    (hU_smooth : ∀ u ∈ Un, ∀ p, p.Prime → p ∣ u → p ≤ n / M_cut)
    (hU_mem : ∀ u ∈ Finset.Ioc (2 * n) (2 * n + tn),
      (∀ p, p.Prime → p ∣ u → p ≤ n / M_cut) → u ∈ Un)
    (hn100 : 100 ≤ n) (hY_pos : 0 < Y n) (h2M_lt_Y : 2 * M_cut < Y n)
    (hY_M0 : (M0 : ℝ) ≤ (Y n : ℝ) / (11 / 10 : ℝ))
    (hY_le_div : Y n ≤ n / M_cut) (h3n_sq : 3 * n < (Y n) ^ 2)
    (h2nY_lt_Y : 2 * (n / Y n) < Y n) (h2M_le_2nY : 2 * M_cut ≤ 2 * (n / Y n))
    (h2nY_ge2 : 2 ≤ n / Y n)
    (hX_pow : (11 / 10 : ℝ) * ((n : ℝ) / (Y n : ℝ)) ≤ (n : ℝ) ^ ((36 : ℝ) / 100))
    (ht_lo : (99 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (tn : ℝ))
    (ht_hi : (tn : ℝ) ≤ (101 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)))
    (ht17 : (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (tn : ℝ))
    (ht18 : (tn : ℝ) ≤ (18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))
    (htn : tn ≤ n) (htY : (100 : ℝ) ≤ (tn : ℝ) / (Y n : ℝ))
    (hMerr : (M_cut : ℝ) ≤ (1 / 1000 : ℝ) * (C0 / (2 * (M_cut : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)))
    (hBk : ∀ k ∈ Finset.Icc 14 (M_cut - 1),
      ((B_k n k).card : ℝ) ≤ (101 / 100 : ℝ) *
        ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) * ((n : ℝ) / Real.log (n : ℝ)))
    (hUq : ∀ q ∈ (Finset.Icc 29 (4 * M_cut)).filter Nat.Prime,
      (99 / 100 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        ((∏ u ∈ Un, u).factorization q : ℝ)) :
    ∃ T_mid : Finset ℕ,
      T_mid ⊆ Finset.Ioc n (2 * n) ∧
      (∀ b ∈ T_mid, ∃ q p, q.Prime ∧ p.Prime ∧ 29 ≤ q ∧ q < Y n ∧
        Y n < p ∧ p ≤ n / 14 ∧ b = q * p) ∧
      (∀ p, p.Prime → Y n < p → p ≤ n / 14 →
        (∏ b ∈ T_mid, b).factorization p =
          (Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization p) ∧
      (∀ p, p.Prime → (p ≤ 23 ∨ n / 14 < p) →
        (∏ b ∈ T_mid, b).factorization p = 0) ∧
      (∀ q, q.Prime → 2 * (n / Y n) < q → q ≤ Y n →
        (∏ b ∈ T_mid, b).factorization q = 0) ∧
      (∀ q, q.Prime → 29 ≤ q → q ≤ Y n →
        (∏ b ∈ T_mid, b).factorization q ≤
          (Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q ∧
        ⌊(1 / 5 : ℝ) * (tn : ℝ) / (q : ℝ)⌋₊ ≤
          (Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q -
            (∏ b ∈ T_mid, b).factorization q) := by
  have hn1 : 1 < n := by omega
  have hsq : 2 * n + tn < (Y n) ^ 2 := by omega
  let E_mid : Finset (ℕ × ℕ) := E_mid1 n ∪ E_mid2 n Un
  let T_mid : Finset ℕ := E_mid.image (fun qp : ℕ × ℕ => qp.1 * qp.2)
  have hE_disj : Disjoint (E_mid1 n) (E_mid2 n Un) := by
    rw [Finset.disjoint_left]
    intro qp h1 h2
    have hgt := (E_mid1_mem_spec h1).2.2.2.2.1
    have hle := (E_mid2_mem_spec hY_pos hY_le_div h2nY_ge2 h2).2.2.2.2.2.1
    omega
  have hE_spec : ∀ qp ∈ E_mid,
      qp.1.Prime ∧ qp.2.Prime ∧ 29 ≤ qp.1 ∧ qp.1 < Y n ∧ Y n < qp.2 ∧ qp.2 ≤ n / 14 ∧
        n < qp.1 * qp.2 ∧ qp.1 * qp.2 ≤ 2 * n := by
    intro qp hqp
    rcases Finset.mem_union.mp hqp with h1 | h2
    · have ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h⟩ := E_mid1_mem_spec h1
      exact ⟨h1a, h1b, h1c, by omega, by omega, h1f, h1g, h1h⟩
    · have ⟨h2a, h2b, h2c, h2d, h2e, h2f, h2g, h2h⟩ :=
        E_mid2_mem_spec hY_pos hY_le_div h2nY_ge2 h2
      have hM : 1000 ≤ M_cut := M_cut_ge
      have hp14 : qp.2 ≤ n / 14 := le_trans h2f (Nat.div_le_div_left (by omega) (by omega))
      exact ⟨h2a, h2b, by omega, by omega, h2e, hp14, h2g, h2h⟩
  have hSemi := semiprime_image_spec E_mid (Y n) fun qp hqp => by
    have ⟨h1, h2, _, h4, h5, _, _, _⟩ := hE_spec qp hqp
    exact ⟨h1, h2, h4, h5⟩
  have hch_ne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hU_ne : ∏ u ∈ Un, u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu => by
    have := Finset.mem_Ioc.mp (hU_sub hu); omega
  refine ⟨T_mid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    simp only [T_mid, Finset.mem_image] at hb
    obtain ⟨qp, hqp, rfl⟩ := hb
    have ⟨_, _, _, _, _, _, hlo, hhi⟩ := hE_spec qp hqp
    exact Finset.mem_Ioc.mpr ⟨hlo, hhi⟩
  · intro b hb
    simp only [T_mid, Finset.mem_image] at hb
    obtain ⟨qp, hqp, rfl⟩ := hb
    have ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hE_spec qp hqp
    exact ⟨qp.1, qp.2, h1, h2, h3, h4, h5, h6, rfl⟩
  · intro p hp hp_lo hp_hi
    rw [hSemi.1 p hp hp_lo]
    have hfilt_union : E_mid.filter (fun qp => qp.2 = p) =
        (E_mid1 n).filter (fun qp => qp.2 = p) ∪ (E_mid2 n Un).filter (fun qp => qp.2 = p) := by
      ext qp; simp [E_mid, Finset.mem_union, Finset.mem_filter]; tauto
    have hfilt_disj : Disjoint ((E_mid1 n).filter (fun qp => qp.2 = p))
        ((E_mid2 n Un).filter (fun qp => qp.2 = p)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hE_disj
    rw [hfilt_union, Finset.card_union_of_disjoint hfilt_disj]
    by_cases hpM : p ≤ n / M_cut
    · have h1_zero : (E_mid1 n).filter (fun qp => qp.2 = p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro qp hqp heq
        have := (E_mid1_mem_spec hqp).2.2.2.2.1
        omega
      rw [h1_zero, Finset.card_empty, zero_add]
      exact E_mid2_card_snd hp hp_lo hpM hY_pos hY_le_div hU_sub hsq ht18 hX_pow hn1
    · have h2_zero : (E_mid2 n Un).filter (fun qp => qp.2 = p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro qp hqp heq
        have := (E_mid2_mem_spec hY_pos hY_le_div h2nY_ge2 hqp).2.2.2.2.2.1
        omega
      rw [h2_zero, Finset.card_empty, add_zero]
      have hpsq : 2 * n < p ^ 2 := by
        have : (Y n) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_lo.le 2
        omega
      rw [E_mid1_card_snd hp (by omega) hp_hi hpsq,
        Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply]
      have hU_zero : (∏ u ∈ Un, u).factorization p = 0 := by
        rw [Nat.factorization_prod (fun u hu => by have := Finset.mem_Ioc.mp (hU_sub hu); omega),
          Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun u hu => ?_
        refine Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
        have := hU_smooth u hu p hp hdvd
        omega
      omega
  · intro p hp hcase
    rcases hcase with h23 | h14
    · rw [hSemi.2.1 p hp (by have := M_cut_ge; omega)]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro qp hqp heq
      have := (hE_spec qp hqp).2.2.1
      omega
    · have hp_gt_Y : Y n < p := by
        have hM := M_cut_ge
        have : n / M_cut ≤ n / 14 := Nat.div_le_div_left (by omega) (by omega)
        omega
      rw [hSemi.1 p hp hp_gt_Y, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro qp hqp heq
      have := (hE_spec qp hqp).2.2.2.2.2.1
      omega
  · intro q hq hq_lo hq_hi
    by_cases hqY : q = Y n
    · exact hSemi.2.2 q hq hqY
    · rw [hSemi.2.1 q hq (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro qp hqp heq
      rcases Finset.mem_union.mp hqp with h1 | h2
      · have := (E_mid1_mem_spec h1).2.2.2.1
        omega
      · have := (E_mid2_mem_spec hY_pos hY_le_div h2nY_ge2 h2).2.2.2.1
        omega
  · intro q hq hq29 hqY
    have hRHS_ge_U : (∏ u ∈ Un, u).factorization q ≤
        (Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q := by
      rw [Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply]
      omega
    have hT_le_sum : (∏ b ∈ T_mid, b).factorization q ≤
        ((E_mid1 n).filter (fun qp => qp.1 = q)).card +
        ((E_mid2 n Un).filter (fun qp => qp.1 = q)).card := by
      by_cases hqeq : q = Y n
      · rw [hSemi.2.2 q hq hqeq]; exact Nat.zero_le _
      · rw [hSemi.2.1 q hq (by omega)]
        have hfilt_union : E_mid.filter (fun qp => qp.1 = q) =
            (E_mid1 n).filter (fun qp => qp.1 = q) ∪ (E_mid2 n Un).filter (fun qp => qp.1 = q) := by
          ext qp; simp [E_mid, Finset.mem_union, Finset.mem_filter]; tauto
        rw [hfilt_union]
        exact Finset.card_union_le _ _
    suffices hmarginR :
        ((∏ b ∈ T_mid, b).factorization q : ℝ) + (1 / 5 : ℝ) * (tn : ℝ) / (q : ℝ) ≤
          ((∏ u ∈ Un, u).factorization q : ℝ) by
      have hT_le_U : (∏ b ∈ T_mid, b).factorization q ≤ (∏ u ∈ Un, u).factorization q := by
        have hnonneg : 0 ≤ (1 / 5 : ℝ) * (tn : ℝ) / (q : ℝ) := by positivity
        have : ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤ ((∏ u ∈ Un, u).factorization q : ℝ) := by
          linarith
        exact_mod_cast this
      have hT_le_RHS : (∏ b ∈ T_mid, b).factorization q ≤
          (Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q :=
        le_trans hT_le_U hRHS_ge_U
      refine ⟨hT_le_RHS, ?_⟩
      refine Nat.floor_le_of_le ?_
      have hsub_cast : (((Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q -
            (∏ b ∈ T_mid, b).factorization q : ℕ) : ℝ) =
          ((Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q : ℝ) -
            ((∏ b ∈ T_mid, b).factorization q : ℝ) := Nat.cast_sub hT_le_RHS
      have hRHS_ge_UR : ((∏ u ∈ Un, u).factorization q : ℝ) ≤
          ((Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q : ℝ) := by exact_mod_cast hRHS_ge_U
      linarith
    have hT_le_sumR : ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤
        (((E_mid1 n).filter (fun qp => qp.1 = q)).card : ℝ) +
        (((E_mid2 n Un).filter (fun qp => qp.1 = q)).card : ℝ) := by exact_mod_cast hT_le_sum
    have hmarg := exists_T_mid_at_margin hε0 hq hq29 hqY hU_sub hU_mem hn100 hY_pos hY_M0
      hY_le_div h3n_sq h2nY_ge2 hX_pow ht_lo ht_hi ht17 ht18 htn htY hMerr hBk hUq
    linarith

/-- Main Stage 3 existence theorem: constructs the middle-prime semiprime set
`T_mid ⊆ Finset.Ioc n (2 * n)` canceling all primes `p ∈ (Y n, n / 14]` in
`Nat.choose (2 * n) n * ∏ u ∈ U n, u` while preserving at least
`⌊(1 / 5) * t n / q⌋₊` valuation margin on every prime `q ∈ [29, Y n]`. -/
theorem exists_T_mid {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 100)
    (t : ℕ → ℕ)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 (C0 + ε)))
    (U : ℕ → Finset ℕ)
    (hU_sub : ∀ n, U n ⊆ Finset.Ioc (2 * n) (2 * n + t n))
    (hU_smooth : ∀ n, ∀ u ∈ U n, ∀ p, p.Prime → p ∣ u → p ≤ n / M_cut)
    (hU_mem : ∀ n, ∀ u ∈ Finset.Ioc (2 * n) (2 * n + t n),
      (∀ p, p.Prime → p ∣ u → p ≤ n / M_cut) → u ∈ U n)
    (hU_small_q : ∀ q, q.Prime → 29 ≤ q → q ≤ 4 * M_cut →
      Tendsto (fun n : ℕ => ((∏ u ∈ U n, u).factorization q : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 ((C0 + ε) / ((q : ℝ) - 1)))) :
    ∀ᶠ n : ℕ in atTop, ∃ T_mid : Finset ℕ,
      T_mid ⊆ Finset.Ioc n (2 * n) ∧
      (∀ b ∈ T_mid, ∃ q p, q.Prime ∧ p.Prime ∧ 29 ≤ q ∧ q < Y n ∧
        Y n < p ∧ p ≤ n / 14 ∧ b = q * p) ∧
      (∀ p, p.Prime → Y n < p → p ≤ n / 14 →
        (∏ b ∈ T_mid, b).factorization p =
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization p) ∧
      (∀ p, p.Prime → (p ≤ 23 ∨ n / 14 < p) →
        (∏ b ∈ T_mid, b).factorization p = 0) ∧
      (∀ q, q.Prime → 2 * (n / Y n) < q → q ≤ Y n →
        (∏ b ∈ T_mid, b).factorization q = 0) ∧
      (∀ q, q.Prime → 29 ≤ q → q ≤ Y n →
        (∏ b ∈ T_mid, b).factorization q ≤
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q ∧
        ⌊(1 / 5 : ℝ) * (t n : ℝ) / (q : ℝ)⌋₊ ≤
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q -
            (∏ b ∈ T_mid, b).factorization q) := by
  have h4 : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc 14 (M_cut - 1),
      ((B_k n k).card : ℝ) ≤ (101 / 100 : ℝ) *
        ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) * ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [Finset.eventually_all]
    intro k _
    have hlim := tendsto_B_k_card k
    have hc_pos : (0 : ℝ) < (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by positivity
    filter_upwards [eventually_gt_atTop 1,
      hlim.eventually (gt_mem_nhds (by linarith :
        (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) <
          (101 / 100 : ℝ) * ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)))))] with n hn hlt
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    rw [div_lt_iff₀ hden_pos] at hlt
    exact hlt.le
  have h5 : ∀ᶠ n : ℕ in atTop, ∀ q ∈ (Finset.Icc 29 (4 * M_cut)).filter Nat.Prime,
      (99 / 100 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        ((∏ u ∈ U n, u).factorization q : ℝ) := by
    rw [Finset.eventually_all]
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    have hlim := hU_small_q q hq.2 hq.1.1 hq.1.2
    have hqR : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1.1
      linarith
    have hc_pos : 0 < (C0 + ε) / ((q : ℝ) - 1) := div_pos (by linarith [C0_pos]) hqR
    filter_upwards [eventually_gt_atTop 1,
      hlim.eventually (lt_mem_nhds (by linarith :
        (99 / 100 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) < (C0 + ε) / ((q : ℝ) - 1)))] with n hn hlt
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    rw [lt_div_iff₀ hden_pos] at hlt
    exact hlt.le
  filter_upwards [eventually_Y_bounds, eventually_t_bounds hε0 hε1 t ht, h4, h5]
    with n hYb htb hBk hUq
  rcases hYb with ⟨hn100, hY_pos, h2M_lt_Y, hY_M0, hY_le_div, h3n_sq, h2nY_lt_Y, h2M_le_2nY,
    h2nY_ge2, hX_pow⟩
  rcases htb with ⟨ht_lo, ht_hi, ht17, ht18, htn, htY, hMerr⟩
  exact exists_T_mid_at hε0 (hU_sub n) (hU_smooth n) (hU_mem n)
    hn100 hY_pos h2M_lt_Y hY_M0 hY_le_div h3n_sq h2nY_lt_Y h2M_le_2nY h2nY_ge2 hX_pow
    ht_lo ht_hi ht17 ht18 htn htY hMerr hBk hUq

/-! ### Section 9: Sharp Two-Sided Stage 3 Profile (`exists_T_mid_profile`) -/

private lemma cyclicPairing_card_fst_ge {A B : Finset ℕ} {e : ℕ → ℕ} (hA : 0 < A.card)
    (he : ∀ p ∈ B, e p ≤ A.card) (q : ℕ) :
    (if q ∈ A then (∑ p ∈ B, e p) / A.card else 0) ≤
      ((cyclicPairing A B e hA).filter (fun qp => qp.1 = q)).card := by
  by_cases hqA : q ∈ A
  · simp only [hqA, ↓reduceIte]
    let Al := A.toList
    let L := B.toList.flatMap (fun x => List.replicate (e x) x)
    have hAl_len : Al.length = A.card := Finset.length_toList A
    have hAl : 0 < Al.length := by omega
    let f : Fin L.length → ℕ × ℕ := fun i =>
      (Al[i.1 % Al.length]'(Nat.mod_lt _ hAl), L[i.1]'i.2)
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 : Al[i.1 % Al.length]'(Nat.mod_lt _ hAl) = Al[j.1 % Al.length]'(Nat.mod_lt _ hAl) :=
        congrArg Prod.fst hij
      have h2 : L[i.1]'i.2 = L[j.1]'j.2 := congrArg Prod.snd hij
      have hmod : i.1 % Al.length = j.1 % Al.length :=
        (List.Nodup.getElem_inj_iff (Finset.nodup_toList A)).mp h1
      have hmem : L[i.1]'i.2 ∈ B :=
        (Finset.mem_toList).mp (flatMap_replicate_mem B.toList e (List.getElem_mem _))
      have hleA : e (L[i.1]'i.2) ≤ Al.length := by rw [hAl_len]; exact he _ hmem
      rcases le_total i.1 j.1 with hle | hle
      · have hdiff : j.1 - i.1 < e L[i.1] :=
          flatMap_replicate_index_sub_lt B.toList (Finset.nodup_toList B) e i.1 j.1 i.2 j.2 hle h2
        have hdiv_i := Nat.div_add_mod i.1 Al.length
        have hdiv_j := Nat.div_add_mod j.1 Al.length
        have hq : i.1 / Al.length = j.1 / Al.length := by
          by_contra hne
          have hlt : i.1 / Al.length + 1 ≤ j.1 / Al.length := by
            have : i.1 / Al.length ≤ j.1 / Al.length := Nat.div_le_div_right hle
            omega
          have hstep : Al.length * (i.1 / Al.length + 1) ≤ Al.length * (j.1 / Al.length) :=
            Nat.mul_le_mul_left Al.length hlt
          rw [Nat.mul_add, mul_one] at hstep
          omega
        ext; rw [hq] at hdiv_i; omega
      · have hdiff : i.1 - j.1 < e L[j.1] :=
          flatMap_replicate_index_sub_lt B.toList (Finset.nodup_toList B) e j.1 i.1 j.2 i.2 hle h2.symm
        rw [← h2] at hdiff
        have hdiv_i := Nat.div_add_mod i.1 Al.length
        have hdiv_j := Nat.div_add_mod j.1 Al.length
        have hq : j.1 / Al.length = i.1 / Al.length := by
          by_contra hne
          have hlt : j.1 / Al.length + 1 ≤ i.1 / Al.length := by
            have : j.1 / Al.length ≤ i.1 / Al.length := Nat.div_le_div_right hle
            omega
          have hstep : Al.length * (j.1 / Al.length + 1) ≤ Al.length * (i.1 / Al.length) :=
            Nat.mul_le_mul_left Al.length hlt
          rw [Nat.mul_add, mul_one] at hstep
          omega
        ext; rw [hq] at hdiv_j; omega
    obtain ⟨r, hr, hAlr⟩ := List.getElem_of_mem ((Finset.mem_toList).mpr hqA)
    have hr' : r < Al.length := hr
    have hAlr' : Al[r] = q := hAlr
    let g : Fin (L.length / Al.length) → Fin L.length := fun k =>
      ⟨k.1 * Al.length + r, by
        have hk1 : k.1 + 1 ≤ L.length / Al.length := k.2
        have hmul : (k.1 + 1) * Al.length ≤ L.length :=
          (Nat.le_div_iff_mul_le hAl).mp hk1
        rw [add_mul, one_mul] at hmul
        omega⟩
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ hk
      have hval : k₁.1 * Al.length + r = k₂.1 * Al.length + r := congrArg Fin.val hk
      have hmul : k₁.1 * Al.length = k₂.1 * Al.length := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hAl hmul)
    have hsub : (Finset.univ : Finset (Fin (L.length / Al.length))).image (f ∘ g) ⊆
        (cyclicPairing A B e hA).filter (fun qp => qp.1 = q) := by
      intro qp hqp
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply] at hqp
      obtain ⟨k, rfl⟩ := hqp
      simp only [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold cyclicPairing
        exact Finset.mem_image.mpr ⟨g k, Finset.mem_univ _, rfl⟩
      · dsimp only [f, g]
        have hmod : (k.1 * Al.length + r) % Al.length = r := by
          rw [Nat.mul_add_mod_of_lt hr']
        simp only [hmod]
        exact hAlr'
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (hf_inj.comp hg_inj), Finset.card_fin,
      hAl_len, flatMap_replicate_length] at hcard
    exact hcard
  · simp only [hqA, ↓reduceIte, Nat.zero_le]

private lemma log_eleven_tenths_bounds :
    (9530 / 100000 : ℝ) ≤ Real.log (11 / 10 : ℝ) ∧
    Real.log (11 / 10 : ℝ) ≤ (9532 / 100000 : ℝ) := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have hb := Real.exp_bound (x := (9530 / 100000 : ℝ)) (n := 4) (by norm_num) (by decide)
    rw [abs_le] at hb
    have hsum : (∑ m ∈ Finset.range 4, (9530 / 100000 : ℝ) ^ m / (m.factorial : ℝ)) +
        |(9530 / 100000 : ℝ)| ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℝ))) ≤
        11 / 10 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [hb.2]
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have hb := Real.exp_bound (x := (9532 / 100000 : ℝ)) (n := 4) (by norm_num) (by decide)
    rw [abs_le] at hb
    have hsum : (11 / 10 : ℝ) ≤
        (∑ m ∈ Finset.range 4, (9532 / 100000 : ℝ) ^ m / (m.factorial : ℝ)) -
        |(9532 / 100000 : ℝ)| ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℝ))) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [hb.1]

private lemma exists_M1 :
    ∃ M : ℕ, 10 ^ 8 ≤ M ∧ Real.exp 10000 ≤ (M : ℝ) ∧
      ∀ x : ℝ, (M : ℝ) ≤ x →
        (99999 / 100000 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
        (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (100001 / 100000 : ℝ) * (x / Real.log x) := by
  have hpnt : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact (div_pos (by linarith) (Real.log_pos hx)).ne')).mp
      Erdos390PNT.primeCounting_real_isEquivalent
  have h1 : ∀ᶠ x : ℝ in atTop,
      (99999 / 100000 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < (100001 / 100000 : ℝ) :=
    (hpnt.eventually (lt_mem_nhds (by norm_num : (99999 / 100000 : ℝ) < 1))).and
      (hpnt.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 100001 / 100000)))
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp h1
  obtain ⟨M, hM⟩ := exists_nat_ge (max (max X0 (10 ^ 8 : ℝ)) (Real.exp 10000))
  refine ⟨M, ?_, ?_, ?_⟩
  · have h : (10 ^ 8 : ℝ) ≤ (M : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    exact_mod_cast h
  · exact le_trans (le_max_right _ _) hM
  · intro x hx
    have hX : X0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hM.trans hx)
    have hx8 : (10 ^ 8 : ℝ) ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hM.trans hx)
    have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos (by linarith))
    have ⟨hlo, hhi⟩ := hX0 x hX
    rw [lt_div_iff₀ hpos] at hlo
    rw [div_lt_iff₀ hpos] at hhi
    exact ⟨hlo.le, hhi.le⟩

/-- High-precision PNT threshold `M1` where `π(⌊x⌋₊) ∈ [1 - 10⁻⁵, 1 + 10⁻⁵] * x / log x`. -/
private noncomputable def M1 : ℕ := Classical.choose exists_M1

private lemma M1_spec :
    10 ^ 8 ≤ M1 ∧ Real.exp 10000 ≤ (M1 : ℝ) ∧
      ∀ x : ℝ, (M1 : ℝ) ≤ x →
        (99999 / 100000 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
        (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (100001 / 100000 : ℝ) * (x / Real.log x) :=
  Classical.choose_spec exists_M1

private lemma log_ge_10000_of_ge_M1 {x : ℝ} (hx : (M1 : ℝ) ≤ x) : 10000 ≤ Real.log x := by
  have hexp : Real.exp 10000 ≤ x := M1_spec.2.1.trans hx
  calc (10000 : ℝ) = Real.log (Real.exp 10000) := (Real.log_exp 10000).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 10000) hexp

private lemma card_primes_Ioc_ratio_tight {x : ℝ} (hx : (M1 : ℝ) ≤ x) :
    (9996 / 100000 : ℝ) * (x / Real.log x) ≤
      (((Finset.Ioc ⌊x⌋₊ ⌊(11 / 10 : ℝ) * x⌋₊).filter Nat.Prime).card : ℝ) ∧
    (((Finset.Ioc ⌊x⌋₊ ⌊(11 / 10 : ℝ) * x⌋₊).filter Nat.Prime).card : ℝ) ≤
      (10003 / 100000 : ℝ) * (x / Real.log x) := by
  have hx8 : (10 ^ 8 : ℝ) ≤ x := le_trans (by exact_mod_cast M1_spec.1) hx
  have hxpos : 0 < x := by linarith
  have hrx : (M1 : ℝ) ≤ (11 / 10 : ℝ) * x := by linarith
  have hfl : ⌊x⌋₊ ≤ ⌊(11 / 10 : ℝ) * x⌋₊ := Nat.floor_mono (by linarith)
  have hpc_mono : Nat.primeCounting ⌊x⌋₊ ≤ Nat.primeCounting ⌊(11 / 10 : ℝ) * x⌋₊ :=
    Nat.monotone_primeCounting hfl
  rw [card_primes_Ioc_eq_sub hfl, Nat.cast_sub hpc_mono]
  have ⟨hlo1, hhi1⟩ := M1_spec.2.2 x hx
  have ⟨hlo2, hhi2⟩ := M1_spec.2.2 ((11 / 10 : ℝ) * x) hrx
  have hlog10k : 10000 ≤ Real.log x := log_ge_10000_of_ge_M1 hx
  have hlogpos : 0 < Real.log x := by linarith
  have hlogr : Real.log ((11 / 10 : ℝ) * x) ≤ (100001 / 100000 : ℝ) * Real.log x := by
    rw [Real.log_mul (by norm_num) hxpos.ne']
    have h11 : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by linarith [log_eleven_tenths_bounds.2]
    linarith
  have hlog_ge : Real.log x ≤ Real.log ((11 / 10 : ℝ) * x) :=
    Real.log_le_log hxpos (by linarith)
  have hlogr_pos : 0 < Real.log ((11 / 10 : ℝ) * x) := lt_of_lt_of_le hlogpos hlog_ge
  have hdiv_ge : (11 / 10 : ℝ) * x / ((100001 / 100000 : ℝ) * Real.log x) ≤
      (11 / 10 : ℝ) * x / Real.log ((11 / 10 : ℝ) * x) :=
    div_le_div_of_nonneg_left (by linarith) hlogr_pos hlogr
  have hdiv_le : (11 / 10 : ℝ) * x / Real.log ((11 / 10 : ℝ) * x) ≤
      (11 / 10 : ℝ) * x / Real.log x :=
    div_le_div_of_nonneg_left (by linarith) hlogpos hlog_ge
  have hqpos : 0 < x / Real.log x := div_pos hxpos hlogpos
  have hrew : (11 / 10 : ℝ) * x / ((100001 / 100000 : ℝ) * Real.log x) =
      (110000 / 100001 : ℝ) * (x / Real.log x) := by ring
  have hrew2 : (11 / 10 : ℝ) * x / Real.log x = (11 / 10 : ℝ) * (x / Real.log x) := by ring
  rw [hrew] at hdiv_ge
  rw [hrew2] at hdiv_le
  have hnum_lo : (9996 / 100000 : ℝ) ≤
      (99999 / 100000 : ℝ) * (110000 / 100001 : ℝ) - (100001 / 100000 : ℝ) := by norm_num
  have hnum_hi : (100001 / 100000 : ℝ) * (11 / 10 : ℝ) - (99999 / 100000 : ℝ) ≤
      (10003 / 100000 : ℝ) := by norm_num
  constructor
  · have hstep := mul_le_mul_of_nonneg_right hnum_lo hqpos.le
    nlinarith
  · have hstep := mul_le_mul_of_nonneg_right hnum_hi hqpos.le
    nlinarith

private lemma abel_sum_Ico (f g : ℕ → ℝ) (a b : ℕ) (hab : a + 1 ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) * g (k + 1) =
      f b * g b - f a * g (a + 1) +
        ∑ k ∈ Finset.Ico (a + 1) b, f k * (g k - g (k + 1)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hbase : b = a
    · subst hbase
      simp
      ring
    · have hab' : a + 1 ≤ b := by omega
      rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top hab', ih hab']
      ring

private lemma sum_inv_succ_Ico_bounds (a b : ℕ) (ha : 1 ≤ a) (hab : a + 1 ≤ b) :
    Real.log (((b : ℝ) + 1) / ((a : ℝ) + 2)) ≤
      ∑ k ∈ Finset.Ico (a + 1) b, (1 : ℝ) / ((k : ℝ) + 1) ∧
    ∑ k ∈ Finset.Ico (a + 1) b, (1 : ℝ) / ((k : ℝ) + 1) ≤
      Real.log ((b : ℝ) / ((a : ℝ) + 1)) := by
  have htele : ∀ c : ℕ, a + 1 ≤ c →
      Real.log (((c : ℝ) + 1) / ((a : ℝ) + 2)) ≤
        ∑ k ∈ Finset.Ico (a + 1) c, (1 : ℝ) / ((k : ℝ) + 1) ∧
      ∑ k ∈ Finset.Ico (a + 1) c, (1 : ℝ) / ((k : ℝ) + 1) ≤
        Real.log ((c : ℝ) / ((a : ℝ) + 1)) := by
    intro c hc
    induction c with
    | zero => omega
    | succ c ih =>
      by_cases hbase : c = a
      · subst c
        simp only [Finset.Ico_self, Finset.sum_empty]
        have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        have ha2 : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have h1 : (((a : ℝ) + 1) + 1) / ((a : ℝ) + 2) = 1 := by field_simp [ha2.ne']; ring
        have h2 : ((a : ℝ) + 1) / ((a : ℝ) + 1) = 1 := div_self ha1.ne'
        push_cast
        rw [h1, h2, Real.log_one]
        exact ⟨le_rfl, le_rfl⟩
      · have hac : a + 1 ≤ c := by omega
        obtain ⟨ih_lo, ih_hi⟩ := ih hac
        rw [Finset.sum_Ico_succ_top hac]
        have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
        have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by linarith
        have hc2_pos : (0 : ℝ) < (c : ℝ) + 2 := by linarith
        have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        have ha2_pos : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have hstep_lo : Real.log (((c : ℝ) + 2) / ((c : ℝ) + 1)) ≤ 1 / ((c : ℝ) + 1) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hc2_pos hc1_pos)
          have hrew : ((c : ℝ) + 2) / ((c : ℝ) + 1) - 1 = 1 / ((c : ℝ) + 1) := by
            field_simp [hc1_pos.ne']; ring
          linarith
        have hstep_hi : 1 / ((c : ℝ) + 1) ≤ Real.log (((c : ℝ) + 1) / (c : ℝ)) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hc_pos hc1_pos)
          have hneg : Real.log ((c : ℝ) / ((c : ℝ) + 1)) = -Real.log (((c : ℝ) + 1) / (c : ℝ)) := by
            rw [← Real.log_inv, inv_div]
          have hrew : (c : ℝ) / ((c : ℝ) + 1) - 1 = -(1 / ((c : ℝ) + 1)) := by
            field_simp [hc1_pos.ne']; ring
          linarith
        have hlog_add1 : Real.log ((((c + 1 : ℕ) : ℝ) + 1) / ((a : ℝ) + 2)) =
            Real.log (((c : ℝ) + 1) / ((a : ℝ) + 2)) + Real.log (((c : ℝ) + 2) / ((c : ℝ) + 1)) := by
          push_cast
          rw [← Real.log_mul (div_pos hc1_pos ha2_pos).ne' (div_pos hc2_pos hc1_pos).ne']
          congr 1; field_simp [hc1_pos.ne', ha2_pos.ne']; ring
        have hlog_add2 : Real.log (((c + 1 : ℕ) : ℝ) / ((a : ℝ) + 1)) =
            Real.log ((c : ℝ) / ((a : ℝ) + 1)) + Real.log (((c : ℝ) + 1) / (c : ℝ)) := by
          push_cast
          rw [← Real.log_mul (div_pos hc_pos ha1_pos).ne' (div_pos hc1_pos hc_pos).ne']
          congr 1; field_simp [hc_pos.ne', ha1_pos.ne']
        constructor <;> linarith
  exact htele b hab

private lemma sum_inv_primes_Ioc_ratio_bounds {y : ℝ} (hy : (M1 : ℝ) ≤ y) :
    (9525 / 100000 : ℝ) / Real.log y ≤
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊(11 / 10 : ℝ) * y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
    ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊(11 / 10 : ℝ) * y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (9536 / 100000 : ℝ) / Real.log y := by
  have hy8 : (10 ^ 8 : ℝ) ≤ y := le_trans (by exact_mod_cast M1_spec.1) hy
  have hy_pos : 0 < y := by linarith
  have hlog10k : 10000 ≤ Real.log y := log_ge_10000_of_ge_M1 hy
  have hlog_pos : 0 < Real.log y := by linarith
  let a : ℕ := ⌊y⌋₊
  let b : ℕ := ⌊(11 / 10 : ℝ) * y⌋₊
  have ha_ge : 10 ^ 8 ≤ a := Nat.le_floor (by exact_mod_cast hy8)
  have ha_le : (a : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hy_lt_a1 : y < (a : ℝ) + 1 := Nat.lt_floor_add_one y
  have hb_le : (b : ℝ) ≤ (11 / 10 : ℝ) * y := Nat.floor_le (by linarith)
  have h11y_lt_b1 : (11 / 10 : ℝ) * y < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hab : a + 1 ≤ b := by
    have hR : (a : ℝ) + 2 < (b : ℝ) + 1 := by linarith
    have hN : a + 2 < b + 1 := by exact_mod_cast hR
    omega
  have hstep_pc : ∀ k : ℕ,
      ((Nat.primeCounting (k + 1) : ℝ) - (Nat.primeCounting k : ℝ)) =
        if (k + 1).Prime then (1 : ℝ) else 0 := by
    intro k
    have hsub := card_primes_Ioc_eq_sub (Nat.le_succ k)
    have hmono : Nat.primeCounting k ≤ Nat.primeCounting (k + 1) :=
      Nat.monotone_primeCounting (Nat.le_succ k)
    have hIoc : Finset.Ioc k (k + 1) = {k + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [hIoc] at hsub
    have hcast : ((Nat.primeCounting (k + 1) : ℝ) - (Nat.primeCounting k : ℝ)) =
        (((Finset.filter Nat.Prime ({k + 1} : Finset ℕ)).card : ℕ) : ℝ) := by
      rw [hsub, Nat.cast_sub hmono]
    rw [hcast]
    by_cases hp : (k + 1).Prime <;> simp [Finset.filter_singleton, hp]
  have hsum_eq :
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ k ∈ Finset.Ico a b,
          ((Nat.primeCounting (k + 1) : ℝ) - (Nat.primeCounting k : ℝ)) *
            ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_filter]
    have hbij : ∑ m ∈ Finset.Ioc a b, (if m.Prime then (1 : ℝ) / (m : ℝ) else 0) =
        ∑ k ∈ Finset.Ico a b, (if (k + 1).Prime then (1 : ℝ) / ((k + 1 : ℕ) : ℝ) else 0) := by
      refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ioc, Finset.mem_Ico] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.coe_Ioc, Set.mem_Ioc] at hm₁ hm₂
        dsimp only at h; omega
      · intro k hk
        simp only [Finset.coe_Ico, Set.mem_Ico] at hk
        exact ⟨k + 1, by simp only [Finset.coe_Ioc, Set.mem_Ioc]; omega, by dsimp only; omega⟩
      · intro m hm
        simp only [Finset.mem_Ioc] at hm
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1]
    rw [hbij]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hstep_pc k]
    split_ifs <;> ring
  rw [hsum_eq, abel_sum_Ico (fun k => (Nat.primeCounting k : ℝ)) (fun k => (1 : ℝ) / (k : ℝ)) a b hab]
  have hlogr : Real.log ((11 / 10 : ℝ) * y) ≤ (100001 / 100000 : ℝ) * Real.log y := by
    rw [Real.log_mul (by norm_num) hy_pos.ne']
    linarith [log_eleven_tenths_bounds.2]
  -- Pointwise bound on `π(k) / k` for `y ≤ k ≤ (11 / 10) * y`
  have hpi_div : ∀ k : ℕ, y ≤ (k : ℝ) → (k : ℝ) ≤ (11 / 10 : ℝ) * y →
      (99999 / 100001 : ℝ) / Real.log y ≤ (Nat.primeCounting k : ℝ) / (k : ℝ) ∧
      (Nat.primeCounting k : ℝ) / (k : ℝ) ≤ (100001 / 100000 : ℝ) / Real.log y := by
    intro k hky hku
    have hkM1 : (M1 : ℝ) ≤ (k : ℝ) := hy.trans hky
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hy_pos hky
    have hlogk_lo : Real.log y ≤ Real.log (k : ℝ) := Real.log_le_log hy_pos hky
    have hlogk_hi : Real.log (k : ℝ) ≤ (100001 / 100000 : ℝ) * Real.log y :=
      (Real.log_le_log hk_pos hku).trans hlogr
    have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlog_pos hlogk_lo
    have ⟨hlo, hhi⟩ := M1_spec.2.2 (k : ℝ) hkM1
    rw [Nat.floor_natCast] at hlo hhi
    have hdiv_lo : (99999 / 100000 : ℝ) / Real.log (k : ℝ) ≤ (Nat.primeCounting k : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ hlogk_pos hk_pos]
      have hmul : (99999 / 100000 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) * Real.log (k : ℝ) =
          (99999 / 100000 : ℝ) * (k : ℝ) := by field_simp [hlogk_pos.ne']
      nlinarith
    have hdiv_hi : (Nat.primeCounting k : ℝ) / (k : ℝ) ≤ (100001 / 100000 : ℝ) / Real.log (k : ℝ) := by
      rw [div_le_div_iff₀ hk_pos hlogk_pos]
      have hmul : (100001 / 100000 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) * Real.log (k : ℝ) =
          (100001 / 100000 : ℝ) * (k : ℝ) := by field_simp [hlogk_pos.ne']
      nlinarith
    have hinv_lo : (99999 / 100001 : ℝ) / Real.log y ≤ (99999 / 100000 : ℝ) / Real.log (k : ℝ) := by
      rw [div_le_div_iff₀ hlog_pos hlogk_pos]; linarith
    have hinv_hi : (100001 / 100000 : ℝ) / Real.log (k : ℝ) ≤ (100001 / 100000 : ℝ) / Real.log y := by
      rw [div_le_div_iff₀ hlogk_pos hlog_pos]; linarith
    exact ⟨hinv_lo.trans hdiv_lo, hdiv_hi.trans hinv_hi⟩
  -- Boundary term 1: `π(b) / b`
  have hb_ge_y : y ≤ (b : ℝ) := by linarith
  have hpi_b := hpi_div b hb_ge_y hb_le
  -- Boundary term 2: `π(a) / (a + 1)`
  have hpi_a_lo : (99998 / 100000 : ℝ) / Real.log y ≤
      (Nat.primeCounting a : ℝ) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
    have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hM := (M1_spec.2.2 y hy).1
    have h1 : (99998 / 100000 : ℝ) * ((a : ℝ) + 1) ≤ (99999 / 100000 : ℝ) * y := by linarith
    push_cast
    rw [mul_one_div, div_le_div_iff₀ hlog_pos ha1_pos]
    have hmul : (99999 / 100000 : ℝ) * (y / Real.log y) * Real.log y =
        (99999 / 100000 : ℝ) * y := by field_simp [hlog_pos.ne']
    nlinarith
  have hpi_a_hi : (Nat.primeCounting a : ℝ) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
      (100001 / 100000 : ℝ) / Real.log y := by
    have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hM := (M1_spec.2.2 y hy).2
    push_cast
    rw [mul_one_div, div_le_div_iff₀ ha1_pos hlog_pos]
    have hmul : (100001 / 100000 : ℝ) * (y / Real.log y) * Real.log y =
        (100001 / 100000 : ℝ) * y := by field_simp [hlog_pos.ne']
    nlinarith
  -- Main Abel sum
  have hdiff_eq : ∀ k ∈ Finset.Ico (a + 1) b,
      (Nat.primeCounting k : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) =
        ((Nat.primeCounting k : ℝ) / (k : ℝ)) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    push_cast
    field_simp [hk_pos.ne', hk1_pos.ne']
    ring
  have hmain_lo : ((99999 / 100001 : ℝ) / Real.log y) *
        (∑ k ∈ Finset.Ico (a + 1) b, (1 : ℝ) / ((k : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Ico (a + 1) b,
        (Nat.primeCounting k : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hdiff_eq k hk]
    simp only [Finset.mem_Ico] at hk
    have hky : y ≤ (k : ℝ) := by
      have : (a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith
    have hku : (k : ℝ) ≤ (11 / 10 : ℝ) * y := le_trans (by exact_mod_cast hk.2.le) hb_le
    exact mul_le_mul_of_nonneg_right (hpi_div k hky hku).1 (by positivity)
  have hmain_hi :
      ∑ k ∈ Finset.Ico (a + 1) b,
        (Nat.primeCounting k : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
      ((100001 / 100000 : ℝ) / Real.log y) *
        (∑ k ∈ Finset.Ico (a + 1) b, (1 : ℝ) / ((k : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hdiff_eq k hk]
    simp only [Finset.mem_Ico] at hk
    have hky : y ≤ (k : ℝ) := by
      have : (a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith
    have hku : (k : ℝ) ≤ (11 / 10 : ℝ) * y := le_trans (by exact_mod_cast hk.2.le) hb_le
    exact mul_le_mul_of_nonneg_right (hpi_div k hky hku).2 (by positivity)
  have ⟨hharm_lo, hharm_hi⟩ := sum_inv_succ_Ico_bounds a b (by omega) hab
  have hlog_hi : Real.log ((b : ℝ) / ((a : ℝ) + 1)) ≤ 9532 / 100000 := by
    have hrat : (b : ℝ) / ((a : ℝ) + 1) ≤ 11 / 10 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) + 1)]; linarith
    have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
    exact (Real.log_le_log (div_pos hb_pos (by positivity)) hrat).trans log_eleven_tenths_bounds.2
  have hlog_lo : (9529 / 100000 : ℝ) ≤ Real.log (((b : ℝ) + 1) / ((a : ℝ) + 2)) := by
    have hrat : (11 / 10 : ℝ) * (y / (y + 2)) ≤ ((b : ℝ) + 1) / ((a : ℝ) + 2) := by
      have h1 : (11 / 10 : ℝ) * y ≤ (b : ℝ) + 1 := h11y_lt_b1.le
      have h2 : (a : ℝ) + 2 ≤ y + 2 := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have hlog_y2 : Real.log (y / (y + 2)) ≥ -(2 / 10 ^ 8 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y + 2) hy_pos)
      have hneg : Real.log (y / (y + 2)) = -Real.log ((y + 2) / y) := by
        rw [← Real.log_inv, inv_div]
      have hrew : (y + 2) / y - 1 = 2 / y := by field_simp [hy_pos.ne']; ring
      have h2y : 2 / y ≤ 2 / (10 ^ 8 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hy8
      linarith
    have hlog_split : Real.log ((11 / 10 : ℝ) * (y / (y + 2))) =
        Real.log (11 / 10 : ℝ) + Real.log (y / (y + 2)) :=
      Real.log_mul (by norm_num) (div_pos hy_pos (by linarith)).ne'
    have hmono := Real.log_le_log (mul_pos (by norm_num) (div_pos hy_pos (by linarith))) hrat
    linarith [log_eleven_tenths_bounds.1]
  have hinv_pos : 0 < (1 : ℝ) / Real.log y := div_pos one_pos hlog_pos
  have hpi_b_eq : (Nat.primeCounting b : ℝ) * ((1 : ℝ) / (b : ℝ)) =
      (Nat.primeCounting b : ℝ) / (b : ℝ) := mul_one_div _ _
  rw [hpi_b_eq]
  have hlo_step : ((99999 / 100001 : ℝ) * (9529 / 100000 : ℝ)) / Real.log y ≤
      ((99999 / 100001 : ℝ) / Real.log y) *
        (∑ k ∈ Finset.Ico (a + 1) b, (1 : ℝ) / ((k : ℝ) + 1)) := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hlog_lo.trans hharm_lo) (by positivity)
  have hhi_step : ((100001 / 100000 : ℝ) / Real.log y) *
        (∑ k ∈ Finset.Ico (a + 1) b, (1 : ℝ) / ((k : ℝ) + 1)) ≤
      ((100001 / 100000 : ℝ) * (9532 / 100000 : ℝ)) / Real.log y := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hharm_hi.trans hlog_hi) (by positivity)
  have hnum_lo : (9525 / 100000 : ℝ) ≤
      (99999 / 100001 : ℝ) - (100001 / 100000 : ℝ) + (99999 / 100001 : ℝ) * (9529 / 100000 : ℝ) := by
    norm_num
  have hnum_hi : (100001 / 100000 : ℝ) - (99998 / 100000 : ℝ) +
      (100001 / 100000 : ℝ) * (9532 / 100000 : ℝ) ≤ (9536 / 100000 : ℝ) := by
    norm_num
  constructor
  · have := mul_le_mul_of_nonneg_right hnum_lo hinv_pos.le
    simp only [mul_one_div, add_div, sub_div] at this
    linarith
  · have := mul_le_mul_of_nonneg_right hnum_hi hinv_pos.le
    simp only [mul_one_div, add_div, sub_div] at this
    linarith

private lemma E_mid2_sum_bounds_interior {n t j0 : ℕ} {U : Finset ℕ}
    (hj0_succ_lt : j0 + 1 < J_min n)
    (hn1 : 1 < n) (hY_pos : 0 < Y n) (hY_le : Y n ≤ n / M_cut) (htn : t ≤ n)
    (hU_sub : U ⊆ Finset.Ioc (2 * n) (2 * n + t))
    (hU_mem : ∀ u ∈ Finset.Ioc (2 * n) (2 * n + t),
      (∀ p, p.Prime → p ∣ u → p ≤ n / M_cut) → u ∈ U)
    (hsq : 2 * n + t < (Y n) ^ 2)
    (ht_lb : (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t : ℝ))
    (h4M_lt_Y : 4 * M_cut ≤ Y n)
    (hY_M1 : (M1 : ℝ) ≤ (Y n : ℝ))
    (hX1_lo : (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / (11 / 10 : ℝ) ≤ X (j0 + 1))
    (htp_min : (100000 : ℝ) ≤ (10 / 77 : ℝ) * ((⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ)))) :
    (99999 / 100000 : ℝ) * (t : ℝ) * ((9525 / 100000 : ℝ) / Real.log ((n : ℝ) / X (j0 + 1))) ≤
      ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) ∧
    ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) ≤
      (100002 / 100000 : ℝ) * (t : ℝ) * ((9536 / 100000 : ℝ) / Real.log ((n : ℝ) / X (j0 + 1))) := by
  have hj0_lt : j0 < J_min n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hY_posR : (0 : ℝ) < (Y n : ℝ) := Nat.cast_pos.mpr hY_pos
  have hX1_pos : 0 < X (j0 + 1) := X_pos (j0 + 1)
  let y : ℝ := (n : ℝ) / X (j0 + 1)
  have hX1_lt_nY : X (j0 + 1) < (n : ℝ) / (Y n : ℝ) := lt_J_min_imp hj0_succ_lt
  have hY_lt_y : (Y n : ℝ) < y := by
    dsimp only [y]
    rw [lt_div_iff₀ (X_pos _)]
    rw [lt_div_iff₀ hY_posR] at hX1_lt_nY
    linarith
  have hy_ge_M1 : (M1 : ℝ) ≤ y := hY_M1.trans hY_lt_y.le
  have hY_le_fly : Y n ≤ ⌊y⌋₊ := Nat.le_floor hY_lt_y.le
  have h11y_eq : (11 / 10 : ℝ) * y = (n : ℝ) / X j0 := by
    dsimp only [y]; rw [X_succ j0]; field_simp [(X_pos j0).ne']
  have hB_eq : B_j n j0 = (Finset.Ioc ⌊y⌋₊ ⌊(11 / 10 : ℝ) * y⌋₊).filter Nat.Prime := by
    unfold B_j
    have hfl_mono : ⌊y⌋₊ ≤ ⌊(n : ℝ) / X j0⌋₊ := by
      rw [← h11y_eq]; exact Nat.floor_mono (by linarith [hY_lt_y])
    rw [max_eq_right hY_le_fly, max_eq_right (le_trans hY_le_fly hfl_mono), h11y_eq]
  have hch_ne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hU_ne : ∏ u ∈ U, u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu => by
    have := Finset.mem_Ioc.mp (hU_sub hu); omega
  have he_bounds : ∀ p ∈ B_j n j0,
      (99999 / 100000 : ℝ) * ((t : ℝ) * ((1 : ℝ) / (p : ℝ))) ≤
        ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ∧
      ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ≤
        (100002 / 100000 : ℝ) * ((t : ℝ) * ((1 : ℝ) / (p : ℝ))) := by
    intro p hp
    have hpB := hp
    rw [hB_eq] at hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpr : p.Prime := hp.2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hp_gt_Y : Y n < p := lt_of_le_of_lt hY_le_fly hp.1.1
    have hp_le_11y : (p : ℝ) ≤ (11 / 10 : ℝ) * y :=
      le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le (by linarith))
    have hpsq : 2 * n + t < p ^ 2 := lt_of_lt_of_le hsq (Nat.pow_le_pow_left hp_gt_Y.le 2)
    have hp_le_nM : p ≤ n / M_cut := by
      have h1 : p ∈ (Finset.range (J_min n)).biUnion (B_j n) :=
        Finset.mem_biUnion.mpr ⟨j0, Finset.mem_range.mpr hj0_lt, hpB⟩
      rw [B_j_biUnion_eq hY_pos hY_le] at h1
      exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have htp_big : (100000 : ℝ) ≤ (t : ℝ) / (p : ℝ) := by
      have h1 : (t : ℝ) / ((11 / 10 : ℝ) * y) ≤ (t : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg t) hp_pos hp_le_11y
      have h2 : (t : ℝ) / ((11 / 10 : ℝ) * y) = (10 / 11 : ℝ) * ((t : ℝ) * X (j0 + 1) / (n : ℝ)) := by
        dsimp only [y]; field_simp [hX1_pos.ne', hn_pos.ne']
      have h3 : (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * X (j0 + 1) / (n : ℝ) ≤
          (t : ℝ) * X (j0 + 1) / (n : ℝ) := by gcongr
      have h4 : (10 / 11 : ℝ) * ((1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * X (j0 + 1) / (n : ℝ)) =
          (10 / 77 : ℝ) * (X (j0 + 1) / Real.log (n : ℝ)) := by
        field_simp [hn_pos.ne', hlogn_pos.ne']; ring
      have h6 : (10 / 77 : ℝ) * ((⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ))) ≤
          (10 / 77 : ℝ) * (X (j0 + 1) / Real.log (n : ℝ)) := by
        have : (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ)) =
            ((⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / (11 / 10 : ℝ)) / Real.log (n : ℝ) := by ring
        rw [this]; gcongr
      linarith
    have hv_lo_nat : t / p ≤ (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p := by
      rw [Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply]
      have hU_ge := factorization_prod_U_ge_large_q hpr (by omega) hp_le_nM htn hU_sub hU_mem
      omega
    have hv_hi_nat : (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p ≤ t / p + 2 := by
      rw [Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply]
      have h1 : (Nat.choose (2 * n) n).factorization p ≤ 1 := Nat.factorization_choose_le_one (by omega)
      have h2 := factorization_prod_U_le hpr hU_sub hpsq
      omega
    have hdiv_lo : (t : ℝ) / (p : ℝ) - 1 < ((t / p : ℕ) : ℝ) := by
      have hrem : t < p * (t / p + 1) := by
        have := Nat.div_add_mod t p; have := Nat.mod_lt t hpr.pos; nlinarith
      have hremR : (t : ℝ) < (p : ℝ) * (((t / p : ℕ) : ℝ) + 1) := by exact_mod_cast hrem
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos]; linarith
    have hdiv_hi : ((t / p : ℕ) : ℝ) ≤ (t : ℝ) / (p : ℝ) := Nat.cast_div_le
    have hv_loR : ((t / p : ℕ) : ℝ) ≤ ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) := by
      exact_mod_cast hv_lo_nat
    have hv_hiR : ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ≤ ((t / p : ℕ) : ℝ) + 2 := by
      exact_mod_cast hv_hi_nat
    rw [mul_one_div]
    constructor <;> linarith only [htp_big, hdiv_lo, hdiv_hi, hv_loR, hv_hiR]
  have hS_bounds := sum_inv_primes_Ioc_ratio_bounds hy_ge_M1
  rw [← hB_eq] at hS_bounds
  constructor
  · rw [Nat.cast_sum]
    calc (99999 / 100000 : ℝ) * (t : ℝ) * ((9525 / 100000 : ℝ) / Real.log y)
      _ ≤ (99999 / 100000 : ℝ) * (t : ℝ) * ∑ p ∈ B_j n j0, (1 : ℝ) / (p : ℝ) := by gcongr; exact hS_bounds.1
      _ = ∑ p ∈ B_j n j0, (99999 / 100000 : ℝ) * ((t : ℝ) * ((1 : ℝ) / (p : ℝ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ B_j n j0, ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) :=
          Finset.sum_le_sum fun p hp => (he_bounds p hp).1
  · rw [Nat.cast_sum]
    calc ∑ p ∈ B_j n j0, ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ)
      _ ≤ ∑ p ∈ B_j n j0, (100002 / 100000 : ℝ) * ((t : ℝ) * ((1 : ℝ) / (p : ℝ))) :=
          Finset.sum_le_sum fun p hp => (he_bounds p hp).2
      _ = (100002 / 100000 : ℝ) * (t : ℝ) * ∑ p ∈ B_j n j0, (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (100002 / 100000 : ℝ) * (t : ℝ) * ((9536 / 100000 : ℝ) / Real.log y) := by gcongr; exact hS_bounds.2

private lemma E_mid2_card_fst_profile_interior {n t q : ℕ} {U : Finset ℕ}
    (hq : q.Prime)
    (hq_lo : ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ q) (hq_hi : q ≤ n / Y n)
    (hn1 : 1 < n) (hY_pos : 0 < Y n) (hY_le : Y n ≤ n / M_cut) (htn : t ≤ n)
    (hU_sub : U ⊆ Finset.Ioc (2 * n) (2 * n + t))
    (hU_mem : ∀ u ∈ Finset.Ioc (2 * n) (2 * n + t),
      (∀ p, p.Prime → p ∣ u → p ≤ n / M_cut) → u ∈ U)
    (hsq : 2 * n + t < (Y n) ^ 2)
    (ht_lb : (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t : ℝ))
    (ht_ub : (t : ℝ) ≤ (18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))
    (hX_pow : (11 / 10 : ℝ) * ((n : ℝ) / (Y n : ℝ)) ≤ (n : ℝ) ^ ((36 : ℝ) / 100))
    (h4M_lt_Y : 4 * M_cut ≤ Y n)
    (hY_M1 : (M1 : ℝ) ≤ (Y n : ℝ))
    (hX1_lt_qlo : X 1 < (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ))
    (hM1_le_qlo : (11 / 10 : ℝ) * (M1 : ℝ) ≤ (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ))
    (hlog_qlo : (10000 : ℝ) ≤ Real.log (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ))
    (htp_min : (100000 : ℝ) ≤ (10 / 77 : ℝ) * ((⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ))))
    (htY_big : (10 ^ 6 : ℝ) ≤ (t : ℝ) / (Y n : ℝ))
    (hlog_ratio_min : (3 / 1000 : ℝ) ≤ Real.log (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / Real.log (n : ℝ)) :
    (949 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
        ((t : ℝ) / (q : ℝ)) ≤
      (((E_mid2 n U).filter (fun qp => qp.1 = q)).card : ℝ) ∧
    (((E_mid2 n U).filter (fun qp => qp.1 = q)).card : ℝ) ≤
      (1053 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
        ((t : ℝ) / (q : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hY_posR : (0 : ℝ) < (Y n : ℝ) := Nat.cast_pos.mpr hY_pos
  have hqlo_le_q : (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
  -- Find unique interior `j0` with `j0 + 1 < J_min n` and `q ∈ A_j j0`
  have hq_le_XJ : q ≤ ⌊X (J_min n)⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : ((n / Y n : ℕ) : ℝ) ≤ (n : ℝ) / (Y n : ℝ) := Nat.cast_div_le
    exact le_trans (by exact_mod_cast hq_hi) (h1.trans (J_min_ge n))
  have hex_m : ∃ m : ℕ, q ≤ ⌊X m⌋₊ := ⟨J_min n, hq_le_XJ⟩
  classical
  let m := Nat.find hex_m
  have hm_ge : q ≤ ⌊X m⌋₊ := Nat.find_spec hex_m
  have hm_le_J : m ≤ J_min n := Nat.find_min' hex_m hq_le_XJ
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    have hX_le : X m ≤ X 1 := X_mono hm1
    have hq_le_X1 : (q : ℝ) ≤ X 1 := (by exact_mod_cast hm_ge : (q : ℝ) ≤ (⌊X m⌋₊ : ℝ)).trans
      ((Nat.floor_le (X_pos m).le).trans hX_le)
    linarith
  let j0 : ℕ := m - 2
  have hj0_add2 : j0 + 2 = m := by omega
  have hj0_lt : j0 < J_min n := by omega
  have hj0_succ_lt : j0 + 1 < J_min n := by omega
  have hqA0 : q ∈ A_j j0 := by
    simp only [A_j, Finset.mem_filter, Finset.mem_Ioc, hj0_add2]
    refine ⟨⟨?_, hm_ge⟩, hq⟩
    exact not_le.mp (Nat.find_min hex_m (show j0 + 1 < m by omega))
  have hfilt : (E_mid2 n U).filter (fun qp => qp.1 = q) =
      (E_j n U j0).filter (fun qp => qp.1 = q) := by
    ext qp
    simp only [E_mid2, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, _, hmem⟩, rfl⟩
      have hqAj := (cyclicPairing_mem hmem).1
      have hjeq : j = j0 := by
        by_contra hne
        exact Finset.disjoint_left.mp (A_j_disjoint hne) hqAj hqA0
      subst hjeq; exact ⟨hmem, rfl⟩
    · rintro ⟨hmem, rfl⟩
      exact ⟨⟨j0, hj0_lt, hmem⟩, rfl⟩
  rw [hfilt, E_j]
  have hmult : ∀ p' ∈ B_j n j0,
      (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p' ≤ (A_j j0).card :=
    fun p' hp' => E_mid2_multiplicity_le_card hj0_lt hp' hU_sub hsq ht_ub hX_pow hn1
  have hcard_le := cyclicPairing_card_fst_le (A_j_card_pos j0) hmult q
  have hcard_ge := cyclicPairing_card_fst_ge (A_j_card_pos j0) hmult q
  simp only [hqA0, ↓reduceIte] at hcard_le hcard_ge
  let y : ℝ := (n : ℝ) / X (j0 + 1)
  have hX1_lt_nY : X (j0 + 1) < (n : ℝ) / (Y n : ℝ) := lt_J_min_imp hj0_succ_lt
  have hY_lt_y : (Y n : ℝ) < y := by
    dsimp only [y]
    rw [lt_div_iff₀ (X_pos _)]
    rw [lt_div_iff₀ hY_posR] at hX1_lt_nY
    linarith
  have hy_ge_M1 : (M1 : ℝ) ≤ y := hY_M1.trans hY_lt_y.le
  have hq_gt_X1 : X (j0 + 1) < (q : ℝ) := by
    simp only [A_j, Finset.mem_filter, Finset.mem_Ioc] at hqA0
    have h1 : (⌊X (j0 + 1)⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hqA0.1.1
    linarith [Nat.lt_floor_add_one (X (j0 + 1))]
  have hq_le_X2 : (q : ℝ) ≤ (11 / 10 : ℝ) * X (j0 + 1) := by
    simp only [A_j, Finset.mem_filter, Finset.mem_Ioc] at hqA0
    rw [← X_succ (j0 + 1)]
    exact le_trans (by exact_mod_cast hqA0.1.2) (Nat.floor_le (X_pos _).le)
  have hX1_ge_M1 : (M1 : ℝ) ≤ X (j0 + 1) := by linarith
  have hX1_pos : 0 < X (j0 + 1) := X_pos (j0 + 1)
  have hlogX1_pos : 0 < Real.log (X (j0 + 1)) := by linarith [log_ge_10000_of_ge_M1 hX1_ge_M1]
  have hlogy_pos : 0 < Real.log y := by linarith [log_ge_10000_of_ge_M1 hy_ge_M1]
  have hA_bounds :
      (9996 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1))) ≤ ((A_j j0).card : ℝ) ∧
      ((A_j j0).card : ℝ) ≤ (10003 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1))) := by
    unfold A_j; rw [X_succ (j0 + 1)]
    exact card_primes_Ioc_ratio_tight hX1_ge_M1
  have hX1_lo : (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / (11 / 10 : ℝ) ≤ X (j0 + 1) := by linarith
  have ⟨hsum_lo, hsum_hi⟩ := E_mid2_sum_bounds_interior hj0_succ_lt hn1 hY_pos hY_le htn
    hU_sub hU_mem hsq ht_lb h4M_lt_Y hY_M1 hX1_lo htp_min
  -- Compare `Real.log (X (j0 + 1)) / Real.log y` with `Real.log q / (Real.log n - Real.log q)`
  have hqlo_pos : (0 : ℝ) < (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) := lt_trans (X_pos 1) hX1_lt_qlo
  have hlogy_eq : Real.log y = Real.log (n : ℝ) - Real.log (X (j0 + 1)) := by
    dsimp only [y]; exact Real.log_div hn_pos.ne' hX1_pos.ne'
  have hlogq_ge : (10000 : ℝ) ≤ Real.log (q : ℝ) :=
    hlog_qlo.trans (Real.log_le_log hqlo_pos hqlo_le_q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith only [hlogq_ge]
  have hlog_diff_le : Real.log (q : ℝ) - Real.log (X (j0 + 1)) ≤ 96 / 1000 := by
    have h1 : Real.log (q : ℝ) ≤ Real.log ((11 / 10 : ℝ) * X (j0 + 1)) :=
      Real.log_le_log hq_pos hq_le_X2
    rw [Real.log_mul (by norm_num) hX1_pos.ne'] at h1
    linarith only [h1, log_eleven_tenths_bounds.2]
  have hlogX1_le_logq : Real.log (X (j0 + 1)) ≤ Real.log (q : ℝ) :=
    Real.log_le_log hX1_pos hq_gt_X1.le
  have hnq_pos : 0 < Real.log (n : ℝ) - Real.log (q : ℝ) := by
    have h1 : Real.log y ≥ 10000 := log_ge_10000_of_ge_M1 hy_ge_M1
    linarith only [h1, hlogy_eq, hlog_diff_le]
  have hnq_ge : (9999 : ℝ) ≤ Real.log (n : ℝ) - Real.log (q : ℝ) := by
    have h1 : Real.log y ≥ 10000 := log_ge_10000_of_ge_M1 hy_ge_M1
    linarith only [h1, hlogy_eq, hlog_diff_le]
  have hlograt_hi : Real.log (X (j0 + 1)) / Real.log y ≤
      Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ)) := by
    rw [div_le_div_iff₀ hlogy_pos hnq_pos]
    have h1 : Real.log (n : ℝ) - Real.log (q : ℝ) ≤ Real.log y := by
      linarith only [hlogy_eq, hlogX1_le_logq]
    nlinarith only [h1, hlogX1_le_logq, hlogX1_pos, hnq_pos]
  have hlograt_lo : (99998 / 100000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) ≤
      Real.log (X (j0 + 1)) / Real.log y := by
    have h1 : (99999 / 100000 : ℝ) * Real.log (q : ℝ) ≤ Real.log (X (j0 + 1)) := by
      linarith only [hlog_diff_le, hlogq_ge]
    have h2 : Real.log y ≤ (100001 / 100000 : ℝ) * (Real.log (n : ℝ) - Real.log (q : ℝ)) := by
      linarith only [hlogy_eq, hlog_diff_le, hnq_ge]
    have h3 : (99999 / 100001 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) ≤
        Real.log (X (j0 + 1)) / Real.log y := by
      rw [mul_div_assoc', div_le_div_iff₀ hnq_pos hlogy_pos]
      nlinarith only [h1, h2, hlogq_pos, hlogy_pos, hnq_pos]
    have hpos_rat : 0 ≤ Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ)) :=
      div_nonneg hlogq_pos.le hnq_pos.le
    have hc : (99998 / 100000 : ℝ) ≤ (99999 / 100001 : ℝ) := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_right hc hpos_rat) h3
  have hinvX_lo : (1 : ℝ) / (q : ℝ) ≤ 1 / X (j0 + 1) :=
    div_le_div_of_nonneg_left zero_le_one hX1_pos hq_gt_X1.le
  have hinvX_hi : 1 / X (j0 + 1) ≤ (11 / 10 : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ hX1_pos hq_pos]; linarith only [hq_le_X2]
  have hone_le : (1 : ℝ) ≤
      (1 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
        ((t : ℝ) / (q : ℝ)) := by
    have hq_le_Y : (q : ℝ) ≤ (Y n : ℝ) := by
      have h1 : ((n / Y n : ℕ) : ℝ) ≤ (n : ℝ) / (Y n : ℝ) := Nat.cast_div_le
      have h2 : (n : ℝ) / (Y n : ℝ) ≤ (Y n : ℝ) := by
        rw [div_le_iff₀ hY_posR]
        have hsqR : (2 * n + t : ℝ) < (Y n : ℝ) ^ 2 := by exact_mod_cast hsq
        nlinarith only [hsqR, hn_pos, Nat.cast_nonneg (α := ℝ) t]
      exact (by exact_mod_cast hq_hi : (q : ℝ) ≤ ((n / Y n : ℕ) : ℝ)).trans (h1.trans h2)
    have htq_big : (10 ^ 6 : ℝ) ≤ (t : ℝ) / (q : ℝ) :=
      htY_big.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg t) hq_pos hq_le_Y)
    have hrat_ge : (3 / 1000 : ℝ) ≤ Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ)) := by
      have h1 : (3 / 1000 : ℝ) ≤ Real.log (q : ℝ) / Real.log (n : ℝ) :=
        hlog_ratio_min.trans (div_le_div_of_nonneg_right (Real.log_le_log hqlo_pos hqlo_le_q) hlogn_pos.le)
      exact h1.trans (div_le_div_of_nonneg_left hlogq_pos.le hnq_pos (by linarith only [hlogq_pos]))
    have hprod : (3 / 1000 : ℝ) * (10 ^ 6 : ℝ) ≤
        (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) * ((t : ℝ) / (q : ℝ)) :=
      mul_le_mul hrat_ge htq_big (by norm_num) (by positivity)
    linarith only [hprod]
  have hA_pos : (0 : ℝ) < ((A_j j0).card : ℝ) := Nat.cast_pos.mpr (A_j_card_pos j0)
  have hQ_pos : 0 ≤ (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) * ((t : ℝ) / (q : ℝ)) := by
    positivity
  have hdiv_lo : (950 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
        ((t : ℝ) / (q : ℝ)) ≤
      ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) /
        ((A_j j0).card : ℝ) := by
    have h1 : ((99999 / 100000 : ℝ) * (t : ℝ) * ((9525 / 100000 : ℝ) / Real.log y)) /
          ((10003 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1)))) ≤
        ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) /
          ((A_j j0).card : ℝ) :=
      div_le_div₀ (by positivity) hsum_lo hA_pos hA_bounds.2
    have h2 : ((99999 / 100000 : ℝ) * (t : ℝ) * ((9525 / 100000 : ℝ) / Real.log y)) /
          ((10003 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1)))) =
        ((99999 / 100000 : ℝ) * (9525 / 10003 : ℝ)) *
          (Real.log (X (j0 + 1)) / Real.log y) * ((t : ℝ) * (1 / X (j0 + 1))) := by
      field_simp [hX1_pos.ne', hlogX1_pos.ne', hlogy_pos.ne']
    have h3 : ((99999 / 100000 : ℝ) * (9525 / 10003 : ℝ)) *
          ((99998 / 100000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ)))) *
          ((t : ℝ) * ((1 : ℝ) / (q : ℝ))) ≤
        ((99999 / 100000 : ℝ) * (9525 / 10003 : ℝ)) *
          (Real.log (X (j0 + 1)) / Real.log y) * ((t : ℝ) * (1 / X (j0 + 1))) := by
      gcongr
    have h4 : ((99999 / 100000 : ℝ) * (9525 / 10003 : ℝ)) *
          ((99998 / 100000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ)))) *
          ((t : ℝ) * ((1 : ℝ) / (q : ℝ))) =
        ((99999 / 100000 : ℝ) * (9525 / 10003 : ℝ) * (99998 / 100000 : ℝ)) *
          ((Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) * ((t : ℝ) / (q : ℝ))) := by
      ring
    have hcoef : (950 / 1000 : ℝ) ≤
        (99999 / 100000 : ℝ) * (9525 / 10003 : ℝ) * (99998 / 100000 : ℝ) := by norm_num
    have h5 := mul_le_mul_of_nonneg_right hcoef hQ_pos
    linarith only [h1, h2, h3, h4, h5]
  have hdiv_hi :
      ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) /
        ((A_j j0).card : ℝ) ≤
      (1052 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
        ((t : ℝ) / (q : ℝ)) := by
    have hden_pos : 0 < (9996 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1))) := by positivity
    have h1 : ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) /
          ((A_j j0).card : ℝ) ≤
        ((100002 / 100000 : ℝ) * (t : ℝ) * ((9536 / 100000 : ℝ) / Real.log y)) /
          ((9996 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1)))) :=
      div_le_div₀ (by positivity) hsum_hi hden_pos hA_bounds.1
    have h2 : ((100002 / 100000 : ℝ) * (t : ℝ) * ((9536 / 100000 : ℝ) / Real.log y)) /
          ((9996 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1)))) =
        ((100002 / 100000 : ℝ) * (9536 / 9996 : ℝ)) *
          (Real.log (X (j0 + 1)) / Real.log y) * ((t : ℝ) * (1 / X (j0 + 1))) := by
      field_simp [hX1_pos.ne', hlogX1_pos.ne', hlogy_pos.ne']
    have h3 : ((100002 / 100000 : ℝ) * (9536 / 9996 : ℝ)) *
          (Real.log (X (j0 + 1)) / Real.log y) * ((t : ℝ) * (1 / X (j0 + 1))) ≤
        ((100002 / 100000 : ℝ) * (9536 / 9996 : ℝ)) *
          (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
          ((t : ℝ) * ((11 / 10 : ℝ) / (q : ℝ))) := by
      gcongr
    have h4 : ((100002 / 100000 : ℝ) * (9536 / 9996 : ℝ)) *
          (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
          ((t : ℝ) * ((11 / 10 : ℝ) / (q : ℝ))) =
        ((100002 / 100000 : ℝ) * (9536 / 9996 : ℝ) * (11 / 10 : ℝ)) *
          ((Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) * ((t : ℝ) / (q : ℝ))) := by
      ring
    have hcoef : (100002 / 100000 : ℝ) * (9536 / 9996 : ℝ) * (11 / 10 : ℝ) ≤ (1052 / 1000 : ℝ) := by
      norm_num
    have h5 := mul_le_mul_of_nonneg_right hcoef hQ_pos
    linarith only [h1, h2, h3, h4, h5]
  -- Convert `Nat.div` bounds from `cyclicPairing_card_fst_ge/le` to `ℝ`
  have hcast_ge : ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) /
        ((A_j j0).card : ℝ) - 1 <
      (((cyclicPairing (A_j j0) (B_j n j0)
          (fun p => (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p)
          (A_j_card_pos j0)).filter (fun qp => qp.1 = q)).card : ℝ) := by
    set S := ∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p
    have hrem : S < (A_j j0).card * (S / (A_j j0).card + 1) := by
      rw [mul_add, mul_one]
      have h1 := Nat.div_add_mod S (A_j j0).card
      have h2 := Nat.mod_lt S (A_j_card_pos j0)
      omega
    have hremR : (S : ℝ) < ((A_j j0).card : ℝ) * (((S / (A_j j0).card : ℕ) : ℝ) + 1) := by
      exact_mod_cast hrem
    have hdiv_lt : (S : ℝ) / ((A_j j0).card : ℝ) - 1 < ((S / (A_j j0).card : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hA_pos]; linarith only [hremR]
    have hleR : ((S / (A_j j0).card : ℕ) : ℝ) ≤
        (((cyclicPairing (A_j j0) (B_j n j0)
          (fun p => (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p)
          (A_j_card_pos j0)).filter (fun qp => qp.1 = q)).card : ℝ) := by
      exact_mod_cast hcard_ge
    linarith only [hdiv_lt, hleR]
  have hcast_le :
      (((cyclicPairing (A_j j0) (B_j n j0)
          (fun p => (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p)
          (A_j_card_pos j0)).filter (fun qp => qp.1 = q)).card : ℝ) ≤
      ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) /
        ((A_j j0).card : ℝ) + 1 := by
    set S := ∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p
    have h1 : (((cyclicPairing (A_j j0) (B_j n j0)
          (fun p => (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p)
          (A_j_card_pos j0)).filter (fun qp => qp.1 = q)).card : ℝ) ≤
        ((S / (A_j j0).card : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith only [h1, Nat.cast_div_le (m := S) (n := (A_j j0).card) (α := ℝ)]
  constructor <;> linarith only [hdiv_lo, hdiv_hi, hcast_ge, hcast_le, hone_le]

private lemma E_mid2_card_fst_boundary_ub {n t q : ℕ} {U : Finset ℕ}
    (hq : q.Prime) (hq_lo : n / Y n < q) (hq_hi : q ≤ Y n)
    (hn1 : 1 < n) (hY_pos : 0 < Y n)
    (hU_sub : U ⊆ Finset.Ioc (2 * n) (2 * n + t))
    (hsq : 2 * n + t < (Y n) ^ 2)
    (ht_lb : (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t : ℝ))
    (ht_ub : (t : ℝ) ≤ (18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))
    (hX_pow : (11 / 10 : ℝ) * ((n : ℝ) / (Y n : ℝ)) ≤ (n : ℝ) ^ ((36 : ℝ) / 100))
    (hY_M1 : (11 / 10 : ℝ) * (M1 : ℝ) ≤ (Y n : ℝ))
    (hM1_le_nY : (11 / 10 : ℝ) * (M1 : ℝ) ≤ ((n / Y n : ℕ) : ℝ))
    (htp_min : (100000 : ℝ) ≤ (10 / 77 : ℝ) * (((n / Y n : ℕ) : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ))))
    (htY_big : (10 ^ 6 : ℝ) ≤ (t : ℝ) / (Y n : ℝ)) :
    (((E_mid2 n U).filter (fun qp => qp.1 = q)).card : ℝ) ≤
      (60 / 100 : ℝ) * ((t : ℝ) / (q : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hY_posR : (0 : ℝ) < (Y n : ℝ) := Nat.cast_pos.mpr hY_pos
  by_cases hex : ∃ j < J_min n, q ∈ A_j j
  · obtain ⟨j0, hj0, hqA0⟩ := hex
    have hfilt : (E_mid2 n U).filter (fun qp => qp.1 = q) =
        (E_j n U j0).filter (fun qp => qp.1 = q) := by
      ext qp
      simp only [E_mid2, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨j, _, hmem⟩, rfl⟩
        have hqAj := (cyclicPairing_mem hmem).1
        have hjeq : j = j0 := by
          by_contra hne
          exact Finset.disjoint_left.mp (A_j_disjoint hne) hqAj hqA0
        subst hjeq; exact ⟨hmem, rfl⟩
      · rintro ⟨hmem, rfl⟩
        exact ⟨⟨j0, hj0, hmem⟩, rfl⟩
    rw [hfilt, E_j]
    have hcard_le := cyclicPairing_card_fst_le (A_j_card_pos j0)
      (fun p' hp' => E_mid2_multiplicity_le_card hj0 hp' hU_sub hsq ht_ub hX_pow hn1) q
    simp only [hqA0, ↓reduceIte] at hcard_le
    let y : ℝ := (n : ℝ) / X (j0 + 1)
    have hXj_lt : X j0 < (n : ℝ) / (Y n : ℝ) := lt_J_min_imp hj0
    have hy_ge_M1 : (M1 : ℝ) ≤ y := by
      have h1 : (Y n : ℝ) < (n : ℝ) / X j0 := by
        rw [lt_div_iff₀ (X_pos j0)]; rw [lt_div_iff₀ hY_posR] at hXj_lt; linarith
      have hy_eq : y = ((n : ℝ) / X j0) / (11 / 10 : ℝ) := by
        dsimp only [y]; rw [X_succ j0]; ring
      rw [hy_eq]; linarith
    have hq_le_X2 : (q : ℝ) ≤ (11 / 10 : ℝ) * X (j0 + 1) := by
      simp only [A_j, Finset.mem_filter, Finset.mem_Ioc] at hqA0
      rw [← X_succ (j0 + 1)]
      exact le_trans (by exact_mod_cast hqA0.1.2) (Nat.floor_le (X_pos _).le)
    have hX1_ge_M1 : (M1 : ℝ) ≤ X (j0 + 1) := by
      have : ((n / Y n : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hq_lo
      linarith
    have hX1_pos : 0 < X (j0 + 1) := X_pos (j0 + 1)
    have hlogX1_pos : 0 < Real.log (X (j0 + 1)) := by linarith [log_ge_10000_of_ge_M1 hX1_ge_M1]
    have hlogy_pos : 0 < Real.log y := by linarith [log_ge_10000_of_ge_M1 hy_ge_M1]
    have hA_lo : (9996 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1))) ≤ ((A_j j0).card : ℝ) := by
      unfold A_j; rw [X_succ (j0 + 1)]; exact (card_primes_Ioc_ratio_tight hX1_ge_M1).1
    have h11y_eq : (11 / 10 : ℝ) * y = (n : ℝ) / X j0 := by
      dsimp only [y]; rw [X_succ j0]; field_simp [(X_pos j0).ne']
    have hch_ne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hU_ne : ∏ u ∈ U, u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu => by
      have := Finset.mem_Ioc.mp (hU_sub hu); omega
    have hsum_hi :
        ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) ≤
        (100002 / 100000 : ℝ) * (t : ℝ) * ((9536 / 100000 : ℝ) / Real.log y) := by
      rw [Nat.cast_sum]
      have hpw : ∀ p ∈ B_j n j0,
          ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ≤
            (100002 / 100000 : ℝ) * ((t : ℝ) * ((1 : ℝ) / (p : ℝ))) := by
        intro p hp
        have hpRaw := B_j_subset_raw n j0 hp
        simp only [B_j, Finset.mem_filter, Finset.mem_Ioc] at hp
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hpRaw
        have hYp : Y n < p := lt_of_le_of_lt (le_max_left _ _) hp.1.1
        have hpsq : 2 * n + t < p ^ 2 := lt_of_lt_of_le hsq (Nat.pow_le_pow_left hYp.le 2)
        have hv : (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p ≤ t / p + 2 := by
          rw [Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply]
          have h1 : (Nat.choose (2 * n) n).factorization p ≤ 1 := Nat.factorization_choose_le_one (by omega)
          have h2 := factorization_prod_U_le hpRaw.2 hU_sub hpsq
          omega
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpRaw.2.pos
        have hp_le_11y : (p : ℝ) ≤ (11 / 10 : ℝ) * y := by
          rw [h11y_eq]
          exact le_trans (by exact_mod_cast hpRaw.1.2) (Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (X_pos j0).le))
        have htp_big : (100000 : ℝ) ≤ (t : ℝ) / (p : ℝ) := by
          have h1 : (t : ℝ) / ((11 / 10 : ℝ) * y) ≤ (t : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg t) hp_pos hp_le_11y
          have h2 : (t : ℝ) / ((11 / 10 : ℝ) * y) = (10 / 11 : ℝ) * ((t : ℝ) * X (j0 + 1) / (n : ℝ)) := by
            dsimp only [y]; field_simp [hX1_pos.ne', hn_pos.ne']
          have h3 : (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * X (j0 + 1) / (n : ℝ) ≤
              (t : ℝ) * X (j0 + 1) / (n : ℝ) := by gcongr
          have h4 : (10 / 11 : ℝ) * ((1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * X (j0 + 1) / (n : ℝ)) =
              (10 / 77 : ℝ) * (X (j0 + 1) / Real.log (n : ℝ)) := by
            field_simp [hn_pos.ne', hlogn_pos.ne']; ring
          have h5 : ((n / Y n : ℕ) : ℝ) / (11 / 10 : ℝ) ≤ X (j0 + 1) := by
            have : ((n / Y n : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hq_lo
            linarith
          have h6 : (10 / 77 : ℝ) * (((n / Y n : ℕ) : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ))) ≤
              (10 / 77 : ℝ) * (X (j0 + 1) / Real.log (n : ℝ)) := by
            have : ((n / Y n : ℕ) : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ)) =
                (((n / Y n : ℕ) : ℝ) / (11 / 10 : ℝ)) / Real.log (n : ℝ) := by ring
            rw [this]; gcongr
          linarith
        have hvR1 : ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ≤
            ((t / p : ℕ) : ℝ) + 2 := by exact_mod_cast hv
        have hvR : ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ≤
            (t : ℝ) / (p : ℝ) + 2 := by
          linarith only [hvR1, Nat.cast_div_le (m := t) (n := p) (α := ℝ)]
        rw [mul_one_div]; linarith only [hvR, htp_big]
      calc ∑ p ∈ B_j n j0, ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ)
        _ ≤ ∑ p ∈ B_j n j0, (100002 / 100000 : ℝ) * ((t : ℝ) * ((1 : ℝ) / (p : ℝ))) :=
            Finset.sum_le_sum hpw
        _ = (100002 / 100000 : ℝ) * (t : ℝ) * ∑ p ∈ B_j n j0, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (100002 / 100000 : ℝ) * (t : ℝ) *
              ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊(11 / 10 : ℝ) * y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
            gcongr
            rw [h11y_eq]; exact B_j_subset_raw n j0
        _ ≤ (100002 / 100000 : ℝ) * (t : ℝ) * ((9536 / 100000 : ℝ) / Real.log y) := by
            gcongr; exact (sum_inv_primes_Ioc_ratio_bounds hy_ge_M1).2
    have hX1_le : X (j0 + 1) ≤ (n : ℝ) ^ ((36 : ℝ) / 100) := by
      rw [X_succ j0]; linarith [lt_J_min_imp hj0]
    have hlogX1_le : Real.log (X (j0 + 1)) ≤ (36 / 100 : ℝ) * Real.log (n : ℝ) := by
      calc Real.log (X (j0 + 1)) ≤ Real.log ((n : ℝ) ^ ((36 : ℝ) / 100)) :=
            Real.log_le_log hX1_pos hX1_le
        _ = (36 / 100 : ℝ) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
    have hlogy_ge : (64 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log y := by
      dsimp only [y]; rw [Real.log_div hn_pos.ne' hX1_pos.ne']; linarith
    have hlog_rat : Real.log (X (j0 + 1)) / Real.log y ≤ 9 / 16 := by
      rw [div_le_div_iff₀ hlogy_pos (by norm_num)]; linarith
    have hinv_X1 : 1 / X (j0 + 1) ≤ (11 / 10 : ℝ) / (q : ℝ) := by
      rw [div_le_div_iff₀ hX1_pos hq_pos]; linarith
    have hden_pos : 0 < (9996 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1))) := by positivity
    have hdiv_hi :
        ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) /
          ((A_j j0).card : ℝ) ≤ (595 / 1000 : ℝ) * ((t : ℝ) / (q : ℝ)) := by
      have h1 : ((∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℕ) : ℝ) /
            ((A_j j0).card : ℝ) ≤
          ((100002 / 100000 : ℝ) * (t : ℝ) * ((9536 / 100000 : ℝ) / Real.log y)) /
            ((9996 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1)))) :=
        div_le_div₀ (by positivity) hsum_hi hden_pos hA_lo
      have h2 : ((100002 / 100000 : ℝ) * (t : ℝ) * ((9536 / 100000 : ℝ) / Real.log y)) /
            ((9996 / 100000 : ℝ) * (X (j0 + 1) / Real.log (X (j0 + 1)))) =
          ((100002 / 100000 : ℝ) * (9536 / 9996 : ℝ)) *
            (Real.log (X (j0 + 1)) / Real.log y) * ((t : ℝ) * (1 / X (j0 + 1))) := by
        field_simp [hX1_pos.ne', hlogX1_pos.ne', hlogy_pos.ne']
      have h3 : ((100002 / 100000 : ℝ) * (9536 / 9996 : ℝ)) *
            (Real.log (X (j0 + 1)) / Real.log y) * ((t : ℝ) * (1 / X (j0 + 1))) ≤
          ((100002 / 100000 : ℝ) * (9536 / 9996 : ℝ)) * (9 / 16 : ℝ) *
            ((t : ℝ) * ((11 / 10 : ℝ) / (q : ℝ))) := by
        gcongr
      have h4 : ((100002 / 100000 : ℝ) * (9536 / 9996 : ℝ)) * (9 / 16 : ℝ) *
            ((t : ℝ) * ((11 / 10 : ℝ) / (q : ℝ))) =
          ((100002 / 100000 : ℝ) * (9536 / 9996 : ℝ) * (9 / 16 : ℝ) * (11 / 10 : ℝ)) *
            ((t : ℝ) / (q : ℝ)) := by ring
      have htq_nn : 0 ≤ (t : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg t) hq_pos.le
      have hcoef : (100002 / 100000 : ℝ) * (9536 / 9996 : ℝ) * (9 / 16 : ℝ) * (11 / 10 : ℝ) ≤
          (595 / 1000 : ℝ) := by norm_num
      have h5 := mul_le_mul_of_nonneg_right hcoef htq_nn
      linarith only [h1, h2, h3, h4, h5]
    have hone_le : (1 : ℝ) ≤ (5 / 1000 : ℝ) * ((t : ℝ) / (q : ℝ)) := by
      have htq_big : (10 ^ 6 : ℝ) ≤ (t : ℝ) / (q : ℝ) :=
        htY_big.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg t) hq_pos (by exact_mod_cast hq_hi))
      linarith only [htq_big]
    set S := ∑ p ∈ B_j n j0, (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p
    have hcast_le :
        (((cyclicPairing (A_j j0) (B_j n j0)
            (fun p => (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p)
            (A_j_card_pos j0)).filter (fun qp => qp.1 = q)).card : ℝ) ≤
        ((S / (A_j j0).card : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith only [hcast_le, hdiv_hi, hone_le, Nat.cast_div_le (m := S) (n := (A_j j0).card) (α := ℝ)]
  · have hempty : (E_mid2 n U).filter (fun qp => qp.1 = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro qp hqp heq
      unfold E_mid2 at hqp
      rw [Finset.mem_biUnion] at hqp
      obtain ⟨j, hj, hmem⟩ := hqp
      exact hex ⟨j, Finset.mem_range.mp hj, heq ▸ (cyclicPairing_mem hmem).1⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma eventually_profile_extra_basic :
    ∀ᶠ n : ℕ in atTop,
      4 * M_cut < ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ∧
      4 * M_cut < n / Y n ∧
      4 * M_cut ≤ Y n ∧
      (11 / 10 : ℝ) * (M1 : ℝ) ≤ (Y n : ℝ) ∧
      (11 / 10 : ℝ) * (M1 : ℝ) ≤ ((n / Y n : ℕ) : ℝ) ∧
      X 1 < (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (11 / 10 : ℝ) * (M1 : ℝ) ≤ (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (10000 : ℝ) ≤ Real.log (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) := by
  have hp004 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 1000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 1000)).comp tendsto_natCast_atTop_atTop
  have hp065 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((13 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 20)).comp tendsto_natCast_atTop_atTop
  have hp035 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((7 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_Y_bounds,
    hp004.eventually (eventually_ge_atTop (max (max (8 * (M_cut : ℝ) + 10) (2 * X 1 + 10))
      (max (3 * (M1 : ℝ) + 10) (2 * Real.exp 10000 + 10)))),
    hp065.eventually (eventually_ge_atTop (max (8 * (M_cut : ℝ) + 10) (3 * (M1 : ℝ) + 10))),
    hp035.eventually (eventually_ge_atTop (max (8 * (M_cut : ℝ) + 10) (3 * (M1 : ℝ) + 10)))]
    with n hYb h004 h065 h035
  have hn100 : 100 ≤ n := hYb.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY_pos : 0 < Y n := hYb.2.1
  have hY_posR : (0 : ℝ) < (Y n : ℝ) := Nat.cast_pos.mpr hY_pos
  have h004_a : 8 * (M_cut : ℝ) + 10 ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h004)
  have h004_b : 2 * X 1 + 10 ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h004)
  have h004_c : 3 * (M1 : ℝ) + 10 ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h004)
  have h004_d : 2 * Real.exp 10000 + 10 ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h004)
  have h065_a : 8 * (M_cut : ℝ) + 10 ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := le_trans (le_max_left _ _) h065
  have h065_b : 3 * (M1 : ℝ) + 10 ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := le_trans (le_max_right _ _) h065
  have h035_a : 8 * (M_cut : ℝ) + 10 ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := le_trans (le_max_left _ _) h035
  have h035_b : 3 * (M1 : ℝ) + 10 ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := le_trans (le_max_right _ _) h035
  have hfl004_gt : (1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000) ≤ (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((n : ℝ) ^ ((4 : ℝ) / 1000))
    linarith only [h1, h004_a, Nat.cast_nonneg (α := ℝ) M_cut]
  have hY_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) ≤ (Y n : ℝ) := by
    have h1 : (n : ℝ) ^ ((13 : ℝ) / 20) - 1 < (Y n : ℝ) := by
      unfold Y; exact Nat.sub_one_lt_floor _
    linarith only [h1, h065_a, Nat.cast_nonneg (α := ℝ) M_cut]
  have hY_le_rpow : (Y n : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hmul35 : (n : ℝ) ^ ((13 : ℝ) / 20) * (n : ℝ) ^ ((7 : ℝ) / 20) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hdivY_ge : (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (n : ℝ) / (Y n : ℝ) := by
    rw [le_div_iff₀ hY_posR]
    have h1 := mul_le_mul_of_nonneg_left hY_le_rpow (Real.rpow_nonneg hn_pos.le ((7 : ℝ) / 20))
    linarith only [h1, hmul35]
  have hnY_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤ ((n / Y n : ℕ) : ℝ) := by
    have hrem : (n : ℝ) / (Y n : ℝ) - 1 < ((n / Y n : ℕ) : ℝ) := by
      have h1 : n < Y n * (n / Y n + 1) := by
        rw [mul_add, mul_one]; have := Nat.div_add_mod n (Y n); have := Nat.mod_lt n hY_pos; omega
      have h1R : (n : ℝ) < (Y n : ℝ) * (((n / Y n : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hY_posR]; linarith only [h1R]
    linarith only [hrem, hdivY_ge, h035_a, Nat.cast_nonneg (α := ℝ) M_cut]
  have hlog_fl : (10000 : ℝ) ≤ Real.log (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) := by
    have hexp : Real.exp 10000 ≤ (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) := by
      linarith only [hfl004_gt, h004_d]
    calc (10000 : ℝ) = Real.log (Real.exp 10000) := (Real.log_exp 10000).symm
      _ ≤ Real.log (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) := Real.log_le_log (Real.exp_pos 10000) hexp
  refine ⟨?_, ?_, ?_, by linarith only [hY_ge_half, h065_b, Nat.cast_nonneg (α := ℝ) M1],
    by linarith only [hnY_ge, h035_b, Nat.cast_nonneg (α := ℝ) M1],
    by linarith only [hfl004_gt, h004_b],
    by linarith only [hfl004_gt, h004_c, Nat.cast_nonneg (α := ℝ) M1], hlog_fl⟩
  · exact_mod_cast (by linarith only [hfl004_gt, h004_a] : (4 * M_cut : ℝ) < (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ))
  · exact_mod_cast (by linarith only [hnY_ge, h035_a] : (4 * M_cut : ℝ) < ((n / Y n : ℕ) : ℝ))
  · exact_mod_cast (by linarith only [hY_ge_half, h065_a] : (4 * M_cut : ℝ) ≤ (Y n : ℝ))

private lemma eventually_profile_extra_rates {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 100)
    (t : ℕ → ℕ)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 (C0 + ε))) :
    ∀ᶠ n : ℕ in atTop,
      (100000 : ℝ) ≤ (10 / 77 : ℝ) *
        ((⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ))) ∧
      (100000 : ℝ) ≤ (10 / 77 : ℝ) *
        (((n / Y n : ℕ) : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ))) ∧
      (10 ^ 6 : ℝ) ≤ (t n : ℝ) / (Y n : ℝ) ∧
      (3 / 1000 : ℝ) ≤ Real.log (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / Real.log (n : ℝ) ∧
      ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ))⌋₊ < Y n := by
  have hp004 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 1000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 1000)).comp tendsto_natCast_atTop_atTop
  have hp004_log : Tendsto (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 1000) / Real.log (n : ℝ)) atTop atTop :=
    tendsto_rpow_div_log (4 / 1000) (by norm_num)
  have hp035_log : Tendsto (fun n : ℕ => (n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ)) atTop atTop :=
    tendsto_rpow_div_log (7 / 20) (by norm_num)
  have hp035 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((7 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_Y_bounds, eventually_t_bounds hε0 hε1 t ht,
    hp004.eventually (eventually_ge_atTop (10 : ℝ)),
    hp004_log.eventually (eventually_ge_atTop (2 * 10 ^ 6 : ℝ)),
    hp035_log.eventually (eventually_ge_atTop (10 ^ 7 : ℝ)),
    hp035.eventually (eventually_ge_atTop (10 : ℝ)),
    hlog_top.eventually (eventually_ge_atTop (10000 : ℝ))]
    with n hYb htb h004 h004l h035l h035 hlogn
  have hn100 : 100 ≤ n := hYb.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY_pos : 0 < Y n := hYb.2.1
  have hY_posR : (0 : ℝ) < (Y n : ℝ) := Nat.cast_pos.mpr hY_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hfl004_gt : (1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000) ≤ (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((n : ℝ) ^ ((4 : ℝ) / 1000))
    linarith only [h1, h004]
  have hY_le_rpow : (Y n : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hmul35 : (n : ℝ) ^ ((13 : ℝ) / 20) * (n : ℝ) ^ ((7 : ℝ) / 20) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hdivY_ge : (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (n : ℝ) / (Y n : ℝ) := by
    rw [le_div_iff₀ hY_posR]
    have h1 := mul_le_mul_of_nonneg_left hY_le_rpow (Real.rpow_nonneg hn_pos.le ((7 : ℝ) / 20))
    linarith only [h1, hmul35]
  have hnY_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤ ((n / Y n : ℕ) : ℝ) := by
    have hrem : (n : ℝ) / (Y n : ℝ) - 1 < ((n / Y n : ℕ) : ℝ) := by
      have h1 : n < Y n * (n / Y n + 1) := by
        rw [mul_add, mul_one]; have := Nat.div_add_mod n (Y n); have := Nat.mod_lt n hY_pos; omega
      have h1R : (n : ℝ) < (Y n : ℝ) * (((n / Y n : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hY_posR]; linarith only [h1R]
    linarith only [hrem, hdivY_ge, h035]
  have htY_ge : (10 ^ 6 : ℝ) ≤ (t n : ℝ) / (Y n : ℝ) := by
    have h1 : (n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ) ≤
        ((n : ℝ) / Real.log (n : ℝ)) / (Y n : ℝ) := by
      rw [le_div_iff₀ hY_posR]
      have hstep : (n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ) * (Y n : ℝ) ≤
          (n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_left hY_le_rpow (div_nonneg (Real.rpow_nonneg hn_pos.le _) hlogn_pos.le)
      have hrew : (n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) =
          (n : ℝ) / Real.log (n : ℝ) := by rw [div_mul_eq_mul_div, mul_comm, hmul35]
      linarith only [hstep, hrew]
    have h2 := div_le_div_of_nonneg_right htb.2.2.1 hY_posR.le
    rw [mul_div_assoc] at h2
    linarith only [h1, h2, h035l]
  have hlog_rat : (3 / 1000 : ℝ) ≤
      Real.log (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos]
    have h1 : Real.log ((1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000)) ≤
        Real.log (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) :=
      Real.log_le_log (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _)) hfl004_gt
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos] at h1
    have hlog2 : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      linarith only [h, hinv]
    linarith only [h1, hlog2, hlogn]
  have h121_lt_Y : ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ))⌋₊ < Y n := by
    have h2nY_lt : 2 * (n / Y n) < Y n := hYb.2.2.2.2.2.2.1
    have hdiv_lt : (n : ℝ) / (Y n : ℝ) < ((n / Y n : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hY_posR]
      have hrem : n < Y n * (n / Y n + 1) := by
        rw [mul_add, mul_one]; have := Nat.div_add_mod n (Y n); have := Nat.mod_lt n hY_pos; omega
      have hremR : (n : ℝ) < (Y n : ℝ) * (((n / Y n : ℕ) : ℝ) + 1) := by exact_mod_cast hrem
      linarith only [hremR]
    have hR : (121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ)) < (Y n : ℝ) := by
      have h2R : (2 : ℝ) * ((n / Y n : ℕ) : ℝ) < (Y n : ℝ) := by exact_mod_cast h2nY_lt
      have hnY2 : (2 : ℝ) ≤ ((n / Y n : ℕ) : ℝ) := by exact_mod_cast hYb.2.2.2.2.2.2.2.2.1
      linarith only [hdiv_lt, h2R, hnY2]
    have hfl_le : (⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ))⌋₊ : ℝ) ≤
        (121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ)) :=
      Nat.floor_le (by positivity)
    exact_mod_cast (lt_of_le_of_lt hfl_le hR)
  refine ⟨?_, ?_, htY_ge, hlog_rat, h121_lt_Y⟩
  · have h1 : ((1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000)) / ((11 / 10 : ℝ) * Real.log (n : ℝ)) ≤
        (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_right hfl004_gt (by positivity)
    have h2 : ((1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000)) / ((11 / 10 : ℝ) * Real.log (n : ℝ)) =
        (5 / 11 : ℝ) * ((n : ℝ) ^ ((4 : ℝ) / 1000) / Real.log (n : ℝ)) := by ring
    linarith only [h1, h2, h004l]
  · have h1 : ((1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20)) / ((11 / 10 : ℝ) * Real.log (n : ℝ)) ≤
        ((n / Y n : ℕ) : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_right hnY_ge (by positivity)
    have h2 : ((1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20)) / ((11 / 10 : ℝ) * Real.log (n : ℝ)) =
        (5 / 11 : ℝ) * ((n : ℝ) ^ ((7 : ℝ) / 20) / Real.log (n : ℝ)) := by ring
    linarith only [h1, h2, h035l]

private lemma exists_T_mid_profile_at {ε : ℝ} (hε0 : 0 < ε)
    {n tn : ℕ} {Un : Finset ℕ}
    (hU_sub : Un ⊆ Finset.Ioc (2 * n) (2 * n + tn))
    (hU_smooth : ∀ u ∈ Un, ∀ p, p.Prime → p ∣ u → p ≤ n / M_cut)
    (hU_mem : ∀ u ∈ Finset.Ioc (2 * n) (2 * n + tn),
      (∀ p, p.Prime → p ∣ u → p ≤ n / M_cut) → u ∈ Un)
    (hn100 : 100 ≤ n) (hY_pos : 0 < Y n) (h2M_lt_Y : 2 * M_cut < Y n)
    (hY_M0 : (M0 : ℝ) ≤ (Y n : ℝ) / (11 / 10 : ℝ)) (hY_le_div : Y n ≤ n / M_cut)
    (h3n_sq : 3 * n < (Y n) ^ 2) (h2nY_lt_Y : 2 * (n / Y n) < Y n)
    (h2nY_ge2 : 2 ≤ n / Y n)
    (hX_pow : (11 / 10 : ℝ) * ((n : ℝ) / (Y n : ℝ)) ≤ (n : ℝ) ^ ((36 : ℝ) / 100))
    (ht_lo : (99 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (tn : ℝ))
    (ht_hi : (tn : ℝ) ≤ (101 / 100 : ℝ) * (C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)))
    (ht17 : (1 / 7 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (tn : ℝ))
    (ht18 : (tn : ℝ) ≤ (18 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))
    (htn : tn ≤ n) (htY : (100 : ℝ) ≤ (tn : ℝ) / (Y n : ℝ))
    (hMerr : (M_cut : ℝ) ≤ (1 / 1000 : ℝ) * (C0 / (2 * (M_cut : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)))
    (hBk : ∀ k ∈ Finset.Icc 14 (M_cut - 1),
      ((B_k n k).card : ℝ) ≤ (101 / 100 : ℝ) *
        ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) * ((n : ℝ) / Real.log (n : ℝ)))
    (hUq : ∀ q ∈ (Finset.Icc 29 (4 * M_cut)).filter Nat.Prime,
      (99 / 100 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        ((∏ u ∈ Un, u).factorization q : ℝ))
    (h4M_lt_qlo : 4 * M_cut < ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊)
    (h4M_lt_nY : 4 * M_cut < n / Y n)
    (h4M_le_Y : 4 * M_cut ≤ Y n)
    (hY_M1 : (11 / 10 : ℝ) * (M1 : ℝ) ≤ (Y n : ℝ))
    (hM1_le_nY : (11 / 10 : ℝ) * (M1 : ℝ) ≤ ((n / Y n : ℕ) : ℝ))
    (hX1_lt_qlo : X 1 < (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ))
    (hM1_le_qlo : (11 / 10 : ℝ) * (M1 : ℝ) ≤ (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ))
    (hlog_qlo : (10000 : ℝ) ≤ Real.log (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ))
    (htp_qlo : (100000 : ℝ) ≤ (10 / 77 : ℝ) *
      ((⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ))))
    (htp_nY : (100000 : ℝ) ≤ (10 / 77 : ℝ) *
      (((n / Y n : ℕ) : ℝ) / ((11 / 10 : ℝ) * Real.log (n : ℝ))))
    (htY_big : (10 ^ 6 : ℝ) ≤ (tn : ℝ) / (Y n : ℝ))
    (hlog_rat : (3 / 1000 : ℝ) ≤ Real.log (⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ : ℝ) / Real.log (n : ℝ))
    (h121_lt_Y : ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ))⌋₊ < Y n) :
    ∃ T_mid : Finset ℕ,
      T_mid ⊆ Finset.Ioc n (2 * n) ∧
      (∀ b ∈ T_mid, ∃ q p, q.Prime ∧ p.Prime ∧ 29 ≤ q ∧ q < Y n ∧
        Y n < p ∧ p ≤ n / 14 ∧ b = q * p) ∧
      (∀ p, p.Prime → Y n < p → p ≤ n / 14 →
        (∏ b ∈ T_mid, b).factorization p =
          (Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization p) ∧
      (∀ p, p.Prime → (p ≤ 23 ∨ n / 14 < p) →
        (∏ b ∈ T_mid, b).factorization p = 0) ∧
      (∀ q, q.Prime → 2 * (n / Y n) < q → q ≤ Y n →
        (∏ b ∈ T_mid, b).factorization q = 0) ∧
      (∀ q, q.Prime → 29 ≤ q → q ≤ Y n →
        (∏ b ∈ T_mid, b).factorization q ≤
          (Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q ∧
        ⌊(1 / 5 : ℝ) * (tn : ℝ) / (q : ℝ)⌋₊ ≤
          (Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q -
            (∏ b ∈ T_mid, b).factorization q) ∧
      (∀ q, q.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ q → q ≤ n / Y n →
        (949 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
            ((tn : ℝ) / (q : ℝ)) ≤
          ((∏ b ∈ T_mid, b).factorization q : ℝ) ∧
        ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤
          (1053 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
            ((tn : ℝ) / (q : ℝ))) ∧
      (∀ q, q.Prime → n / Y n < q → q ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ))⌋₊ →
        ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤ (60 / 100 : ℝ) * ((tn : ℝ) / (q : ℝ))) ∧
      (∀ q, q.Prime → ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ))⌋₊ < q → q ≤ Y n →
        (∏ b ∈ T_mid, b).factorization q = 0) := by
  have hn1 : 1 < n := by omega
  have hsq : 2 * n + tn < (Y n) ^ 2 := by omega
  let E_mid : Finset (ℕ × ℕ) := E_mid1 n ∪ E_mid2 n Un
  let T_mid : Finset ℕ := E_mid.image (fun qp : ℕ × ℕ => qp.1 * qp.2)
  have hE_disj : Disjoint (E_mid1 n) (E_mid2 n Un) := by
    rw [Finset.disjoint_left]
    intro qp h1 h2
    have hgt := (E_mid1_mem_spec h1).2.2.2.2.1
    have hle := (E_mid2_mem_spec hY_pos hY_le_div h2nY_ge2 h2).2.2.2.2.2.1
    omega
  have hE_spec : ∀ qp ∈ E_mid,
      qp.1.Prime ∧ qp.2.Prime ∧ 29 ≤ qp.1 ∧ qp.1 < Y n ∧ Y n < qp.2 ∧ qp.2 ≤ n / 14 ∧
        n < qp.1 * qp.2 ∧ qp.1 * qp.2 ≤ 2 * n := by
    intro qp hqp
    rcases Finset.mem_union.mp hqp with h1 | h2
    · have ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h⟩ := E_mid1_mem_spec h1
      exact ⟨h1a, h1b, h1c, by omega, by omega, h1f, h1g, h1h⟩
    · have ⟨h2a, h2b, h2c, h2d, h2e, h2f, h2g, h2h⟩ :=
        E_mid2_mem_spec hY_pos hY_le_div h2nY_ge2 h2
      have hM : 1000 ≤ M_cut := M_cut_ge
      have hp14 : qp.2 ≤ n / 14 := le_trans h2f (Nat.div_le_div_left (by omega) (by omega))
      exact ⟨h2a, h2b, by omega, by omega, h2e, hp14, h2g, h2h⟩
  have hSemi := semiprime_image_spec E_mid (Y n) fun qp hqp => by
    have ⟨h1, h2, _, h4, h5, _, _, _⟩ := hE_spec qp hqp
    exact ⟨h1, h2, h4, h5⟩
  have hch_ne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hU_ne : ∏ u ∈ Un, u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu => by
    have := Finset.mem_Ioc.mp (hU_sub hu); omega
  have hfac_eq_E2 : ∀ q, q.Prime → 4 * M_cut < q → q < Y n →
      (∏ b ∈ T_mid, b).factorization q = ((E_mid2 n Un).filter (fun qp => qp.1 = q)).card := by
    intro q hq hq4M hqY
    rw [hSemi.2.1 q hq hqY]
    have hfilt : E_mid.filter (fun qp => qp.1 = q) = (E_mid2 n Un).filter (fun qp => qp.1 = q) := by
      ext qp
      simp only [E_mid, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, heq⟩
        · exfalso; have := (E_mid1_mem_spec h1).2.2.2.1; omega
        · exact ⟨h2, heq⟩
      · rintro ⟨h2, heq⟩; exact ⟨Or.inr h2, heq⟩
    rw [hfilt]
  refine ⟨T_mid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    simp only [T_mid, Finset.mem_image] at hb
    obtain ⟨qp, hqp, rfl⟩ := hb
    exact Finset.mem_Ioc.mpr ⟨(hE_spec qp hqp).2.2.2.2.2.2.1, (hE_spec qp hqp).2.2.2.2.2.2.2⟩
  · intro b hb
    simp only [T_mid, Finset.mem_image] at hb
    obtain ⟨qp, hqp, rfl⟩ := hb
    have ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hE_spec qp hqp
    exact ⟨qp.1, qp.2, h1, h2, h3, h4, h5, h6, rfl⟩
  · intro p hp hp_lo hp_hi
    rw [hSemi.1 p hp hp_lo]
    have hfilt_union : E_mid.filter (fun qp => qp.2 = p) =
        (E_mid1 n).filter (fun qp => qp.2 = p) ∪ (E_mid2 n Un).filter (fun qp => qp.2 = p) := by
      ext qp; simp [E_mid, Finset.mem_union, Finset.mem_filter]; tauto
    have hfilt_disj : Disjoint ((E_mid1 n).filter (fun qp => qp.2 = p))
        ((E_mid2 n Un).filter (fun qp => qp.2 = p)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hE_disj
    rw [hfilt_union, Finset.card_union_of_disjoint hfilt_disj]
    by_cases hpM : p ≤ n / M_cut
    · have h1_zero : (E_mid1 n).filter (fun qp => qp.2 = p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro qp hqp heq
        have := (E_mid1_mem_spec hqp).2.2.2.2.1; omega
      rw [h1_zero, Finset.card_empty, zero_add]
      exact E_mid2_card_snd hp hp_lo hpM hY_pos hY_le_div hU_sub hsq ht18 hX_pow hn1
    · have h2_zero : (E_mid2 n Un).filter (fun qp => qp.2 = p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro qp hqp heq
        have := (E_mid2_mem_spec hY_pos hY_le_div h2nY_ge2 hqp).2.2.2.2.2.1; omega
      rw [h2_zero, Finset.card_empty, add_zero]
      have hpsq : 2 * n < p ^ 2 := by
        have : (Y n) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_lo.le 2; omega
      rw [E_mid1_card_snd hp (by omega) hp_hi hpsq, Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply]
      have hU_zero : (∏ u ∈ Un, u).factorization p = 0 := by
        rw [Nat.factorization_prod (fun u hu => by have := Finset.mem_Ioc.mp (hU_sub hu); omega),
          Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun u hu => Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
        have := hU_smooth u hu p hp hdvd; omega
      omega
  · intro p hp hcase
    rcases hcase with h23 | h14
    · rw [hSemi.2.1 p hp (by have := M_cut_ge; omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro qp hqp heq; have := (hE_spec qp hqp).2.2.1; omega
    · have hp_gt_Y : Y n < p := by
        have hM := M_cut_ge
        have : n / M_cut ≤ n / 14 := Nat.div_le_div_left (by omega) (by omega)
        omega
      rw [hSemi.1 p hp hp_gt_Y, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro qp hqp heq; have := (hE_spec qp hqp).2.2.2.2.2.1; omega
  · intro q hq hq_lo hq_hi
    by_cases hqY : q = Y n
    · exact hSemi.2.2 q hq hqY
    · rw [hSemi.2.1 q hq (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro qp hqp heq
      rcases Finset.mem_union.mp hqp with h1 | h2
      · have := (E_mid1_mem_spec h1).2.2.2.1; omega
      · have := (E_mid2_mem_spec hY_pos hY_le_div h2nY_ge2 h2).2.2.2.1; omega
  · intro q hq hq29 hqY
    have hRHS_ge_U : (∏ u ∈ Un, u).factorization q ≤
        (Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q := by
      rw [Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply]; omega
    have hT_le_sum : (∏ b ∈ T_mid, b).factorization q ≤
        ((E_mid1 n).filter (fun qp => qp.1 = q)).card +
        ((E_mid2 n Un).filter (fun qp => qp.1 = q)).card := by
      by_cases hqeq : q = Y n
      · rw [hSemi.2.2 q hq hqeq]; exact Nat.zero_le _
      · rw [hSemi.2.1 q hq (by omega)]
        have hfilt_union : E_mid.filter (fun qp => qp.1 = q) =
            (E_mid1 n).filter (fun qp => qp.1 = q) ∪ (E_mid2 n Un).filter (fun qp => qp.1 = q) := by
          ext qp; simp [E_mid, Finset.mem_union, Finset.mem_filter]; tauto
        rw [hfilt_union]; exact Finset.card_union_le _ _
    have hT_le_sumR : ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤
        (((E_mid1 n).filter (fun qp => qp.1 = q)).card : ℝ) +
        (((E_mid2 n Un).filter (fun qp => qp.1 = q)).card : ℝ) := by exact_mod_cast hT_le_sum
    have hmarg := exists_T_mid_at_margin hε0 hq hq29 hqY hU_sub hU_mem hn100 hY_pos hY_M0
      hY_le_div h3n_sq h2nY_ge2 hX_pow ht_lo ht_hi ht17 ht18 htn htY hMerr hBk hUq
    have hT_le_U : (∏ b ∈ T_mid, b).factorization q ≤ (∏ u ∈ Un, u).factorization q := by
      have hnonneg : 0 ≤ (1 / 5 : ℝ) * (tn : ℝ) / (q : ℝ) := by positivity
      exact_mod_cast (by linarith : ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤ ((∏ u ∈ Un, u).factorization q : ℝ))
    have hT_le_RHS : (∏ b ∈ T_mid, b).factorization q ≤
        (Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q := le_trans hT_le_U hRHS_ge_U
    refine ⟨hT_le_RHS, Nat.floor_le_of_le ?_⟩
    rw [Nat.cast_sub hT_le_RHS]
    have hRHS_ge_UR : ((∏ u ∈ Un, u).factorization q : ℝ) ≤
        ((Nat.choose (2 * n) n * ∏ u ∈ Un, u).factorization q : ℝ) := by exact_mod_cast hRHS_ge_U
    linarith
  · -- Band 1: interior two-sided Abel profile
    intro q hq hq_lo hq_hi
    have hq_lt_Y : q < Y n := by omega
    rw [hfac_eq_E2 q hq (by omega) hq_lt_Y]
    exact E_mid2_card_fst_profile_interior hq hq_lo hq_hi hn1 hY_pos hY_le_div htn
      hU_sub hU_mem hsq ht17 ht18 hX_pow h4M_le_Y (by linarith)
      hX1_lt_qlo hM1_le_qlo hlog_qlo htp_qlo htY_big hlog_rat
  · -- Band 2: boundary bucket upper bound
    intro q hq hq_lo hq_hi
    have hq_lt_Y : q < Y n := lt_of_le_of_lt hq_hi h121_lt_Y
    rw [hfac_eq_E2 q hq (by omega) hq_lt_Y]
    exact E_mid2_card_fst_boundary_ub hq hq_lo hq_lt_Y.le hn1 hY_pos hU_sub hsq ht17 ht18
      hX_pow hY_M1 hM1_le_nY htp_nY htY_big
  · -- Band 3: exact vanishing above `⌊(121 / 100) * (n / Y n)⌋₊`
    intro q hq hq_lo hq_hi
    by_cases hqY : q = Y n
    · exact hSemi.2.2 q hq hqY
    · rw [hSemi.2.1 q hq (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro qp hqp heq
      rcases Finset.mem_union.mp hqp with h1 | h2
      · have := (E_mid1_mem_spec h1).2.2.2.1
        have h121_ge : n / Y n ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ))⌋₊ := by
          refine Nat.le_floor ?_
          have hdiv : ((n / Y n : ℕ) : ℝ) ≤ (n : ℝ) / (Y n : ℝ) := Nat.cast_div_le
          linarith [Nat.cast_nonneg (α := ℝ) (n / Y n)]
        omega
      · unfold E_mid2 at h2
        rw [Finset.mem_biUnion] at h2
        obtain ⟨j, hj, hmem⟩ := h2
        rw [Finset.mem_range] at hj
        have hqA := (cyclicPairing_mem hmem).1
        simp only [A_j, Finset.mem_filter, Finset.mem_Ioc] at hqA
        have hXj_lt : X j < (n : ℝ) / (Y n : ℝ) := lt_J_min_imp hj
        have hX2 : X (j + 2) = (121 / 100 : ℝ) * X j := by
          rw [X_succ (j + 1), X_succ j]; ring
        have hqp_le : (qp.1 : ℝ) ≤ X (j + 2) :=
          le_trans (by exact_mod_cast hqA.1.2) (Nat.floor_le (X_pos _).le)
        have hqp_lt : (qp.1 : ℝ) < (121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ)) := by linarith
        have hqp_fl : qp.1 ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ))⌋₊ := Nat.le_floor hqp_lt.le
        omega

/-- Sharp Stage 3 profile theorem: exports the same `T_mid` as `exists_T_mid` together with
two-sided Abel-summation profile bounds on `q ∈ [⌊n^(4/1000)⌋₊, n / Y n]`, an upper bound
on the `≤ 6`-micro-shell boundary band `(n / Y n, ⌊(121/100) * (n / Y n)⌋₊]`, and exact
vanishing on `(⌊(121/100) * (n / Y n)⌋₊, Y n]`. -/
theorem exists_T_mid_profile {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 100)
    (t : ℕ → ℕ)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 (C0 + ε)))
    (U : ℕ → Finset ℕ)
    (hU_sub : ∀ n, U n ⊆ Finset.Ioc (2 * n) (2 * n + t n))
    (hU_smooth : ∀ n, ∀ u ∈ U n, ∀ p, p.Prime → p ∣ u → p ≤ n / M_cut)
    (hU_mem : ∀ n, ∀ u ∈ Finset.Ioc (2 * n) (2 * n + t n),
      (∀ p, p.Prime → p ∣ u → p ≤ n / M_cut) → u ∈ U n)
    (hU_small_q : ∀ q, q.Prime → 29 ≤ q → q ≤ 4 * M_cut →
      Tendsto (fun n : ℕ => ((∏ u ∈ U n, u).factorization q : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 ((C0 + ε) / ((q : ℝ) - 1)))) :
    ∀ᶠ n : ℕ in atTop, ∃ T_mid : Finset ℕ,
      T_mid ⊆ Finset.Ioc n (2 * n) ∧
      (∀ b ∈ T_mid, ∃ q p, q.Prime ∧ p.Prime ∧ 29 ≤ q ∧ q < Y n ∧
        Y n < p ∧ p ≤ n / 14 ∧ b = q * p) ∧
      (∀ p, p.Prime → Y n < p → p ≤ n / 14 →
        (∏ b ∈ T_mid, b).factorization p =
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization p) ∧
      (∀ p, p.Prime → (p ≤ 23 ∨ n / 14 < p) →
        (∏ b ∈ T_mid, b).factorization p = 0) ∧
      (∀ q, q.Prime → 2 * (n / Y n) < q → q ≤ Y n →
        (∏ b ∈ T_mid, b).factorization q = 0) ∧
      (∀ q, q.Prime → 29 ≤ q → q ≤ Y n →
        (∏ b ∈ T_mid, b).factorization q ≤
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q ∧
        ⌊(1 / 5 : ℝ) * (t n : ℝ) / (q : ℝ)⌋₊ ≤
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q -
            (∏ b ∈ T_mid, b).factorization q) ∧
      (∀ q, q.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ q → q ≤ n / Y n →
        (949 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
            ((t n : ℝ) / (q : ℝ)) ≤
          ((∏ b ∈ T_mid, b).factorization q : ℝ) ∧
        ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤
          (1053 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
            ((t n : ℝ) / (q : ℝ))) ∧
      (∀ q, q.Prime → n / Y n < q → q ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ))⌋₊ →
        ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤ (60 / 100 : ℝ) * ((t n : ℝ) / (q : ℝ))) ∧
      (∀ q, q.Prime → ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y n : ℝ))⌋₊ < q → q ≤ Y n →
        (∏ b ∈ T_mid, b).factorization q = 0) := by
  have h4 : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc 14 (M_cut - 1),
      ((B_k n k).card : ℝ) ≤ (101 / 100 : ℝ) *
        ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) * ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [Finset.eventually_all]
    intro k _
    have hlim := tendsto_B_k_card k
    have hc_pos : (0 : ℝ) < (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by positivity
    filter_upwards [eventually_gt_atTop 1,
      hlim.eventually (gt_mem_nhds (by linarith :
        (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) <
          (101 / 100 : ℝ) * ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)))))] with n hn hlt
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    rw [div_lt_iff₀ hden_pos] at hlt
    exact hlt.le
  have h5 : ∀ᶠ n : ℕ in atTop, ∀ q ∈ (Finset.Icc 29 (4 * M_cut)).filter Nat.Prime,
      (99 / 100 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        ((∏ u ∈ U n, u).factorization q : ℝ) := by
    rw [Finset.eventually_all]
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    have hlim := hU_small_q q hq.2 hq.1.1 hq.1.2
    have hqR : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1.1
      linarith
    have hc_pos : 0 < (C0 + ε) / ((q : ℝ) - 1) := div_pos (by linarith [C0_pos]) hqR
    filter_upwards [eventually_gt_atTop 1,
      hlim.eventually (lt_mem_nhds (by linarith :
        (99 / 100 : ℝ) * ((C0 + ε) / ((q : ℝ) - 1)) < (C0 + ε) / ((q : ℝ) - 1)))] with n hn hlt
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    rw [lt_div_iff₀ hden_pos] at hlt
    exact hlt.le
  filter_upwards [eventually_Y_bounds, eventually_t_bounds hε0 hε1 t ht, h4, h5,
    eventually_profile_extra_basic, eventually_profile_extra_rates hε0 hε1 t ht]
    with n hYb htb hBk hUq hEx1 hEx2
  rcases hYb with ⟨hn100, hY_pos, h2M_lt_Y, hY_M0, hY_le_div, h3n_sq, h2nY_lt_Y, _,
    h2nY_ge2, hX_pow⟩
  rcases htb with ⟨ht_lo, ht_hi, ht17, ht18, htn, htY, hMerr⟩
  rcases hEx1 with ⟨h4M_lt_qlo, h4M_lt_nY, h4M_le_Y, hY_M1, hM1_le_nY, hX1_lt_qlo, hM1_le_qlo,
    hlog_qlo⟩
  rcases hEx2 with ⟨htp_qlo, htp_nY, htY_big, hlog_rat, h121_lt_Y⟩
  exact exists_T_mid_profile_at hε0 (hU_sub n) (hU_smooth n) (hU_mem n)
    hn100 hY_pos h2M_lt_Y hY_M0 hY_le_div h3n_sq h2nY_lt_Y h2nY_ge2 hX_pow
    ht_lo ht_hi ht17 ht18 htn htY hMerr hBk hUq
    h4M_lt_qlo h4M_lt_nY h4M_le_Y hY_M1 hM1_le_nY hX1_lt_qlo hM1_le_qlo hlog_qlo
    htp_qlo htp_nY htY_big hlog_rat h121_lt_Y

end Erdos390UpperMid




