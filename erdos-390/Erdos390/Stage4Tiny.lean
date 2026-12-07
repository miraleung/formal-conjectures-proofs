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
public import Erdos390.Absorber
public import Erdos390.SmoothU
public import Erdos390.Stage5

/-!
# Stage 4.2a: `[29, Z]` Packing, Round-2 Stride Cleanup, and Pure 2-Prime Weight Matching

This file implements Module 1 of Stage 4.2 for Erdős Problem 390 (`f(n) - 2n ~ C₀ n / log n`):
1. Finite-product hypergeometric averaging engine over fixed-cardinality subsets of `Fin M`,
   giving exact zero-remainder packing of primes in `[29, Z]` (`Z = ⌊n^{0.004}⌋₊`) with simultaneous
   second-moment concentration for every `u ≤ n^{0.03}`, bad-bin counts, bad-bin log-weight, and
   per-prime bad-bin multiplicities `e_bad(q)`.
2. Partial-stride packing (`partialStridePack`) on the bottom `9/10` of `M_2` sorted bins, giving
   exact zero-remainder Round-2 packing with both `u_i ≤ n^{0.03}` and `fiberCard u ≤ M_2 / u + 2`.
3. Discrete Abel-summation prime-sum bounds from `Erdos390PNT` and valuation upper bounds from
   `Erdos390ValuationBounds`.
4. Dynamic shared-pool pairing for `T_round2` and `T_pairs` inside `(n, 2n]` via the diagonal
   product map `diagPair` and `Erdos390Stage5.complete_bipartite_simple_flow`, with prefix stopping to
   match remaining log-weight on `(Z, Y]` to `∑ (log n - log u_i)` within `log(2n)`.
-/

@[expose] public section

open scoped Nat
open Finset Filter Asymptotics Topology Erdos390Absorber

namespace Erdos390Stage4Tiny

/-- Multiplicity (fiber cardinality) of `x` in `bins : Fin M → ℕ`. -/
def fiberCard {M : ℕ} (bins : Fin M → ℕ) (x : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin M => bins i = x).card

private lemma stride_bound_step {M a q S m : ℕ} (hq : 1 ≤ q) (hqS : q ≤ S)
    (hm : m ≤ M / a + 2) :
    (m + S - 1) / S ≤ M / (a * q) + 2 := by
  have hS : 0 < S := lt_of_lt_of_le (by omega) hqS
  set u := M / a
  have h1 : m + S - 1 ≤ S * (u / S + 2) + (S - 1) := by
    have hdiv : u ≤ S * (u / S) + (S - 1) := by
      have hdm := Nat.div_add_mod u S
      have hmod := Nat.mod_lt u hS
      omega
    have hexp : S * (u / S + 2) = S * (u / S) + 2 * S := by ring
    omega
  have h2 : (m + S - 1) / S ≤ u / S + 2 := (Nat.div_le_iff_le_mul_add_pred hS).mpr h1
  have h3 : u / S ≤ u / q := Nat.div_le_div_left hqS hq
  have h4 : u / q = M / (a * q) := Nat.div_div_eq_div_mul M a q
  omega

/-- Internal Round-1 tiny-prime cutoff `Z0(n) = ⌊n^{4/1000}⌋₊`. -/
noncomputable def Z0 (n : ℕ) : ℕ := ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊

/-- Exported tiny-prime cutoff `Z(n) = ⌊n^{6/100}⌋₊`. -/
noncomputable def Z (n : ℕ) : ℕ := ⌊(n : ℝ) ^ ((6 : ℝ) / 100)⌋₊

/-- Upper prime cutoff `Y(n) = ⌊n^{13/20}⌋₊` (definitionally equal to `Erdos390UpperMid.Y`). -/
noncomputable def Y (n : ℕ) : ℕ := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊

/-- Total logarithmic weight `∑_{p ∈ [a, b] prime} e(p) * log p`. -/
noncomputable def logWeight (a b : ℕ) (e : ℕ → ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc a b).filter Nat.Prime, (e p : ℝ) * Real.log (p : ℝ)

/-! ### Section 1: Finite-Product Hypergeometric Averaging Engine -/

/-- The finite set of `e`-element subsets of `Fin M`. -/
def kSubsets (M e : ℕ) : Finset (Finset (Fin M)) :=
  (Finset.univ : Finset (Fin M)).powersetCard e

/-- The finite product probability space assigning each prime `q ∈ qs` an `e q`-subset of
`Fin M`. -/
abbrev PackSpace (M : ℕ) (qs : Finset ℕ) (e : ℕ → ℕ) : Type :=
  ∀ q : {q // q ∈ qs}, {S : Finset (Fin M) // S ∈ kSubsets M (e q.1)}

/-- Bin values determined by a point `ω` of `PackSpace M qs e`. -/
def binsOf {M : ℕ} {qs : Finset ℕ} {e : ℕ → ℕ}
    (ω : PackSpace M qs e) (i : Fin M) : ℕ :=
  ∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then q.1 else 1

lemma card_kSubsets (M e : ℕ) : (kSubsets M e).card = M.choose e := by
  simp [kSubsets]

lemma kSubsets_nonempty {M e : ℕ} (he : e ≤ M) : (kSubsets M e).Nonempty := by
  rw [← Finset.card_pos, card_kSubsets]
  exact Nat.choose_pos he

lemma card_kSubsets_filter_mem {M e : ℕ} (i : Fin M) :
    ((kSubsets M e).filter (fun S => i ∈ S)).card =
      if 1 ≤ e then (M - 1).choose (e - 1) else 0 := by
  split_ifs with he
  · have hbij : ((kSubsets M e).filter (fun S => i ∈ S)).card =
        ((Finset.univ.erase i).powersetCard (e - 1)).card := by
      refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
          ?_⟩
        rw [Finset.card_erase_of_mem hS.2, (Finset.mem_powersetCard.mp hS.1).2]
      · intro S₁ hS₁ S₂ hS₂ hEq
        have hi₁ := (Finset.mem_filter.mp hS₁).2
        have hi₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, hEq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hiT : i ∉ T := fun hi => (Finset.mem_erase.mp (hT.1 hi)).1 rfl
        refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
        rw [Finset.mem_filter, kSubsets, Finset.mem_powersetCard]
        refine ⟨⟨fun x _ => Finset.mem_univ x, ?_⟩, Finset.mem_insert_self i T⟩
        rw [Finset.card_insert_of_notMem hiT, hT.2]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
  · have he0 : e = 0 := by omega
    subst he0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hi
    have hcard := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    exact Finset.notMem_empty i hi

lemma card_kSubsets_filter_mem_two {M e : ℕ} {i j : Fin M} (hij : i ≠ j) :
    ((kSubsets M e).filter (fun S => i ∈ S ∧ j ∈ S)).card =
      if 2 ≤ e then (M - 2).choose (e - 2) else 0 := by
  split_ifs with he
  · have hbij : ((kSubsets M e).filter (fun S => i ∈ S ∧ j ∈ S)).card =
        (((Finset.univ.erase i).erase j).powersetCard (e - 2)).card := by
      refine Finset.card_bij (fun S _ => (S.erase i).erase j) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, ?_⟩
        · have hx1 := Finset.mem_erase.mp hx
          have hx2 := Finset.mem_erase.mp hx1.2
          exact Finset.mem_erase.mpr ⟨hx1.1, Finset.mem_erase.mpr ⟨hx2.1, Finset.mem_univ _⟩⟩
        · have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hS.2.2⟩
          rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hS.2.1,
            (Finset.mem_powersetCard.mp hS.1).2]
          omega
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h1 := (Finset.mem_filter.mp hS₁).2
        have h2 := (Finset.mem_filter.mp hS₂).2
        have hj1 : j ∈ S₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, h1.2⟩
        have hj2 : j ∈ S₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, h2.2⟩
        have hEq1 : S₁.erase i = S₂.erase i := by
          rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, hEq]
        rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, hEq1]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hjT : j ∉ T := fun hj => (Finset.mem_erase.mp (hT.1 hj)).1 rfl
        have hiT : i ∉ T := fun hi =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 hi)).2).1 rfl
        have hi_jT : i ∉ insert j T := by
          simp [hij, hiT]
        refine ⟨insert i (insert j T), ?_, ?_⟩
        · rw [Finset.mem_filter, kSubsets, Finset.mem_powersetCard]
          refine ⟨⟨fun x _ => Finset.mem_univ x, ?_⟩,
            Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j T)⟩
          rw [Finset.card_insert_of_notMem hi_jT, Finset.card_insert_of_notMem hjT, hT.2]
          omega
        · rw [Finset.erase_insert hi_jT, Finset.erase_insert hjT]
    have hj_mem : j ∈ (Finset.univ : Finset (Fin M)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hj_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.sub_sub]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS ⟨hi, hj⟩
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hsub : ({i, j} : Finset (Fin M)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : 2 ≤ S.card := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hij] at hc
      exact hc
    omega

private lemma choose_pred_div_choose {M e : ℕ} (hM : 1 ≤ M) (he : e ≤ M) :
    ((if 1 ≤ e then (M - 1).choose (e - 1) else 0 : ℕ) : ℝ) / (M.choose e : ℝ) =
      (e : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hC_pos : (0 : ℝ) < (M.choose e : ℝ) := by exact_mod_cast Nat.choose_pos he
  split_ifs with he1
  · rw [div_eq_div_iff hC_pos.ne' hM_pos.ne']
    have hnat : (M - 1).choose (e - 1) * M = e * M.choose e := by
      have h := Nat.add_one_mul_choose_eq (M - 1) (e - 1)
      have hM' : M - 1 + 1 = M := by omega
      have he' : e - 1 + 1 = e := by omega
      rw [hM', he'] at h
      linarith
    exact_mod_cast hnat
  · have he0 : e = 0 := by omega
    subst he0
    simp

private lemma choose_pred2_div_choose_le {M e : ℕ} (hM : 2 ≤ M) (he : e ≤ M) :
    ((if 2 ≤ e then (M - 2).choose (e - 2) else 0 : ℕ) : ℝ) / (M.choose e : ℝ) ≤
      ((e : ℝ) / (M : ℝ)) ^ 2 := by
  split_ifs with he2
  · have hC_pos : (0 : ℝ) < (M.choose e : ℝ) := by exact_mod_cast Nat.choose_pos he
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hnat1 : (M - 1).choose (e - 1) * M = e * M.choose e := by
      have h := Nat.add_one_mul_choose_eq (M - 1) (e - 1)
      have hM' : M - 1 + 1 = M := by omega
      have he' : e - 1 + 1 = e := by omega
      rw [hM', he'] at h
      linarith
    have hnat2 : (M - 2).choose (e - 2) * (M - 1) = (e - 1) * (M - 1).choose (e - 1) := by
      have h := Nat.add_one_mul_choose_eq (M - 2) (e - 2)
      have hM' : M - 2 + 1 = M - 1 := by omega
      have he' : e - 2 + 1 = e - 1 := by omega
      rw [hM', he'] at h
      linarith
    have hnat3 : (M - 2).choose (e - 2) * (M - 1) * M = (e - 1) * e * M.choose e := by
      calc (M - 2).choose (e - 2) * (M - 1) * M
        _ = (e - 1) * ((M - 1).choose (e - 1) * M) := by rw [hnat2]; ring
        _ = (e - 1) * e * M.choose e := by rw [hnat1]; ring
    have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
      have : 0 < M - 1 := by omega
      exact_mod_cast this
    have hEq : ((M - 2).choose (e - 2) : ℝ) / (M.choose e : ℝ) =
        (((e - 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ)) * ((e : ℝ) / (M : ℝ)) := by
      rw [div_mul_div_comm, div_eq_div_iff hC_pos.ne' (mul_pos hM1_pos hM_pos).ne']
      have hcast : ((M - 2).choose (e - 2) : ℝ) * ((M - 1 : ℕ) : ℝ) * (M : ℝ) =
          ((e - 1 : ℕ) : ℝ) * (e : ℝ) * (M.choose e : ℝ) := by exact_mod_cast hnat3
      linarith
    rw [hEq, sq]
    have hfrac : ((e - 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ (e : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff₀ hM1_pos hM_pos]
      have he1 : 1 ≤ e := by omega
      have hM1 : 1 ≤ M := by omega
      have he_sub : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) he1
      have hM_sub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hM1
      have heM_r : (e : ℝ) ≤ (M : ℝ) := by exact_mod_cast he
      rw [he_sub, hM_sub]
      nlinarith
    have he_nn : 0 ≤ (e : ℝ) / (M : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right hfrac he_nn
  · simp only [Nat.cast_zero, zero_div]
    positivity

private lemma avg_single_weight_eq {M e : ℕ} (hM : 1 ≤ M) (he : e ≤ M)
    (i : Fin M) (a b : ℝ) :
    (∑ S ∈ kSubsets M e, if i ∈ S then a else b) / (M.choose e : ℝ) =
      b + ((e : ℝ) / (M : ℝ)) * (a - b) := by
  have hC_pos : (0 : ℝ) < (M.choose e : ℝ) := by exact_mod_cast Nat.choose_pos he
  have hsum : (∑ S ∈ kSubsets M e, if i ∈ S then a else b) =
      (((kSubsets M e).filter (fun S => i ∈ S)).card : ℝ) * (a - b) +
        ((kSubsets M e).card : ℝ) * b := by
    have hpt : ∀ S ∈ kSubsets M e,
        (if i ∈ S then a else b) = (if i ∈ S then (1 : ℝ) else 0) * (a - b) + b := by
      intro S _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, add_div, mul_div_right_comm, card_kSubsets_filter_mem, choose_pred_div_choose hM he,
    card_kSubsets, mul_div_cancel_left₀ _ hC_pos.ne']
  ring

private lemma avg_single_weight_pair_le {M e : ℕ} (hM : 2 ≤ M) (he : e ≤ M)
    {i j : Fin M} (hij : i ≠ j) (a b : ℝ) :
    (∑ S ∈ kSubsets M e, (if i ∈ S then a else b) * (if j ∈ S then a else b)) /
        (M.choose e : ℝ) ≤
      (b + ((e : ℝ) / (M : ℝ)) * (a - b)) ^ 2 := by
  have hC_pos : (0 : ℝ) < (M.choose e : ℝ) := by exact_mod_cast Nat.choose_pos he
  have hM1 : 1 ≤ M := by omega
  have hpt : ∀ S ∈ kSubsets M e,
      (if i ∈ S then a else b) * (if j ∈ S then a else b) =
        b ^ 2 + b * (a - b) * (if i ∈ S then (1 : ℝ) else 0) +
          b * (a - b) * (if j ∈ S then (1 : ℝ) else 0) +
          (a - b) ^ 2 * (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) := by
    intro S _
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj] <;> ring
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    nsmul_eq_mul, card_kSubsets, card_kSubsets_filter_mem, card_kSubsets_filter_mem_two hij]
  have hdiv :
      ((M.choose e : ℝ) * b ^ 2 +
        b * (a - b) * ((if 1 ≤ e then (M - 1).choose (e - 1) else 0 : ℕ) : ℝ) +
        b * (a - b) * ((if 1 ≤ e then (M - 1).choose (e - 1) else 0 : ℕ) : ℝ) +
        (a - b) ^ 2 * ((if 2 ≤ e then (M - 2).choose (e - 2) else 0 : ℕ) : ℝ)) /
        (M.choose e : ℝ) =
      b ^ 2 + 2 * b * (a - b) * ((e : ℝ) / (M : ℝ)) +
        (a - b) ^ 2 * (((if 2 ≤ e then (M - 2).choose (e - 2) else 0 : ℕ) : ℝ) /
          (M.choose e : ℝ)) := by
    have h1 := choose_pred_div_choose hM1 he
    simp only [add_div, mul_div_assoc]
    rw [mul_div_left_comm, div_self hC_pos.ne', mul_one, h1]
    ring
  rw [hdiv]
  have h2 := choose_pred2_div_choose_le hM he
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  nlinarith

/-- Product-space expectation equals the product of coordinate expectations. -/
private lemma avg_packSpace_prod {M : ℕ} {qs : Finset ℕ} {e : ℕ → ℕ}
    (_he : ∀ q ∈ qs, e q ≤ M)
    (g : ∀ _q : {q // q ∈ qs}, Finset (Fin M) → ℝ) :
    (∑ ω : PackSpace M qs e, ∏ q : {q // q ∈ qs}, g q (ω q).1) /
        (Fintype.card (PackSpace M qs e) : ℝ) =
      ∏ q : {q // q ∈ qs}, (∑ S ∈ kSubsets M (e q.1), g q S) / (M.choose (e q.1) : ℝ) := by
  have hcard_eq : (Fintype.card (PackSpace M qs e) : ℝ) =
      ∏ q : {q // q ∈ qs}, (M.choose (e q.1) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Fintype.card_coe, card_kSubsets]
  have hsum : (∑ ω : PackSpace M qs e, ∏ q : {q // q ∈ qs}, g q (ω q).1) =
      ∏ q : {q // q ∈ qs}, ∑ S ∈ kSubsets M (e q.1), g q S := by
    have hps := (Fintype.prod_sum (fun (q : {q // q ∈ qs}) (S : {S : Finset (Fin M) // S ∈ kSubsets M (e q.1)}) => g q S.1)).symm
    rw [hps]
    refine Finset.prod_congr rfl fun q _ => ?_
    exact Finset.sum_coe_sort (kSubsets M (e q.1)) (g q)
  rw [hcard_eq, hsum, Finset.prod_div_distrib]

/-- For any product-factor weight `W_i(ω) = ∏_{q ∈ qs} (if i ∈ ω q then a q else b q)` with
`a q, b q ≥ 0`, the variance over `PackSpace M qs e` of `∑_{i ∈ I} W_i(ω)` is at most
`|I| * ∏_{q ∈ qs} ((b q)^2 + p_q * ((a q)^2 - (b q)^2))` (because distinct bins `i ≠ j` have
non-positive covariance!). -/
theorem avg_prodWeight_variance_le {M : ℕ} {qs : Finset ℕ} {e : ℕ → ℕ}
    (hM : 2 ≤ M) (he : ∀ q ∈ qs, e q ≤ M)
    (a b : ℕ → ℝ) (ha : ∀ q ∈ qs, 0 ≤ a q) (hb : ∀ q ∈ qs, 0 ≤ b q)
    (I : Finset (Fin M)) :
    let W : PackSpace M qs e → Fin M → ℝ := fun ω i =>
      ∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then a q.1 else b q.1
    let μ : ℝ := ∏ q ∈ qs, (b q + ((e q : ℝ) / (M : ℝ)) * (a q - b q))
    let μ2 : ℝ := ∏ q ∈ qs, ((b q) ^ 2 + ((e q : ℝ) / (M : ℝ)) * ((a q) ^ 2 - (b q) ^ 2))
    (∑ ω : PackSpace M qs e, ((∑ i ∈ I, W ω i) - (I.card : ℝ) * μ) ^ 2) /
        (Fintype.card (PackSpace M qs e) : ℝ) ≤
      (I.card : ℝ) * μ2 := by
  intro W μ μ2
  have hM1 : 1 ≤ M := by omega
  have hcard_pos : (0 : ℝ) < (Fintype.card (PackSpace M qs e) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    refine Finset.prod_pos fun q _ => ?_
    rw [Fintype.card_coe, card_kSubsets]
    exact_mod_cast Nat.choose_pos (he q.1 q.2)
  have hμ_sub : (∏ q : {q // q ∈ qs}, (b q.1 + ((e q.1 : ℝ) / (M : ℝ)) * (a q.1 - b q.1))) = μ :=
    Finset.prod_coe_sort qs (fun q => b q + ((e q : ℝ) / (M : ℝ)) * (a q - b q))
  have hμ2_sub :
      (∏ q : {q // q ∈ qs}, ((b q.1) ^ 2 + ((e q.1 : ℝ) / (M : ℝ)) * ((a q.1) ^ 2 - (b q.1) ^ 2))) =
        μ2 :=
    Finset.prod_coe_sort qs (fun q => (b q) ^ 2 + ((e q : ℝ) / (M : ℝ)) * ((a q) ^ 2 - (b q) ^ 2))
  have hmean : ∀ i : Fin M,
      (∑ ω : PackSpace M qs e, W ω i) / (Fintype.card (PackSpace M qs e) : ℝ) = μ := by
    intro i
    rw [avg_packSpace_prod he (fun q S => if i ∈ S then a q.1 else b q.1)]
    rw [← hμ_sub]
    refine Finset.prod_congr rfl fun q _ => avg_single_weight_eq hM1 (he q.1 q.2) i (a q.1) (b q.1)
  have hsq_diag : ∀ i : Fin M,
      (∑ ω : PackSpace M qs e, (W ω i) ^ 2) / (Fintype.card (PackSpace M qs e) : ℝ) = μ2 := by
    intro i
    have hpt : ∀ ω : PackSpace M qs e,
        (W ω i) ^ 2 = ∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then (a q.1) ^ 2 else (b q.1) ^ 2 := by
      intro ω
      dsimp only [W]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun q _ => by split_ifs <;> rfl
    simp_rw [hpt]
    rw [avg_packSpace_prod he (fun q S => if i ∈ S then (a q.1) ^ 2 else (b q.1) ^ 2), ← hμ2_sub]
    refine Finset.prod_congr rfl fun q _ =>
      avg_single_weight_eq hM1 (he q.1 q.2) i ((a q.1) ^ 2) ((b q.1) ^ 2)
  have hpair_le : ∀ i j : Fin M, i ≠ j →
      (∑ ω : PackSpace M qs e, W ω i * W ω j) / (Fintype.card (PackSpace M qs e) : ℝ) ≤ μ ^ 2 := by
    intro i j hij
    have hpt : ∀ ω : PackSpace M qs e,
        W ω i * W ω j = ∏ q : {q // q ∈ qs},
          (if i ∈ (ω q).1 then a q.1 else b q.1) * (if j ∈ (ω q).1 then a q.1 else b q.1) := by
      intro ω
      dsimp only [W]
      rw [Finset.prod_mul_distrib]
    simp_rw [hpt]
    rw [avg_packSpace_prod he (fun q S =>
      (if i ∈ S then a q.1 else b q.1) * (if j ∈ S then a q.1 else b q.1))]
    rw [← hμ_sub, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro q _
      refine div_nonneg (Finset.sum_nonneg fun S _ => ?_)
        (by exact_mod_cast Nat.zero_le _)
      exact mul_nonneg (by split_ifs <;> [exact ha q.1 q.2; exact hb q.1 q.2])
        (by split_ifs <;> [exact ha q.1 q.2; exact hb q.1 q.2])
    · intro q _
      exact avg_single_weight_pair_le hM (he q.1 q.2) hij (a q.1) (b q.1)
  -- Expand variance: E[(∑_I W - |I| μ)^2] = ∑_{i, j ∈ I} E[W_i W_j] - |I|^2 μ^2
  have hexpand :
      (∑ ω : PackSpace M qs e, ((∑ i ∈ I, W ω i) - (I.card : ℝ) * μ) ^ 2) /
          (Fintype.card (PackSpace M qs e) : ℝ) =
        (∑ i ∈ I, ∑ j ∈ I,
          (∑ ω : PackSpace M qs e, W ω i * W ω j) / (Fintype.card (PackSpace M qs e) : ℝ)) -
          ((I.card : ℝ) * μ) ^ 2 := by
    have hpt : ∀ ω : PackSpace M qs e,
        ((∑ i ∈ I, W ω i) - (I.card : ℝ) * μ) ^ 2 =
          (∑ i ∈ I, ∑ j ∈ I, W ω i * W ω j) -
            2 * ((I.card : ℝ) * μ) * (∑ i ∈ I, W ω i) + ((I.card : ℝ) * μ) ^ 2 := by
      intro ω
      have hsq : (∑ i ∈ I, W ω i) ^ 2 = ∑ i ∈ I, ∑ j ∈ I, W ω i * W ω j := by
        rw [sq, Finset.sum_mul_sum]
      linarith
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [add_div, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hcard_pos.ne']
    have hswap1 : (∑ ω : PackSpace M qs e, ∑ i ∈ I, W ω i) /
        (Fintype.card (PackSpace M qs e) : ℝ) = (I.card : ℝ) * μ := by
      rw [Finset.sum_comm, Finset.sum_div]
      calc ∑ i ∈ I, (∑ ω : PackSpace M qs e, W ω i) / (Fintype.card (PackSpace M qs e) : ℝ)
        _ = ∑ _i ∈ I, μ := Finset.sum_congr rfl fun i _ => hmean i
        _ = (I.card : ℝ) * μ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hswap2 : (∑ ω : PackSpace M qs e, ∑ i ∈ I, W ω i * ∑ j ∈ I, W ω j) /
        (Fintype.card (PackSpace M qs e) : ℝ) =
        ∑ i ∈ I, ∑ j ∈ I,
          (∑ ω : PackSpace M qs e, W ω i * W ω j) / (Fintype.card (PackSpace M qs e) : ℝ) := by
      have hmul : ∀ ω : PackSpace M qs e,
          ∑ i ∈ I, W ω i * ∑ j ∈ I, W ω j = ∑ i ∈ I, ∑ j ∈ I, W ω i * W ω j := fun ω =>
        Finset.sum_congr rfl fun i _ => Finset.mul_sum I (fun j => W ω j) (W ω i)
      simp_rw [hmul]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
    rw [hswap1, hswap2]
    ring
  rw [hexpand]
  have hsplit : ∑ i ∈ I, ∑ j ∈ I,
      (∑ ω : PackSpace M qs e, W ω i * W ω j) / (Fintype.card (PackSpace M qs e) : ℝ) ≤
      (I.card : ℝ) * μ2 + (I.card : ℝ) * ((I.card : ℝ) - 1) * μ ^ 2 := by
    have hrow : ∀ i ∈ I,
        ∑ j ∈ I, (∑ ω : PackSpace M qs e, W ω i * W ω j) / (Fintype.card (PackSpace M qs e) : ℝ) ≤
          μ2 + ((I.card : ℝ) - 1) * μ ^ 2 := by
      intro i hi
      rw [← Finset.add_sum_erase _ _ hi]
      have hdiag : (∑ ω : PackSpace M qs e, W ω i * W ω i) /
          (Fintype.card (PackSpace M qs e) : ℝ) = μ2 := by
        simpa [sq] using hsq_diag i
      rw [hdiag]
      have hoff : ∑ j ∈ I.erase i,
          (∑ ω : PackSpace M qs e, W ω i * W ω j) / (Fintype.card (PackSpace M qs e) : ℝ) ≤
          ∑ _j ∈ I.erase i, μ ^ 2 :=
        Finset.sum_le_sum fun j hj => hpair_le i j (Finset.mem_erase.mp hj).1.symm
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi] at hoff
      have hcast : ((I.card - 1 : ℕ) : ℝ) = (I.card : ℝ) - 1 := by
        have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨i, hi⟩
        simpa using Nat.cast_sub (R := ℝ) hpos
      rw [hcast] at hoff
      linarith
    calc ∑ i ∈ I, ∑ j ∈ I,
          (∑ ω : PackSpace M qs e, W ω i * W ω j) / (Fintype.card (PackSpace M qs e) : ℝ)
      _ ≤ ∑ _i ∈ I, (μ2 + ((I.card : ℝ) - 1) * μ ^ 2) := Finset.sum_le_sum hrow
      _ = (I.card : ℝ) * μ2 + (I.card : ℝ) * ((I.card : ℝ) - 1) * μ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hμsq : 0 ≤ (I.card : ℝ) * μ ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- Conditioned variance bound: fixing one coordinate `q₀ ∈ qs`, the average over `PackSpace M qs e`
of `(∑_{i ∈ ω q₀} W_{≠ q₀}(ω, i) - e(q₀) * μ_{≠ q₀})^2` is at most `e(q₀) * μ2_{≠ q₀}`. -/
theorem avg_prodWeight_cond_variance_le {M : ℕ} {qs : Finset ℕ} {e : ℕ → ℕ}
    (hM : 2 ≤ M) (he : ∀ q ∈ qs, e q ≤ M)
    {q₀ : ℕ} (hq₀ : q₀ ∈ qs)
    (a b : ℕ → ℝ) (ha : ∀ q ∈ qs, 0 ≤ a q) (hb : ∀ q ∈ qs, 0 ≤ b q) :
    let qs' := qs.erase q₀
    let W' : PackSpace M qs e → Fin M → ℝ := fun ω i =>
      ∏ q : {q // q ∈ qs'},
        if i ∈ (ω ⟨q.1, Finset.mem_of_mem_erase q.2⟩).1 then a q.1 else b q.1
    let μ' : ℝ := ∏ q ∈ qs', (b q + ((e q : ℝ) / (M : ℝ)) * (a q - b q))
    let μ2' : ℝ := ∏ q ∈ qs', ((b q) ^ 2 + ((e q : ℝ) / (M : ℝ)) * ((a q) ^ 2 - (b q) ^ 2))
    (∑ ω : PackSpace M qs e,
        ((∑ i ∈ (ω ⟨q₀, hq₀⟩).1, W' ω i) - (e q₀ : ℝ) * μ') ^ 2) /
        (Fintype.card (PackSpace M qs e) : ℝ) ≤
      (e q₀ : ℝ) * μ2' := by
  intro qs' W' μ' μ2'
  let S₀Type := {S : Finset (Fin M) // S ∈ kSubsets M (e q₀)}
  -- Bijection `PackSpace M qs e ≃ S₀Type × PackSpace M qs' e`
  let splitEquiv : PackSpace M qs e ≃ S₀Type × PackSpace M qs' e :=
    { toFun := fun ω =>
        (ω ⟨q₀, hq₀⟩, fun q => ω ⟨q.1, Finset.mem_of_mem_erase q.2⟩)
      invFun := fun p q =>
        if h : q.1 = q₀ then
          cast (by subst h; rfl) p.1
        else
          p.2 ⟨q.1, Finset.mem_erase.mpr ⟨h, q.2⟩⟩
      left_inv := by
        intro ω
        funext q
        by_cases h : q.1 = q₀
        · subst h; simp
        · simp [h]
      right_inv := by
        rintro ⟨s, ω'⟩
        refine Prod.ext (by simp) ?_
        funext q
        have hne : q.1 ≠ q₀ := (Finset.mem_erase.mp q.2).1
        simp [hne] }
  have hcard : (Fintype.card (PackSpace M qs e) : ℝ) =
      (Fintype.card S₀Type : ℝ) * (Fintype.card (PackSpace M qs' e) : ℝ) := by
    have hc := Fintype.card_congr splitEquiv
    rw [Fintype.card_prod] at hc
    exact_mod_cast hc
  have hS0_pos : (0 : ℝ) < (Fintype.card S₀Type : ℝ) := by
    rw [Fintype.card_coe, card_kSubsets]
    exact_mod_cast Nat.choose_pos (he q₀ hq₀)
  have hsum_split :
      (∑ ω : PackSpace M qs e,
        ((∑ i ∈ (ω ⟨q₀, hq₀⟩).1, W' ω i) - (e q₀ : ℝ) * μ') ^ 2) =
      ∑ s : S₀Type, ∑ ω' : PackSpace M qs' e,
        ((∑ i ∈ s.1, ∏ q : {q // q ∈ qs'}, if i ∈ (ω' q).1 then a q.1 else b q.1) -
          (s.1.card : ℝ) * μ') ^ 2 := by
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp splitEquiv.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨s, ω'⟩
    have hcard_s : s.1.card = e q₀ := (Finset.mem_powersetCard.mp s.2).2
    have hq0_eq : (splitEquiv.symm (s, ω') ⟨q₀, hq₀⟩).1 = s.1 := by
      simp [splitEquiv]
    have hW_eq : ∀ i, W' (splitEquiv.symm (s, ω')) i =
        ∏ q : {q // q ∈ qs'}, if i ∈ (ω' q).1 then a q.1 else b q.1 := by
      intro i
      dsimp only [W', splitEquiv]
      refine Finset.prod_congr rfl fun q _ => ?_
      have hne : q.1 ≠ q₀ := (Finset.mem_erase.mp q.2).1
      simp [hne]
    rw [hq0_eq, hcard_s]
    simp_rw [hW_eq]
  rw [hsum_split, hcard, mul_comm (Fintype.card S₀Type : ℝ), ← div_div, Finset.sum_div]
  have hinner : ∀ s : S₀Type,
      (∑ ω' : PackSpace M qs' e,
        ((∑ i ∈ s.1, ∏ q : {q // q ∈ qs'}, if i ∈ (ω' q).1 then a q.1 else b q.1) -
          (s.1.card : ℝ) * μ') ^ 2) / (Fintype.card (PackSpace M qs' e) : ℝ) ≤
        (e q₀ : ℝ) * μ2' := by
    intro s
    have hcard_s : s.1.card = e q₀ := (Finset.mem_powersetCard.mp s.2).2
    have hbound := avg_prodWeight_variance_le (qs := qs') (e := e) hM
      (fun q hq => he q (Finset.mem_of_mem_erase hq)) a b
      (fun q hq => ha q (Finset.mem_of_mem_erase hq))
      (fun q hq => hb q (Finset.mem_of_mem_erase hq)) s.1
    simpa [hcard_s, μ', μ2'] using hbound
  calc (∑ s : S₀Type,
        (∑ ω' : PackSpace M qs' e,
          ((∑ i ∈ s.1, ∏ q : {q // q ∈ qs'}, if i ∈ (ω' q).1 then a q.1 else b q.1) -
            (s.1.card : ℝ) * μ') ^ 2) / (Fintype.card (PackSpace M qs' e) : ℝ)) /
        (Fintype.card S₀Type : ℝ)
    _ ≤ (∑ _s : S₀Type, (e q₀ : ℝ) * μ2') / (Fintype.card S₀Type : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => hinner s) hS0_pos.le
    _ = (e q₀ : ℝ) * μ2' := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hS0_pos.ne']

/-- Basic structural properties of `binsOf ω`: positivity, exact product, squarefreeness, and
prime divisibility equivalence. -/
lemma binsOf_props {M : ℕ} {qs : Finset ℕ} {e : ℕ → ℕ}
    (hprime : ∀ q ∈ qs, q.Prime) (ω : PackSpace M qs e) :
    (∀ i, 0 < binsOf ω i) ∧
    (∀ i, Squarefree (binsOf ω i)) ∧
    (∀ i q, q.Prime → (q ∣ binsOf ω i ↔ ∃ hq : q ∈ qs, i ∈ (ω ⟨q, hq⟩).1)) ∧
    (∏ i : Fin M, binsOf ω i = ∏ q ∈ qs, q ^ e q) := by
  have hpos : ∀ i, 0 < binsOf ω i := by
    intro i
    dsimp only [binsOf]
    refine Finset.prod_pos fun q _ => ?_
    split_ifs
    · exact (hprime q.1 q.2).pos
    · norm_num
  have hdvd : ∀ i q, q.Prime → (q ∣ binsOf ω i ↔ ∃ hq : q ∈ qs, i ∈ (ω ⟨q, hq⟩).1) := by
    intro i q hq_pr
    dsimp only [binsOf]
    rw [hq_pr.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨r, _, hdr⟩
      split_ifs at hdr with hi
      · have heq := (Nat.prime_dvd_prime_iff_eq hq_pr (hprime r.1 r.2)).mp hdr
        subst heq
        exact ⟨r.2, hi⟩
      · exact absurd (Nat.le_of_dvd (by decide) hdr) (not_le.mpr hq_pr.one_lt)
    · rintro ⟨hq_mem, hi⟩
      exact ⟨⟨q, hq_mem⟩, Finset.mem_univ _, by simp [hi]⟩
  have hsqf : ∀ i, Squarefree (binsOf ω i) := by
    intro i
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hsq
    dsimp only [binsOf] at hsq
    have hpd : p ∣ binsOf ω i := dvd_trans (dvd_mul_left p p) hsq
    obtain ⟨hp_mem, hi⟩ := (hdvd i p hp).mp hpd
    let p' : {q // q ∈ qs} := ⟨p, hp_mem⟩
    have hsplit : (∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then q.1 else 1) =
        p * ∏ q ∈ Finset.univ.erase p', if i ∈ (ω q).1 then q.1 else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p')]
      simp [p', hi]
    rw [hsplit] at hsq
    have hrest : p ∣ ∏ q ∈ Finset.univ.erase p', if i ∈ (ω q).1 then q.1 else 1 :=
      (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
    rw [hp.prime.dvd_finsetProd_iff] at hrest
    rcases hrest with ⟨r, hr, hdr⟩
    have hne : r ≠ p' := (Finset.mem_erase.mp hr).1
    split_ifs at hdr with hri
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (hprime r.1 r.2)).mp hdr
      exact hne (Subtype.ext heq.symm)
    · exact absurd (Nat.le_of_dvd (by decide) hdr) (not_le.mpr hp.one_lt)
  have hprod : ∏ i : Fin M, binsOf ω i = ∏ q ∈ qs, q ^ e q := by
    dsimp only [binsOf]
    rw [Finset.prod_comm]
    calc ∏ q : {q // q ∈ qs}, ∏ i : Fin M, (if i ∈ (ω q).1 then q.1 else 1)
      _ = ∏ q : {q // q ∈ qs}, q.1 ^ e q.1 := by
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          have hfilt : (Finset.univ.filter fun i : Fin M => i ∈ (ω q).1) = (ω q).1 := by
            ext i; simp
          rw [hfilt, (Finset.mem_powersetCard.mp (ω q).2).2]
      _ = ∏ q ∈ qs, q ^ e q := Finset.prod_coe_sort qs (fun q => q ^ e q)
  exact ⟨hpos, hsqf, hdvd, hprod⟩

/-- For any squarefree integer `u` whose prime factors lie in `qs`, `binsOf ω i = u` iff `i` hits
the exact prime factors of `u`. -/
lemma binsOf_eq_iff_indicator {M : ℕ} {qs : Finset ℕ} {e : ℕ → ℕ}
    (hprime : ∀ q ∈ qs, q.Prime) (ω : PackSpace M qs e) (i : Fin M)
    {u : ℕ} (hu_pos : 0 < u) (hu_sqf : Squarefree u)
    (hu_sub : ∀ q, q.Prime → q ∣ u → q ∈ qs) :
    (if binsOf ω i = u then (1 : ℝ) else 0) =
      ∏ q : {q // q ∈ qs},
        if i ∈ (ω q).1 then (if q.1 ∣ u then (1 : ℝ) else 0)
        else (if q.1 ∣ u then (0 : ℝ) else 1) := by
  have hprops := binsOf_props hprime ω
  have hiff : binsOf ω i = u ↔ ∀ q : {q // q ∈ qs}, (i ∈ (ω q).1 ↔ q.1 ∣ u) := by
    constructor
    · intro heq q
      rw [← heq]
      constructor
      · intro hi; exact (hprops.2.2.1 i q.1 (hprime q.1 q.2)).mpr ⟨q.2, hi⟩
      · intro hd
        obtain ⟨hq', hi⟩ := (hprops.2.2.1 i q.1 (hprime q.1 q.2)).mp hd
        exact hi
    · intro hall
      apply Nat.eq_of_factorization_eq (hprops.1 i).ne' hu_pos.ne'
      intro p
      by_cases hp : p.Prime
      · have hsq1 : ∀ {m : ℕ}, Squarefree m → m.factorization p ≤ 1 := by
          intro m hm
          by_contra h2
          push Not at h2
          have hne : m ≠ 0 := hm.ne_zero
          have hdvd2 : p ^ 2 ∣ m := (hp.pow_dvd_iff_le_factorization hne).mpr h2
          have hsqp : p * p ∣ m := by simpa [sq] using hdvd2
          exact Nat.squarefree_iff_prime_squarefree.mp hm p hp hsqp
        have h1 : (binsOf ω i).factorization p ≤ 1 := hsq1 (hprops.2.1 i)
        have h2 : u.factorization p ≤ 1 := hsq1 hu_sqf
        have hd1 : p ∣ binsOf ω i ↔ (binsOf ω i).factorization p = 1 := by
          rw [hp.dvd_iff_one_le_factorization (hprops.1 i).ne']; omega
        have hd2 : p ∣ u ↔ u.factorization p = 1 := by
          rw [hp.dvd_iff_one_le_factorization hu_pos.ne']; omega
        have hdeq : p ∣ binsOf ω i ↔ p ∣ u := by
          constructor
          · intro hd
            obtain ⟨hp_mem, hi⟩ := (hprops.2.2.1 i p hp).mp hd
            exact (hall ⟨p, hp_mem⟩).mp hi
          · intro hd
            have hp_mem := hu_sub p hp hd
            exact (hprops.2.2.1 i p hp).mpr ⟨hp_mem, (hall ⟨p, hp_mem⟩).mpr hd⟩
        by_cases hpu : p ∣ u
        · rw [hd2.mp hpu, hd1.mp (hdeq.mpr hpu)]
        · have h10 : (binsOf ω i).factorization p = 0 := by
            by_contra hne; exact hpu (hdeq.mp (hd1.mpr (by omega)))
          have h20 : u.factorization p = 0 := by
            by_contra hne; exact hpu (hd2.mpr (by omega))
          rw [h10, h20]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  by_cases heq : binsOf ω i = u
  · rw [ite_eq_left heq]
    have hall := hiff.mp heq
    symm
    refine Finset.prod_eq_one fun q _ => ?_
    by_cases hi : i ∈ (ω q).1
    · simp [hi, (hall q).mp hi]
    · simp [hi, mt (hall q).mpr hi]
  · rw [ite_eq_right heq]
    have hnot : ¬ ∀ q : {q // q ∈ qs}, (i ∈ (ω q).1 ↔ q.1 ∣ u) := mt hiff.mpr heq
    push Not at hnot
    obtain ⟨q₀, hq₀⟩ := hnot
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
    by_cases hi : i ∈ (ω q₀).1
    · have hnd : ¬ q₀.1 ∣ u := by
        rcases hq₀ with ⟨_, hnd⟩ | ⟨hni, _⟩
        · exact hnd
        · exact absurd hi hni
      simp [hi, hnd]
    · have hd : q₀.1 ∣ u := by
        rcases hq₀ with ⟨hi', _⟩ | ⟨_, hd⟩
        · exact absurd hi' hi
        · exact hd
      simp [hi, hd]

/-! ### Section 2: Partial-Stride Packing (`partialStridePack`) for Round 2 -/

/-- One step of partial-stride packing: sort the `M` bins monotonely and multiply `e` indices
spaced by `S = M' / e` inside the bottom `M'` bins (`0, S, 2S, ..., (e - 1) * S < M'`). -/
def partialStrideStep {M : ℕ} (M' q e : ℕ) (bins : Fin M → ℕ) : Fin M → ℕ :=
  let σ := Tuple.sort bins
  let S := M' / e
  fun i => if i.val % S = 0 ∧ i.val / S < e then bins (σ i) * q else bins (σ i)

/-- Iterated partial-stride packing of primes `qs` with multiplicities `e` into `M` bins, always
placing into the bottom `M'` sorted bins. -/
def partialStridePack (M M' : ℕ) (qs : List ℕ) (e : ℕ → ℕ) : Fin M → ℕ :=
  qs.foldl (fun bins q => partialStrideStep M' q (e q) bins) (fun _ => 1)

private lemma partialStrideStep_spec {M M' q e : ℕ}
    (hM' : M' < M) (hq : q.Prime) (he_pos : 0 < e) (heM' : e ≤ M')
    (bins : Fin M → ℕ)
    (hpos : ∀ i, 0 < bins i)
    (hlt : ∀ i, ∀ r, r.Prime → r ∣ bins i → r < q) :
    let bins' := partialStrideStep M' q e bins
    let S := M' / e
    (∀ i, 0 < bins' i) ∧
    (∀ i, ∀ r, r.Prime → r ∣ bins' i → r ≤ q) ∧
    (∏ i : Fin M, bins' i = (∏ i : Fin M, bins i) * q ^ e) ∧
    (∀ x, ¬ q ∣ x → fiberCard bins' x ≤ fiberCard bins x) ∧
    (∀ a, (∀ r, r.Prime → r ∣ a → r < q) →
      fiberCard bins' (a * q) ≤ (fiberCard bins a + S - 1) / S) ∧
    (∀ i, Real.log (bins' i : ℝ) ≤
      max (Real.log (bins (Tuple.sort bins i) : ℝ))
        ((∑ j : Fin M, Real.log (bins j : ℝ)) / ((M - M' : ℕ) : ℝ) + Real.log (q : ℝ))) := by
  intro bins' S
  set σ := Tuple.sort bins with hσ_def
  have hS_pos : 0 < S := Nat.div_pos heM' he_pos
  have hsorted : Monotone (bins ∘ σ) := Tuple.monotone_sort bins
  have hq_ndvd : ∀ i, ¬ q ∣ bins i := fun i hd => lt_irrefl q (hlt i q hq hd)
  let hitSet : Finset (Fin M) := Finset.univ.filter fun i : Fin M => i.val % S = 0 ∧ i.val / S < e
  have hhit_lt_M' : ∀ i ∈ hitSet, i.val < M' := by
    intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    have hdiv : i.val = S * (i.val / S) := by
      have := Nat.div_add_mod i.val S
      omega
    have hmul : S * e ≤ M' := Nat.div_mul_le_self M' e
    have hlt1 : S * (i.val / S) < S * e := Nat.mul_lt_mul_of_pos_left hmem.2 hS_pos
    omega
  have hhit_card : hitSet.card = e := by
    have hbij : hitSet.card = (Finset.range e).card := by
      refine Finset.card_bij (fun i _ => i.val / S) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2
      · intro i₁ hi₁ i₂ hi₂ hdiv
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        apply Fin.ext
        have e1 := Nat.div_add_mod i₁.val S
        have e2 := Nat.div_add_mod i₂.val S
        rw [h1.1, hdiv] at e1
        rw [h2.1] at e2
        omega
      · intro j hj
        have hjlt : j < e := Finset.mem_range.mp hj
        have hmul : j * S < M := by
          have h1 : (j + 1) * S ≤ e * S := Nat.mul_le_mul_right S hjlt
          have h2 : e * S ≤ M' := by rw [mul_comm]; exact Nat.div_mul_le_self M' e
          have h3 : j * S < (j + 1) * S := by nlinarith
          omega
        refine ⟨⟨j * S, hmul⟩, ?_, Nat.mul_div_cancel j hS_pos⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Nat.mul_mod_left j S, by rw [Nat.mul_div_cancel j hS_pos]; exact hjlt⟩
    rw [hbij, Finset.card_range]
  have hpos' : ∀ i, 0 < bins' i := by
    intro i
    dsimp only [bins', partialStrideStep]
    split_ifs
    · exact Nat.mul_pos (hpos _) hq.pos
    · exact hpos _
  have hle' : ∀ i, ∀ r, r.Prime → r ∣ bins' i → r ≤ q := by
    intro i r hr hrd
    dsimp only [bins', partialStrideStep] at hrd
    split_ifs at hrd with hcond
    · rcases hr.dvd_mul.mp hrd with h1 | h2
      · exact le_of_lt (hlt _ r hr h1)
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h2)
    · exact le_of_lt (hlt _ r hr hrd)
  have hprod' : ∏ i : Fin M, bins' i = (∏ i : Fin M, bins i) * q ^ e := by
    have hsplit : ∏ i : Fin M, bins' i =
        (∏ i : Fin M, bins (σ i)) * ∏ i : Fin M, (if i.val % S = 0 ∧ i.val / S < e then q else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [bins', partialStrideStep]
      split_ifs <;> ring
    rw [hsplit, Equiv.prod_comp σ bins, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    exact congrArg (fun k => (∏ i : Fin M, bins i) * q ^ k) hhit_card
  have hndvd : ∀ x, ¬ q ∣ x → fiberCard bins' x ≤ fiberCard bins x := by
    intro x hqx
    unfold fiberCard
    calc (Finset.univ.filter fun i : Fin M => bins' i = x).card
      _ ≤ (Finset.univ.filter fun i : Fin M => bins (σ i) = x).card := by
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          dsimp only [bins', partialStrideStep] at hi
          split_ifs at hi with hcond
          · exact absurd (hi ▸ dvd_mul_left q _) hqx
          · exact hi
      _ = (Finset.univ.filter fun i : Fin M => bins i = x).card := by
          refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
          · intro i hi; simpa using hi
          · intro i₁ _ i₂ _ h; exact σ.injective h
          · intro j hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩
  have hdvd_a : ∀ a, (∀ r, r.Prime → r ∣ a → r < q) →
      fiberCard bins' (a * q) ≤ (fiberCard bins a + S - 1) / S := by
    intro a ha
    unfold fiberCard
    set F : Finset (Fin M) := Finset.univ.filter fun i : Fin M => bins (σ i) = a
    have hF_card : F.card = fiberCard bins a := by
      unfold fiberCard
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi; simpa [F] using hi
      · intro i₁ _ i₂ _ h; exact σ.injective h
      · intro j hj; exact ⟨σ.symm j, by simpa [F] using hj, by simp⟩
    by_cases hF_emp : F = ∅
    · have hemp : (Finset.univ.filter fun i : Fin M => bins' i = a * q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hi
        dsimp only [bins', partialStrideStep] at hi
        split_ifs at hi with hcond
        · have hba : bins (σ i) = a := Nat.eq_of_mul_eq_mul_right hq.pos hi
          have hmem : i ∈ F := by simp [F, hba]
          rw [hF_emp] at hmem; exact Finset.notMem_empty i hmem
        · exact hq_ndvd (σ i) (hi ▸ dvd_mul_left q a)
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_emp
      let L := (F.min' hF_ne).val
      let R := (F.max' hF_ne).val + 1
      have hLR : R - L = F.card := by
        have hF_eq : F = Finset.univ.filter (fun i : Fin M => L ≤ i.val ∧ i.val < R) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            have h1 := Finset.min'_le F i hi
            have h2 := Finset.le_max' F i hi
            exact ⟨h1, Nat.lt_succ_of_le h2⟩
          · rintro ⟨h1, h2⟩
            have hmin_eq : bins (σ (F.min' hF_ne)) = a := (Finset.mem_filter.mp (F.min'_mem hF_ne)).2
            have hmax_eq : bins (σ (F.max' hF_ne)) = a := (Finset.mem_filter.mp (F.max'_mem hF_ne)).2
            have hlo : a ≤ bins (σ i) := hmin_eq ▸ hsorted h1
            have hhi : bins (σ i) ≤ a := hmax_eq ▸ hsorted (Nat.lt_succ_iff.mp h2)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hhi hlo⟩
        have hcard_int : (Finset.univ.filter (fun i : Fin M => L ≤ i.val ∧ i.val < R)).card =
            (Finset.Ico L R).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_Ico.mpr hi.2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro k hk
            rw [Finset.mem_Ico] at hk
            have hkM : k < M := lt_of_lt_of_le hk.2 (F.max' hF_ne).isLt
            exact ⟨⟨k, hkM⟩, by simp [hk.1, hk.2], rfl⟩
        rw [hF_eq, hcard_int, Nat.card_Ico]
      have hsub : (Finset.univ.filter fun i : Fin M => bins' i = a * q) ⊆
          (Finset.univ.filter fun i : Fin M => L ≤ i.val ∧ i.val < R ∧ i.val % S = 0) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        dsimp only [bins', partialStrideStep] at hi
        split_ifs at hi with hcond
        · have hba : bins (σ i) = a := Nat.eq_of_mul_eq_mul_right hq.pos hi
          have hmem : i ∈ F := by simp [F, hba]
          exact ⟨Finset.min'_le F i hmem, Nat.lt_succ_of_le (Finset.le_max' F i hmem), hcond.1⟩
        · exact absurd (hi ▸ dvd_mul_left q a) (hq_ndvd (σ i))
      have hcnt : (Finset.univ.filter fun i : Fin M => L ≤ i.val ∧ i.val < R ∧ i.val % S = 0).card ≤
          (R - L + S - 1) / S := by
        set lo := (L + S - 1) / S
        set hi := (R + S - 1) / S
        have hsub_rng : (Finset.univ.filter fun i : Fin M => L ≤ i.val ∧ i.val < R ∧ i.val % S = 0).card ≤
            (Finset.Ico lo hi).card := by
          refine Finset.card_le_card_of_injOn (fun i => i.val / S) ?_ ?_
          · intro i hi_mem
            rw [Finset.mem_coe, Finset.mem_filter] at hi_mem
            have hi_cond := hi_mem.2
            rw [Finset.mem_coe, Finset.mem_Ico]
            have heq : i.val = S * (i.val / S) := by
              have := Nat.div_add_mod i.val S; rw [hi_cond.2.2] at this; omega
            constructor
            · dsimp only [lo]
              exact (Nat.div_le_iff_le_mul_add_pred hS_pos).mpr (by omega)
            · by_contra hge; push Not at hge
              have hlt : R + S - 1 < S * hi + S := by
                have hmod := Nat.mod_lt (R + S - 1) hS_pos
                have hdm := Nat.div_add_mod (R + S - 1) S
                dsimp only [hi]
                omega
              have hle : S * hi ≤ S * (i.val / S) := Nat.mul_le_mul_left S hge
              omega
          · intro i₁ hi₁ i₂ hi₂ heq
            rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
            apply Fin.ext
            have e1 := Nat.div_add_mod i₁.val S
            have e2 := Nat.div_add_mod i₂.val S
            dsimp only at heq
            rw [hi₁.2.2.2, heq] at e1
            rw [hi₂.2.2.2] at e2
            omega
        rw [Nat.card_Ico] at hsub_rng
        refine hsub_rng.trans ?_
        by_cases hle : hi ≤ lo
        · rw [Nat.sub_eq_zero_of_le hle]; exact Nat.zero_le _
        · have h1 : hi * S ≤ R + S - 1 := Nat.div_mul_le_self (R + S - 1) S
          have h2 : L ≤ lo * S := by
            have hmod := Nat.mod_lt (L + S - 1) hS_pos
            have hdm := Nat.div_add_mod (L + S - 1) S
            have hmul_comm : S * lo = lo * S := mul_comm S lo
            dsimp only [lo] at hmul_comm ⊢
            omega
          have hmul : (hi - lo) * S ≤ R - L + S - 1 := by
            rw [Nat.sub_mul]; omega
          exact (Nat.le_div_iff_mul_le hS_pos).mpr hmul
      exact (Finset.card_le_card hsub).trans (hcnt.trans (by rw [hLR, hF_card]; rfl))
  have hlog' : ∀ i, Real.log (bins' i : ℝ) ≤
      max (Real.log (bins (Tuple.sort bins i) : ℝ))
        ((∑ j : Fin M, Real.log (bins j : ℝ)) / ((M - M' : ℕ) : ℝ) + Real.log (q : ℝ)) := by
    intro i
    dsimp only [bins', partialStrideStep]
    split_ifs with hcond
    · refine le_max_of_le_right ?_
      have hi_lt : i.val < M' := hhit_lt_M' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)
      have hbi_pos : (0 : ℝ) < (bins (σ i) : ℝ) := by exact_mod_cast hpos (σ i)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
      rw [Nat.cast_mul, Real.log_mul hbi_pos.ne' hq_pos.ne']
      suffices hle : Real.log (bins (σ i) : ℝ) ≤
          (∑ j : Fin M, Real.log (bins j : ℝ)) / ((M - M' : ℕ) : ℝ) by linarith
      have hden_pos : (0 : ℝ) < ((M - M' : ℕ) : ℝ) := by
        have : 0 < M - M' := by omega
        exact_mod_cast this
      rw [le_div_iff₀ hden_pos]
      let topSet : Finset (Fin M) := Finset.univ.filter fun j : Fin M => M' ≤ j.val
      have htop_card : topSet.card = M - M' := by
        have hbij : topSet.card = (Finset.Ico M' M).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro k hk
            rw [Finset.mem_Ico] at hk
            exact ⟨⟨k, hk.2⟩, by simp [topSet, hk.1], rfl⟩
        rw [hbij, Nat.card_Ico]
      have hle_top : ∑ _j ∈ topSet, Real.log (bins (σ i) : ℝ) ≤
          ∑ j ∈ topSet, Real.log (bins (σ j) : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hji : i ≤ j := Fin.le_def.mpr (le_of_lt (lt_of_lt_of_le hi_lt (Finset.mem_filter.mp hj).2))
        exact Real.log_le_log hbi_pos (by exact_mod_cast hsorted hji)
      have htop_le_all : ∑ j ∈ topSet, Real.log (bins (σ j) : ℝ) ≤
          ∑ j : Fin M, Real.log (bins (σ j) : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
        exact Real.log_nonneg (by exact_mod_cast hpos (σ j))
      rw [Finset.sum_const, htop_card, nsmul_eq_mul, mul_comm] at hle_top
      rw [Equiv.sum_comp σ (fun k => Real.log (bins k : ℝ))] at htop_le_all
      exact hle_top.trans htop_le_all
    · exact le_max_left _ _
  exact ⟨hpos', hle', hprod', hndvd, hdvd_a, hlog'⟩

/-- Full specification of `partialStridePack`: exact product, squarefree `qs`-smooth bins,
exact multiplicity bound `fiberCard bins x ≤ M / x + 2`, AND deterministic uniform log bound
`log (bins i) ≤ (∑_{q ∈ qs} e q * log q) / (M - M') + log Z_max` on EVERY single bin! -/
theorem partialStridePack_spec {M M' Zmax : ℕ} (hM' : M' < M) (hZmax : 1 ≤ Zmax)
    (qs : List ℕ) (e : ℕ → ℕ)
    (hsorted : qs.Pairwise (· < ·))
    (hprime : ∀ q ∈ qs, q.Prime)
    (hleZ : ∀ q ∈ qs, q ≤ Zmax)
    (he_pos : ∀ q ∈ qs, 0 < e q)
    (he_le : ∀ q ∈ qs, e q * q ≤ M') :
    let bins := partialStridePack M M' qs e
    (∀ i, 0 < bins i) ∧
    (∀ i, Squarefree (bins i)) ∧
    (∀ i, ∀ r, r.Prime → r ∣ bins i → r ∈ qs) ∧
    (∏ i : Fin M, bins i = (qs.map fun q => q ^ e q).prod) ∧
    (∀ x, 1 ≤ x → fiberCard bins x ≤ M / x + 2) ∧
    (∀ i, Real.log (bins i : ℝ) ≤
      ((qs.map fun q => (e q : ℝ) * Real.log (q : ℝ)).sum) / ((M - M' : ℕ) : ℝ) +
        Real.log (Zmax : ℝ)) := by
  have hden_pos : (0 : ℝ) < ((M - M' : ℕ) : ℝ) := by
    have : 0 < M - M' := by omega
    exact_mod_cast this
  suffices h : ∀ l : List ℕ, l.Pairwise (· < ·) →
      (∀ q ∈ l, q.Prime) → (∀ q ∈ l, q ≤ Zmax) → (∀ q ∈ l, 0 < e q) → (∀ q ∈ l, e q * q ≤ M') →
      let bins := partialStridePack M M' l e
      (∀ i, 0 < bins i) ∧
      (∀ i, Squarefree (bins i)) ∧
      (∀ i, ∀ r, r.Prime → r ∣ bins i → r ∈ l) ∧
      (∏ i : Fin M, bins i = (l.map fun q => q ^ e q).prod) ∧
      (∀ x, 1 ≤ x → fiberCard bins x ≤ M / x + 2) ∧
      (∀ i, Real.log (bins i : ℝ) ≤
        ((l.map fun q => (e q : ℝ) * Real.log (q : ℝ)).sum) / ((M - M' : ℕ) : ℝ) +
          Real.log (Zmax : ℝ)) by
    exact h qs hsorted hprime hleZ he_pos he_le
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _ _ _ _
    refine ⟨fun _ => by simp [partialStridePack], fun _ => by simp [partialStridePack], ?_,
      by simp [partialStridePack], ?_, ?_⟩
    · intro i r hr hrd
      simp only [partialStridePack, List.foldl_nil] at hrd
      exact absurd (Nat.le_of_dvd (by decide) hrd) (not_le.mpr hr.one_lt)
    · intro x hx
      unfold fiberCard partialStridePack
      simp only [List.foldl_nil]
      by_cases hx1 : x = 1
      · subst hx1; simp
      · have hemp : (Finset.univ.filter fun i : Fin M => (1 : ℕ) = x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro _ _; omega
        change (Finset.univ.filter fun i : Fin M => (1 : ℕ) = x).card ≤ M / x + 2
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · intro i
      simp only [partialStridePack, List.foldl_nil, Nat.cast_one, Real.log_one, List.map_nil,
        List.sum_nil, zero_div, zero_add]
      exact Real.log_nonneg (by exact_mod_cast hZmax)
  | append_singleton l q ih =>
    intro hpw hpr hleZ' hepos hele
    have hpw_l : l.Pairwise (· < ·) := (List.pairwise_append.mp hpw).1
    have hlt_q : ∀ p ∈ l, p < q := fun p hp => (List.pairwise_append.mp hpw).2.2 p hp q (by simp)
    have hq_pr : q.Prime := hpr q (by simp)
    have hq_Z : q ≤ Zmax := hleZ' q (by simp)
    have heq_pos : 0 < e q := hepos q (by simp)
    have heq_le : e q * q ≤ M' := hele q (by simp)
    have heq_M' : e q ≤ M' := le_trans (Nat.le_mul_of_pos_right _ hq_pr.pos) heq_le
    obtain ⟨hpos_l, hsqf_l, hmem_l, hprod_l, hfib_l, hlog_l⟩ :=
      ih hpw_l (fun p hp => hpr p (by simp [hp])) (fun p hp => hleZ' p (by simp [hp]))
        (fun p hp => hepos p (by simp [hp])) (fun p hp => hele p (by simp [hp]))
    have hbins_eq : partialStridePack M M' (l ++ [q]) e =
        partialStrideStep M' q (e q) (partialStridePack M M' l e) := by
      simp [partialStridePack]
    rw [hbins_eq]
    have hlt_l : ∀ i, ∀ r, r.Prime → r ∣ partialStridePack M M' l e i → r < q := fun i r hr hrd =>
      hlt_q r (hmem_l i r hr hrd)
    obtain ⟨hpos', hle', hprod', hndvd', hdvd_a', hlog'⟩ :=
      partialStrideStep_spec hM' hq_pr heq_pos heq_M' (partialStridePack M M' l e) hpos_l hlt_l
    refine ⟨hpos', ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [partialStrideStep]
      split_ifs
      · refine (Nat.squarefree_mul ?_).mpr ⟨hsqf_l _, hq_pr.squarefree⟩
        exact (hq_pr.coprime_iff_not_dvd.mpr fun hd => lt_irrefl q (hlt_l _ q hq_pr hd)).symm
      · exact hsqf_l _
    · intro i r hr hrd
      dsimp only [partialStrideStep] at hrd
      split_ifs at hrd
      · rcases hr.dvd_mul.mp hrd with h1 | h2
        · exact List.mem_append_left _ (hmem_l _ r hr h1)
        · have heq := (Nat.prime_dvd_prime_iff_eq hr hq_pr).mp h2
          subst heq; simp
      · exact List.mem_append_left _ (hmem_l _ r hr hrd)
    · rw [hprod', hprod_l, List.map_append, List.prod_append]
      simp
    · intro x hx
      by_cases hqx : q ∣ x
      · rcases hqx with ⟨a, rfl⟩
        have ha_pos : 1 ≤ a := by
          by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; subst h0; simp at hx
        by_cases ha_lt : ∀ r, r.Prime → r ∣ a → r < q
        · have hS_ge : q ≤ M' / e q := (Nat.le_div_iff_mul_le heq_pos).mpr (by rw [mul_comm]; exact heq_le)
          have h1 := hdvd_a' a ha_lt
          have h2 := hfib_l a ha_pos
          have h3 := stride_bound_step (M := M) (a := a) hq_pr.one_lt.le hS_ge h2
          rw [mul_comm q a]
          exact h1.trans h3
        · push Not at ha_lt
          obtain ⟨r, hr_pr, hr_dvd, hr_ge⟩ := ha_lt
          have hemp : (Finset.univ.filter fun i : Fin M =>
              partialStrideStep M' q (e q) (partialStridePack M M' l e) i = q * a) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _ hi
            dsimp only [partialStrideStep] at hi
            split_ifs at hi with hcond
            · have hba : partialStridePack M M' l e (Tuple.sort (partialStridePack M M' l e) i) = a := by
                have hi' : partialStridePack M M' l e (Tuple.sort (partialStridePack M M' l e) i) * q =
                    a * q := by rw [hi, mul_comm]
                exact Nat.eq_of_mul_eq_mul_right hq_pr.pos hi'
              have hr_lt := hlt_l _ r hr_pr (hba.symm ▸ hr_dvd)
              omega
            · exact lt_irrefl q (hlt_l _ q hq_pr (hi ▸ dvd_mul_right q a))
          unfold fiberCard
          rw [hemp, Finset.card_empty]
          exact Nat.zero_le _
      · exact (hndvd' x hqx).trans (hfib_l x hx)
    · intro i
      have hsum_l : ∑ j : Fin M, Real.log (partialStridePack M M' l e j : ℝ) =
          (l.map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum := by
        have hprod_pos : ∀ j ∈ (Finset.univ : Finset (Fin M)),
            (partialStridePack M M' l e j : ℝ) ≠ 0 :=
          fun j _ => by exact_mod_cast (hpos_l j).ne'
        rw [← Real.log_prod hprod_pos, ← Nat.cast_prod, hprod_l]
        have hlog_list : ∀ m : List ℕ, (∀ r ∈ m, r.Prime) →
            Real.log (((m.map fun r => r ^ e r).prod : ℕ) : ℝ) =
              (m.map fun r => (e r : ℝ) * Real.log (r : ℝ)).sum := by
          intro m hm
          induction m with
          | nil => simp
          | cons p ps ihp =>
            have hp_pr : p.Prime := hm p (by simp)
            have hps_pr : ∀ r ∈ ps, r.Prime := fun r hr => hm r (by simp [hr])
            have hps_pos : 0 < (ps.map fun r => r ^ e r).prod := by
              refine List.prod_pos fun x hx => ?_
              rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
              exact pow_pos (hps_pr r hr).pos _
            have hpe_ne : ((p : ℝ) ^ e p) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp_pr.ne_zero)
            simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul, Nat.cast_pow]
            rw [Real.log_mul hpe_ne (by exact_mod_cast hps_pos.ne'), Real.log_pow, ihp hps_pr]
        exact hlog_list l (fun r hr => hpr r (by simp [hr]))
      have hlog_step := hlog' i
      have hsum_app : ((l ++ [q]).map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum =
          (l.map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum + (e q : ℝ) * Real.log (q : ℝ) := by
        simp
      have heq_log_nn : 0 ≤ (e q : ℝ) * Real.log (q : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hq_pr.one_lt.le))
      have hlog_q_le : Real.log (q : ℝ) ≤ Real.log (Zmax : ℝ) :=
        Real.log_le_log (by exact_mod_cast hq_pr.pos) (by exact_mod_cast hq_Z)
      rw [hsum_app, add_div]
      have h1 : Real.log (partialStridePack M M' l e (Tuple.sort (partialStridePack M M' l e) i) : ℝ) ≤
          (l.map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum / ((M - M' : ℕ) : ℝ) +
            Real.log (Zmax : ℝ) := hlog_l _
      have h2 : (∑ j : Fin M, Real.log (partialStridePack M M' l e j : ℝ)) / ((M - M' : ℕ) : ℝ) +
          Real.log (q : ℝ) ≤
          (l.map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum / ((M - M' : ℕ) : ℝ) +
            Real.log (Zmax : ℝ) := by
        rw [hsum_l]; linarith
      have h3 : 0 ≤ (e q : ℝ) * Real.log (q : ℝ) / ((M - M' : ℕ) : ℝ) :=
        div_nonneg heq_log_nn hden_pos.le
      exact hlog_step.trans (max_le (by linarith) (by linarith))

/-! ### Section 3: Analytic Prime Sums, Valuation Bounds, and Micro-Shells -/

/-- Helper geometric sum `∑ j ∈ Icc 1 K, ((q : ℝ) ^ j)⁻¹ ≤ 1 / (q - 1)` for `q ≥ 2`. -/
private lemma sum_inv_pow_Icc_le {q : ℕ} (hq : 2 ≤ q) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((q : ℝ) ^ j)⁻¹ ≤ 1 / ((q : ℝ) - 1) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hinv_ne : (q : ℝ)⁻¹ ≠ 1 := by
    intro h
    have : (q : ℝ) = 1 := by simpa using congr_arg Inv.inv h
    linarith
  have hsum : ∑ j ∈ Finset.Icc 1 K, ((q : ℝ) ^ j)⁻¹ =
      (q : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ((q : ℝ)⁻¹) ^ k := by
    induction K with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ, mul_add, inv_pow, pow_succ']
      ring
  rw [hsum, geom_sum_eq hinv_ne]
  have hclosed : (q : ℝ)⁻¹ * ((((q : ℝ)⁻¹) ^ K - 1) / ((q : ℝ)⁻¹ - 1)) =
      (1 - ((q : ℝ)⁻¹) ^ K) / ((q : ℝ) - 1) := by
    have h1q : (q : ℝ) - 1 ≠ 0 := hq1_pos.ne'
    have h1q' : 1 - (q : ℝ) ≠ 0 := by linarith
    have hsub : (q : ℝ)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hinv_ne
    field_simp [hq0, h1q, h1q', hsub]
    ring
  rw [hclosed]
  refine div_le_div_of_nonneg_right ?_ hq1_pos.le
  have : 0 ≤ ((q : ℝ)⁻¹) ^ K := by positivity
  linarith

/-- The number of multiples of `c > 0` in `(a, a + t]` is at most `t / c + 1`. -/
private lemma card_filter_dvd_Ioc_le_local (a t c : ℕ) (hc : 0 < c) :
    ((Finset.Ioc a (a + t)).filter (fun u => c ∣ u)).card ≤ t / c + 1 := by
  rw [Erdos390SmoothU.card_filter_dvd_Ioc a (a + t) c hc]
  have ha := Nat.div_add_mod a c
  have hma := Nat.mod_lt a hc
  have ht := Nat.div_add_mod t c
  have hmt := Nat.mod_lt t hc
  have hlt : a + t < c * (a / c + t / c + 2) := by nlinarith
  have hdiv : (a + t) / c < a / c + t / c + 2 :=
    (Nat.div_lt_iff_lt_mul hc).mpr (by linarith)
  have hle : (a + t) / c ≤ (t / c + 1) + a / c := by linarith
  exact Nat.sub_le_of_le_add hle

/-- Real geometric upper bound on `v_q(∏ u ∈ U, u)` for any `U ⊆ (2n, 2n + t]`. -/
lemma factorization_prod_U_le_geo_real {n t q : ℕ} {U : Finset ℕ}
    (hq : q.Prime) (hU : U ⊆ Finset.Ioc (2 * n) (2 * n + t)) :
    ((∏ u ∈ U, u).factorization q : ℝ) ≤
      (t : ℝ) / ((q : ℝ) - 1) + (Nat.log q (2 * n + t) : ℝ) := by
  have hnat : (∏ u ∈ U, u).factorization q ≤
      (∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), t / q ^ j) + Nat.log q (2 * n + t) := by
    rw [Erdos390SmoothU.factorization_prod_eq_sum_card_filter hq hU]
    calc ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), (U.filter (fun u => q ^ j ∣ u)).card
      _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)),
            ((Finset.Ioc (2 * n) (2 * n + t)).filter (fun u => q ^ j ∣ u)).card :=
          Finset.sum_le_sum fun j _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ hU)
      _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), (t / q ^ j + 1) :=
          Finset.sum_le_sum fun j _ =>
            card_filter_dvd_Ioc_le_local (2 * n) t (q ^ j) (pow_pos hq.pos j)
      _ = (∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), t / q ^ j) + Nat.log q (2 * n + t) := by
          rw [Finset.sum_add_distrib]; simp
  have hcast : ((∏ u ∈ U, u).factorization q : ℝ) ≤
      (∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), ((t / q ^ j : ℕ) : ℝ)) +
        (Nat.log q (2 * n + t) : ℝ) := by exact_mod_cast hnat
  have hsum : ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), ((t / q ^ j : ℕ) : ℝ) ≤
      (t : ℝ) / ((q : ℝ) - 1) := by
    calc ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), ((t / q ^ j : ℕ) : ℝ)
      _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), (t : ℝ) * ((q : ℝ) ^ j)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hqj_pos : (0 : ℝ) < (q : ℝ) ^ j := pow_pos (by exact_mod_cast hq.pos) j
          rw [← div_eq_mul_inv, le_div_iff₀ hqj_pos]
          have hmul : q ^ j * (t / q ^ j) ≤ t := Nat.mul_div_le t (q ^ j)
          have hmulR : ((q : ℝ) ^ j) * ((t / q ^ j : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmul
          linarith
      _ = (t : ℝ) * ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), ((q : ℝ) ^ j)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (t : ℝ) * (1 / ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_pow_Icc_le hq.two_le _) (Nat.cast_nonneg t)
      _ = (t : ℝ) / ((q : ℝ) - 1) := by ring
  linarith

/-- Legendre bound: `v_q(choose (2n) n) ≤ Nat.log q (2n)` for every prime `q`. -/
private lemma factorization_choose_le_log_local (n q : ℕ) (hq : q.Prime) :
    (Nat.choose (2 * n) n).factorization q ≤ Nat.log q (2 * n) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hfac_eq : Nat.choose (2 * n) n * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    exact h
  have hne_ch : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hne_f : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hadd : (Nat.choose (2 * n) n).factorization q + 2 * n.factorial.factorization q =
      (2 * n).factorial.factorization q := by
    have h1 := congrArg (fun x => x.factorization q) hfac_eq
    rw [Nat.factorization_mul (mul_ne_zero hne_ch hne_f) hne_f,
      Nat.factorization_mul hne_ch hne_f, Finsupp.add_apply, Finsupp.add_apply] at h1
    omega
  set L := Nat.log q (2 * n) + 1
  have hlog2 : Nat.log q (2 * n) < L := Nat.lt_succ_self _
  have hlog1 : Nat.log q n < L :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega : n ≤ 2 * n)) hlog2
  rw [Nat.factorization_factorial hq hlog2, Nat.factorization_factorial hq hlog1] at hadd
  have hsum_le : ∑ k ∈ Finset.Ico 1 L, (2 * n) / q ^ k ≤
      2 * (∑ k ∈ Finset.Ico 1 L, n / q ^ k) + Nat.log q (2 * n) := by
    have hsum1 : ∑ _k ∈ Finset.Ico 1 L, (1 : ℕ) = Nat.log q (2 * n) := by simp [L]
    rw [Finset.mul_sum, ← hsum1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hqk : 0 < q ^ k := pow_pos hq.pos k
    have hdiv := Nat.div_add_mod n (q ^ k)
    have hmod := Nat.mod_lt n hqk
    have hlt : 2 * n < q ^ k * (2 * (n / q ^ k) + 2) := by nlinarith
    have hdiv_lt : (2 * n) / q ^ k < 2 * (n / q ^ k) + 2 :=
      (Nat.div_lt_iff_lt_mul hqk).mpr (by linarith)
    omega
  omega

/-- Combined real upper bound on `v_q(choose (2n) n * ∏ U)` for any `U ⊆ (2n, 2n + t]`. -/
lemma factorization_choose_mul_U_le {n t q : ℕ} {U : Finset ℕ}
    (hq : q.Prime) (hU : U ⊆ Finset.Ioc (2 * n) (2 * n + t)) :
    ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization q : ℝ) ≤
      (t : ℝ) / ((q : ℝ) - 1) + 2 * (Nat.log q (2 * n + t) : ℝ) := by
  have hch_ne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hU_ne : (∏ u ∈ U, u) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    have := (Finset.mem_Ioc.mp (hU hu)).1
    omega
  rw [Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply, Nat.cast_add]
  have h1 : ((Nat.choose (2 * n) n).factorization q : ℝ) ≤ (Nat.log q (2 * n + t) : ℝ) := by
    have ha := factorization_choose_le_log_local n q hq
    have hb := Nat.log_mono_right (b := q) (Nat.le_add_right (2 * n) t)
    exact_mod_cast ha.trans hb
  have h2 := factorization_prod_U_le_geo_real hq hU
  linarith

/-- `(Nat.log q m : ℝ) ≤ Real.log m / Real.log q` for `2 ≤ q` and `1 ≤ m`. -/
private lemma nat_log_le_real_log_div {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (Nat.log q m : ℝ) ≤ Real.log (m : ℝ) / Real.log (q : ℝ) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hpow : q ^ Nat.log q m ≤ m := Nat.pow_log_le_self q (by omega)
  have hpowR : (q : ℝ) ^ Nat.log q m ≤ (m : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos (by exact_mod_cast (by omega : 0 < q)) _) hpowR
  rw [Real.log_pow] at hlog
  rwa [le_div_iff₀ hlogq]

/-- Discrete step difference of `Chebyshev.theta` on natural arguments. -/
private lemma theta_sub_pred_eq {k : ℕ} (hk : 1 ≤ k) :
    Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ) =
      if k.Prime then Real.log (k : ℝ) else 0 := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hIoc : Finset.Ioc 0 k = insert k (Finset.Ioc 0 (k - 1)) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hnot : k ∉ Finset.Ioc 0 (k - 1) := by simp
  rw [hIoc, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
    ring
  · ring

/-- Discrete Abel summation identity for `Chebyshev.theta` over `Ioc a b`. -/
private lemma abel_sum_theta_Ioc (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b,
        (Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ)) * f k =
      if a < b then
        Chebyshev.theta (b : ℝ) * f b - Chebyshev.theta (a : ℝ) * f (a + 1) +
          ∑ k ∈ Finset.Ioc a (b - 1), Chebyshev.theta (k : ℝ) * (f k - f (k + 1))
      else 0 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIoc : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ioc a m := by simp
    rw [hIoc, Finset.sum_insert hnot, ih]
    have hlt : a < m + 1 := by omega
    simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]
    by_cases ham : a < m
    · simp only [ham, ↓reduceIte]
      have hIoc2 : Finset.Ioc a m = insert m (Finset.Ioc a (m - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot2 : m ∉ Finset.Ioc a (m - 1) := by simp; omega
      rw [hIoc2, Finset.sum_insert hnot2]
      ring
    · have heq : m = a := by omega
      subst heq
      simp only [lt_irrefl, ↓reduceIte, Finset.Ioc_eq_empty_of_le (le_refl _), Finset.sum_empty]
      ring

/-- Elementary bound `1 / (k + 1) ≤ log(k + 1) - log k` for `k ≥ 1`. -/
private lemma inv_succ_le_log_succ_sub_log {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h
  have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp [hk1_pos.ne']
    ring
  linarith

/-- Elementary bound `log(k + 1) - log k ≤ 1 / k` for `k ≥ 1`. -/
private lemma log_succ_sub_log_le_inv {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
  rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h
  have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
    push_cast
    field_simp [hk_pos.ne']
    ring
  linarith

/-- Telescoping bound `∑_{k ∈ Ioc a (b - 1)} 1 / (k + 1) ≤ log b - log a` for `1 ≤ a < b`. -/
private lemma sum_inv_succ_Ioc_le {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∑ k ∈ Finset.Ioc a (b - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      Real.log (b : ℝ) - Real.log (a : ℝ) := by
  have hstep : ∑ k ∈ Finset.Ioc a (b - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Ioc a (b - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
    Finset.sum_le_sum fun k hk => inv_succ_le_log_succ_sub_log (by
      have := (Finset.mem_Ioc.mp hk).1; omega)
  have htel : ∀ m : ℕ, a ≤ m →
      ∑ k ∈ Finset.Ioc a m, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
        if a < m then Real.log ((m + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) else 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ r hr ih =>
      have hIoc : Finset.Ioc a (r + 1) = insert (r + 1) (Finset.Ioc a r) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih]
      have hlt : a < r + 1 := by omega
      simp only [hlt, ↓reduceIte]
      by_cases har : a < r
      · simp only [har, ↓reduceIte]; ring
      · have heq : r = a := by omega
        subst heq; simp
  rw [htel (b - 1) (by omega)] at hstep
  split_ifs at hstep with hlt
  · have hb_eq : b - 1 + 1 = b := by omega
    rw [hb_eq] at hstep
    have hlog_le : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast (by omega : a ≤ a + 1))
    linarith
  · have hlog_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab.le)
    linarith

/-- Elementary bound `1 / ((k + 1) * log (k + 1)) ≤ log(log(k + 1)) - log(log k)` for `k ≥ 3`. -/
private lemma inv_succ_log_le_log_log_diff {k : ℕ} (hk : 3 ≤ k) :
    (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
  have h1 := Real.log_le_sub_one_of_pos (div_pos hlogk hlogk1)
  rw [Real.log_div hlogk.ne' hlogk1.ne'] at h1
  have h2 := inv_succ_le_log_succ_sub_log (by omega : 1 ≤ k)
  have h3 : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
    have hsub : 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) =
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
      field_simp [hlogk1.ne']
    rw [hsub, ← div_div]
    exact div_le_div_of_nonneg_right h2 hlogk1.le
  linarith

/-- Elementary bound `log(log(k + 1)) - log(log k) ≤ 1 / (k * log k)` for `k ≥ 3`. -/
private lemma log_log_diff_le_inv_log {k : ℕ} (hk : 3 ≤ k) :
    Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ≤
      (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) := by
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
  have h1 := Real.log_le_sub_one_of_pos (div_pos hlogk1 hlogk)
  rw [Real.log_div hlogk1.ne' hlogk.ne'] at h1
  have h2 := log_succ_sub_log_le_inv (by omega : 1 ≤ k)
  have hsub : Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) - 1 =
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
    field_simp [hlogk.ne']
  rw [hsub] at h1
  have h3 : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) ≤
      (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right h2 hlogk.le
  linarith

/-- PNT cutoff: for every `δ > 0`, eventually `(1 - δ) k ≤ θ(k) ≤ (1 + δ) k`. -/
lemma exists_theta_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : ℕ, 1000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      (1 - δ) * (k : ℝ) ≤ Chebyshev.theta (k : ℝ) ∧
      Chebyshev.theta (k : ℝ) ≤ (1 + δ) * (k : ℝ) := by
  have htend : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hx.ne')).mp
      Erdos390PNT.chebyshev_theta_isEquivalent
  have hev := (htend.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))).and
    (htend.eventually (gt_mem_nhds (by linarith : 1 < 1 + δ)))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max X₀ (1000 : ℝ))
  refine ⟨K₀, by exact_mod_cast (le_trans (le_max_right _ _) hK₀), fun k hk => ?_⟩
  have hkX : X₀ ≤ (k : ℝ) :=
    le_trans (le_max_left _ _) (hK₀.trans (Nat.cast_le.mpr hk))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (1000 : ℝ) ≤ (k : ℝ) := le_trans (le_max_right _ _) (hK₀.trans (Nat.cast_le.mpr hk))
    linarith
  obtain ⟨hlo, hhi⟩ := hX₀ (k : ℝ) hkX
  rw [lt_div_iff₀ hk_pos] at hlo
  rw [div_lt_iff₀ hk_pos] at hhi
  exact ⟨hlo.le, hhi.le⟩

/-- Mertens-type upper bound on `∑_{p ∈ (a, b] prime} log p / p` from two-sided `θ` bounds. -/
lemma sum_prime_log_div_Ioc_le_of_theta {K₀ a b : ℕ} {δ : ℝ}
    (hK₀ : 1000 ≤ K₀) (ha : K₀ ≤ a) (hab : a < b) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (htheta : ∀ k : ℕ, K₀ ≤ k →
      (1 - δ) * (k : ℝ) ≤ Chebyshev.theta (k : ℝ) ∧
      Chebyshev.theta (k : ℝ) ≤ (1 + δ) * (k : ℝ)) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      (1 + δ) * (Real.log (b : ℝ) - Real.log (a : ℝ)) + 2 * δ + 1 / (a : ℝ) := by
  have hrewrite :
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
        ∑ k ∈ Finset.Ioc a b,
          (Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ)) * (1 / (k : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    rw [theta_sub_pred_eq hk1]
    split_ifs <;> ring
  rw [hrewrite, abel_sum_theta_Ioc (fun k => 1 / (k : ℝ)) hab.le]
  simp only [hab, ↓reduceIte]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have h1 : Chebyshev.theta (b : ℝ) * (1 / (b : ℝ)) ≤ 1 + δ := by
    have hb_hi := (htheta b (by omega)).2
    have hmul := mul_le_mul_of_nonneg_right hb_hi (by positivity : 0 ≤ (1 : ℝ) / (b : ℝ))
    have hsimp : (1 + δ) * (b : ℝ) * (1 / (b : ℝ)) = 1 + δ := by field_simp [hb_pos.ne']
    linarith
  have h2 : (1 - δ) - 1 / (a : ℝ) ≤ Chebyshev.theta (a : ℝ) * (1 / ((a + 1 : ℕ) : ℝ)) := by
    have ha_lo := (htheta a ha).1
    have hmul := mul_le_mul_of_nonneg_right ha_lo (by positivity : 0 ≤ (1 : ℝ) / ((a + 1 : ℕ) : ℝ))
    have hfrac : (1 - δ) * (a : ℝ) * (1 / ((a + 1 : ℕ) : ℝ)) =
        (1 - δ) - (1 - δ) / ((a + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [ha1_pos.ne']; ring
    have hsmall : (1 - δ) / ((a + 1 : ℕ) : ℝ) ≤ 1 / (a : ℝ) := by
      have hnum : 1 - δ ≤ 1 := by linarith
      have hden : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ a + 1)
      calc (1 - δ) / ((a + 1 : ℕ) : ℝ)
        _ ≤ 1 / ((a + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hnum ha1_pos.le
        _ ≤ 1 / (a : ℝ) := one_div_le_one_div_of_le ha_pos hden
    linarith
  have h3 : ∑ k ∈ Finset.Ioc a (b - 1),
        Chebyshev.theta (k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      (1 + δ) * (Real.log (b : ℝ) - Real.log (a : ℝ)) := by
    calc ∑ k ∈ Finset.Ioc a (b - 1),
          Chebyshev.theta (k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
      _ ≤ ∑ k ∈ Finset.Ioc a (b - 1), (1 + δ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_ge : K₀ ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hdiff : (1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
              1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
          rw [hdiff]
          have hhi := (htheta k hk_ge).2
          have hmul := mul_le_mul_of_nonneg_right hhi
            (by positivity : 0 ≤ (1 : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))
          have hsimp : (1 + δ) * (k : ℝ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) =
              (1 + δ) * (1 / ((k + 1 : ℕ) : ℝ)) := by
            field_simp [hk_pos.ne', hk1_pos.ne']
          linarith
      _ = (1 + δ) * ∑ k ∈ Finset.Ioc a (b - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 + δ) * (Real.log (b : ℝ) - Real.log (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_succ_Ioc_le (by omega) hab) (by linarith)
  linarith

/-- Eventual upper bound `∑_{p ∈ [29, ⌊n^α⌋₊] prime} log p / p ≤ (α + ε) log n`. -/
lemma sum_prime_log_div_Icc_le_eventually {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∑ p ∈ (Finset.Icc 29 ⌊(n : ℝ) ^ α⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        (α + ε) * Real.log (n : ℝ) := by
  set δ : ℝ := min (ε / (4 * α)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδ_mul : δ * α ≤ ε / 4 := by
    have h := min_le_left (ε / (4 * α)) (1 / 2)
    have hmul := mul_le_mul_of_nonneg_right h hα.le
    have hsimp : ε / (4 * α) * α = ε / 4 := by field_simp [hα.ne']
    linarith
  obtain ⟨K₀, hK₀, htheta⟩ := exists_theta_bounds hδ_pos
  set C₀ : ℝ :=
    ∑ p ∈ (Finset.Icc 29 K₀).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hpow_top : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
      hpow_top.eventually (eventually_gt_atTop ((K₀ + 1 : ℕ) : ℝ)),
      hlog_top.eventually (eventually_ge_atTop ((|C₀| + 4) / (ε / 2)))] with n hn hpow hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set B : ℕ := ⌊(n : ℝ) ^ α⌋₊
  have hK₀_lt_B : K₀ < B := by
    have hle : K₀ + 1 ≤ B := Nat.le_floor hpow.le
    omega
  have hsplit : (Finset.Icc 29 B).filter Nat.Prime =
      (Finset.Icc 29 K₀).filter Nat.Prime ∪ (Finset.Ioc K₀ B).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ K₀
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 29 K₀).filter Nat.Prime)
      ((Finset.Ioc K₀ B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail := sum_prime_log_div_Ioc_le_of_theta hK₀ le_rfl hK₀_lt_B hδ_pos hδ_le1 htheta
  have hlogB : Real.log (B : ℝ) ≤ α * Real.log (n : ℝ) := by
    have hB_le : (B : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    calc Real.log (B : ℝ)
      _ ≤ Real.log ((n : ℝ) ^ α) := Real.log_le_log hB_pos hB_le
      _ = α * Real.log (n : ℝ) := Real.log_rpow hn_pos α
  have hlogK₀_nn : 0 ≤ Real.log (K₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K₀))
  have hinvK₀ : (1 : ℝ) / (K₀ : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < K₀))]
    exact_mod_cast (by omega : 1 ≤ K₀)
  have hC₀_bound : C₀ + 2 * δ + 1 / (K₀ : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) := by
    have h1 : C₀ + 2 * δ + 1 / (K₀ : ℝ) ≤ |C₀| + 4 := by
      have := le_abs_self C₀; linarith
    have h2 : (|C₀| + 4) ≤ (ε / 2) * Real.log (n : ℝ) := by
      rwa [div_le_iff₀ (by positivity : 0 < ε / 2), mul_comm] at hlog
    linarith
  have hmain : (1 + δ) * (Real.log (B : ℝ) - Real.log (K₀ : ℝ)) ≤
      (α + ε / 4) * Real.log (n : ℝ) := by
    have hdiff : Real.log (B : ℝ) - Real.log (K₀ : ℝ) ≤ α * Real.log (n : ℝ) := by linarith
    calc (1 + δ) * (Real.log (B : ℝ) - Real.log (K₀ : ℝ))
      _ ≤ (1 + δ) * (α * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (by linarith)
      _ = (α + δ * α) * Real.log (n : ℝ) := by ring
      _ ≤ (α + ε / 4) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
  dsimp only [C₀] at hC₀_bound
  nlinarith

/-- Eventual two-sided Mertens bound on `∑_{p ∈ (1000, Z0 n] prime} 1 / p`. -/
lemma sum_prime_inv_Ioc_bounds_eventually :
    ∀ᶠ n : ℕ in atTop,
      (99 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (105 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) := by
  set δ : ℝ := 1 / 400
  obtain ⟨K₀, hK₀, htheta⟩ := exists_theta_bounds (by norm_num : (0 : ℝ) < δ)
  obtain ⟨K₁_raw, hK₁_raw⟩ := exists_nat_ge (max (K₀ : ℝ) (Real.exp 200))
  set K₁ : ℕ := max K₁_raw 1000
  have hK₁_ge_K₀ : K₀ ≤ K₁ := by
    have h1 : (K₀ : ℝ) ≤ (K₁_raw : ℝ) := le_trans (le_max_left _ _) hK₁_raw
    exact (Nat.cast_le.mp h1).trans (le_max_left _ _)
  have hK₁_ge_1000 : 1000 ≤ K₁ := le_max_right _ _
  have hlogK₁_ge : (200 : ℝ) ≤ Real.log (K₁ : ℝ) := by
    have hexp : Real.exp 200 ≤ (K₁ : ℝ) :=
      (le_trans (le_max_right _ _) hK₁_raw).trans (Nat.cast_le.mpr (le_max_left _ _))
    calc (200 : ℝ) = Real.log (Real.exp 200) := (Real.log_exp 200).symm
      _ ≤ Real.log (K₁ : ℝ) := Real.log_le_log (Real.exp_pos 200) hexp
  set C₁ : ℝ := ∑ p ∈ (Finset.Ioc 1000 K₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  have hZ_top : Tendsto (fun n : ℕ => (Z0 n : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 1000)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun n => by
      have : (n : ℝ) ^ ((4 : ℝ) / 1000) - 1 ≤ (Z0 n : ℝ) := (Nat.sub_one_lt_floor _).le
      exact this) (hpow.atTop_add tendsto_const_nhds)
  have hllZ_top : Tendsto (fun n : ℕ => Real.log (Real.log (Z0 n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hZ_top)
  set Econst : ℝ := |C₁| + 2 + 2 * |Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ))| +
    2 * |Real.log (Real.log (K₁ : ℝ))|
  filter_upwards [hZ_top.eventually (eventually_gt_atTop ((K₁ + 2 : ℕ) : ℝ)),
      hllZ_top.eventually (eventually_ge_atTop (400 * (Econst + 1)))] with n hZ_gt hllZ
  have hK₁_lt_Z : K₁ < Z0 n := by
    have h1 : ((K₁ + 2 : ℕ) : ℝ) < (Z0 n : ℝ) := hZ_gt
    have h2 : K₁ + 2 < Z0 n := Nat.cast_lt.mp h1
    omega
  have hsplit : (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime =
      (Finset.Ioc 1000 K₁).filter Nat.Prime ∪ (Finset.Ioc K₁ (Z0 n)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ K₁
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint ((Finset.Ioc 1000 K₁).filter Nat.Prime)
      ((Finset.Ioc K₁ (Z0 n)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2; simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
  have habel :
      ∑ p ∈ (Finset.Ioc K₁ (Z0 n)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        Chebyshev.theta (Z0 n : ℝ) * (1 / ((Z0 n : ℝ) * Real.log (Z0 n : ℝ))) -
          Chebyshev.theta (K₁ : ℝ) * (1 / (((K₁ + 1 : ℕ) : ℝ) * Real.log ((K₁ + 1 : ℕ) : ℝ))) +
          ∑ k ∈ Finset.Ioc K₁ (Z0 n - 1),
            Chebyshev.theta (k : ℝ) *
              (1 / ((k : ℝ) * Real.log (k : ℝ)) -
                1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) := by
    have hrw : ∑ p ∈ (Finset.Ioc K₁ (Z0 n)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ k ∈ Finset.Ioc K₁ (Z0 n),
          (Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ)) *
            (1 / ((k : ℝ) * Real.log (k : ℝ))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
      have hlogk : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by have := (Finset.mem_Ioc.mp hk).1; omega : 1 < k))).ne'
      rw [theta_sub_pred_eq hk1]
      split_ifs
      · field_simp [hlogk]
      · simp
    rw [hrw, abel_sum_theta_Ioc (fun k => 1 / ((k : ℝ) * Real.log (k : ℝ))) hK₁_lt_Z.le]
    simp only [hK₁_lt_Z, ↓reduceIte]
  have htel : ∑ k ∈ Finset.Ioc K₁ (Z0 n - 1),
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
      Real.log (Real.log (Z0 n : ℝ)) - Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ)) := by
    have hgen : ∀ m : ℕ, K₁ < m →
        ∑ k ∈ Finset.Ioc K₁ m,
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
          Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ r hr ih =>
        have hIoc : Finset.Ioc K₁ (r + 1) = insert (r + 1) (Finset.Ioc K₁ r) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), ih]
        ring
    have hgt1 : K₁ < Z0 n - 1 := by
      have : K₁ + 2 < Z0 n := Nat.cast_lt.mp hZ_gt
      omega
    rw [hgen (Z0 n - 1) hgt1]
    have heq : Z0 n - 1 + 1 = Z0 n := by omega
    rw [heq]
  have hZ_pos : (0 : ℝ) < (Z0 n : ℝ) := by exact_mod_cast (by omega : 0 < Z0 n)
  have hlogZ_ge : (200 : ℝ) ≤ Real.log (Z0 n : ℝ) :=
    hlogK₁_ge.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < K₁))
      (by exact_mod_cast hK₁_lt_Z.le))
  have hlogK1_ge : (200 : ℝ) ≤ Real.log ((K₁ + 1 : ℕ) : ℝ) :=
    hlogK₁_ge.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < K₁))
      (by exact_mod_cast (by omega : K₁ ≤ K₁ + 1)))
  have hbd_Z : 0 ≤ Chebyshev.theta (Z0 n : ℝ) * (1 / ((Z0 n : ℝ) * Real.log (Z0 n : ℝ))) ∧
      Chebyshev.theta (Z0 n : ℝ) * (1 / ((Z0 n : ℝ) * Real.log (Z0 n : ℝ))) ≤ 1 := by
    constructor
    · exact mul_nonneg (Chebyshev.theta_nonneg _)
        (div_nonneg zero_le_one (mul_nonneg hZ_pos.le (by linarith)))
    · have hhi := (htheta (Z0 n) (by omega)).2
      have hmul := mul_le_mul_of_nonneg_right hhi
        (div_nonneg zero_le_one (mul_nonneg hZ_pos.le (by linarith)) :
          0 ≤ 1 / ((Z0 n : ℝ) * Real.log (Z0 n : ℝ)))
      have hsimp : (1 + δ) * (Z0 n : ℝ) * (1 / ((Z0 n : ℝ) * Real.log (Z0 n : ℝ))) =
          (1 + δ) / Real.log (Z0 n : ℝ) := by
        field_simp [hZ_pos.ne', (by linarith : Real.log (Z0 n : ℝ) ≠ 0)]
      have hle1 : (1 + δ) / Real.log (Z0 n : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; dsimp only [δ]; linarith
      linarith
  have hbd_K : 0 ≤ Chebyshev.theta (K₁ : ℝ) *
        (1 / (((K₁ + 1 : ℕ) : ℝ) * Real.log ((K₁ + 1 : ℕ) : ℝ))) ∧
      Chebyshev.theta (K₁ : ℝ) *
        (1 / (((K₁ + 1 : ℕ) : ℝ) * Real.log ((K₁ + 1 : ℕ) : ℝ))) ≤ 1 := by
    have hK1_pos : (0 : ℝ) < ((K₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K₁ + 1)
    constructor
    · exact mul_nonneg (Chebyshev.theta_nonneg _)
        (div_nonneg zero_le_one (mul_nonneg hK1_pos.le (by linarith)))
    · have hhi := (htheta K₁ hK₁_ge_K₀).2
      have hle_k : (K₁ : ℝ) ≤ ((K₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₁ ≤ K₁ + 1)
      have h1 : Chebyshev.theta (K₁ : ℝ) ≤ (1 + δ) * ((K₁ + 1 : ℕ) : ℝ) := by
        have : 0 ≤ 1 + δ := by dsimp only [δ]; norm_num
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right h1
        (div_nonneg zero_le_one (mul_nonneg hK1_pos.le (by linarith)) :
          0 ≤ 1 / (((K₁ + 1 : ℕ) : ℝ) * Real.log ((K₁ + 1 : ℕ) : ℝ)))
      have hsimp : (1 + δ) * ((K₁ + 1 : ℕ) : ℝ) *
          (1 / (((K₁ + 1 : ℕ) : ℝ) * Real.log ((K₁ + 1 : ℕ) : ℝ))) =
          (1 + δ) / Real.log ((K₁ + 1 : ℕ) : ℝ) := by
        field_simp [hK1_pos.ne', (by linarith : Real.log ((K₁ + 1 : ℕ) : ℝ) ≠ 0)]
      have hle1 : (1 + δ) / Real.log ((K₁ + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; dsimp only [δ]; linarith
      linarith
  have hC1_nn : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ => by positivity
  rw [hsplit, Finset.sum_union hdisj]
  change (99 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) ≤
      C₁ + ∑ p ∈ (Finset.Ioc K₁ (Z0 n)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
    C₁ + ∑ p ∈ (Finset.Ioc K₁ (Z0 n)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (105 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
  rw [habel]
  constructor
  · have hsum_lo : (995 / 1000 : ℝ) *
        (Real.log (Real.log (Z0 n : ℝ)) - Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ))) ≤
      ∑ k ∈ Finset.Ioc K₁ (Z0 n - 1),
        Chebyshev.theta (k : ℝ) *
          (1 / ((k : ℝ) * Real.log (k : ℝ)) -
            1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) := by
      rw [← htel, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_gt : K₁ < k := (Finset.mem_Ioc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
      have hk1_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
      have hlogk : (200 : ℝ) ≤ Real.log (k : ℝ) :=
        hlogK₁_ge.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < K₁))
          (by exact_mod_cast hk_gt.le))
      have hlogk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log hk_pos (by exact_mod_cast (by omega : k ≤ k + 1))
      have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
      have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by linarith
      have hdiff_ge : 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) ≤
          1 / ((k : ℝ) * Real.log (k : ℝ)) -
            1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
        have heq : 1 / ((k : ℝ) * Real.log (k : ℝ)) -
            1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) =
            (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
              ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
          field_simp [hk_pos.ne', hk1_pos.ne', hlogk_pos.ne', hlogk1_pos.ne']
        rw [heq]
        have hnum : Real.log ((k + 1 : ℕ) : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hlogk1 hk_pos.le
          have hrew : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) =
              ((k : ℝ) + 1) * Real.log ((k + 1 : ℕ) : ℝ) := by rw [hk1_eq]
          linarith
        have hden_pos : 0 < (k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) *
            Real.log ((k + 1 : ℕ) : ℝ) :=
          mul_pos (mul_pos (mul_pos hk_pos hk1_pos) hlogk_pos) hlogk1_pos
        have hstep := div_le_div_of_nonneg_right hnum hden_pos.le
        have hsimp : Real.log ((k + 1 : ℕ) : ℝ) /
            ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) =
            1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
          field_simp [hk_pos.ne', hk1_pos.ne', hlogk_pos.ne', hlogk1_pos.ne']
        linarith
      have hth_lo := (htheta k (by omega)).1
      have hinv3_nn : 0 ≤ 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) :=
        div_nonneg zero_le_one (mul_nonneg (mul_nonneg hk_pos.le hk1_pos.le) hlogk_pos.le)
      have hth_mul : (1 - δ) * (k : ℝ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ))) ≤
          Chebyshev.theta (k : ℝ) *
            (1 / ((k : ℝ) * Real.log (k : ℝ)) -
              1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) :=
        mul_le_mul hth_lo hdiff_ge hinv3_nn (Chebyshev.theta_nonneg _)
      have hsimp : (1 - δ) * (k : ℝ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ))) =
          (1 - δ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * (1 / ((k : ℝ) * Real.log (k : ℝ))) := by
        field_simp [hk_pos.ne', hk1_pos.ne', hlogk_pos.ne']
      have hratio : (995 / 1000 : ℝ) ≤ (1 - δ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1000 ≤ k)
        have hrat : (1000 : ℝ) / 1001 ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hk1_pos, hk1_eq]; linarith
        dsimp only [δ]; nlinarith
      have hll_le := log_log_diff_le_inv_log (by omega : 3 ≤ k)
      have hinv2_nn : 0 ≤ 1 / ((k : ℝ) * Real.log (k : ℝ)) :=
        div_nonneg zero_le_one (mul_nonneg hk_pos.le hlogk_pos.le)
      calc (995 / 1000 : ℝ) *
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))
        _ ≤ (995 / 1000 : ℝ) * (1 / ((k : ℝ) * Real.log (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hll_le (by norm_num)
        _ ≤ (1 - δ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * (1 / ((k : ℝ) * Real.log (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hratio hinv2_nn
        _ ≤ _ := by linarith
    have hE : |Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ))| + 1 ≤ Econst := by
      dsimp only [Econst]; linarith [abs_nonneg C₁, abs_nonneg (Real.log (Real.log (K₁ : ℝ))),
        abs_nonneg (Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ)))]
    have habs_le := le_abs_self (Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ)))
    have habs_nn := abs_nonneg (Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ)))
    have hE_nn : 0 ≤ Econst := by
      dsimp only [Econst]
      linarith [abs_nonneg C₁, abs_nonneg (Real.log (Real.log (K₁ : ℝ))), habs_nn]
    have h400 : 2 * Econst + 2 ≤ (5 / 1000 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) := by linarith
    linarith [hbd_Z.1, hbd_K.2]
  · have hsum_hi :
      ∑ k ∈ Finset.Ioc K₁ (Z0 n - 1),
        Chebyshev.theta (k : ℝ) *
          (1 / ((k : ℝ) * Real.log (k : ℝ)) -
            1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) ≤
        (103 / 100 : ℝ) *
          (Real.log (Real.log (Z0 n : ℝ)) - Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ))) := by
      rw [← htel, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_gt : K₁ < k := (Finset.mem_Ioc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
      have hk1_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
      have hlogk : (200 : ℝ) ≤ Real.log (k : ℝ) :=
        hlogK₁_ge.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < K₁))
          (by exact_mod_cast hk_gt.le))
      have hlogk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log hk_pos (by exact_mod_cast (by omega : k ≤ k + 1))
      have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
      have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by linarith
      have hlog_step := log_succ_sub_log_le_inv (by omega : 1 ≤ k)
      have hnum_le : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) + 1 := by
        have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hlog_step hk_pos.le
          have hsimp : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
          linarith
        have hrew : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) =
            ((k : ℝ) + 1) * Real.log ((k + 1 : ℕ) : ℝ) := by rw [hk1_eq]
        linarith
      have hdiff_le : 1 / ((k : ℝ) * Real.log (k : ℝ)) -
            1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
          (1 + 2 / (200 : ℝ)) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
        have heq : 1 / ((k : ℝ) * Real.log (k : ℝ)) -
            1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) =
            (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
              ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
          field_simp [hk_pos.ne', hk1_pos.ne', hlogk_pos.ne', hlogk1_pos.ne']
        rw [heq]
        have hlog_add : Real.log ((k + 1 : ℕ) : ℝ) + 1 ≤ (1 + 2 / (200 : ℝ)) * Real.log (k : ℝ) := by
          have hinv1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by
            rw [div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k)
          linarith
        have hden_pos : 0 < (k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) *
            Real.log ((k + 1 : ℕ) : ℝ) :=
          mul_pos (mul_pos (mul_pos hk_pos hk1_pos) hlogk_pos) hlogk1_pos
        have hstep := div_le_div_of_nonneg_right (hnum_le.trans hlog_add) hden_pos.le
        have hsimp : (1 + 2 / (200 : ℝ)) * Real.log (k : ℝ) /
            ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) =
            (1 + 2 / (200 : ℝ)) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
          field_simp [hk_pos.ne', hk1_pos.ne', hlogk_pos.ne', hlogk1_pos.ne']
        linarith
      have hth_hi := (htheta k (by omega)).2
      have hdiff_nn : 0 ≤ 1 / ((k : ℝ) * Real.log (k : ℝ)) -
          1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
        have hmul_le : (k : ℝ) * Real.log (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul (by exact_mod_cast (by omega : k ≤ k + 1)) hlogk1 hlogk_pos.le hk1_pos.le
        have h1 := one_div_le_one_div_of_le (mul_pos hk_pos hlogk_pos) hmul_le
        linarith
      have h1d_nn : 0 ≤ (1 + δ) * (k : ℝ) := mul_nonneg (by dsimp only [δ]; norm_num) hk_pos.le
      have hmul := mul_le_mul hth_hi hdiff_le hdiff_nn h1d_nn
      have hsimp : (1 + δ) * (k : ℝ) *
          ((1 + 2 / (200 : ℝ)) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) =
          ((1 + δ) * (1 + 2 / (200 : ℝ))) *
            (1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) := by
        field_simp [hk_pos.ne', hk1_pos.ne', hlogk1_pos.ne']
      have hcoeff : (1 + δ) * (1 + 2 / (200 : ℝ)) ≤ 103 / 100 := by dsimp only [δ]; norm_num
      have hll_ge := inv_succ_log_le_log_log_diff (by omega : 3 ≤ k)
      have hinv21_nn : 0 ≤ 1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
        div_nonneg zero_le_one (mul_nonneg hk1_pos.le hlogk1_pos.le)
      calc Chebyshev.theta (k : ℝ) *
            (1 / ((k : ℝ) * Real.log (k : ℝ)) -
              1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)))
        _ ≤ ((1 + δ) * (1 + 2 / (200 : ℝ))) *
              (1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) := by linarith
        _ ≤ (103 / 100 : ℝ) *
              (1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoeff hinv21_nn
        _ ≤ (103 / 100 : ℝ) *
              (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hll_ge (by norm_num)
    have hE : C₁ + 1 + (103 / 100 : ℝ) * (-Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ))) ≤
        2 * Econst := by
      have h1 := le_abs_self C₁
      have h2 := neg_le_abs (Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ)))
      dsimp only [Econst]
      linarith [abs_nonneg C₁, abs_nonneg (Real.log (Real.log (K₁ : ℝ))),
        abs_nonneg (Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ)))]
    have hE_nn : 0 ≤ Econst := by
      dsimp only [Econst]
      linarith [abs_nonneg C₁, abs_nonneg (Real.log (Real.log (K₁ : ℝ))),
        abs_nonneg (Real.log (Real.log ((K₁ + 1 : ℕ) : ℝ)))]
    have h400 : 2 * Econst + 2 ≤ (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) := by linarith
    linarith [hbd_Z.2, hbd_K.1]

/-- Eventual upper bound `logWeight 29 (Y n) e ≤ (66 / 100) * t n * log n`. -/
lemma logWeight_le_eventually {c : ℝ} {t : ℕ → ℕ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (U : Finset ℕ) (e : ℕ → ℕ),
        U ⊆ Finset.Ioc (2 * n) (2 * n + t n) →
        (∀ p, p.Prime → 29 ≤ p → p ≤ Y n →
          e p ≤ (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p) →
        logWeight 29 (Y n) e ≤ (66 / 100 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
  have hsum := sum_prime_log_div_Icc_le_eventually (α := (13 : ℝ) / 20) (ε := (1 : ℝ) / 200)
    (by norm_num) (by norm_num)
  have ht_lo : ∀ᶠ n : ℕ in atTop, (c / 2) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) := by
    filter_upwards [ht.eventually (lt_mem_nhds (by linarith : c / 2 < c)),
      eventually_gt_atTop 1] with n hn hn1
    have hden : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn1))
    exact ((lt_div_iff₀ hden).mp hn).le
  have ht_hi : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ (2 * c) * ((n : ℝ) / Real.log (n : ℝ)) := by
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : c < 2 * c)),
      eventually_gt_atTop 1] with n hn hn1
    have hden : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn1))
    exact ((div_lt_iff₀ hden).mp hn).le
  have hpow_o : Tendsto (fun n : ℕ => (n : ℝ) ^ ((13 : ℝ) / 20) * Real.log (3 * (n : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((7 : ℝ) / 20)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun n : ℕ => Real.log (3 * (n : ℝ)) / (3 * (n : ℝ)) ^ ((7 : ℝ) / 20))
        atTop (𝓝 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    have h3 := h2.const_mul ((3 : ℝ) ^ ((7 : ℝ) / 20))
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.mul_rpow (by norm_num) hn_pos.le]
    have h3ne : (3 : ℝ) ^ ((7 : ℝ) / 20) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hsplit : (n : ℝ) ^ ((13 : ℝ) / 20) * (n : ℝ) ^ ((7 : ℝ) / 20) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hne7 : (n : ℝ) ^ ((7 : ℝ) / 20) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hne13 : (n : ℝ) ^ ((13 : ℝ) / 20) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hstep : (3 : ℝ) ^ ((7 : ℝ) / 20) *
        (Real.log (3 * (n : ℝ)) / ((3 : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((7 : ℝ) / 20))) =
        (n : ℝ) ^ ((13 : ℝ) / 20) * Real.log (3 * (n : ℝ)) /
          ((n : ℝ) ^ ((13 : ℝ) / 20) * (n : ℝ) ^ ((7 : ℝ) / 20)) := by
      field_simp [h3ne, hne7, hne13]
    rw [hstep, hsplit]
  have hC1000 : Tendsto (fun n : ℕ => ((1000 : ℝ) * Real.log 1000) / Real.log (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht_le_n_ev : ∀ᶠ n : ℕ in atTop, t n ≤ n := by
    have hlog_ge := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max (2 * c) 1))
    filter_upwards [eventually_gt_atTop 1, ht_hi, hlog_ge] with n hn hth hlg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have h1 : (2 * c) / Real.log (n : ℝ) ≤ 1 := by
      rw [div_le_one hlog_pos]; exact le_trans (le_max_left _ _) hlg
    have h2 : (t n : ℝ) ≤ (n : ℝ) := by
      calc (t n : ℝ)
        _ ≤ (2 * c) * ((n : ℝ) / Real.log (n : ℝ)) := hth
        _ = ((2 * c) / Real.log (n : ℝ)) * (n : ℝ) := by ring
        _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hn_pos.le
        _ = (n : ℝ) := one_mul _
    exact Nat.cast_le.mp h2
  filter_upwards [eventually_ge_atTop 10000, hsum, ht_lo, ht_hi, ht_le_n_ev,
      hpow_o.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c / 2000)),
      hC1000.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))]
      with n hn hsum_n htl hth htn_le hpo hC1
  intro U e hU he
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have htn_log : (c / 2) * (n : ℝ) ≤ (t n : ℝ) * Real.log (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right htl hlogn_pos.le
    have hsimp : (c / 2) * ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) = (c / 2) * (n : ℝ) := by
      field_simp [hlogn_pos.ne']
    linarith
  have hlog3n : Real.log ((2 * n + t n : ℕ) : ℝ) ≤ Real.log (3 * (n : ℝ)) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * n + t n))
      (by exact_mod_cast (by omega : 2 * n + t n ≤ 3 * n))
  have hY_le : (Y n : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hsplit : logWeight 29 (Y n) e ≤
      ∑ p ∈ (Finset.Icc 29 (Y n)).filter Nat.Prime,
        ((t n : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) * (Real.log (p : ℝ) / (p : ℝ)) +
          2 * Real.log (3 * (n : ℝ))) := by
    unfold logWeight
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_pr : p.Prime := hp.2
    have hlogp_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast hp_pr.one_lt)
    have hep_le : (e p : ℝ) ≤
        (t n : ℝ) / ((p : ℝ) - 1) + 2 * (Nat.log p (2 * n + t n) : ℝ) := by
      have h1 : (e p : ℝ) ≤ ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) := by
        exact_mod_cast he p hp_pr hp.1.1 hp.1.2
      exact h1.trans (factorization_choose_mul_U_le hp_pr hU)
    have hnl : (Nat.log p (2 * n + t n) : ℝ) ≤ Real.log (3 * (n : ℝ)) / Real.log (p : ℝ) := by
      have h1 := nat_log_le_real_log_div hp_pr.two_le (by omega : 1 ≤ 2 * n + t n)
      exact h1.trans (div_le_div_of_nonneg_right hlog3n hlogp_pos.le)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      linarith
    have hterm1 : (t n : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) =
        (t n : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) * (Real.log (p : ℝ) / (p : ℝ)) := by
      field_simp [hp_pos.ne', hp1_pos.ne']
    have hterm2 : 2 * (Nat.log p (2 * n + t n) : ℝ) * Real.log (p : ℝ) ≤
        2 * Real.log (3 * (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hnl hlogp_pos.le
      have hsimp : Real.log (3 * (n : ℝ)) / Real.log (p : ℝ) * Real.log (p : ℝ) =
          Real.log (3 * (n : ℝ)) := by field_simp [hlogp_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_right hep_le hlogp_pos.le
    rw [add_mul] at hmul
    linarith
  rw [Finset.sum_add_distrib] at hsplit
  have hpart2 : ∑ _p ∈ (Finset.Icc 29 (Y n)).filter Nat.Prime, (2 * Real.log (3 * (n : ℝ))) ≤
      (2 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.Icc 29 (Y n)).filter Nat.Prime).card : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := by
      have h1 : ((Finset.Icc 29 (Y n)).filter Nat.Prime).card ≤ Y n := by
        have hsub : (Finset.Icc 29 (Y n)).filter Nat.Prime ⊆ Finset.Icc 1 (Y n) := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      exact (Nat.cast_le.mpr h1).trans hY_le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog3_nn : 0 ≤ Real.log (3 * (n : ℝ)) := Real.log_nonneg (by linarith)
    have hpo' : (n : ℝ) ^ ((13 : ℝ) / 20) * Real.log (3 * (n : ℝ)) ≤ (c / 2000) * (n : ℝ) :=
      ((div_lt_iff₀ hn_pos).mp hpo).le
    have h1 : (((Finset.Icc 29 (Y n)).filter Nat.Prime).card : ℝ) * (2 * Real.log (3 * (n : ℝ))) ≤
        2 * ((n : ℝ) ^ ((13 : ℝ) / 20) * Real.log (3 * (n : ℝ))) := by nlinarith
    linarith
  have hpart1 :
      ∑ p ∈ (Finset.Icc 29 (Y n)).filter Nat.Prime,
          (t n : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) * (Real.log (p : ℝ) / (p : ℝ)) ≤
        (657 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
    have hterm_le : ∀ p ∈ (Finset.Icc 29 (Y n)).filter Nat.Prime,
        (t n : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) * (Real.log (p : ℝ) / (p : ℝ)) ≤
          (1001 / 1000 : ℝ) * (t n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (if p ≤ 1000 then (t n : ℝ) * Real.log 1000 else 0) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (29 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
        linarith
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
      split_ifs with hp1000
      · have hp29 : (29 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
        have hratio : (p : ℝ) / ((p : ℝ) - 1) ≤ 1001 / 1000 + (p : ℝ) := by
          have : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hp1_pos]; linarith
          linarith
        have hlogp_le : Real.log (p : ℝ) ≤ Real.log 1000 :=
          Real.log_le_log hp_pos (by exact_mod_cast hp1000)
        have hmul := mul_le_mul_of_nonneg_right hratio (div_nonneg hlogp_nn hp_pos.le)
        have hsimp : (p : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) = Real.log (p : ℝ) := by
          field_simp [hp_pos.ne']
        have h1 : (p : ℝ) / ((p : ℝ) - 1) * (Real.log (p : ℝ) / (p : ℝ)) ≤
            (1001 / 1000 : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) + Real.log 1000 := by
          rw [add_mul, hsimp] at hmul; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (t n))
        linarith
      · have hp_gt : (1001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1001 ≤ p)
        have hratio : (p : ℝ) / ((p : ℝ) - 1) ≤ 1001 / 1000 := by
          rw [div_le_iff₀ hp1_pos]; linarith
        have h1 : (t n : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) * (Real.log (p : ℝ) / (p : ℝ)) ≤
            (1001 / 1000 : ℝ) * (t n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
          have hnn : 0 ≤ (t n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by positivity
          nlinarith
        linarith
    have hsum_le := (Finset.sum_le_sum hterm_le).trans_eq Finset.sum_add_distrib
    have hmain : ∑ p ∈ (Finset.Icc 29 (Y n)).filter Nat.Prime,
          (1001 / 1000 : ℝ) * (t n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) ≤
        (1001 / 1000 : ℝ) * (13 / 20 + 1 / 200 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
      rw [← Finset.mul_sum]
      have hnn : 0 ≤ (1001 / 1000 : ℝ) * (t n : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_n hnn
      dsimp only [Y] at hmul ⊢
      linarith
    have hsmall : ∑ p ∈ (Finset.Icc 29 (Y n)).filter Nat.Prime,
          (if p ≤ 1000 then (t n : ℝ) * Real.log 1000 else 0) ≤
        (1 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
      rw [← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((((Finset.Icc 29 (Y n)).filter Nat.Prime).filter (· ≤ 1000)).card : ℝ) ≤ 1000 := by
        have hsub : ((Finset.Icc 29 (Y n)).filter Nat.Prime).filter (· ≤ 1000) ⊆ Finset.Icc 1 1000 := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; omega
        have hle := (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 1000).card ≤ 1000)
        exact_mod_cast hle
      have hC1' : (1000 : ℝ) * Real.log 1000 ≤ (1 / 1000 : ℝ) * Real.log (n : ℝ) :=
        ((div_lt_iff₀ hlogn_pos).mp hC1).le
      have hlog1000_nn : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
      have h1 : ((((Finset.Icc 29 (Y n)).filter Nat.Prime).filter (· ≤ 1000)).card : ℝ) *
          ((t n : ℝ) * Real.log 1000) ≤ (t n : ℝ) * ((1000 : ℝ) * Real.log 1000) := by
        have hmul := mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg (t n)) hlog1000_nn)
        linarith
      have h2 : (t n : ℝ) * ((1000 : ℝ) * Real.log 1000) ≤
          (t n : ℝ) * ((1 / 1000 : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hC1' (Nat.cast_nonneg _)
      linarith
    have hnum : (1001 / 1000 : ℝ) * (13 / 20 + 1 / 200 : ℝ) + 1 / 1000 ≤ 657 / 1000 := by norm_num
    have htn_nn : 0 ≤ (t n : ℝ) * Real.log (n : ℝ) := by positivity
    nlinarith
  have htn_nn : 0 ≤ (t n : ℝ) * Real.log (n : ℝ) := by positivity
  linarith

/-! #### Micro-Shells (`L = 20`) and Prime Counts -/

/-- Pure-`Nat` micro-shell index `⌊log₂(x^20)⌋`. -/
def microShell (x : ℕ) : ℕ := Nat.log 2 (x ^ 20)

/-- Target micro-shell sum `⌊log₂(n^20)⌋ + 1`. -/
def T0 (n : ℕ) : ℕ := Nat.log 2 (n ^ 20) + 1

/-- Primes belonging to micro-shell `k`. -/
def microPrimes (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ (k / 20 + 1))).filter fun p => p.Prime ∧ microShell p = k

lemma microShell_mono {x y : ℕ} (hxy : x ≤ y) : microShell x ≤ microShell y :=
  Nat.log_mono_right (Nat.pow_le_pow_left hxy 20)

lemma mem_microPrimes_iff {k p : ℕ} :
    p ∈ microPrimes k ↔ p.Prime ∧ microShell p = k := by
  simp only [microPrimes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hp, hms⟩; exact ⟨hp, hms⟩
  · rintro ⟨hp, hms⟩
    refine ⟨⟨hp.one_lt.le, ?_⟩, hp, hms⟩
    have hlt : p ^ 20 < 2 ^ (k + 1) := by
      rw [← hms]; exact Nat.lt_pow_succ_log_self (by decide) _
    have hpow : 2 ^ (k + 1) ≤ (2 ^ (k / 20 + 1)) ^ 20 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlt2 : p ^ 20 < (2 ^ (k / 20 + 1)) ^ 20 := lt_of_lt_of_le hlt hpow
    by_contra hnot
    push Not at hnot
    have := Nat.pow_le_pow_left hnot.le 20
    omega

/-- Two factors whose micro-shells sum to `T0 n` have product in `(n, 2n]`. -/
lemma prod_two_mem_Ioc_of_microShell {n p₁ p₂ : ℕ} (hn : 1 ≤ n) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hsum : microShell p₁ + microShell p₂ = T0 n) :
    p₁ * p₂ ∈ Finset.Ioc n (2 * n) := by
  have hlo₁ : 2 ^ microShell p₁ ≤ p₁ ^ 20 := Nat.pow_log_le_self 2 (by positivity)
  have hlo₂ : 2 ^ microShell p₂ ≤ p₂ ^ 20 := Nat.pow_log_le_self 2 (by positivity)
  have hhi₁ : p₁ ^ 20 < 2 ^ (microShell p₁ + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hhi₂ : p₂ ^ 20 < 2 ^ (microShell p₂ + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hn_hi : n ^ 20 < 2 ^ T0 n := Nat.lt_pow_succ_log_self (by decide) _
  have hn_lo : 2 ^ (Nat.log 2 (n ^ 20)) ≤ n ^ 20 := Nat.pow_log_le_self 2 (by positivity)
  have hprod_lo : n ^ 20 < (p₁ * p₂) ^ 20 := by
    rw [mul_pow]
    calc n ^ 20 < 2 ^ T0 n := hn_hi
      _ = 2 ^ microShell p₁ * 2 ^ microShell p₂ := by rw [← pow_add, hsum]
      _ ≤ p₁ ^ 20 * p₂ ^ 20 := Nat.mul_le_mul hlo₁ hlo₂
  have hprod_hi : (p₁ * p₂) ^ 20 < (2 * n) ^ 20 := by
    rw [mul_pow, mul_pow]
    have hmul : p₁ ^ 20 * p₂ ^ 20 < 2 ^ (microShell p₁ + 1) * 2 ^ (microShell p₂ + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hhi₁ hhi₂
    have hexp : 2 ^ (microShell p₁ + 1) * 2 ^ (microShell p₂ + 1) =
        2 ^ 3 * 2 ^ Nat.log 2 (n ^ 20) := by
      rw [← pow_add, ← pow_add]
      congr 1; unfold T0 at hsum; omega
    have h20 : 2 ^ 3 < 2 ^ 20 := by decide
    have hpos : 0 < n ^ 20 := by positivity
    calc p₁ ^ 20 * p₂ ^ 20 < 2 ^ 3 * 2 ^ Nat.log 2 (n ^ 20) := by omega
      _ ≤ 2 ^ 3 * n ^ 20 := Nat.mul_le_mul_left _ hn_lo
      _ < 2 ^ 20 * n ^ 20 := Nat.mul_lt_mul_of_pos_right h20 hpos
  rw [Finset.mem_Ioc]
  constructor
  · by_contra hle; push Not at hle
    have := Nat.pow_le_pow_left hle 20; omega
  · by_contra hgt; push Not at hgt
    have := Nat.pow_le_pow_left hgt.le 20; omega

/-- Three factors whose micro-shells sum to `T0 n` have product in `(n, 2n]`. -/
lemma prod_three_mem_Ioc_of_microShell {n u p₁ p₂ : ℕ} (hn : 1 ≤ n)
    (hu : 1 ≤ u) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hsum : microShell u + microShell p₁ + microShell p₂ = T0 n) :
    u * p₁ * p₂ ∈ Finset.Ioc n (2 * n) := by
  have hlo₀ : 2 ^ microShell u ≤ u ^ 20 := Nat.pow_log_le_self 2 (by positivity)
  have hlo₁ : 2 ^ microShell p₁ ≤ p₁ ^ 20 := Nat.pow_log_le_self 2 (by positivity)
  have hlo₂ : 2 ^ microShell p₂ ≤ p₂ ^ 20 := Nat.pow_log_le_self 2 (by positivity)
  have hhi₀ : u ^ 20 < 2 ^ (microShell u + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hhi₁ : p₁ ^ 20 < 2 ^ (microShell p₁ + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hhi₂ : p₂ ^ 20 < 2 ^ (microShell p₂ + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hn_hi : n ^ 20 < 2 ^ T0 n := Nat.lt_pow_succ_log_self (by decide) _
  have hn_lo : 2 ^ (Nat.log 2 (n ^ 20)) ≤ n ^ 20 := Nat.pow_log_le_self 2 (by positivity)
  have hprod_lo : n ^ 20 < (u * p₁ * p₂) ^ 20 := by
    rw [mul_pow, mul_pow]
    calc n ^ 20 < 2 ^ T0 n := hn_hi
      _ = 2 ^ microShell u * 2 ^ microShell p₁ * 2 ^ microShell p₂ := by
          rw [← pow_add, ← pow_add, hsum]
      _ ≤ u ^ 20 * p₁ ^ 20 * p₂ ^ 20 := Nat.mul_le_mul (Nat.mul_le_mul hlo₀ hlo₁) hlo₂
  have hprod_hi : (u * p₁ * p₂) ^ 20 < (2 * n) ^ 20 := by
    rw [mul_pow, mul_pow, mul_pow]
    have hmul : u ^ 20 * p₁ ^ 20 * p₂ ^ 20 <
        2 ^ (microShell u + 1) * 2 ^ (microShell p₁ + 1) * 2 ^ (microShell p₂ + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hhi₀ hhi₁) hhi₂
    have hexp : 2 ^ (microShell u + 1) * 2 ^ (microShell p₁ + 1) * 2 ^ (microShell p₂ + 1) =
        2 ^ 4 * 2 ^ Nat.log 2 (n ^ 20) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; unfold T0 at hsum; omega
    have h20 : 2 ^ 4 < 2 ^ 20 := by decide
    have hpos : 0 < n ^ 20 := by positivity
    calc u ^ 20 * p₁ ^ 20 * p₂ ^ 20 < 2 ^ 4 * 2 ^ Nat.log 2 (n ^ 20) := by omega
      _ ≤ 2 ^ 4 * n ^ 20 := Nat.mul_le_mul_left _ hn_lo
      _ < 2 ^ 20 * n ^ 20 := Nat.mul_lt_mul_of_pos_right h20 hpos
  rw [Finset.mem_Ioc]
  constructor
  · by_contra hle; push Not at hle
    have := Nat.pow_le_pow_left hle 20; omega
  · by_contra hgt; push Not at hgt
    have := Nat.pow_le_pow_left hgt.le 20; omega

/-- Exact interval characterization of `microPrimes k` for `k ≥ 21`. -/
lemma microPrimes_eq_Ioc_filter {k : ℕ} (hk : 21 ≤ k) :
    microPrimes k =
      (Finset.Ioc ⌊(2 : ℝ) ^ ((k : ℝ) / 20)⌋₊ ⌊(2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 20)⌋₊).filter
        Nat.Prime := by
  ext p
  rw [mem_microPrimes_iff, Finset.mem_filter, Finset.mem_Ioc]
  have hrpow_pow : ∀ m : ℕ, ((2 : ℝ) ^ ((m : ℝ) / 20)) ^ (20 : ℕ) = ((2 ^ m : ℕ) : ℝ) := by
    intro m
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((m : ℝ) / 20) * (20 : ℕ) = (m : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hne_pow2 : ∀ (q m : ℕ), q.Prime → 3 ≤ q → q ^ 20 ≠ 2 ^ m := by
    intro q m hq hq3 heq
    have hdvd : q ∣ 2 ^ m := by
      have : q ∣ q ^ 20 := dvd_pow_self q (by decide)
      rwa [heq] at this
    have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow hdvd
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hq2
    omega
  constructor
  · rintro ⟨hp, hms⟩
    have hlo : 2 ^ k ≤ p ^ 20 := by
      rw [← hms]; exact Nat.pow_log_le_self 2 (pow_ne_zero 20 hp.ne_zero)
    have hhi : p ^ 20 < 2 ^ (k + 1) := by rw [← hms]; exact Nat.lt_pow_succ_log_self (by decide) _
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      by_contra hlt
      have hp2 : p = 2 := by omega
      subst hp2
      have hpow : 2 ^ 21 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have : 2 ^ 20 < 2 ^ 21 := by decide
      omega
    have hne : p ^ 20 ≠ 2 ^ k := hne_pow2 p k hp hp3
    have hlo_lt : 2 ^ k < p ^ 20 := lt_of_le_of_ne hlo hne.symm
    refine ⟨⟨?_, ?_⟩, hp⟩
    · rw [Nat.floor_lt (Real.rpow_nonneg (by norm_num) _)]
      by_contra hle; push Not at hle
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg p) hle 20
      rw [hrpow_pow k] at hpow
      have hnat : p ^ 20 ≤ 2 ^ k := by exact_mod_cast hpow
      omega
    · rw [Nat.le_floor_iff (Real.rpow_nonneg (by norm_num) _)]
      by_contra hgt; push Not at hgt
      have hpow := pow_lt_pow_left₀ hgt (Real.rpow_nonneg (by norm_num) _) (by decide : 20 ≠ 0)
      rw [hrpow_pow (k + 1)] at hpow
      have hnat : 2 ^ (k + 1) < p ^ 20 := by exact_mod_cast hpow
      omega
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    refine ⟨hp, ?_⟩
    have hloR : (2 : ℝ) ^ ((k : ℝ) / 20) < (p : ℝ) :=
      (Nat.floor_lt (Real.rpow_nonneg (by norm_num) _)).mp hlo
    have hhiR : (p : ℝ) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 20) :=
      (Nat.le_floor_iff (Real.rpow_nonneg (by norm_num) _)).mp hhi
    have hlo_pow : ((2 ^ k : ℕ) : ℝ) < ((p ^ 20 : ℕ) : ℝ) := by
      have := pow_lt_pow_left₀ hloR (Real.rpow_nonneg (by norm_num) _) (by decide : 20 ≠ 0)
      rw [hrpow_pow k] at this
      exact_mod_cast this
    have hhi_pow : ((p ^ 20 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg p) hhiR 20
      rw [hrpow_pow (k + 1)] at this
      exact_mod_cast this
    have hloN : 2 ^ k < p ^ 20 := Nat.cast_lt.mp hlo_pow
    have hhiN : p ^ 20 ≤ 2 ^ (k + 1) := Nat.cast_le.mp hhi_pow
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      by_contra hlt
      have hp2 : p = 2 := by omega
      subst hp2
      have hpow : 2 ^ 21 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have : 2 ^ 20 < 2 ^ 21 := by decide
      omega
    have hhiN_lt : p ^ 20 < 2 ^ (k + 1) := lt_of_le_of_ne hhiN (hne_pow2 p (k + 1) hp hp3)
    unfold microShell
    have hge := Nat.le_log_of_pow_le (by decide : 1 < 2) hloN.le
    have hlt := Nat.log_lt_of_lt_pow (by positivity) hhiN_lt
    omega

/-- Two-sided PNT cardinality bounds for `microPrimes k` for all sufficiently large `k`. -/
lemma exists_microPrimes_card_bounds :
    ∃ K₂ : ℕ, 1000 ≤ K₂ ∧ ∀ k : ℕ, K₂ ≤ k →
      (342 / 10000 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 20) / Real.log ((2 : ℝ) ^ ((k : ℝ) / 20)) ≤
        ((microPrimes k).card : ℝ) ∧
      ((microPrimes k).card : ℝ) ≤
        (365 / 10000 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 20) / Real.log ((2 : ℝ) ^ ((k : ℝ) / 20)) := by
  have hex_M0 : ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∀ x : ℝ, (M₀ : ℝ) ≤ x →
      (9999 / 10000 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (10001 / 10000 : ℝ) * (x / Real.log x) := by
    have hdiv : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
        atTop (𝓝 1) := by
      have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact (div_pos (by linarith) (Real.log_pos hx)).ne'
      exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp Erdos390PNT.primeCounting_real_isEquivalent
    have hev : ∀ᶠ x : ℝ in atTop,
        (9999 / 10000 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
        (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (10001 / 10000 : ℝ) * (x / Real.log x) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        hdiv.eventually (Ioo_mem_nhds (by norm_num : (9999 / 10000 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 10001 / 10000))] with x hx hioo
      have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
      exact ⟨((lt_div_iff₀ hpos).mp hioo.1).le, ((div_lt_iff₀ hpos).mp hioo.2).le⟩
    rw [Filter.eventually_atTop] at hev
    obtain ⟨B, hB⟩ := hev
    obtain ⟨M₀_raw, hM₀_raw⟩ := exists_nat_ge B
    refine ⟨max M₀_raw 100, le_max_right _ _, fun x hx => ?_⟩
    have hBx : B ≤ x := hM₀_raw.trans ((Nat.cast_le.mpr (le_max_left _ _)).trans hx)
    exact hB x hBx
  obtain ⟨M₀, hM₀_ge, hM₀⟩ := hex_M0
  obtain ⟨K_raw, hK_raw⟩ := exists_nat_ge (20 * Real.log (M₀ : ℝ) / Real.log 2 + 2000)
  set K₂ : ℕ := max K_raw 2000
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2_20_lo : (10352 / 10000 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 20) := by
    have hpow : ((10352 / 10000 : ℝ)) ^ (20 : ℕ) ≤ 2 := by norm_num
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr
    simpa using hr
  have h2_20_hi : (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ (10353 / 10000 : ℝ) := by
    have hpow : (2 : ℝ) ≤ ((10353 / 10000 : ℝ)) ^ (20 : ℕ) := by norm_num
    have hr := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr
    simpa using hr
  refine ⟨K₂, by omega, fun k hk => ?_⟩
  set xlo : ℝ := (2 : ℝ) ^ ((k : ℝ) / 20)
  set xhi : ℝ := (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 20)
  have hxhi_eq : xhi = (2 : ℝ) ^ ((1 : ℝ) / 20) * xlo := by
    dsimp only [xhi, xlo]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hxlo_ge : (M₀ : ℝ) ≤ xlo := by
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
    have hk_ge : 20 * Real.log (M₀ : ℝ) / Real.log 2 ≤ (k : ℝ) := by
      have h1 : (K_raw : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hk)
      linarith
    have hlog_le : Real.log (M₀ : ℝ) ≤ ((k : ℝ) / 20) * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_right hk_ge hlog2_pos.le
      have hsimp : 20 * Real.log (M₀ : ℝ) / Real.log 2 * Real.log 2 = 20 * Real.log (M₀ : ℝ) := by
        field_simp [hlog2_pos.ne']
      linarith
    rw [← Real.exp_log hM₀_pos]
    dsimp only [xlo]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hxlo_pos : 0 < xlo := Real.rpow_pos_of_pos (by norm_num) _
  have hxhi_ge : (M₀ : ℝ) ≤ xhi := by
    have : xlo ≤ xhi := by
      rw [hxhi_eq]; nlinarith [h2_20_lo]
    exact hxlo_ge.trans this
  have hlog_xlo : Real.log xlo = ((k : ℝ) / 20) * Real.log 2 := by
    dsimp only [xlo]; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog_xhi : Real.log xhi = (((k + 1 : ℕ) : ℝ) / 20) * Real.log 2 := by
    dsimp only [xhi]; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog_xlo_pos : 0 < Real.log xlo := by
    rw [hlog_xlo]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hlog_xhi_pos : 0 < Real.log xhi := by
    rw [hlog_xhi]; positivity
  have hcard_eq : (microPrimes k).card = Nat.primeCounting ⌊xhi⌋₊ - Nat.primeCounting ⌊xlo⌋₊ := by
    rw [microPrimes_eq_Ioc_filter (by omega : 21 ≤ k)]
    have hle : ⌊xlo⌋₊ ≤ ⌊xhi⌋₊ := Nat.floor_mono (by rw [hxhi_eq]; nlinarith [h2_20_lo])
    have hpc : ∀ m : ℕ, Nat.primeCounting m = ((Finset.Icc 0 m).filter Nat.Prime).card := fun m => by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      congr 1; ext x; simp [Finset.mem_range, Finset.mem_Icc]
    rw [hpc, hpc]
    have hunion : (Finset.Icc 0 ⌊xlo⌋₊).filter Nat.Prime ∪
        (Finset.Ioc ⌊xlo⌋₊ ⌊xhi⌋₊).filter Nat.Prime =
        (Finset.Icc 0 ⌊xhi⌋₊).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro (⟨⟨_, h1⟩, hp⟩ | ⟨⟨_, h1⟩, hp⟩) <;> exact ⟨⟨Nat.zero_le _, by omega⟩, hp⟩
      · rintro ⟨⟨_, h1⟩, hp⟩
        by_cases hp_le : p ≤ ⌊xlo⌋₊
        · exact Or.inl ⟨⟨Nat.zero_le _, hp_le⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h1⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 0 ⌊xlo⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊xlo⌋₊ ⌊xhi⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hcu
    exact Nat.eq_sub_of_add_eq' hcu.symm
  have hpi_lo := hM₀ xlo hxlo_ge
  have hpi_hi := hM₀ xhi hxhi_ge
  have hpi_mono : Nat.primeCounting ⌊xlo⌋₊ ≤ Nat.primeCounting ⌊xhi⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_mono (by rw [hxhi_eq]; nlinarith [h2_20_lo]))
  rw [hcard_eq, Nat.cast_sub hpi_mono]
  have hratio_eq : xhi / Real.log xhi =
      ((2 : ℝ) ^ ((1 : ℝ) / 20) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ))) * (xlo / Real.log xlo) := by
    rw [hlog_xhi, hlog_xlo, hxhi_eq]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne, hk1_ne, hlog2_pos.ne']
  have hk_ratio_lo : (2000 : ℝ) / 2001 ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have hk2000 : (2000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2000 ≤ k)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    push_cast; linarith
  have hk_ratio_hi : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : k ≤ k + 1)
  have hxdiv_pos : 0 < xlo / Real.log xlo := div_pos hxlo_pos hlog_xlo_pos
  constructor
  · have h1 : (342 / 10000 : ℝ) ≤
        (9999 / 10000 : ℝ) * ((10352 / 10000 : ℝ) * (2000 / 2001 : ℝ)) - 10001 / 10000 := by
      norm_num
    have h2 : ((10352 / 10000 : ℝ) * (2000 / 2001 : ℝ)) * (xlo / Real.log xlo) ≤
        xhi / Real.log xhi := by
      rw [hratio_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h2_20_lo hk_ratio_lo (by norm_num) (by positivity)) hxdiv_pos.le
    have hlo_hi := hpi_hi.1
    have hhi_lo := hpi_lo.2
    change (342 / 10000 : ℝ) * xlo / Real.log xlo ≤ _
    rw [mul_div_assoc]
    nlinarith
  · have h1 : (10001 / 10000 : ℝ) * (10353 / 10000 : ℝ) - 9999 / 10000 ≤ 365 / 10000 := by
      norm_num
    have h2 : xhi / Real.log xhi ≤ (10353 / 10000 : ℝ) * (xlo / Real.log xlo) := by
      rw [hratio_eq]
      have hprod : (2 : ℝ) ^ ((1 : ℝ) / 20) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 10353 / 10000 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 20) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ))
          _ ≤ (10353 / 10000 : ℝ) * 1 :=
              mul_le_mul h2_20_hi hk_ratio_hi (by positivity) (by norm_num)
          _ = 10353 / 10000 := mul_one _
      exact mul_le_mul_of_nonneg_right hprod hxdiv_pos.le
    have hhi_hi := hpi_hi.2
    have hlo_lo := hpi_lo.1
    change _ ≤ (365 / 10000 : ℝ) * xlo / Real.log xlo
    rw [mul_div_assoc]
    nlinarith

/-! ### Section 4: Diagonal Product Map, Prefix-Stopping, and Shared-Pool Pairing -/

/-- Diagonal product enumeration `j ↦ ((j % q₂ + j / q₂) % q₁, j % q₂)`. -/
def diagPair (q₁ q₂ j : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) : Fin q₁ × Fin q₂ :=
  (⟨(j % q₂ + j / q₂) % q₁, Nat.mod_lt _ hq₁⟩, ⟨j % q₂, Nat.mod_lt _ hq₂⟩)

lemma diagPair_inj_of_lt {q₁ q₂ j₁ j₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h₁ : j₁ < q₁ * q₂) (h₂ : j₂ < q₁ * q₂)
    (heq : diagPair q₁ q₂ j₁ hq₁ hq₂ = diagPair q₁ q₂ j₂ hq₁ hq₂) :
    j₁ = j₂ := by
  have hfst : (j₁ % q₂ + j₁ / q₂) % q₁ = (j₂ % q₂ + j₂ / q₂) % q₁ :=
    congr_arg (fun p => p.1.val) heq
  have hsnd : j₁ % q₂ = j₂ % q₂ := congr_arg (fun p => p.2.val) heq
  have hd₁ : j₁ / q₂ < q₁ := (Nat.div_lt_iff_lt_mul hq₂).mpr h₁
  have hd₂ : j₂ / q₂ < q₁ := (Nat.div_lt_iff_lt_mul hq₂).mpr h₂
  rw [hsnd] at hfst
  have hdiv : j₁ / q₂ = j₂ / q₂ := by
    have hcongr : (j₂ % q₂ + j₁ / q₂) ≡ (j₂ % q₂ + j₂ / q₂) [MOD q₁] := hfst
    have hcancel := Nat.ModEq.add_left_cancel' (j₂ % q₂) hcongr
    rw [Nat.ModEq, Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] at hcancel
    exact hcancel
  have e1 := Nat.div_add_mod j₁ q₂
  have e2 := Nat.div_add_mod j₂ q₂
  rw [← e1, ← e2, hdiv, hsnd]

private lemma card_filter_mod_eq_le {m d r : ℕ} (_hd : 0 < d) :
    ((Finset.univ : Finset (Fin m)).filter fun j => j.val % d = r).card ≤ m / d + 1 := by
  have hsub : ((Finset.univ : Finset (Fin m)).filter fun j => j.val % d = r).card ≤
      (Finset.range (m / d + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun j => j.val / d) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)
    · intro j₁ hj₁ j₂ hj₂ hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      apply Fin.ext
      have e1 := Nat.div_add_mod j₁.val d
      have e2 := Nat.div_add_mod j₂.val d
      dsimp only at hdiv
      rw [← e1, ← e2, hj₁.2, hj₂.2, hdiv]
  simpa using hsub

private lemma card_filter_add_mod_eq_le {m d s r : ℕ} (_hd : 0 < d) :
    ((Finset.univ : Finset (Fin m)).filter fun j => (j.val + s) % d = r).card ≤ m / d + 1 := by
  have hsub : ((Finset.univ : Finset (Fin m)).filter fun j => (j.val + s) % d = r).card ≤
      (Finset.range (m / d + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun j => j.val / d) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)
    · intro j₁ hj₁ j₂ hj₂ hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      apply Fin.ext
      have hmod_eq : j₁.val % d = j₂.val % d := by
        have hcongr : j₁.val + s ≡ j₂.val + s [MOD d] := by
          rw [Nat.ModEq, hj₁.2, hj₂.2]
        exact Nat.ModEq.add_right_cancel' s hcongr
      have e1 := Nat.div_add_mod j₁.val d
      have e2 := Nat.div_add_mod j₂.val d
      dsimp only at hdiv
      rw [hmod_eq, hdiv] at e1
      omega
  simpa using hsub

lemma diagPair_fiber_snd_le {m q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (b : Fin q₂) :
    ((Finset.univ : Finset (Fin m)).filter fun j =>
      (diagPair q₁ q₂ j.val hq₁ hq₂).2 = b).card ≤ m / q₂ + 1 := by
  have hsub : (Finset.univ.filter fun j : Fin m => (diagPair q₁ q₂ j.val hq₁ hq₂).2 = b) ⊆
      (Finset.univ.filter fun j : Fin m => j.val % q₂ = b.val) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact congr_arg Fin.val hj
  exact (Finset.card_le_card hsub).trans (card_filter_mod_eq_le hq₂)

lemma diagPair_fiber_pair_le {m q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (ab : Fin q₁ × Fin q₂) :
    ((Finset.univ : Finset (Fin m)).filter fun j =>
      diagPair q₁ q₂ j.val hq₁ hq₂ = ab).card ≤ m / (q₁ * q₂) + 1 := by
  have hprod_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁ hq₂
  have hsub : ((Finset.univ : Finset (Fin m)).filter fun j =>
      diagPair q₁ q₂ j.val hq₁ hq₂ = ab).card ≤ (Finset.range (m / (q₁ * q₂) + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun j => j.val / (q₁ * q₂)) ?_ ?_
    · intro j _
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)
    · intro j₁ hj₁ j₂ hj₂ hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      dsimp only at hdiv
      have hsnd₁ : j₁.val % q₂ = ab.2.val := congr_arg (fun p => p.2.val) hj₁.2
      have hsnd₂ : j₂.val % q₂ = ab.2.val := congr_arg (fun p => p.2.val) hj₂.2
      have hfst₁ : (j₁.val % q₂ + j₁.val / q₂) % q₁ = ab.1.val :=
        congr_arg (fun p => p.1.val) hj₁.2
      have hfst₂ : (j₂.val % q₂ + j₂.val / q₂) % q₁ = ab.1.val :=
        congr_arg (fun p => p.1.val) hj₂.2
      have hq_mod : (j₁.val / q₂) % q₁ = (j₂.val / q₂) % q₁ := by
        have hcongr : ab.2.val + j₁.val / q₂ ≡ ab.2.val + j₂.val / q₂ [MOD q₁] := by
          rw [Nat.ModEq]
          calc (ab.2.val + j₁.val / q₂) % q₁
            _ = (j₁.val % q₂ + j₁.val / q₂) % q₁ := by rw [hsnd₁]
            _ = ab.1.val := hfst₁
            _ = (j₂.val % q₂ + j₂.val / q₂) % q₁ := hfst₂.symm
            _ = (ab.2.val + j₂.val / q₂) % q₁ := by rw [hsnd₂]
        exact Nat.ModEq.add_left_cancel' ab.2.val hcongr
      have hq_div : (j₁.val / q₂) / q₁ = (j₂.val / q₂) / q₁ := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm q₂ q₁]
        exact hdiv
      have hdiv2 : j₁.val / q₂ = j₂.val / q₂ := by
        have e1 := Nat.div_add_mod (j₁.val / q₂) q₁
        have e2 := Nat.div_add_mod (j₂.val / q₂) q₁
        rw [← e1, ← e2, hq_div, hq_mod]
      apply Fin.ext
      have e1 := Nat.div_add_mod j₁.val q₂
      have e2 := Nat.div_add_mod j₂.val q₂
      rw [← e1, ← e2, hdiv2, hsnd₁, hsnd₂]
  simpa using hsub

lemma diagPair_fiber_fst_le {m q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (a : Fin q₁) :
    ((Finset.univ : Finset (Fin m)).filter fun j =>
      (diagPair q₁ q₂ j.val hq₁ hq₂).1 = a).card ≤ m / q₁ + m / q₂ + 1 := by
  set F := (Finset.univ : Finset (Fin m)).filter fun j => (diagPair q₁ q₂ j.val hq₁ hq₂).1 = a
  have hpart : F.card = ∑ r ∈ Finset.range (m / q₂ + 1),
      (F.filter fun j => j.val / q₂ = r).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hj
        exact ⟨j.val / q₂, Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le), hj, rfl⟩
      · rintro ⟨_, _, hj, _⟩; exact hj
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Finset.sum_range_succ]
  have hfull : ∀ r ∈ Finset.range (m / q₂),
      (F.filter fun j => j.val / q₂ = r).card ≤ q₂ / q₁ + 1 := by
    intro r _
    have hinj : (F.filter fun j => j.val / q₂ = r).card ≤
        ((Finset.univ : Finset (Fin q₂)).filter fun y => (y.val + r) % q₁ = a.val).card := by
      refine Finset.card_le_card_of_injOn (fun j => ⟨j.val % q₂, Nat.mod_lt _ hq₂⟩) ?_ ?_
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        have hjF := (Finset.mem_filter.mp hj.1).2
        have hfst : (j.val % q₂ + j.val / q₂) % q₁ = a.val := congr_arg Fin.val hjF
        rw [hj.2] at hfst
        simp [hfst]
      · intro j₁ hj₁ j₂ hj₂ hmod
        rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
        have hmv : j₁.val % q₂ = j₂.val % q₂ := congr_arg Fin.val hmod
        apply Fin.ext
        have e1 := Nat.div_add_mod j₁.val q₂
        have e2 := Nat.div_add_mod j₂.val q₂
        rw [← e1, ← e2, hj₁.2, hj₂.2, hmv]
    exact hinj.trans (card_filter_add_mod_eq_le hq₁)
  have hlast : (F.filter fun j => j.val / q₂ = m / q₂).card ≤ (m % q₂) / q₁ + 1 := by
    have hinj : (F.filter fun j => j.val / q₂ = m / q₂).card ≤
        ((Finset.range (m % q₂)).filter fun y => (y + m / q₂) % q₁ = a.val).card := by
      refine Finset.card_le_card_of_injOn (fun j => j.val % q₂) ?_ ?_
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        have hjF := (Finset.mem_filter.mp hj.1).2
        have hfst : (j.val % q₂ + j.val / q₂) % q₁ = a.val := congr_arg Fin.val hjF
        rw [hj.2] at hfst
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hfst⟩
        have ej := Nat.div_add_mod j.val q₂
        have em := Nat.div_add_mod m q₂
        rw [hj.2] at ej
        have hlt : q₂ * (m / q₂) + j.val % q₂ < m := by rw [ej]; exact j.isLt
        dsimp only
        omega
      · intro j₁ hj₁ j₂ hj₂ hmod
        rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
        apply Fin.ext
        have e1 := Nat.div_add_mod j₁.val q₂
        have e2 := Nat.div_add_mod j₂.val q₂
        dsimp only at hmod
        rw [← e1, ← e2, hj₁.2, hj₂.2, hmod]
    have hrange_le : ((Finset.range (m % q₂)).filter fun y => (y + m / q₂) % q₁ = a.val).card ≤
        (m % q₂) / q₁ + 1 := by
      by_cases hm0 : m % q₂ = 0
      · simp [hm0]
      · have hpos : 0 < m % q₂ := Nat.pos_of_ne_zero hm0
        have hfin : ((Finset.range (m % q₂)).filter fun y => (y + m / q₂) % q₁ = a.val).card ≤
            ((Finset.univ : Finset (Fin (m % q₂))).filter fun y =>
              (y.val + m / q₂) % q₁ = a.val).card := by
          refine Finset.card_le_card_of_injOn
            (fun y => if h : y < m % q₂ then ⟨y, h⟩ else ⟨0, hpos⟩) ?_ ?_
          · intro y hy
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hy
            simp [hy.1, hy.2]
          · intro y₁ hy₁ y₂ hy₂ heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hy₁ hy₂
            simp only [hy₁.1, hy₂.1, ↓reduceDIte] at heq
            exact congr_arg Fin.val heq
        exact hfin.trans (card_filter_add_mod_eq_le hq₁)
    exact hinj.trans hrange_le
  have hsum_full : ∑ r ∈ Finset.range (m / q₂),
      (F.filter fun j => j.val / q₂ = r).card ≤ (m / q₂) * (q₂ / q₁ + 1) := by
    calc ∑ r ∈ Finset.range (m / q₂), (F.filter fun j => j.val / q₂ = r).card
      _ ≤ ∑ _r ∈ Finset.range (m / q₂), (q₂ / q₁ + 1) := Finset.sum_le_sum hfull
      _ = (m / q₂) * (q₂ / q₁ + 1) := by simp
  have hdiv_comb : (m / q₂) * (q₂ / q₁) + (m % q₂) / q₁ ≤ m / q₁ := by
    rw [Nat.le_div_iff_mul_le hq₁]
    have h1 : q₁ * (q₂ / q₁) ≤ q₂ := Nat.mul_div_le q₂ q₁
    have h2 : q₁ * ((m % q₂) / q₁) ≤ m % q₂ := Nat.mul_div_le (m % q₂) q₁
    have h3 : q₂ * (m / q₂) + m % q₂ = m := Nat.div_add_mod m q₂
    have h4 : (m / q₂) * (q₁ * (q₂ / q₁)) ≤ (m / q₂) * q₂ := Nat.mul_le_mul_left _ h1
    nlinarith
  have hexp : (m / q₂) * (q₂ / q₁ + 1) = (m / q₂) * (q₂ / q₁) + m / q₂ := by ring
  omega

/-- Prefix-stopping lemma: for `S ⊆ Ioc n (2n)` and `0 ≤ target ≤ ∑_{b ∈ S} log b`,
there exists `T ⊆ S` with `0 ≤ target - ∑_{b ∈ T} log b ≤ log(2n)`. -/
lemma exists_subset_sum_log_approx {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc n (2 * n)) (target : ℝ) (ht0 : 0 ≤ target)
    (ht_le : target ≤ ∑ b ∈ S, Real.log (b : ℝ)) :
    ∃ T : Finset ℕ, T ⊆ S ∧
      0 ≤ target - ∑ b ∈ T, Real.log (b : ℝ) ∧
      target - ∑ b ∈ T, Real.log (b : ℝ) ≤ Real.log ((2 * n : ℕ) : ℝ) := by
  classical
  induction S using Finset.induction_on generalizing target with
  | empty =>
    simp only [Finset.sum_empty] at ht_le ⊢
    refine ⟨∅, Finset.Subset.refl _, by simp [ht0], ?_⟩
    have hlog_nn : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
    simp only [Finset.sum_empty]; linarith
  | insert a s ha ih =>
    have hs : s ⊆ Finset.Ioc n (2 * n) := (Finset.subset_insert a s).trans hS
    have ha_mem : a ∈ Finset.Ioc n (2 * n) := hS (Finset.mem_insert_self a s)
    have ha_bounds := Finset.mem_Ioc.mp ha_mem
    have hloga_pos : 0 ≤ Real.log (a : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
    have hloga_le : Real.log (a : ℝ) ≤ Real.log ((2 * n : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast ha_bounds.2)
    rw [Finset.sum_insert ha] at ht_le
    by_cases hfit : target ≤ ∑ b ∈ s, Real.log (b : ℝ)
    · obtain ⟨T, hT_sub, h1, h2⟩ := ih hs target ht0 hfit
      exact ⟨T, hT_sub.trans (Finset.subset_insert a s), h1, h2⟩
    · by_cases hsmall : target < Real.log (a : ℝ)
      · exact ⟨∅, Finset.empty_subset _, by simp [ht0], by simp only [Finset.sum_empty]; linarith⟩
      · obtain ⟨T, hT_sub, h1, h2⟩ :=
          ih hs (target - Real.log (a : ℝ)) (by linarith) (by linarith)
        have haT : a ∉ T := fun h => ha (hT_sub h)
        refine ⟨insert a T, Finset.insert_subset_insert a hT_sub, ?_, ?_⟩
        · rw [Finset.sum_insert haT]; linarith
        · rw [Finset.sum_insert haT]; linarith

/-- Unique decomposition of `u * p₁ * p₂` when `u` is `Zmax`-smooth and `Zmax < p₁ < p₂` are
primes with `microShell p₁ < microShell p₂`. -/
private lemma eq_of_mul_prime_prime_eq {Zmax u₁ u₂ p₁ p₂ q₁ q₂ : ℕ}
    (hu₁ : ∀ r, r.Prime → r ∣ u₁ → r ≤ Zmax)
    (hu₂ : ∀ r, r.Prime → r ∣ u₂ → r ≤ Zmax)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hZ_p₁ : Zmax < p₁) (hZ_p₂ : Zmax < p₂) (hZ_q₁ : Zmax < q₁) (hZ_q₂ : Zmax < q₂)
    (hlt_p : p₁ < p₂) (hlt_q : q₁ < q₂)
    (heq : u₁ * p₁ * p₂ = u₂ * q₁ * q₂) :
    u₁ = u₂ ∧ p₁ = q₁ ∧ p₂ = q₂ := by
  have hp₂_dvd : p₂ ∣ u₂ * q₁ * q₂ := by rw [← heq]; exact dvd_mul_left p₂ _
  have hp₂_or : p₂ = q₁ ∨ p₂ = q₂ := by
    rcases hp₂.dvd_mul.mp hp₂_dvd with h1 | h2
    · rcases hp₂.dvd_mul.mp h1 with hu | hq
      · have := hu₂ p₂ hp₂ hu; omega
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp₂ hq₁).mp hq)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp₂ hq₂).mp h2)
  have hq₂_dvd : q₂ ∣ u₁ * p₁ * p₂ := by rw [heq]; exact dvd_mul_left q₂ _
  have hq₂_or : q₂ = p₁ ∨ q₂ = p₂ := by
    rcases hq₂.dvd_mul.mp hq₂_dvd with h1 | h2
    · rcases hq₂.dvd_mul.mp h1 with hu | hp
      · have := hu₁ q₂ hq₂ hu; omega
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq₂ hp₁).mp hp)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq₂ hp₂).mp h2)
  have hp₂_eq : p₂ = q₂ := by omega
  subst hp₂_eq
  have heq1 : u₁ * p₁ = u₂ * q₁ := Nat.eq_of_mul_eq_mul_right hp₂.pos heq
  have hp₁_dvd : p₁ ∣ u₂ * q₁ := by rw [← heq1]; exact dvd_mul_left p₁ _
  have hp₁_eq : p₁ = q₁ := by
    rcases hp₁.dvd_mul.mp hp₁_dvd with hu | hq
    · have := hu₂ p₁ hp₁ hu; omega
    · exact (Nat.prime_dvd_prime_iff_eq hp₁ hq₁).mp hq
  subst hp₁_eq
  have hu_eq : u₁ = u₂ := Nat.eq_of_mul_eq_mul_right hp₁.pos heq1
  exact ⟨hu_eq, rfl, rfl⟩

/-- Strict ordering `p₁ < p₂` whenever `microShell p₁ < microShell p₂`. -/
private lemma lt_of_microShell_lt {p₁ p₂ : ℕ} (hlt : microShell p₁ < microShell p₂) : p₁ < p₂ := by
  by_contra hge; push Not at hge
  have := microShell_mono hge; omega

/-- Pair a single `(s, k₁)` cell of `Zmax`-smooth integers `A : Fin m → ℕ` with pairs
`(p₁, p₂) ∈ microPrimes k₁ × microPrimes k₂` via `diagPair` and `complete_bipartite_simple_flow`. -/
lemma pair_cell_three {n Zmax s k₁ k₂ m : ℕ} (hn : 1 ≤ n)
    (hk_lt : k₁ < k₂) (hsum : s + k₁ + k₂ = T0 n)
    (hq₁ : 0 < (microPrimes k₁).card) (hq₂ : 0 < (microPrimes k₂).card)
    (hZ₁ : ∀ p ∈ microPrimes k₁, Zmax < p) (hZ₂ : ∀ p ∈ microPrimes k₂, Zmax < p)
    (A : Fin m → ℕ)
    (hA_gt1 : ∀ i, 1 < A i)
    (hA_smooth : ∀ i, ∀ r, r.Prime → r ∣ A i → r ≤ Zmax)
    (hA_shell : ∀ i, microShell (A i) = s)
    (hflow : m ≤ (microPrimes k₁).card * (microPrimes k₂).card ∨
      ∀ u, fiberCard A u * (m / ((microPrimes k₁).card * (microPrimes k₂).card) + 2) ≤ m) :
    ∃ T : Finset ℕ,
      T ⊆ Finset.Ioc n (2 * n) ∧
      T.card = m ∧
      (∀ b ∈ T, ∃ u p₁ p₂,
        (∃ j : Fin m, A j = u) ∧
        1 < u ∧ (∀ r, r.Prime → r ∣ u → r ≤ Zmax) ∧ microShell u = s ∧
        p₁ ∈ microPrimes k₁ ∧ p₂ ∈ microPrimes k₂ ∧ b = u * p₁ * p₂) ∧
      (∀ p, p.Prime → p ≤ Zmax →
        (∏ b ∈ T, b).factorization p = (∏ i, A i).factorization p) ∧
      (∀ p ∈ microPrimes k₁,
        (∏ b ∈ T, b).factorization p ≤
          m / (microPrimes k₁).card + m / (microPrimes k₂).card + 1) ∧
      (∀ p ∈ microPrimes k₂,
        (∏ b ∈ T, b).factorization p ≤ m / (microPrimes k₂).card + 1) ∧
      (∀ p, p.Prime → Zmax < p → p ∉ microPrimes k₁ → p ∉ microPrimes k₂ →
        (∏ b ∈ T, b).factorization p = 0) := by
  classical
  set q₁ := (microPrimes k₁).card
  set q₂ := (microPrimes k₂).card
  set P₁ := (microPrimes k₁).orderEmbOfFin rfl
  set P₂ := (microPrimes k₂).orderEmbOfFin rfl
  set B : Fin m → Fin q₁ × Fin q₂ := fun j => diagPair q₁ q₂ j.val hq₁ hq₂
  have hσ_ex : ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (A i, B (σ i))) := by
    rcases hflow with hle | hmult
    · refine ⟨Equiv.refl _, fun i₁ i₂ heq => ?_⟩
      have hB : B i₁ = B i₂ := congr_arg Prod.snd heq
      apply Fin.ext
      exact diagPair_inj_of_lt hq₁ hq₂ (lt_of_lt_of_le i₁.isLt hle) (lt_of_lt_of_le i₂.isLt hle) hB
    · refine Erdos390Stage5.complete_bipartite_simple_flow A B fun u ab => ?_
      have hB_le : (Finset.univ.filter fun j : Fin m => B j = ab).card ≤ m / (q₁ * q₂) + 1 :=
        diagPair_fiber_pair_le hq₁ hq₂ ab
      have hA_eq : (Finset.univ.filter fun i : Fin m => A i = u).card = fiberCard A u := rfl
      rw [hA_eq]
      exact (Nat.mul_le_mul_left _ (by omega :
        (Finset.univ.filter fun j : Fin m => B j = ab).card + 1 ≤ m / (q₁ * q₂) + 2)).trans
        (hmult u)
  obtain ⟨σ, hσ_inj⟩ := hσ_ex
  let f : Fin m → ℕ := fun i => A i * P₁ (B (σ i)).1 * P₂ (B (σ i)).2
  have hP₁_mem : ∀ a : Fin q₁, P₁ a ∈ microPrimes k₁ := fun a =>
    Finset.orderEmbOfFin_mem (microPrimes k₁) rfl a
  have hP₂_mem : ∀ b : Fin q₂, P₂ b ∈ microPrimes k₂ := fun b =>
    Finset.orderEmbOfFin_mem (microPrimes k₂) rfl b
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have hp₁ := (mem_microPrimes_iff.mp (hP₁_mem (B (σ i₁)).1))
    have hp₂ := (mem_microPrimes_iff.mp (hP₂_mem (B (σ i₁)).2))
    have hq₁' := (mem_microPrimes_iff.mp (hP₁_mem (B (σ i₂)).1))
    have hq₂' := (mem_microPrimes_iff.mp (hP₂_mem (B (σ i₂)).2))
    have hlt₁ : P₁ (B (σ i₁)).1 < P₂ (B (σ i₁)).2 :=
      lt_of_microShell_lt (by rw [hp₁.2, hp₂.2]; exact hk_lt)
    have hlt₂ : P₁ (B (σ i₂)).1 < P₂ (B (σ i₂)).2 :=
      lt_of_microShell_lt (by rw [hq₁'.2, hq₂'.2]; exact hk_lt)
    obtain ⟨hA_eq, hP₁_eq, hP₂_eq⟩ := eq_of_mul_prime_prime_eq
      (hA_smooth i₁) (hA_smooth i₂) hp₁.1 hp₂.1 hq₁'.1 hq₂'.1
      (hZ₁ _ (hP₁_mem _)) (hZ₂ _ (hP₂_mem _)) (hZ₁ _ (hP₁_mem _)) (hZ₂ _ (hP₂_mem _))
      hlt₁ hlt₂ heq
    have h1 : (B (σ i₁)).1 = (B (σ i₂)).1 := P₁.injective hP₁_eq
    have h2 : (B (σ i₁)).2 = (B (σ i₂)).2 := P₂.injective hP₂_eq
    exact hσ_inj (Prod.ext hA_eq (Prod.ext h1 h2))
  let T : Finset ℕ := Finset.univ.image f
  have hT_prod : ∏ b ∈ T, b =
      (∏ i : Fin m, A i) * (∏ j : Fin m, P₁ (B j).1) * (∏ j : Fin m, P₂ (B j).2) := by
    rw [Finset.prod_image (fun i₁ _ i₂ _ h => hf_inj h)]
    simp only [f, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp σ (fun j => P₁ (B j).1), Equiv.prod_comp σ (fun j => P₂ (B j).2)]
  have hA_ne : (∏ i : Fin m, A i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro i _; have := hA_gt1 i; omega
  have hP₁_ne : (∏ j : Fin m, P₁ (B j).1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j _; exact (mem_microPrimes_iff.mp (hP₁_mem _)).1.ne_zero
  have hP₂_ne : (∏ j : Fin m, P₂ (B j).2) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j _; exact (mem_microPrimes_iff.mp (hP₂_mem _)).1.ne_zero
  have hfac_split : ∀ p : ℕ, (∏ b ∈ T, b).factorization p =
      (∏ i : Fin m, A i).factorization p +
      (∏ j : Fin m, P₁ (B j).1).factorization p +
      (∏ j : Fin m, P₂ (B j).2).factorization p := by
    intro p
    rw [hT_prod, Nat.factorization_mul (mul_ne_zero hA_ne hP₁_ne) hP₂_ne, Finsupp.add_apply,
      Nat.factorization_mul hA_ne hP₁_ne, Finsupp.add_apply]
  have hfac_P₁ : ∀ p : ℕ, p.Prime →
      (∏ j : Fin m, P₁ (B j).1).factorization p =
        (Finset.univ.filter fun j : Fin m => P₁ (B j).1 = p).card := by
    intro p hp
    rw [Nat.factorization_prod_apply (fun j _ => (mem_microPrimes_iff.mp (hP₁_mem _)).1.ne_zero),
      Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hPj := (mem_microPrimes_iff.mp (hP₁_mem (B j).1)).1
    rw [hPj.factorization, Finsupp.single_apply]
  have hfac_P₂ : ∀ p : ℕ, p.Prime →
      (∏ j : Fin m, P₂ (B j).2).factorization p =
        (Finset.univ.filter fun j : Fin m => P₂ (B j).2 = p).card := by
    intro p hp
    rw [Nat.factorization_prod_apply (fun j _ => (mem_microPrimes_iff.mp (hP₂_mem _)).1.ne_zero),
      Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hPj := (mem_microPrimes_iff.mp (hP₂_mem (B j).2)).1
    rw [hPj.factorization, Finsupp.single_apply]
  have hfac_A_gt : ∀ p : ℕ, p.Prime → Zmax < p → (∏ i : Fin m, A i).factorization p = 0 := by
    intro p hp hgt
    rw [Nat.factorization_prod_apply (fun i _ => by have := hA_gt1 i; omega)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Nat.factorization_eq_zero_of_not_dvd]
    intro hdvd; have := hA_smooth i p hp hdvd; omega
  have hdisj_k : Disjoint (microPrimes k₁) (microPrimes k₂) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hm1 := (mem_microPrimes_iff.mp h1).2
    have hm2 := (mem_microPrimes_iff.mp h2).2
    omega
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
    have hp₁ := mem_microPrimes_iff.mp (hP₁_mem (B (σ i)).1)
    have hp₂ := mem_microPrimes_iff.mp (hP₂_mem (B (σ i)).2)
    exact prod_three_mem_Ioc_of_microShell hn (by have := hA_gt1 i; omega)
      hp₁.1.one_lt.le hp₂.1.one_lt.le (by rw [hA_shell i, hp₁.2, hp₂.2]; exact hsum)
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
    exact ⟨A i, P₁ (B (σ i)).1, P₂ (B (σ i)).2, ⟨i, rfl⟩, hA_gt1 i, hA_smooth i, hA_shell i,
      hP₁_mem _, hP₂_mem _, rfl⟩
  · intro p hp hle
    rw [hfac_split p, hfac_P₁ p hp, hfac_P₂ p hp]
    have h1 : (Finset.univ.filter fun j : Fin m => P₁ (B j).1 = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _ heq
      have := hZ₁ p (heq ▸ hP₁_mem (B j).1); omega
    have h2 : (Finset.univ.filter fun j : Fin m => P₂ (B j).2 = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _ heq
      have := hZ₂ p (heq ▸ hP₂_mem (B j).2); omega
    rw [h1, h2]; simp
  · intro p hp
    have hp_pr := (mem_microPrimes_iff.mp hp).1
    have hp_not2 : p ∉ microPrimes k₂ := Finset.disjoint_left.mp hdisj_k hp
    rw [hfac_split p, hfac_A_gt p hp_pr (hZ₁ p hp), hfac_P₁ p hp_pr, hfac_P₂ p hp_pr]
    have h2 : (Finset.univ.filter fun j : Fin m => P₂ (B j).2 = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _ heq; exact hp_not2 (heq ▸ hP₂_mem _)
    rw [h2, Finset.card_empty, zero_add, add_zero]
    have hex : ∃ a : Fin q₁, P₁ a = p := by
      have hrange : Set.range P₁ = (microPrimes k₁ : Set ℕ) :=
        Finset.range_orderEmbOfFin (microPrimes k₁) rfl
      have hmem : p ∈ Set.range P₁ := by rw [hrange]; exact hp
      exact hmem
    rcases hex with ⟨a, rfl⟩
    have hfilt : (Finset.univ.filter fun j : Fin m => P₁ (B j).1 = P₁ a) =
        (Finset.univ.filter fun j : Fin m => (B j).1 = a) := by
      ext j; simp [P₁.injective.eq_iff]
    rw [hfilt]
    exact diagPair_fiber_fst_le hq₁ hq₂ a
  · intro p hp
    have hp_pr := (mem_microPrimes_iff.mp hp).1
    have hp_not1 : p ∉ microPrimes k₁ := Finset.disjoint_right.mp hdisj_k hp
    rw [hfac_split p, hfac_A_gt p hp_pr (hZ₂ p hp), hfac_P₁ p hp_pr, hfac_P₂ p hp_pr]
    have h1 : (Finset.univ.filter fun j : Fin m => P₁ (B j).1 = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _ heq; exact hp_not1 (heq ▸ hP₁_mem _)
    rw [h1, Finset.card_empty, zero_add, zero_add]
    have hex : ∃ b : Fin q₂, P₂ b = p := by
      have hrange : Set.range P₂ = (microPrimes k₂ : Set ℕ) :=
        Finset.range_orderEmbOfFin (microPrimes k₂) rfl
      have hmem : p ∈ Set.range P₂ := by rw [hrange]; exact hp
      exact hmem
    rcases hex with ⟨b, rfl⟩
    have hfilt : (Finset.univ.filter fun j : Fin m => P₂ (B j).2 = P₂ b) =
        (Finset.univ.filter fun j : Fin m => (B j).2 = b) := by
      ext j; simp [P₂.injective.eq_iff]
    rw [hfilt]
    exact diagPair_fiber_snd_le hq₁ hq₂ b
  · intro p hp hgt hnot1 hnot2
    rw [hfac_split p, hfac_A_gt p hp hgt, hfac_P₁ p hp, hfac_P₂ p hp]
    have h1 : (Finset.univ.filter fun j : Fin m => P₁ (B j).1 = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _ heq; exact hnot1 (heq ▸ hP₁_mem _)
    have h2 : (Finset.univ.filter fun j : Fin m => P₂ (B j).2 = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _ heq; exact hnot2 (heq ▸ hP₂_mem _)
    rw [h1, h2]; simp

/-- Build a disjoint pool of pure 2-prime products `p₁ * p₂ ∈ Ioc n (2n)` across shells
`k ∈ K_pairs` (paired with `T0 n - k`) using `diagPair`. -/
lemma build_T_pairs_pool {n Zmax : ℕ} (hn : 1 ≤ n)
    (K_pairs : Finset ℕ)
    (hK_lt : ∀ k ∈ K_pairs, 2 * k < T0 n)
    (hK_q₁ : ∀ k ∈ K_pairs, 0 < (microPrimes k).card)
    (hK_q₂ : ∀ k ∈ K_pairs, 0 < (microPrimes (T0 n - k)).card)
    (hZ₁ : ∀ k ∈ K_pairs, ∀ p ∈ microPrimes k, Zmax < p)
    (hZ₂ : ∀ k ∈ K_pairs, ∀ p ∈ microPrimes (T0 n - k), Zmax < p)
    (R : ℕ → ℕ)
    (hR_lt : ∀ k ∈ K_pairs, R k ≤ (microPrimes k).card * (microPrimes (T0 n - k)).card) :
    ∃ Pool : Finset ℕ,
      Pool ⊆ Finset.Ioc n (2 * n) ∧
      Pool.card = ∑ k ∈ K_pairs, R k ∧
      (∀ b ∈ Pool, ∀ r, r.Prime → r ∣ b → Zmax < r) ∧
      (∀ k ∈ K_pairs, ∀ p ∈ microPrimes k,
        (∏ b ∈ Pool, b).factorization p ≤
          R k / (microPrimes k).card + R k / (microPrimes (T0 n - k)).card + 1) ∧
      (∀ k ∈ K_pairs, ∀ p ∈ microPrimes (T0 n - k),
        (∏ b ∈ Pool, b).factorization p ≤ R k / (microPrimes (T0 n - k)).card + 1) ∧
      (∀ p, p.Prime →
        (∀ k ∈ K_pairs, p ∉ microPrimes k ∧ p ∉ microPrimes (T0 n - k)) →
        (∏ b ∈ Pool, b).factorization p = 0) := by
  classical
  let cell : ℕ → Finset ℕ := fun k =>
    if hk : k ∈ K_pairs then
      let q₁ := (microPrimes k).card
      let q₂ := (microPrimes (T0 n - k)).card
      let P₁ := (microPrimes k).orderEmbOfFin rfl
      let P₂ := (microPrimes (T0 n - k)).orderEmbOfFin rfl
      (Finset.univ : Finset (Fin (R k))).image fun j =>
        let ab := diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)
        P₁ ab.1 * P₂ ab.2
    else ∅
  have hcell_spec : ∀ k (hk : k ∈ K_pairs),
      cell k ⊆ Finset.Ioc n (2 * n) ∧
      (cell k).card = R k ∧
      (∀ b ∈ cell k, ∃ p₁ ∈ microPrimes k, ∃ p₂ ∈ microPrimes (T0 n - k), b = p₁ * p₂) ∧
      (∀ p ∈ microPrimes k,
        (∏ b ∈ cell k, b).factorization p ≤
          R k / (microPrimes k).card + R k / (microPrimes (T0 n - k)).card + 1) ∧
      (∀ p ∈ microPrimes (T0 n - k),
        (∏ b ∈ cell k, b).factorization p ≤ R k / (microPrimes (T0 n - k)).card + 1) ∧
      (∀ p, p.Prime → p ∉ microPrimes k → p ∉ microPrimes (T0 n - k) →
        (∏ b ∈ cell k, b).factorization p = 0) := by
    intro k hk
    set q₁ := (microPrimes k).card
    set q₂ := (microPrimes (T0 n - k)).card
    set P₁ := (microPrimes k).orderEmbOfFin rfl
    set P₂ := (microPrimes (T0 n - k)).orderEmbOfFin rfl
    have hk_lt : k < T0 n - k := by have := hK_lt k hk; omega
    have hP₁_mem : ∀ a : Fin q₁, P₁ a ∈ microPrimes k := fun a =>
      Finset.orderEmbOfFin_mem (microPrimes k) rfl a
    have hP₂_mem : ∀ b : Fin q₂, P₂ b ∈ microPrimes (T0 n - k) := fun b =>
      Finset.orderEmbOfFin_mem (microPrimes (T0 n - k)) rfl b
    let g : Fin (R k) → ℕ := fun j =>
      let ab := diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)
      P₁ ab.1 * P₂ ab.2
    have hcell_eq : cell k = Finset.univ.image g := by simp [cell, hk, g, q₁, q₂, P₁, P₂]
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ heq
      have hp₁ := mem_microPrimes_iff.mp (hP₁_mem (diagPair q₁ q₂ j₁.val (hK_q₁ k hk) (hK_q₂ k hk)).1)
      have hp₂ := mem_microPrimes_iff.mp (hP₂_mem (diagPair q₁ q₂ j₁.val (hK_q₁ k hk) (hK_q₂ k hk)).2)
      have hq₁' := mem_microPrimes_iff.mp (hP₁_mem (diagPair q₁ q₂ j₂.val (hK_q₁ k hk) (hK_q₂ k hk)).1)
      have hq₂' := mem_microPrimes_iff.mp (hP₂_mem (diagPair q₁ q₂ j₂.val (hK_q₁ k hk) (hK_q₂ k hk)).2)
      have hlt₁ : P₁ (diagPair q₁ q₂ j₁.val (hK_q₁ k hk) (hK_q₂ k hk)).1 <
          P₂ (diagPair q₁ q₂ j₁.val (hK_q₁ k hk) (hK_q₂ k hk)).2 :=
        lt_of_microShell_lt (by rw [hp₁.2, hp₂.2]; exact hk_lt)
      have hlt₂ : P₁ (diagPair q₁ q₂ j₂.val (hK_q₁ k hk) (hK_q₂ k hk)).1 <
          P₂ (diagPair q₁ q₂ j₂.val (hK_q₁ k hk) (hK_q₂ k hk)).2 :=
        lt_of_microShell_lt (by rw [hq₁'.2, hq₂'.2]; exact hk_lt)
      have hmul_eq : 1 * P₁ (diagPair q₁ q₂ j₁.val (hK_q₁ k hk) (hK_q₂ k hk)).1 *
          P₂ (diagPair q₁ q₂ j₁.val (hK_q₁ k hk) (hK_q₂ k hk)).2 =
          1 * P₁ (diagPair q₁ q₂ j₂.val (hK_q₁ k hk) (hK_q₂ k hk)).1 *
          P₂ (diagPair q₁ q₂ j₂.val (hK_q₁ k hk) (hK_q₂ k hk)).2 := by
        simpa [g] using heq
      obtain ⟨_, h1, h2⟩ := eq_of_mul_prime_prime_eq (Zmax := 0)
        (fun r hr hd => by have := hr.one_lt; have := Nat.le_of_dvd (by decide) hd; omega)
        (fun r hr hd => by have := hr.one_lt; have := Nat.le_of_dvd (by decide) hd; omega)
        hp₁.1 hp₂.1 hq₁'.1 hq₂'.1 hp₁.1.pos hp₂.1.pos hq₁'.1.pos hq₂'.1.pos hlt₁ hlt₂ hmul_eq
      apply Fin.ext
      exact diagPair_inj_of_lt (hK_q₁ k hk) (hK_q₂ k hk)
        (lt_of_lt_of_le j₁.isLt (hR_lt k hk)) (lt_of_lt_of_le j₂.isLt (hR_lt k hk))
        (Prod.ext (P₁.injective h1) (P₂.injective h2))
    rw [hcell_eq]
    have hprod_eq : ∏ b ∈ Finset.univ.image g, b =
        (∏ j : Fin (R k), P₁ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).1) *
        (∏ j : Fin (R k), P₂ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).2) := by
      rw [Finset.prod_image (fun j₁ _ j₂ _ h => hg_inj h)]
      simp only [g, Finset.prod_mul_distrib]
    have hP₁_ne : (∏ j : Fin (R k), P₁ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).1) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro j _; exact (mem_microPrimes_iff.mp (hP₁_mem _)).1.ne_zero
    have hP₂_ne : (∏ j : Fin (R k), P₂ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro j _; exact (mem_microPrimes_iff.mp (hP₂_mem _)).1.ne_zero
    have hfac1 : ∀ p, p.Prime →
        (∏ j : Fin (R k), P₁ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).1).factorization p =
          (Finset.univ.filter fun j : Fin (R k) =>
            P₁ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).1 = p).card := by
      intro p _
      rw [Nat.factorization_prod_apply (fun j _ => (mem_microPrimes_iff.mp (hP₁_mem _)).1.ne_zero),
        Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(mem_microPrimes_iff.mp (hP₁_mem _)).1.factorization, Finsupp.single_apply]
    have hfac2 : ∀ p, p.Prime →
        (∏ j : Fin (R k), P₂ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).2).factorization p =
          (Finset.univ.filter fun j : Fin (R k) =>
            P₂ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).2 = p).card := by
      intro p _
      rw [Nat.factorization_prod_apply (fun j _ => (mem_microPrimes_iff.mp (hP₂_mem _)).1.ne_zero),
        Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(mem_microPrimes_iff.mp (hP₂_mem _)).1.factorization, Finsupp.single_apply]
    have hdisj : Disjoint (microPrimes k) (microPrimes (T0 n - k)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (mem_microPrimes_iff.mp h1).2; have := (mem_microPrimes_iff.mp h2).2; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      have hp₁ := mem_microPrimes_iff.mp
        (hP₁_mem (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).1)
      have hp₂ := mem_microPrimes_iff.mp
        (hP₂_mem (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).2)
      exact prod_two_mem_Ioc_of_microShell hn hp₁.1.one_lt.le hp₂.1.one_lt.le
        (by rw [hp₁.2, hp₂.2]; have := hK_lt k hk; omega)
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      exact ⟨_, hP₁_mem _, _, hP₂_mem _, rfl⟩
    · intro p hp
      have hp_pr := (mem_microPrimes_iff.mp hp).1
      rw [hprod_eq, Nat.factorization_mul hP₁_ne hP₂_ne, Finsupp.add_apply, hfac1 p hp_pr,
        hfac2 p hp_pr]
      have h2 : (Finset.univ.filter fun j : Fin (R k) =>
          P₂ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).2 = p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _ heq
        exact (Finset.disjoint_left.mp hdisj hp) (heq ▸ hP₂_mem _)
      rw [h2, Finset.card_empty, add_zero]
      have hex : ∃ a : Fin q₁, P₁ a = p := by
        have hr : Set.range P₁ = (microPrimes k : Set ℕ) := Finset.range_orderEmbOfFin _ rfl
        have hmem : p ∈ Set.range P₁ := by rw [hr]; exact hp
        exact hmem
      rcases hex with ⟨a, rfl⟩
      have hfilt : (Finset.univ.filter fun j : Fin (R k) =>
          P₁ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).1 = P₁ a) =
          (Finset.univ.filter fun j : Fin (R k) =>
            (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).1 = a) := by
        ext j; simp [P₁.injective.eq_iff]
      rw [hfilt]
      exact diagPair_fiber_fst_le (hK_q₁ k hk) (hK_q₂ k hk) a
    · intro p hp
      have hp_pr := (mem_microPrimes_iff.mp hp).1
      rw [hprod_eq, Nat.factorization_mul hP₁_ne hP₂_ne, Finsupp.add_apply, hfac1 p hp_pr,
        hfac2 p hp_pr]
      have h1 : (Finset.univ.filter fun j : Fin (R k) =>
          P₁ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).1 = p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _ heq
        exact (Finset.disjoint_right.mp hdisj hp) (heq ▸ hP₁_mem _)
      rw [h1, Finset.card_empty, zero_add]
      have hex : ∃ b : Fin q₂, P₂ b = p := by
        have hr : Set.range P₂ = (microPrimes (T0 n - k) : Set ℕ) :=
          Finset.range_orderEmbOfFin _ rfl
        have hmem : p ∈ Set.range P₂ := by rw [hr]; exact hp
        exact hmem
      rcases hex with ⟨b, rfl⟩
      have hfilt : (Finset.univ.filter fun j : Fin (R k) =>
          P₂ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).2 = P₂ b) =
          (Finset.univ.filter fun j : Fin (R k) =>
            (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).2 = b) := by
        ext j; simp [P₂.injective.eq_iff]
      rw [hfilt]
      exact diagPair_fiber_snd_le (hK_q₁ k hk) (hK_q₂ k hk) b
    · intro p hp h1 h2
      rw [hprod_eq, Nat.factorization_mul hP₁_ne hP₂_ne, Finsupp.add_apply, hfac1 p hp, hfac2 p hp]
      have he1 : (Finset.univ.filter fun j : Fin (R k) =>
          P₁ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).1 = p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _ heq; exact h1 (heq ▸ hP₁_mem _)
      have he2 : (Finset.univ.filter fun j : Fin (R k) =>
          P₂ (diagPair q₁ q₂ j.val (hK_q₁ k hk) (hK_q₂ k hk)).2 = p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _ heq; exact h2 (heq ▸ hP₂_mem _)
      rw [he1, he2]; simp
  have hdisj_cells : (K_pairs : Set ℕ).PairwiseDisjoint cell := by
    intro k₁ hk₁ k₂ hk₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := (hcell_spec k₁ hk₁).2.2.1 b hb₁
    obtain ⟨q₁, hq₁, q₂, hq₂, heq⟩ := (hcell_spec k₂ hk₂).2.2.1 _ hb₂
    have hp₁' := mem_microPrimes_iff.mp hp₁
    have hp₂' := mem_microPrimes_iff.mp hp₂
    have hq₁' := mem_microPrimes_iff.mp hq₁
    have hq₂' := mem_microPrimes_iff.mp hq₂
    have hlt₁ : p₁ < p₂ :=
      lt_of_microShell_lt (by rw [hp₁'.2, hp₂'.2]; have := hK_lt k₁ hk₁; omega)
    have hlt₂ : q₁ < q₂ :=
      lt_of_microShell_lt (by rw [hq₁'.2, hq₂'.2]; have := hK_lt k₂ hk₂; omega)
    have hmul : 1 * p₁ * p₂ = 1 * q₁ * q₂ := by simpa using heq
    obtain ⟨_, h1, _⟩ := eq_of_mul_prime_prime_eq (Zmax := 0)
      (fun r hr hd => by have := hr.one_lt; have := Nat.le_of_dvd (by decide) hd; omega)
      (fun r hr hd => by have := hr.one_lt; have := Nat.le_of_dvd (by decide) hd; omega)
      hp₁'.1 hp₂'.1 hq₁'.1 hq₂'.1 hp₁'.1.pos hp₂'.1.pos hq₁'.1.pos hq₂'.1.pos hlt₁ hlt₂ hmul
    exact hne (by rw [← hp₁'.2, h1, hq₁'.2])
  let Pool : Finset ℕ := K_pairs.biUnion cell
  have hPool_prod : ∏ b ∈ Pool, b = ∏ k ∈ K_pairs, ∏ b ∈ cell k, b :=
    Finset.prod_biUnion hdisj_cells
  have hcell_ne : ∀ k ∈ K_pairs, (∏ b ∈ cell k, b) ≠ 0 := by
    intro k hk
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    have := (Finset.mem_Ioc.mp ((hcell_spec k hk).1 hb)).1
    omega
  refine ⟨Pool, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨k, hk, hbk⟩
    exact (hcell_spec k hk).1 hbk
  · rw [Finset.card_biUnion hdisj_cells]
    exact Finset.sum_congr rfl fun k hk => (hcell_spec k hk).2.1
  · intro b hb r hr hrd
    rcases Finset.mem_biUnion.mp hb with ⟨k, hk, hbk⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := (hcell_spec k hk).2.2.1 b hbk
    rcases hr.dvd_mul.mp hrd with h1 | h2
    · have heq := (Nat.prime_dvd_prime_iff_eq hr (mem_microPrimes_iff.mp hp₁).1).mp h1
      subst heq; exact hZ₁ k hk r hp₁
    · have heq := (Nat.prime_dvd_prime_iff_eq hr (mem_microPrimes_iff.mp hp₂).1).mp h2
      subst heq; exact hZ₂ k hk r hp₂
  · intro k hk p hp
    have hp_pr := (mem_microPrimes_iff.mp hp).1
    have hp_ms := (mem_microPrimes_iff.mp hp).2
    rw [hPool_prod, Nat.factorization_prod_apply hcell_ne, Finset.sum_eq_single k]
    · exact (hcell_spec k hk).2.2.2.1 p hp
    · intro k' hk' hne
      refine (hcell_spec k' hk').2.2.2.2.2 p hp_pr ?_ ?_
      · intro h; exact hne (by rw [← hp_ms, (mem_microPrimes_iff.mp h).2])
      · intro h
        have h1 := hK_lt k hk
        have h2 := hK_lt k' hk'
        have hms := (mem_microPrimes_iff.mp h).2
        omega
    · intro h; exact absurd hk h
  · intro k hk p hp
    have hp_pr := (mem_microPrimes_iff.mp hp).1
    have hp_ms := (mem_microPrimes_iff.mp hp).2
    rw [hPool_prod, Nat.factorization_prod_apply hcell_ne, Finset.sum_eq_single k]
    · exact (hcell_spec k hk).2.2.2.2.1 p hp
    · intro k' hk' hne
      refine (hcell_spec k' hk').2.2.2.2.2 p hp_pr ?_ ?_
      · intro h
        have h1 := hK_lt k hk
        have h2 := hK_lt k' hk'
        have hms := (mem_microPrimes_iff.mp h).2
        omega
      · intro h
        have h1 := hK_lt k hk
        have h2 := hK_lt k' hk'
        have hms := (mem_microPrimes_iff.mp h).2
        exact hne (by omega)
    · intro h; exact absurd hk h
  · intro p hp hnot
    rw [hPool_prod, Nat.factorization_prod_apply hcell_ne]
    refine Finset.sum_eq_zero fun k hk => ?_
    exact (hcell_spec k hk).2.2.2.2.2 p hp (hnot k hk).1 (hnot k hk).2

/-- Helper: count of indices in `[L, R)` congruent to `r` mod `W` is at most `(R - L) / W + 1`. -/
private lemma card_Ico_mod_eq_le {L R W r : ℕ} (hW : 0 < W) :
    ((Finset.Ico L R).filter fun x => x % W = r).card ≤ (R - L) / W + 1 := by
  by_cases hLR : R ≤ L
  · have hemp : Finset.Ico L R = ∅ := Finset.Ico_eq_empty_of_le hLR
    simp [hemp]
  · have hinj : ((Finset.Ico L R).filter fun x => x % W = r).card ≤
        ((Finset.univ : Finset (Fin (R - L))).filter fun j => (j.val + L) % W = r).card := by
      refine Finset.card_le_card_of_injOn (fun x => if h : x - L < R - L then ⟨x - L, h⟩
          else ⟨0, by omega⟩) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx
        have hlt : x - L < R - L := by omega
        simp only [hlt, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hadd : x - L + L = x := by omega
        rw [hadd]
        exact hx.2
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
        have h1 : x₁ - L < R - L := by omega
        have h2 : x₂ - L < R - L := by omega
        simp only [h1, h2, ↓reduceDIte] at heq
        have hv : x₁ - L = x₂ - L := congr_arg Fin.val heq
        omega
    exact hinj.trans (card_filter_add_mod_eq_le hW)

/-- Helper: integer division is superadditive over finite sums. -/
private lemma sum_div_le_div_sum {α : Type*} (S : Finset α) (f : α → ℕ) (d : ℕ) :
    ∑ x ∈ S, f x / d ≤ (∑ x ∈ S, f x) / d := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd), Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm]; exact Nat.mul_div_le (f x) d

/-- Build `T_round2 ⊆ Ioc n (2n)` packing every non-unit bin of `bins₂ : Fin M₂ → ℕ` into
distinct 3-factor products `u * p₁ * p₂` across `k₁ ∈ Icc K_lo (K_lo + W - 1)` and
`k₂ = T0 n - microShell u - k₁`. -/
lemma build_T_round2 {n Zmax Smax K_lo W M₂ : ℕ} (hn : 1 ≤ n) (hW : 0 < W)
    (bins₂ : Fin M₂ → ℕ)
    (hpos : ∀ i, 0 < bins₂ i)
    (hsmooth : ∀ i, ∀ r, r.Prime → r ∣ bins₂ i → r ≤ Zmax)
    (hshell_le : ∀ i, microShell (bins₂ i) ≤ Smax)
    (hK_sep : 2 * (K_lo + W - 1) + Smax < T0 n)
    (hq₁ : ∀ r < W, 0 < (microPrimes (K_lo + r)).card)
    (hq₂ : ∀ s ≤ Smax, ∀ r < W, 0 < (microPrimes (T0 n - s - (K_lo + r))).card)
    (hZ₁ : ∀ r < W, ∀ p ∈ microPrimes (K_lo + r), Zmax < p)
    (hZ₂ : ∀ s ≤ Smax, ∀ r < W, ∀ p ∈ microPrimes (T0 n - s - (K_lo + r)), Zmax < p)
    (hflow_cond : ∀ s ≤ Smax, ∀ r < W, ∀ (m : ℕ),
      m ≤ (Finset.univ.filter fun i : Fin M₂ => 1 < bins₂ i ∧ microShell (bins₂ i) = s).card / W + 1 →
      m ≤ (microPrimes (K_lo + r)).card * (microPrimes (T0 n - s - (K_lo + r))).card ∨
      ∀ u, 1 < u → microShell u = s →
        (fiberCard bins₂ u / W + 1) *
          (m / ((microPrimes (K_lo + r)).card * (microPrimes (T0 n - s - (K_lo + r))).card) + 2) ≤ m) :
    ∃ (T : Finset ℕ) (U₁ U₂ : ℕ → ℕ),
      T ⊆ Finset.Ioc n (2 * n) ∧
      T.card = (Finset.univ.filter fun i : Fin M₂ => 1 < bins₂ i).card ∧
      (∀ b ∈ T, ∃ i : Fin M₂, bins₂ i ∣ b) ∧
      (∀ p, p.Prime → p ≤ Zmax →
        (∏ b ∈ T, b).factorization p = (∏ i : Fin M₂, bins₂ i).factorization p) ∧
      (∀ r < W, U₁ (K_lo + r) ≤ (Finset.univ.filter fun i : Fin M₂ => 1 < bins₂ i).card / W + 1) ∧
      (∀ r < W, ∀ p ∈ microPrimes (K_lo + r),
        (∏ b ∈ T, b).factorization p ≤
          U₁ (K_lo + r) / (microPrimes (K_lo + r)).card +
          (∑ s ∈ Finset.Icc 0 Smax,
            ((Finset.univ.filter fun i : Fin M₂ => 1 < bins₂ i ∧ microShell (bins₂ i) = s).card / W + 1) /
              (microPrimes (T0 n - s - (K_lo + r))).card) + (Smax + 1)) ∧
      (∑ k₂ ∈ Finset.Icc (T0 n - Smax - (K_lo + W - 1)) (T0 n - K_lo), U₂ k₂ =
        (Finset.univ.filter fun i : Fin M₂ => 1 < bins₂ i).card) ∧
      (∀ k₂ ∈ Finset.Icc (T0 n - Smax - (K_lo + W - 1)) (T0 n - K_lo),
        U₂ k₂ ≤ (Finset.univ.filter fun i : Fin M₂ => 1 < bins₂ i).card / W + (Smax + 1)) ∧
      (∀ k₂ ∈ Finset.Icc (T0 n - Smax - (K_lo + W - 1)) (T0 n - K_lo),
        ∀ p ∈ microPrimes k₂,
          (∏ b ∈ T, b).factorization p ≤ U₂ k₂ / (microPrimes k₂).card + (Smax + 1)) ∧
      (∀ p, p.Prime → Zmax < p →
        (∀ r < W, p ∉ microPrimes (K_lo + r)) →
        (∀ k₂ ∈ Finset.Icc (T0 n - Smax - (K_lo + W - 1)) (T0 n - K_lo), p ∉ microPrimes k₂) →
        (∏ b ∈ T, b).factorization p = 0) := by
  classical
  set I₂ : Finset (Fin M₂) := Finset.univ.filter fun i : Fin M₂ => 1 < bins₂ i
  set N₂ := I₂.card
  let e_I₂ := I₂.orderEmbOfFin rfl
  let val_raw : Fin N₂ → ℕ := fun idx => bins₂ (e_I₂ idx)
  let σ_ord : Equiv.Perm (Fin N₂) := Tuple.sort val_raw
  let val : Fin N₂ → ℕ := fun idx => val_raw (σ_ord idx)
  have hval_mono : Monotone val := Tuple.monotone_sort val_raw
  have hval_gt1 : ∀ idx : Fin N₂, 1 < val idx := fun idx =>
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I₂ rfl (σ_ord idx))).2
  have hval_smooth : ∀ idx : Fin N₂, ∀ r, r.Prime → r ∣ val idx → r ≤ Zmax :=
    fun idx => hsmooth (e_I₂ (σ_ord idx))
  have hval_shell_le : ∀ idx : Fin N₂, microShell (val idx) ≤ Smax :=
    fun idx => hshell_le (e_I₂ (σ_ord idx))
  have hval_prod : ∏ idx : Fin N₂, val idx = ∏ i : Fin M₂, bins₂ i := by
    have hcomp : ∏ idx : Fin N₂, val idx = ∏ idx : Fin N₂, val_raw idx :=
      Equiv.prod_comp σ_ord val_raw
    rw [hcomp]
    have himg : Finset.univ.image e_I₂ = I₂ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hr : Set.range e_I₂ = (I₂ : Set (Fin M₂)) := Finset.range_orderEmbOfFin I₂ rfl
      exact Set.ext_iff.mp hr i
    have hprod_I₂ : ∏ idx : Fin N₂, val_raw idx = ∏ i ∈ I₂, bins₂ i := by
      rw [← himg, Finset.prod_image (fun a _ b _ h => e_I₂.injective h)]
    rw [hprod_I₂]
    refine Finset.prod_subset (Finset.subset_univ I₂) fun i _ hi => ?_
    simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have := hpos i; omega
  have hval_fib : ∀ u : ℕ, 1 < u →
      (Finset.univ.filter fun idx : Fin N₂ => val idx = u).card = fiberCard bins₂ u := by
    intro u hu
    have h1 : (Finset.univ.filter fun idx : Fin N₂ => val idx = u).card =
        (Finset.univ.filter fun idx : Fin N₂ => val_raw idx = u).card := by
      refine Finset.card_bij (fun idx _ => σ_ord idx) ?_ ?_ ?_
      · intro idx hidx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢; exact hidx
      · intro a _ b _ h; exact σ_ord.injective h
      · intro j hj; refine ⟨σ_ord.symm j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa [val] using hj
    rw [h1]
    refine Finset.card_bij (fun idx _ => e_I₂ idx) ?_ ?_ ?_
    · intro idx hidx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢; exact hidx
    · intro a _ b _ h; exact e_I₂.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi_mem : i ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ hu⟩
      have hr : Set.range e_I₂ = (I₂ : Set (Fin M₂)) := Finset.range_orderEmbOfFin I₂ rfl
      rcases Set.ext_iff.mp hr i |>.mpr hi_mem with ⟨idx, rfl⟩
      exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hval_shell_card : ∀ s : ℕ,
      (Finset.univ.filter fun idx : Fin N₂ => microShell (val idx) = s).card =
        (Finset.univ.filter fun i : Fin M₂ => 1 < bins₂ i ∧ microShell (bins₂ i) = s).card := by
    intro s
    have h1 : (Finset.univ.filter fun idx : Fin N₂ => microShell (val idx) = s).card =
        (Finset.univ.filter fun idx : Fin N₂ => microShell (val_raw idx) = s).card := by
      refine Finset.card_bij (fun idx _ => σ_ord idx) ?_ ?_ ?_
      · intro idx hidx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢; exact hidx
      · intro a _ b _ h; exact σ_ord.injective h
      · intro j hj; refine ⟨σ_ord.symm j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa [val] using hj
    rw [h1]
    refine Finset.card_bij (fun idx _ => e_I₂ idx) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact ⟨(Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I₂ rfl idx)).2, hidx⟩
    · intro a _ b _ h; exact e_I₂.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi_mem : i ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.1⟩
      have hr : Set.range e_I₂ = (I₂ : Set (Fin M₂)) := Finset.range_orderEmbOfFin I₂ rfl
      rcases Set.ext_iff.mp hr i |>.mpr hi_mem with ⟨idx, rfl⟩
      exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
  -- Contiguous-interval mod bound for any monotone predicate `P` on `Fin N₂`
  have hcontig_mod : ∀ (f : Fin N₂ → ℕ), Monotone f → ∀ (v r : ℕ),
      (Finset.univ.filter fun idx : Fin N₂ => f idx = v ∧ idx.val % W = r).card ≤
        (Finset.univ.filter fun idx : Fin N₂ => f idx = v).card / W + 1 := by
    intro f hf v r
    set F := Finset.univ.filter fun idx : Fin N₂ => f idx = v
    by_cases hF : F.Nonempty
    · set L := (F.min' hF).val
      set R := (F.max' hF).val + 1
      have hF_card : R - L = F.card := by
        have heq : F.image Fin.val = Finset.Ico L R := by
          ext x
          simp only [Finset.mem_image, Finset.mem_Ico]
          constructor
          · rintro ⟨idx, hidx, rfl⟩
            exact ⟨Finset.min'_le F idx hidx, Nat.lt_succ_of_le (Finset.le_max' F idx hidx)⟩
          · rintro ⟨hxL, hxR⟩
            have hxmax : x < N₂ := lt_of_le_of_lt (by omega : x ≤ (F.max' hF).val) (F.max' hF).isLt
            refine ⟨⟨x, hxmax⟩, ?_, rfl⟩
            have hmin_eq : f (F.min' hF) = v := (Finset.mem_filter.mp (F.min'_mem hF)).2
            have hmax_eq : f (F.max' hF) = v := (Finset.mem_filter.mp (F.max'_mem hF)).2
            have hlo : v ≤ f ⟨x, hxmax⟩ := hmin_eq ▸ hf hxL
            have hx_le_max : x ≤ (F.max' hF).val := by dsimp only [R] at hxR; omega
            have hhi : f ⟨x, hxmax⟩ ≤ v :=
              hmax_eq ▸ hf (show (⟨x, hxmax⟩ : Fin N₂) ≤ F.max' hF from Fin.le_iff_val_le_val.mpr hx_le_max)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hhi hlo⟩
        have hc := congr_arg Finset.card heq
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc
        omega
      have hinj : (Finset.univ.filter fun idx : Fin N₂ => f idx = v ∧ idx.val % W = r).card ≤
          ((Finset.Ico L R).filter fun x => x % W = r).card := by
        refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h => Fin.ext h)
        intro idx hidx
        rw [Finset.mem_coe, Finset.mem_filter] at hidx ⊢
        have hmemF : idx ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx.2.1⟩
        exact ⟨Finset.mem_Ico.mpr ⟨Finset.min'_le F idx hmemF,
          Nat.lt_succ_of_le (Finset.le_max' F idx hmemF)⟩, hidx.2.2⟩
      exact hinj.trans (by rw [← hF_card]; exact card_Ico_mod_eq_le hW)
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      have hemp : (Finset.univ.filter fun idx : Fin N₂ => f idx = v ∧ idx.val % W = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro idx _ h
        have : idx ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩
        rw [hF] at this; exact Finset.notMem_empty _ this
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  let cellIdx : ℕ × ℕ → Finset (Fin N₂) := fun sr =>
    Finset.univ.filter fun idx : Fin N₂ => microShell (val idx) = sr.1 ∧ idx.val % W = sr.2
  set Cells : Finset (ℕ × ℕ) := Finset.Icc 0 Smax ×ˢ Finset.range W
  have hcell_exists : ∀ sr : ℕ × ℕ, sr ∈ Cells →
      ∃ T : Finset ℕ,
        T ⊆ Finset.Ioc n (2 * n) ∧
        T.card = (cellIdx sr).card ∧
        (∀ b ∈ T, ∃ u p₁ p₂,
          (∃ idx ∈ cellIdx sr, val idx = u) ∧
          1 < u ∧ (∀ q, q.Prime → q ∣ u → q ≤ Zmax) ∧ microShell u = sr.1 ∧
          p₁ ∈ microPrimes (K_lo + sr.2) ∧
          p₂ ∈ microPrimes (T0 n - sr.1 - (K_lo + sr.2)) ∧ b = u * p₁ * p₂) ∧
        (∀ p, p.Prime → p ≤ Zmax →
          (∏ b ∈ T, b).factorization p = (∏ idx ∈ cellIdx sr, val idx).factorization p) ∧
        (∀ p ∈ microPrimes (K_lo + sr.2),
          (∏ b ∈ T, b).factorization p ≤
            (cellIdx sr).card / (microPrimes (K_lo + sr.2)).card +
            (cellIdx sr).card / (microPrimes (T0 n - sr.1 - (K_lo + sr.2))).card + 1) ∧
        (∀ p ∈ microPrimes (T0 n - sr.1 - (K_lo + sr.2)),
          (∏ b ∈ T, b).factorization p ≤
            (cellIdx sr).card / (microPrimes (T0 n - sr.1 - (K_lo + sr.2))).card + 1) ∧
        (∀ p, p.Prime → Zmax < p →
          p ∉ microPrimes (K_lo + sr.2) → p ∉ microPrimes (T0 n - sr.1 - (K_lo + sr.2)) →
          (∏ b ∈ T, b).factorization p = 0) := by
    intro ⟨s, r⟩ hsr
    simp only [Cells, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hsr
    rcases hsr with ⟨⟨_, hs⟩, hr⟩
    set C := cellIdx (s, r)
    let eC := C.orderEmbOfFin rfl
    let A : Fin C.card → ℕ := fun j => val (eC j)
    have hA_prod : ∏ j : Fin C.card, A j = ∏ idx ∈ C, val idx := by
      refine Finset.prod_bij (fun j _ => eC j) (fun j _ => Finset.orderEmbOfFin_mem C rfl j)
        (fun a _ b _ h => eC.injective h) ?_ (fun _ _ => rfl)
      intro idx hidx
      have hr : Set.range eC = (C : Set (Fin N₂)) := Finset.range_orderEmbOfFin C rfl
      have hmem : idx ∈ Set.range eC := by rw [hr]; exact hidx
      rcases hmem with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_univ _, rfl⟩
    have hC_card_le : C.card ≤
        (Finset.univ.filter fun i : Fin M₂ => 1 < bins₂ i ∧ microShell (bins₂ i) = s).card / W + 1 := by
      rw [← hval_shell_card s]
      exact hcontig_mod (fun idx => microShell (val idx))
        (fun a b hab => microShell_mono (hval_mono hab)) s r
    have hA_fib : ∀ u, fiberCard A u ≤ fiberCard bins₂ u / W + 1 := by
      intro u
      by_cases hu : 1 < u
      · rw [← hval_fib u hu]
        have hle : fiberCard A u ≤
            (Finset.univ.filter fun idx : Fin N₂ => val idx = u ∧ idx.val % W = r).card := by
          unfold fiberCard
          refine Finset.card_le_card_of_injOn eC ?_ (fun a _ b _ h => eC.injective h)
          intro j hj
          rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
          have hmemC := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem C rfl j)
          exact ⟨Finset.mem_univ _, hj.2, hmemC.2.2⟩
        exact hle.trans (hcontig_mod val hval_mono u r)
      · have hemp : (Finset.univ.filter fun j : Fin C.card => A j = u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro j _ h
          have hgt := hval_gt1 (eC j)
          change val (eC j) = u at h
          omega
        unfold fiberCard; rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    have hsep_lt : K_lo + r < T0 n - s - (K_lo + r) := by omega
    have hflow_C : C.card ≤
          (microPrimes (K_lo + r)).card * (microPrimes (T0 n - s - (K_lo + r))).card ∨
        ∀ u, fiberCard A u *
          (C.card / ((microPrimes (K_lo + r)).card * (microPrimes (T0 n - s - (K_lo + r))).card) + 2) ≤
          C.card := by
      rcases hflow_cond s hs r hr C.card hC_card_le with h1 | h2
      · exact Or.inl h1
      · refine Or.inr fun u => ?_
        by_cases hu : 1 < u ∧ microShell u = s
        · exact (Nat.mul_le_mul_right _ (hA_fib u)).trans (h2 u hu.1 hu.2)
        · have hemp : (Finset.univ.filter fun j : Fin C.card => A j = u) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro j _ h
            have h1 := hval_gt1 (eC j)
            have h2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem C rfl j)).2.1
            exact hu ⟨h ▸ h1, h ▸ h2⟩
          unfold fiberCard; rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
    have hsum_sr : s + (K_lo + r) + (T0 n - s - (K_lo + r)) = T0 n := by omega
    obtain ⟨T, hT1, hT2, hT3, hT4, hT5, hT6, hT7⟩ := pair_cell_three hn hsep_lt hsum_sr
      (hq₁ r hr) (hq₂ s hs r hr) (hZ₁ r hr) (hZ₂ s hs r hr) A
      (fun j => hval_gt1 (eC j))
      (fun j => hval_smooth (eC j))
      (fun j => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem C rfl j)).2.1)
      hflow_C
    rw [hA_prod] at hT4
    have hT3' : ∀ b ∈ T, ∃ u p₁ p₂,
        (∃ idx ∈ C, val idx = u) ∧
        1 < u ∧ (∀ q, q.Prime → q ∣ u → q ≤ Zmax) ∧ microShell u = s ∧
        p₁ ∈ microPrimes (K_lo + r) ∧ p₂ ∈ microPrimes (T0 n - s - (K_lo + r)) ∧
        b = u * p₁ * p₂ := by
      intro b hb
      obtain ⟨u, p₁, p₂, ⟨j, hj⟩, hu1, hus, hms, hp₁, hp₂, rfl⟩ := hT3 b hb
      exact ⟨u, p₁, p₂, ⟨eC j, Finset.orderEmbOfFin_mem C rfl j, hj⟩, hu1, hus, hms, hp₁, hp₂, rfl⟩
    exact ⟨T, hT1, hT2, hT3', hT4, hT5, hT6, hT7⟩
  choose cellT hcellT using hcell_exists
  let Tcell : ℕ × ℕ → Finset ℕ := fun sr => if h : sr ∈ Cells then cellT sr h else ∅
  have hdisj : (Cells : Set (ℕ × ℕ)).PairwiseDisjoint Tcell := by
    intro sr₁ hsr₁ sr₂ hsr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [Tcell, Finset.mem_coe.mp hsr₁, Finset.mem_coe.mp hsr₂, ↓reduceDIte] at hb₁ hb₂
    obtain ⟨u₁, p₁, p₂, _, _, hu₁, hs₁, hp₁, hp₂, rfl⟩ := (hcellT sr₁ hsr₁).2.2.1 b hb₁
    obtain ⟨u₂, q₁, q₂, _, _, hu₂, hs₂, hq₁', hq₂', heq⟩ := (hcellT sr₂ hsr₂).2.2.1 _ hb₂
    have hsr₁' := Finset.mem_product.mp hsr₁
    have hsr₂' := Finset.mem_product.mp hsr₂
    have hp₁' := mem_microPrimes_iff.mp hp₁
    have hp₂' := mem_microPrimes_iff.mp hp₂
    have hq₁'' := mem_microPrimes_iff.mp hq₁'
    have hq₂'' := mem_microPrimes_iff.mp hq₂'
    have hlt₁ : p₁ < p₂ := lt_of_microShell_lt (by
      rw [hp₁'.2, hp₂'.2]
      have := (Finset.mem_Icc.mp hsr₁'.1).2; have := Finset.mem_range.mp hsr₁'.2; omega)
    have hlt₂ : q₁ < q₂ := lt_of_microShell_lt (by
      rw [hq₁''.2, hq₂''.2]
      have := (Finset.mem_Icc.mp hsr₂'.1).2; have := Finset.mem_range.mp hsr₂'.2; omega)
    obtain ⟨hu_eq, hp₁_eq, _⟩ := eq_of_mul_prime_prime_eq hu₁ hu₂ hp₁'.1 hp₂'.1 hq₁''.1 hq₂''.1
      (hZ₁ sr₁.2 (Finset.mem_range.mp hsr₁'.2) p₁ hp₁)
      (hZ₂ sr₁.1 (Finset.mem_Icc.mp hsr₁'.1).2 sr₁.2 (Finset.mem_range.mp hsr₁'.2) p₂ hp₂)
      (hZ₁ sr₂.2 (Finset.mem_range.mp hsr₂'.2) q₁ hq₁')
      (hZ₂ sr₂.1 (Finset.mem_Icc.mp hsr₂'.1).2 sr₂.2 (Finset.mem_range.mp hsr₂'.2) q₂ hq₂')
      hlt₁ hlt₂ heq
    have hs_eq : sr₁.1 = sr₂.1 := by rw [← hs₁, hu_eq, hs₂]
    have hr_eq : sr₁.2 = sr₂.2 := by
      have : K_lo + sr₁.2 = K_lo + sr₂.2 := by rw [← hp₁'.2, hp₁_eq, hq₁''.2]
      omega
    exact hne (Prod.ext hs_eq hr_eq)
  let T : Finset ℕ := Cells.biUnion Tcell
  let U₁ : ℕ → ℕ := fun k₁ => ∑ s ∈ Finset.Icc 0 Smax, (cellIdx (s, k₁ - K_lo)).card
  let U₂ : ℕ → ℕ := fun k₂ =>
    ∑ sr ∈ Cells.filter (fun sr => T0 n - sr.1 - (K_lo + sr.2) = k₂), (cellIdx sr).card
  have hpart_N₂ : ∀ idx : Fin N₂, (microShell (val idx), idx.val % W) ∈ Cells := fun idx =>
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hval_shell_le idx⟩,
      Finset.mem_range.mpr (Nat.mod_lt _ hW)⟩
  have hdisj_idx : (Cells : Set (ℕ × ℕ)).PairwiseDisjoint cellIdx := by
    intro sr₁ _ sr₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro idx h1 h2
    simp only [cellIdx, Finset.mem_filter] at h1 h2
    exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
  have hunion_idx : Cells.biUnion cellIdx = Finset.univ := by
    ext idx; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨(microShell (val idx), idx.val % W), hpart_N₂ idx,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  have hTcell_ne : ∀ sr ∈ Cells, (∏ b ∈ Tcell sr, b) ≠ 0 := by
    intro sr hsr
    simp only [Tcell, hsr, ↓reduceDIte]
    rw [Finset.prod_ne_zero_iff]; intro b hb
    have := (Finset.mem_Ioc.mp ((hcellT sr hsr).1 hb)).1; omega
  have hT_prod : ∏ b ∈ T, b = ∏ sr ∈ Cells, ∏ b ∈ Tcell sr, b := Finset.prod_biUnion hdisj
  have hT_card_eq : T.card = N₂ := by
    rw [Finset.card_biUnion hdisj]
    have h1 : ∑ sr ∈ Cells, (Tcell sr).card = ∑ sr ∈ Cells, (cellIdx sr).card := by
      refine Finset.sum_congr rfl fun sr hsr => ?_
      simp only [Tcell, hsr, ↓reduceDIte]; exact (hcellT sr hsr).2.1
    rw [h1, ← Finset.card_biUnion hdisj_idx, hunion_idx, Finset.card_fin]
  refine ⟨T, U₁, U₂, ?_, hT_card_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨sr, hsr, hbt⟩
    simp only [Tcell, hsr, ↓reduceDIte] at hbt
    exact (hcellT sr hsr).1 hbt
  · intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨sr, hsr, hbt⟩
    simp only [Tcell, hsr, ↓reduceDIte] at hbt
    obtain ⟨u, p₁, p₂, ⟨idx, _, hval_u⟩, _, _, _, _, _, rfl⟩ := (hcellT sr hsr).2.2.1 b hbt
    exact ⟨e_I₂ (σ_ord idx), hval_u.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right u p₁) p₂⟩
  · intro p hp hle
    rw [hT_prod, Nat.factorization_prod_apply hTcell_ne]
    have h1 : ∑ sr ∈ Cells, (∏ b ∈ Tcell sr, b).factorization p =
        ∑ sr ∈ Cells, (∏ idx ∈ cellIdx sr, val idx).factorization p := by
      refine Finset.sum_congr rfl fun sr hsr => ?_
      simp only [Tcell, hsr, ↓reduceDIte]
      exact (hcellT sr hsr).2.2.2.1 p hp hle
    rw [h1, ← Nat.factorization_prod_apply (fun sr _ => by
      rw [Finset.prod_ne_zero_iff]; intro idx _; have := hval_gt1 idx; omega),
      ← Finset.prod_biUnion hdisj_idx, hunion_idx, hval_prod]
  · intro r hr
    have hU₁_eq : U₁ (K_lo + r) = (Finset.univ.filter fun idx : Fin N₂ => idx.val % W = r).card := by
      dsimp only [U₁]
      rw [Nat.add_sub_cancel_left]
      rw [← Finset.card_biUnion (fun s₁ _ s₂ _ hne => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro idx h1 h2
        simp only [cellIdx, Finset.mem_filter] at h1 h2
        exact hne (h1.2.1.symm.trans h2.2.1))]
      congr 1; ext idx
      simp only [Finset.mem_biUnion, Finset.mem_Icc, cellIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨microShell (val idx), ⟨Nat.zero_le _, hval_shell_le idx⟩, rfl, h⟩⟩
    rw [hU₁_eq]
    exact card_filter_mod_eq_le hW
  · intro r hr p hp
    have hp_pr := (mem_microPrimes_iff.mp hp).1
    have hp_ms := (mem_microPrimes_iff.mp hp).2
    rw [hT_prod, Nat.factorization_prod_apply hTcell_ne]
    have hzero : ∀ sr ∈ Cells, sr.2 ≠ r → (∏ b ∈ Tcell sr, b).factorization p = 0 := by
      intro sr hsr hne
      simp only [Tcell, hsr, ↓reduceDIte]
      have hsr' := Finset.mem_product.mp hsr
      have hs_le := (Finset.mem_Icc.mp hsr'.1).2
      have hr'_lt := Finset.mem_range.mp hsr'.2
      refine (hcellT sr hsr).2.2.2.2.2.2 p hp_pr (hZ₁ r hr p hp) ?_ ?_
      · intro h; have := (mem_microPrimes_iff.mp h).2; omega
      · intro h; have := (mem_microPrimes_iff.mp h).2; omega
    have hsum_eq : ∑ sr ∈ Cells, (∏ b ∈ Tcell sr, b).factorization p =
        ∑ s ∈ Finset.Icc 0 Smax, (∏ b ∈ Tcell (s, r), b).factorization p := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.sum_eq_single r]
      · intro r' hr' hne
        exact hzero (s, r') (Finset.mem_product.mpr ⟨hs, hr'⟩) hne
      · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
    rw [hsum_eq]
    have hstep : ∑ s ∈ Finset.Icc 0 Smax, (∏ b ∈ Tcell (s, r), b).factorization p ≤
        ∑ s ∈ Finset.Icc 0 Smax,
          ((cellIdx (s, r)).card / (microPrimes (K_lo + r)).card +
            ((Finset.univ.filter fun i : Fin M₂ =>
                1 < bins₂ i ∧ microShell (bins₂ i) = s).card / W + 1) /
              (microPrimes (T0 n - s - (K_lo + r))).card + 1) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsr : (s, r) ∈ Cells := Finset.mem_product.mpr ⟨hs, Finset.mem_range.mpr hr⟩
      simp only [Tcell, hsr, ↓reduceDIte]
      have h1 := (hcellT (s, r) hsr).2.2.2.2.1 p hp
      have hcard_le : (cellIdx (s, r)).card ≤
          (Finset.univ.filter fun i : Fin M₂ =>
            1 < bins₂ i ∧ microShell (bins₂ i) = s).card / W + 1 := by
        rw [← hval_shell_card s]
        exact hcontig_mod (fun idx => microShell (val idx))
          (fun a b hab => microShell_mono (hval_mono hab)) s r
      have hdiv_le := Nat.div_le_div_right (c := (microPrimes (T0 n - s - (K_lo + r))).card) hcard_le
      dsimp only at h1
      exact h1.trans (by omega)
    refine hstep.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 := sum_div_le_div_sum (Finset.Icc 0 Smax) (fun s => (cellIdx (s, r)).card)
      (microPrimes (K_lo + r)).card
    have hU1_rw : ∑ s ∈ Finset.Icc 0 Smax, (cellIdx (s, r)).card = U₁ (K_lo + r) := by
      dsimp only [U₁]; rw [Nat.add_sub_cancel_left]
    rw [hU1_rw] at h1
    have hones : ∑ _s ∈ Finset.Icc 0 Smax, 1 = Smax + 1 := by simp
    omega
  · dsimp only [U₂]
    rw [← Finset.sum_biUnion]
    · have hdom : (Finset.Icc (T0 n - Smax - (K_lo + W - 1)) (T0 n - K_lo)).biUnion
          (fun k₂ => Cells.filter fun sr => T0 n - sr.1 - (K_lo + sr.2) = k₂) = Cells := by
        ext sr
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hsr, _⟩; exact hsr
        · intro hsr
          have hsr' := Finset.mem_product.mp hsr
          have hs := (Finset.mem_Icc.mp hsr'.1).2
          have hr := Finset.mem_range.mp hsr'.2
          exact ⟨T0 n - sr.1 - (K_lo + sr.2), ⟨by omega, by omega⟩, hsr, rfl⟩
      rw [hdom, ← Finset.card_biUnion hdisj_idx, hunion_idx, Finset.card_fin]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro sr h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  · intro k₂ hk₂
    dsimp only [U₂]
    have hsub : Cells.filter (fun sr => T0 n - sr.1 - (K_lo + sr.2) = k₂) ⊆
        (Finset.Icc 0 Smax).image (fun s => (s, T0 n - s - k₂ - K_lo)) := by
      intro sr hsr
      rw [Finset.mem_filter] at hsr
      have hsr' := Finset.mem_product.mp hsr.1
      have hs := (Finset.mem_Icc.mp hsr'.1).2
      have hr := Finset.mem_range.mp hsr'.2
      rw [Finset.mem_image]
      refine ⟨sr.1, hsr'.1, Prod.ext rfl ?_⟩
      omega
    have hle1 : ∑ sr ∈ Cells.filter (fun sr => T0 n - sr.1 - (K_lo + sr.2) = k₂),
          (cellIdx sr).card ≤
        ∑ s ∈ Finset.Icc 0 Smax,
          ((Finset.univ.filter fun idx : Fin N₂ => microShell (val idx) = s).card / W + 1) := by
      calc ∑ sr ∈ Cells.filter (fun sr => T0 n - sr.1 - (K_lo + sr.2) = k₂), (cellIdx sr).card
        _ ≤ ∑ sr ∈ (Finset.Icc 0 Smax).image (fun s => (s, T0 n - s - k₂ - K_lo)),
              (cellIdx sr).card := Finset.sum_le_sum_of_subset hsub
        _ = ∑ s ∈ Finset.Icc 0 Smax, (cellIdx (s, T0 n - s - k₂ - K_lo)).card := by
            rw [Finset.sum_image (fun s₁ _ s₂ _ h => congr_arg Prod.fst h)]
        _ ≤ ∑ s ∈ Finset.Icc 0 Smax,
              ((Finset.univ.filter fun idx : Fin N₂ => microShell (val idx) = s).card / W + 1) := by
            refine Finset.sum_le_sum fun s _ => ?_
            exact hcontig_mod (fun idx => microShell (val idx))
              (fun a b hab => microShell_mono (hval_mono hab)) s _
    refine hle1.trans ?_
    rw [Finset.sum_add_distrib]
    have hdiv := sum_div_le_div_sum (Finset.Icc 0 Smax)
      (fun s => (Finset.univ.filter fun idx : Fin N₂ => microShell (val idx) = s).card) W
    have hsum_tot : ∑ s ∈ Finset.Icc 0 Smax,
        (Finset.univ.filter fun idx : Fin N₂ => microShell (val idx) = s).card = N₂ := by
      rw [← Finset.card_biUnion (fun s₁ _ s₂ _ hne => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro idx h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2))]
      have hun : (Finset.Icc 0 Smax).biUnion
          (fun s => Finset.univ.filter fun idx : Fin N₂ => microShell (val idx) = s) =
          Finset.univ := by
        ext idx; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact ⟨microShell (val idx), ⟨Nat.zero_le _, hval_shell_le idx⟩, rfl⟩
      rw [hun, Finset.card_fin]
    rw [hsum_tot] at hdiv
    have hones : ∑ _s ∈ Finset.Icc 0 Smax, 1 = Smax + 1 := by simp
    omega
  · intro k₂ hk₂ p hp
    have hp_pr := (mem_microPrimes_iff.mp hp).1
    have hp_ms := (mem_microPrimes_iff.mp hp).2
    have hk₂' := Finset.mem_Icc.mp hk₂
    rw [hT_prod, Nat.factorization_prod_apply hTcell_ne]
    set Fk₂ := Cells.filter fun sr => T0 n - sr.1 - (K_lo + sr.2) = k₂
    have hsum_filt : ∑ sr ∈ Cells, (∏ b ∈ Tcell sr, b).factorization p =
        ∑ sr ∈ Fk₂, (∏ b ∈ Tcell sr, b).factorization p := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun sr hsr hnot => ?_
      simp only [Fk₂, Finset.mem_filter, hsr, true_and] at hnot
      simp only [Tcell, hsr, ↓reduceDIte]
      have hsr' := Finset.mem_product.mp hsr
      have hs := (Finset.mem_Icc.mp hsr'.1).2
      have hr := Finset.mem_range.mp hsr'.2
      have hZ_p : Zmax < p := by
        have hs0 : ∃ sr₀ ∈ Cells, T0 n - sr₀.1 - (K_lo + sr₀.2) = k₂ := by
          by_cases hhi : k₂ ≤ T0 n - K_lo - Smax
          · refine ⟨(Smax, T0 n - Smax - k₂ - K_lo), ?_, by omega⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩,
              Finset.mem_range.mpr (by omega)⟩
          · refine ⟨(T0 n - K_lo - k₂, 0), ?_, by omega⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
              Finset.mem_range.mpr hW⟩
        obtain ⟨sr₀, hsr₀, heq₀⟩ := hs0
        have hsr₀' := Finset.mem_product.mp hsr₀
        exact hZ₂ sr₀.1 (Finset.mem_Icc.mp hsr₀'.1).2 sr₀.2 (Finset.mem_range.mp hsr₀'.2) p (heq₀ ▸ hp)
      refine (hcellT sr hsr).2.2.2.2.2.2 p hp_pr hZ_p ?_ ?_
      · intro h; have := (mem_microPrimes_iff.mp h).2; omega
      · intro h; have := (mem_microPrimes_iff.mp h).2; omega
    rw [hsum_filt]
    have hstep : ∑ sr ∈ Fk₂, (∏ b ∈ Tcell sr, b).factorization p ≤
        ∑ sr ∈ Fk₂, ((cellIdx sr).card / (microPrimes k₂).card + 1) := by
      refine Finset.sum_le_sum fun sr hsr => ?_
      have hsr_mem := (Finset.mem_filter.mp hsr).1
      have hsr_eq := (Finset.mem_filter.mp hsr).2
      simp only [Tcell, hsr_mem, ↓reduceDIte]
      have h1 := (hcellT sr hsr_mem).2.2.2.2.2.1 p (hsr_eq.symm ▸ hp)
      simpa [hsr_eq] using h1
    refine hstep.trans ?_
    rw [Finset.sum_add_distrib]
    have hdiv := sum_div_le_div_sum Fk₂ (fun sr => (cellIdx sr).card) (microPrimes k₂).card
    have hcard_Fk₂ : Fk₂.card ≤ Smax + 1 := by
      have hinj : Fk₂.card ≤ (Finset.Icc 0 Smax).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro sr hsr
          rw [Finset.mem_coe] at hsr ⊢
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hsr).1).1
        · intro sr₁ hsr₁ sr₂ hsr₂ hfst
          rw [Finset.mem_coe, Finset.mem_filter] at hsr₁ hsr₂
          have h1 := Finset.mem_product.mp hsr₁.1
          have h2 := Finset.mem_product.mp hsr₂.1
          have hs1 := (Finset.mem_Icc.mp h1.1).2
          have hr1 := Finset.mem_range.mp h1.2
          have hs2 := (Finset.mem_Icc.mp h2.1).2
          have hr2 := Finset.mem_range.mp h2.2
          exact Prod.ext hfst (by omega)
      exact hinj.trans (by simp)
    have hones : ∑ _sr ∈ Fk₂, 1 = Fk₂.card := by simp
    dsimp only [U₂]
    change _ ≤ (∑ sr ∈ Fk₂, (cellIdx sr).card) / (microPrimes k₂).card + (Smax + 1)
    omega
  · intro p hp hZ hnot1 hnot2
    rw [hT_prod, Nat.factorization_prod_apply hTcell_ne]
    refine Finset.sum_eq_zero fun sr hsr => ?_
    simp only [Tcell, hsr, ↓reduceDIte]
    have hsr' := Finset.mem_product.mp hsr
    have hs := (Finset.mem_Icc.mp hsr'.1).2
    have hr := Finset.mem_range.mp hsr'.2
    refine (hcellT sr hsr).2.2.2.2.2.2 p hp hZ (hnot1 sr.2 hr) ?_
    exact hnot2 (T0 n - sr.1 - (K_lo + sr.2)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-! ### Section 5: Stage A (`[29, Z0]`), Stage B (`(Z0, Z]`), and Master Theorem -/

/-! #### Section 5a: Real-Stride Partial Packing from Arbitrary Initial Bins (Stage B) -/

private lemma stride_bound_step_real {A C : ℝ} {a q S m : ℕ}
    (hA : 0 ≤ A) (_hC : 1 ≤ C) (ha : 1 ≤ a) (hq : 1 ≤ q) (hS : 1 ≤ S)
    (hqS : (q : ℝ) ≤ C * (S : ℝ)) (hm : (m : ℝ) ≤ A / (a : ℝ) + 2) :
    (((m + S - 1) / S : ℕ) : ℝ) ≤ (C * A) / ((a * q : ℕ) : ℝ) + 2 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdiv : (((m + S - 1) / S : ℕ) : ℝ) ≤ ((m + S - 1 : ℕ) : ℝ) / (S : ℝ) :=
    Nat.cast_div_le
  have hnum : ((m + S - 1 : ℕ) : ℝ) = (m : ℝ) + (S : ℝ) - 1 := by
    have h1 : 1 ≤ m + S := by omega
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hle1 : ((m : ℝ) + (S : ℝ) - 1) / (S : ℝ) ≤ (A / (a : ℝ) + 2 * (S : ℝ)) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hS_pos.le
  have hsplit : (A / (a : ℝ) + 2 * (S : ℝ)) / (S : ℝ) = A / ((a : ℝ) * (S : ℝ)) + 2 := by
    field_simp [ha_pos.ne', hS_pos.ne']
  have hq_step : A / ((a : ℝ) * (S : ℝ)) ≤ (C * A) / ((a * q : ℕ) : ℝ) := by
    rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos ha_pos hS_pos) (mul_pos ha_pos hq_pos)]
    have h1 : A * ((a : ℝ) * (q : ℝ)) ≤ A * ((a : ℝ) * (C * (S : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqS ha_pos.le) hA
    linarith
  rw [hnum] at hdiv
  linarith

/-- Partial-stride packing of primes `qs` into `M` bins starting from arbitrary initial bins
`bins₀`, always placing into the bottom `M'` sorted bins. -/
def partialStridePackFrom {M : ℕ} (M' : ℕ) (qs : List ℕ) (e : ℕ → ℕ) (bins₀ : Fin M → ℕ) :
    Fin M → ℕ :=
  qs.foldl (fun bins q => partialStrideStep M' q (e q) bins) bins₀

/-- Specification of `partialStridePackFrom`: preserves positivity, squarefreeness, exact product,
uniform log bound, and real-stride multiplicity amplification `C^k` where `k` counts prime factors
in `qs`. -/
lemma partialStridePackFrom_spec {M M' Zmax : ℕ} {A₀ B₀ C : ℝ} {qs : List ℕ} {e : ℕ → ℕ}
    {bins₀ : Fin M → ℕ}
    (hM' : M' < M) (_hZmax : 1 ≤ Zmax) (hA₀ : 0 ≤ A₀) (hC : 1 ≤ C)
    (hpos₀ : ∀ i, 0 < bins₀ i)
    (hsqf₀ : ∀ i, Squarefree (bins₀ i))
    (hlog₀ : ∀ i, Real.log (bins₀ i : ℝ) ≤ B₀)
    (hfib₀ : ∀ a, 1 ≤ a → (fiberCard bins₀ a : ℝ) ≤ A₀ / (a : ℝ) + 2)
    (hpw : qs.Pairwise (· < ·))
    (hpr : ∀ q ∈ qs, q.Prime)
    (hleZ : ∀ q ∈ qs, q ≤ Zmax)
    (hlt₀ : ∀ q ∈ qs, ∀ i, ∀ r, r.Prime → r ∣ bins₀ i → r < q)
    (hepos : ∀ q ∈ qs, 0 < e q)
    (heM' : ∀ q ∈ qs, e q ≤ M')
    (hstride : ∀ q ∈ qs, (q : ℝ) ≤ C * ((M' / e q : ℕ) : ℝ)) :
    let bins := partialStridePackFrom M' qs e bins₀
    (∀ i, 0 < bins i) ∧
    (∀ i, Squarefree (bins i)) ∧
    (∀ i, ∀ r, r.Prime → r ∣ bins i → (∃ j, r ∣ bins₀ j) ∨ r ∈ qs) ∧
    (∏ i : Fin M, bins i = (∏ i : Fin M, bins₀ i) * (qs.map fun q => q ^ e q).prod) ∧
    (∀ x, 1 ≤ x →
      (fiberCard bins x : ℝ) ≤
        C ^ ((x.primeFactors.filter (· ∈ qs)).card) * A₀ / (x : ℝ) + 2) ∧
    (∀ i, Real.log (bins i : ℝ) ≤
      max B₀
        (((∑ j : Fin M, Real.log (bins₀ j : ℝ)) +
            (qs.map fun q => (e q : ℝ) * Real.log (q : ℝ)).sum) / ((M - M' : ℕ) : ℝ) +
          Real.log (Zmax : ℝ))) := by
  have hden_pos : (0 : ℝ) < ((M - M' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - M')
  revert hpw hpr hleZ hlt₀ hepos heM' hstride
  induction qs using List.reverseRecOn with
  | nil =>
    intro _ _ _ _ _ _ _
    refine ⟨hpos₀, hsqf₀, fun i r _ hrd => Or.inl ⟨i, hrd⟩, ?_, ?_, ?_⟩
    · simp [partialStridePackFrom]
    · intro x hx
      simpa [partialStridePackFrom] using hfib₀ x hx
    · intro i
      exact le_trans (hlog₀ i) (le_max_left _ _)
  | append_singleton l q ih =>
    intro hpw hpr hleZ' hlt₀' hepos' heM'' hstride'
    have hpw_l : l.Pairwise (· < ·) := (List.pairwise_append.mp hpw).1
    have hlt_q : ∀ p ∈ l, p < q := fun p hp => (List.pairwise_append.mp hpw).2.2 p hp q (by simp)
    have hq_pr : q.Prime := hpr q (by simp)
    have hq_Z : q ≤ Zmax := hleZ' q (by simp)
    have heq_pos : 0 < e q := hepos' q (by simp)
    have heq_M' : e q ≤ M' := heM'' q (by simp)
    have hq_stride : (q : ℝ) ≤ C * ((M' / e q : ℕ) : ℝ) := hstride' q (by simp)
    have hq_lt₀ : ∀ i, ∀ r, r.Prime → r ∣ bins₀ i → r < q := hlt₀' q (by simp)
    obtain ⟨hpos_l, hsqf_l, hmem_l, hprod_l, hfib_l, hlog_l⟩ :=
      ih hpw_l (fun p hp => hpr p (by simp [hp])) (fun p hp => hleZ' p (by simp [hp]))
        (fun p hp => hlt₀' p (by simp [hp])) (fun p hp => hepos' p (by simp [hp]))
        (fun p hp => heM'' p (by simp [hp])) (fun p hp => hstride' p (by simp [hp]))
    have hbins_eq : partialStridePackFrom M' (l ++ [q]) e bins₀ =
        partialStrideStep M' q (e q) (partialStridePackFrom M' l e bins₀) := by
      simp [partialStridePackFrom]
    rw [hbins_eq]
    have hlt_l : ∀ i, ∀ r, r.Prime → r ∣ partialStridePackFrom M' l e bins₀ i → r < q := by
      intro i r hr hrd
      rcases hmem_l i r hr hrd with ⟨j, hjd⟩ | hrl
      · exact hq_lt₀ j r hr hjd
      · exact hlt_q r hrl
    obtain ⟨hpos', _, hprod', hndvd', hdvd_a', hlog'⟩ :=
      partialStrideStep_spec hM' hq_pr heq_pos heq_M' (partialStridePackFrom M' l e bins₀)
        hpos_l hlt_l
    refine ⟨hpos', ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [partialStrideStep]
      split_ifs
      · refine (Nat.squarefree_mul ?_).mpr ⟨hsqf_l _, hq_pr.squarefree⟩
        exact (hq_pr.coprime_iff_not_dvd.mpr fun hd => lt_irrefl q (hlt_l _ q hq_pr hd)).symm
      · exact hsqf_l _
    · intro i r hr hrd
      dsimp only [partialStrideStep] at hrd
      split_ifs at hrd
      · rcases hr.dvd_mul.mp hrd with h1 | h2
        · rcases hmem_l _ r hr h1 with hex | hrl
          · exact Or.inl hex
          · exact Or.inr (List.mem_append_left _ hrl)
        · have heq := (Nat.prime_dvd_prime_iff_eq hr hq_pr).mp h2
          subst heq; exact Or.inr (by simp)
      · rcases hmem_l _ r hr hrd with hex | hrl
        · exact Or.inl hex
        · exact Or.inr (List.mem_append_left _ hrl)
    · rw [hprod', hprod_l, List.map_append, List.prod_append]
      simp [mul_assoc]
    · intro x hx
      by_cases hqx : q ∣ x
      · rcases hqx with ⟨a, rfl⟩
        have ha_pos : 1 ≤ a := by
          by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; subst h0; simp at hx
        by_cases ha_lt : ∀ r, r.Prime → r ∣ a → r < q
        · have hS_pos : 1 ≤ M' / e q := Nat.div_pos heq_M' heq_pos
          have h1 : (fiberCard (partialStrideStep M' q (e q) (partialStridePackFrom M' l e bins₀))
              (q * a) : ℝ) ≤
              (((fiberCard (partialStridePackFrom M' l e bins₀) a + M' / e q - 1) /
                (M' / e q) : ℕ) : ℝ) := by
            rw [mul_comm q a]
            exact_mod_cast hdvd_a' a ha_lt
          have h2 := hfib_l a ha_pos
          have hA_nn : 0 ≤ C ^ (a.primeFactors.filter (· ∈ l)).card * A₀ :=
            mul_nonneg (pow_nonneg (by linarith) _) hA₀
          have h3 := stride_bound_step_real hA_nn hC ha_pos hq_pr.one_lt.le hS_pos hq_stride h2
          have hcard_eq : ((q * a).primeFactors.filter (· ∈ l ++ [q])).card =
              (a.primeFactors.filter (· ∈ l)).card + 1 := by
            have hset : (q * a).primeFactors.filter (· ∈ l ++ [q]) =
                insert q (a.primeFactors.filter (· ∈ l)) := by
              ext r
              simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert,
                List.mem_append, List.mem_singleton]
              constructor
              · rintro ⟨⟨hr_pr, hr_dvd, _⟩, hrl | rfl⟩
                · right
                  rcases hr_pr.dvd_mul.mp hr_dvd with hrq | hra
                  · have heq := (Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp hrq
                    subst heq; exact absurd (hlt_q r hrl) (lt_irrefl r)
                  · exact ⟨⟨hr_pr, hra, by omega⟩, hrl⟩
                · left; rfl
              · rintro (hrq | ⟨⟨hr_pr, hra, _⟩, hrl⟩)
                · rw [hrq]
                  exact ⟨⟨hq_pr, dvd_mul_right q a, by positivity⟩, Or.inr rfl⟩
                · exact ⟨⟨hr_pr, dvd_mul_of_dvd_right hra q, by positivity⟩, Or.inl hrl⟩
            have hq_not_mem : q ∉ a.primeFactors.filter (· ∈ l) := by
              simp only [Finset.mem_filter, Nat.mem_primeFactors, not_and]
              intro h _; exact lt_irrefl q (ha_lt q h.1 h.2.1)
            rw [hset, Finset.card_insert_of_notMem hq_not_mem]
          rw [hcard_eq, pow_succ', mul_assoc]
          rw [mul_comm a q] at h3
          exact h1.trans h3
        · push Not at ha_lt
          obtain ⟨r, hr_pr, hr_dvd, hr_ge⟩ := ha_lt
          have hemp : (Finset.univ.filter fun i : Fin M =>
              partialStrideStep M' q (e q) (partialStridePackFrom M' l e bins₀) i = q * a) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _ hi
            dsimp only [partialStrideStep] at hi
            split_ifs at hi with hcond
            · have hba : partialStridePackFrom M' l e bins₀
                  (Tuple.sort (partialStridePackFrom M' l e bins₀) i) = a := by
                have hi' : partialStridePackFrom M' l e bins₀
                    (Tuple.sort (partialStridePackFrom M' l e bins₀) i) * q = a * q := by
                  rw [hi, mul_comm]
                exact Nat.eq_of_mul_eq_mul_right hq_pr.pos hi'
              have hr_lt := hlt_l _ r hr_pr (hba.symm ▸ hr_dvd)
              omega
            · exact lt_irrefl q (hlt_l _ q hq_pr (hi ▸ dvd_mul_right q a))
          unfold fiberCard
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          have hnn : 0 ≤ C ^ (((q * a).primeFactors.filter (· ∈ l ++ [q])).card) * A₀ /
              ((q * a : ℕ) : ℝ) :=
            div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hA₀) (Nat.cast_nonneg _)
          linarith
      · have hfilt_eq : x.primeFactors.filter (· ∈ l ++ [q]) = x.primeFactors.filter (· ∈ l) := by
          ext r
          simp only [Finset.mem_filter, Nat.mem_primeFactors, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨hr, hrl | rfl⟩
            · exact ⟨hr, hrl⟩
            · exact absurd hr.2.1 hqx
          · rintro ⟨hr, hrl⟩
            exact ⟨hr, Or.inl hrl⟩
        rw [hfilt_eq]
        exact (Nat.cast_le.mpr (hndvd' x hqx)).trans (hfib_l x hx)
    · intro i
      have hsum_l : ∑ j : Fin M, Real.log (partialStridePackFrom M' l e bins₀ j : ℝ) =
          (∑ j : Fin M, Real.log (bins₀ j : ℝ)) +
            (l.map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum := by
        have hprod_pos : ∀ j ∈ (Finset.univ : Finset (Fin M)),
            (partialStridePackFrom M' l e bins₀ j : ℝ) ≠ 0 :=
          fun j _ => by exact_mod_cast (hpos_l j).ne'
        have hprod₀_pos : ∀ j ∈ (Finset.univ : Finset (Fin M)), (bins₀ j : ℝ) ≠ 0 :=
          fun j _ => by exact_mod_cast (hpos₀ j).ne'
        have hprod₀_ne : ((∏ j : Fin M, bins₀ j : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.prod_pos fun j _ => hpos₀ j).ne'
        have hlist_pos : 0 < (l.map fun r => r ^ e r).prod := by
          refine List.prod_pos fun x hx => ?_
          rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
          exact pow_pos (hpr r (by simp [hr])).pos _
        rw [← Real.log_prod hprod_pos, ← Nat.cast_prod, hprod_l, Nat.cast_mul,
          Real.log_mul hprod₀_ne (by exact_mod_cast hlist_pos.ne'), Nat.cast_prod,
          Real.log_prod hprod₀_pos]
        congr 1
        have hlog_list : ∀ m : List ℕ, (∀ r ∈ m, r.Prime) →
            Real.log (((m.map fun r => r ^ e r).prod : ℕ) : ℝ) =
              (m.map fun r => (e r : ℝ) * Real.log (r : ℝ)).sum := by
          intro m hm
          induction m with
          | nil => simp
          | cons p ps ihp =>
            have hp_pr : p.Prime := hm p (by simp)
            have hps_pr : ∀ r ∈ ps, r.Prime := fun r hr => hm r (by simp [hr])
            have hps_pos : 0 < (ps.map fun r => r ^ e r).prod := by
              refine List.prod_pos fun x hx => ?_
              rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
              exact pow_pos (hps_pr r hr).pos _
            have hpe_ne : ((p : ℝ) ^ e p) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp_pr.ne_zero)
            simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul, Nat.cast_pow]
            rw [Real.log_mul hpe_ne (by exact_mod_cast hps_pos.ne'), Real.log_pow, ihp hps_pr]
        exact hlog_list l (fun r hr => hpr r (by simp [hr]))
      have hlog_step := hlog' i
      have hsum_app : ((l ++ [q]).map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum =
          (l.map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum + (e q : ℝ) * Real.log (q : ℝ) := by
        simp
      have heq_log_nn : 0 ≤ (e q : ℝ) * Real.log (q : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hq_pr.one_lt.le))
      have hlog_q_le : Real.log (q : ℝ) ≤ Real.log (Zmax : ℝ) :=
        Real.log_le_log (by exact_mod_cast hq_pr.pos) (by exact_mod_cast hq_Z)
      have hmono_rhs :
          ((∑ j : Fin M, Real.log (bins₀ j : ℝ)) +
            (l.map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum) / ((M - M' : ℕ) : ℝ) +
            Real.log (Zmax : ℝ) ≤
          ((∑ j : Fin M, Real.log (bins₀ j : ℝ)) +
            ((l ++ [q]).map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum) / ((M - M' : ℕ) : ℝ) +
            Real.log (Zmax : ℝ) := by
        rw [hsum_app, ← add_assoc,
          add_div ((∑ j : Fin M, Real.log (bins₀ j : ℝ)) +
            (l.map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum)]
        have h3 : 0 ≤ (e q : ℝ) * Real.log (q : ℝ) / ((M - M' : ℕ) : ℝ) :=
          div_nonneg heq_log_nn hden_pos.le
        linarith
      have h1 : Real.log (partialStridePackFrom M' l e bins₀
          (Tuple.sort (partialStridePackFrom M' l e bins₀) i) : ℝ) ≤
          max B₀ (((∑ j : Fin M, Real.log (bins₀ j : ℝ)) +
            ((l ++ [q]).map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum) / ((M - M' : ℕ) : ℝ) +
            Real.log (Zmax : ℝ)) :=
        (hlog_l _).trans (max_le_max_left B₀ hmono_rhs)
      have h2 : (∑ j : Fin M, Real.log (partialStridePackFrom M' l e bins₀ j : ℝ)) /
          ((M - M' : ℕ) : ℝ) + Real.log (q : ℝ) ≤
          max B₀ (((∑ j : Fin M, Real.log (bins₀ j : ℝ)) +
            ((l ++ [q]).map fun p => (e p : ℝ) * Real.log (p : ℝ)).sum) / ((M - M' : ℕ) : ℝ) +
            Real.log (Zmax : ℝ)) := by
        rw [hsum_l]
        exact le_trans (by linarith) (le_max_right _ _)
      exact hlog_step.trans (max_le h1 h2)

/-! #### Section 5b: Stage A (`[29, Z0]`) Probabilistic Packing Existence -/

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : 0 ≤ 1 - u) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith

private lemma exp_two_mul_sub_one_le_seven_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (2 * u) - 1 ≤ 7 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by linarith : 0 ≤ 1 - u) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 ≤ 8 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hmul : u * 2 = 2 * u := by ring
  rw [hmul] at hconv
  nlinarith

private lemma exp_sub_one_le_add_two_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ x + 2 * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x * (1 - x) ≤ 1 := by
    calc Real.exp x * (1 - x)
      _ ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by
    have : (1 - x) * (1 + x + 2 * x ^ 2) - 1 = x ^ 2 * (1 - 2 * x) := by ring
    nlinarith [sq_nonneg x]
  have hpos : 0 < 1 - x := by linarith
  nlinarith

private lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : 1 ≤ (1 + 2 * x) * (1 - x) := by
    have : (1 + 2 * x) * (1 - x) - 1 = x * (1 - 2 * x) := by ring
    nlinarith
  have h3 : 1 ≤ Real.exp (2 * x) * (1 - x) :=
    h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(2 * x))).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h4
  exact h4

private lemma mul_log_sub_one_le {x : ℝ} (hx1 : 20 / 100 ≤ x) (hx2 : x ≤ 235 / 100) :
    x * (Real.log x - 1) ≤ -(30 / 100) := by
  have hx_pos : 0 < x := by linarith
  by_cases hhalf : x ≤ 1 / 2
  · have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := exp_sub_one_le_add_two_sq (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
      linarith
    have hx_le_exp : x ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, le_inv_comm₀ hx_pos (Real.exp_pos _)]
      have hinv : (2 : ℝ) ≤ x⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hx_pos]; linarith
      exact hexp_half.trans hinv
    have hlogx : Real.log x ≤ -(1 / 2 : ℝ) := (Real.log_le_iff_le_exp hx_pos).mpr hx_le_exp
    nlinarith
  · push Not at hhalf
    have hexp : (235 / 100 : ℝ) ≤ Real.exp (86 / 100) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 86 / 100) 5
      have hval : (235 / 100 : ℝ) ≤
          ∑ i ∈ Finset.range 5, (86 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
      exact hval.trans hsum
    have hlog235 : Real.log (235 / 100 : ℝ) ≤ 86 / 100 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact hexp
    have hlogx : Real.log x ≤ x / (235 / 100) - 14 / 100 := by
      have hdiv : Real.log x = Real.log (x / (235 / 100)) + Real.log (235 / 100) := by
        rw [Real.log_div hx_pos.ne' (by norm_num)]
        ring
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos (by norm_num : (0 : ℝ) < 235 / 100))
      linarith
    have hquad : (x - 30 / 100) * (235 / 100 - x) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith

private lemma self_le_thirty_mul_exp {x : ℝ} (hx : 30 ≤ x) :
    x ≤ 30 * Real.exp (x - 30) := by
  have h1 := Real.add_one_le_exp (x - 30)
  nlinarith

private lemma exp_neg_twenty_five_point_one_nine_le :
    Real.exp (-(2519 / 100 : ℝ)) ≤ 1 / 10000000000 := by
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he5 : (143 : ℝ) ≤ Real.exp 5 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he1 5
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    linarith [show (143 : ℝ) ≤ (27 / 10 : ℝ) ^ 5 by norm_num]
  have he25 : (10000000000 : ℝ) ≤ Real.exp 25 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 143) he5 5
    rw [← Real.exp_nat_mul] at hpow
    have h5 : (5 : ℕ) * (5 : ℝ) = 25 := by norm_num
    rw [h5] at hpow
    linarith [show (10000000000 : ℝ) ≤ (143 : ℝ) ^ 5 by norm_num]
  have hprod : (10000000000 : ℝ) ≤ Real.exp (2519 / 100) :=
    he25.trans (Real.exp_le_exp.mpr (by norm_num))
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp (2519 / 100) := Real.exp_pos _
  rw [inv_le_iff_one_le_mul₀' hpos]
  linarith

private lemma exists_of_avg_lt_one {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (havg : (∑ a : α, f a) / (Fintype.card α : ℝ) < 1) :
    ∃ a : α, f a < 1 := by
  by_contra hall
  push Not at hall
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hsum : (Fintype.card α : ℝ) ≤ ∑ a : α, f a := by
    calc (Fintype.card α : ℝ) = ∑ _a : α, (1 : ℝ) := by simp
      _ ≤ ∑ a : α, f a := Finset.sum_le_sum fun a _ => hall a
  have h1 : 1 ≤ (∑ a : α, f a) / (Fintype.card α : ℝ) := (le_div_iff₀ hcard).mpr (by linarith)
  linarith

private lemma avg_packSpace_linear_sum {M : ℕ} {qs : Finset ℕ} {e : ℕ → ℕ}
    (hM : 1 ≤ M) (he : ∀ q ∈ qs, e q ≤ M) (a b : ℕ → ℝ) (I : Finset (Fin M)) :
    (∑ ω : PackSpace M qs e, ∑ i ∈ I,
        ∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then a q.1 else b q.1) /
        (Fintype.card (PackSpace M qs e) : ℝ) =
      (I.card : ℝ) * ∏ q ∈ qs, (b q + ((e q : ℝ) / (M : ℝ)) * (a q - b q)) := by
  rw [Finset.sum_comm, Finset.sum_div]
  have hμ : (∏ q : {q // q ∈ qs}, (b q.1 + ((e q.1 : ℝ) / (M : ℝ)) * (a q.1 - b q.1))) =
      ∏ q ∈ qs, (b q + ((e q : ℝ) / (M : ℝ)) * (a q - b q)) :=
    Finset.prod_coe_sort qs (fun q => b q + ((e q : ℝ) / (M : ℝ)) * (a q - b q))
  calc ∑ i ∈ I, (∑ ω : PackSpace M qs e,
          ∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then a q.1 else b q.1) /
          (Fintype.card (PackSpace M qs e) : ℝ)
    _ = ∑ _i ∈ I, ∏ q ∈ qs, (b q + ((e q : ℝ) / (M : ℝ)) * (a q - b q)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [avg_packSpace_prod he (fun q S => if i ∈ S then a q.1 else b q.1), ← hμ]
        exact Finset.prod_congr rfl fun q _ => avg_single_weight_eq hM (he q.1 q.2) i (a q.1) (b q.1)
    _ = (I.card : ℝ) * ∏ q ∈ qs, (b q + ((e q : ℝ) / (M : ℝ)) * (a q - b q)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma prod_one_add_le_exp_sum {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ 1 + f x) :
    ∏ x ∈ S, (1 + f x) ≤ Real.exp (∑ x ∈ S, f x) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ hf fun x _ => by linarith [Real.add_one_le_exp (f x)]


/-- Moment bounds `μ₁ ≤ exp(481/100)` and `μ2₁ ≤ exp 30` for the Stage A size-overflow tilt. -/
private lemma round1_mu1_bounds {n t_n M₁ : ℕ} {e : ℕ → ℕ}
    (hlogZ0 : 1 ≤ Real.log (Z0 n : ℝ)) (hM1_ge2 : 2 ≤ M₁)
    (hM1_lo : (444 / 1000 : ℝ) * (t_n : ℝ) ≤ (M₁ : ℝ))
    (he_hi : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (e q : ℝ) ≤ (104 / 100 : ℝ) * (t_n : ℝ) / (q : ℝ))
    (hsum_log_div : ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) ≤
      (1025 / 1000 : ℝ) * Real.log (Z0 n : ℝ)) :
    let qs := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
    let a₁ : ℕ → ℝ := fun q => Real.exp (Real.log (q : ℝ) / Real.log (Z0 n : ℝ))
    (∏ q ∈ qs, (1 + ((e q : ℝ) / (M₁ : ℝ)) * (a₁ q - 1))) ≤ Real.exp (481 / 100) ∧
    (∏ q ∈ qs, (1 + ((e q : ℝ) / (M₁ : ℝ)) * ((a₁ q) ^ 2 - 1))) ≤ Real.exp 30 := by
  set qs : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
  let a₁ : ℕ → ℝ := fun q => Real.exp (Real.log (q : ℝ) / Real.log (Z0 n : ℝ))
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hqs_leZ0 : ∀ q ∈ qs, q ≤ Z0 n := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have ha₁_ge1 : ∀ q ∈ qs, 1 ≤ a₁ q := fun q hq =>
    Real.one_le_exp (div_nonneg (Real.log_nonneg (by exact_mod_cast (hqs_pr q hq).one_lt.le))
      (by linarith))
  have hqp_tight : ∀ q ∈ qs, (q : ℝ) * p q ≤ 2343 / 1000 := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hqs_pr q hq).pos
    have hq_mul : (q : ℝ) * (e q : ℝ) ≤ (104 / 100 : ℝ) * (t_n : ℝ) := by
      have := mul_le_mul_of_nonneg_left (he_hi q hq) hq_pos.le
      rwa [mul_div_cancel₀ _ hq_pos.ne'] at this
    dsimp only [p]; rw [mul_div_assoc', div_le_iff₀ hM1_pos]; nlinarith
  constructor
  · have hstep : ∀ q ∈ qs, 1 + p q * (a₁ q - 1) ≤
        1 + 2 * (2343 / 1000 : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) / Real.log (Z0 n : ℝ) := by
      intro q hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hqs_pr q hq).pos
      have hu0 : 0 ≤ Real.log (q : ℝ) / Real.log (Z0 n : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (hqs_pr q hq).one_lt.le)) (by linarith)
      have hu1 : Real.log (q : ℝ) / Real.log (Z0 n : ℝ) ≤ 1 :=
        (div_le_one (by linarith)).mpr (Real.log_le_log hq_pos (by exact_mod_cast hqs_leZ0 q hq))
      have hexp := exp_sub_one_le_two_mul hu0 hu1
      have hp_le : p q ≤ (2343 / 1000 : ℝ) / (q : ℝ) :=
        (le_div_iff₀ hq_pos).mpr (by linarith [hqp_tight q hq])
      have hp_nn : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le
      calc 1 + p q * (a₁ q - 1)
        _ ≤ 1 + p q * (2 * (Real.log (q : ℝ) / Real.log (Z0 n : ℝ))) := by gcongr
        _ ≤ 1 + ((2343 / 1000 : ℝ) / (q : ℝ)) * (2 * (Real.log (q : ℝ) / Real.log (Z0 n : ℝ))) := by gcongr
        _ = 1 + 2 * (2343 / 1000 : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) / Real.log (Z0 n : ℝ) := by ring
    have hprod1 := Finset.prod_le_prod₀ (fun q hq => by
      have := ha₁_ge1 q hq; have : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le; nlinarith) hstep
    have hprod2 := prod_one_add_le_exp_sum qs
      (fun q => 2 * (2343 / 1000 : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) / Real.log (Z0 n : ℝ))
      (fun q hq => by
        have h1 : 0 ≤ Real.log (q : ℝ) / (q : ℝ) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (hqs_pr q hq).one_lt.le)) (Nat.cast_nonneg _)
        have h2 : 0 ≤ 2 * (2343 / 1000 : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) / Real.log (Z0 n : ℝ) := by
          positivity
        linarith)
    have hsum_ub : ∑ q ∈ qs,
        2 * (2343 / 1000 : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) / Real.log (Z0 n : ℝ) ≤ 481 / 100 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ (by linarith : 0 < Real.log (Z0 n : ℝ))]
      nlinarith
    exact (hprod1.trans hprod2).trans (Real.exp_le_exp.mpr hsum_ub)
  · have hstep : ∀ q ∈ qs, 1 + p q * ((a₁ q) ^ 2 - 1) ≤
        1 + 7 * (2343 / 1000 : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) / Real.log (Z0 n : ℝ) := by
      intro q hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hqs_pr q hq).pos
      have hu0 : 0 ≤ Real.log (q : ℝ) / Real.log (Z0 n : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (hqs_pr q hq).one_lt.le)) (by linarith)
      have hu1 : Real.log (q : ℝ) / Real.log (Z0 n : ℝ) ≤ 1 :=
        (div_le_one (by linarith)).mpr (Real.log_le_log hq_pos (by exact_mod_cast hqs_leZ0 q hq))
      have ha1sq : (a₁ q) ^ 2 = Real.exp (2 * (Real.log (q : ℝ) / Real.log (Z0 n : ℝ))) := by
        dsimp only [a₁]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hexp : (a₁ q) ^ 2 - 1 ≤ 7 * (Real.log (q : ℝ) / Real.log (Z0 n : ℝ)) := by
        rw [ha1sq]; exact exp_two_mul_sub_one_le_seven_mul hu0 hu1
      have hp_le : p q ≤ (2343 / 1000 : ℝ) / (q : ℝ) :=
        (le_div_iff₀ hq_pos).mpr (by linarith [hqp_tight q hq])
      have hp_nn : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le
      calc 1 + p q * ((a₁ q) ^ 2 - 1)
        _ ≤ 1 + p q * (7 * (Real.log (q : ℝ) / Real.log (Z0 n : ℝ))) := by gcongr
        _ ≤ 1 + ((2343 / 1000 : ℝ) / (q : ℝ)) * (7 * (Real.log (q : ℝ) / Real.log (Z0 n : ℝ))) := by gcongr
        _ = 1 + 7 * (2343 / 1000 : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) / Real.log (Z0 n : ℝ) := by ring
    have hprod1 := Finset.prod_le_prod₀ (fun q hq => by
      have ha := ha₁_ge1 q hq
      have hsq : 1 ≤ (a₁ q) ^ 2 := by nlinarith
      have : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le
      nlinarith) hstep
    have hprod2 := prod_one_add_le_exp_sum qs
      (fun q => 7 * (2343 / 1000 : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) / Real.log (Z0 n : ℝ))
      (fun q hq => by
        have h1 : 0 ≤ Real.log (q : ℝ) / (q : ℝ) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (hqs_pr q hq).one_lt.le)) (Nat.cast_nonneg _)
        have h2 : 0 ≤ 7 * (2343 / 1000 : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) / Real.log (Z0 n : ℝ) := by
          positivity
        linarith)
    have hsum_ub : ∑ q ∈ qs,
        7 * (2343 / 1000 : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) / Real.log (Z0 n : ℝ) ≤ 30 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ (by linarith : 0 < Real.log (Z0 n : ℝ))]
      nlinarith
    exact (hprod1.trans hprod2).trans (Real.exp_le_exp.mpr hsum_ub)

/-- Helper for Term 1 (`|Bad₁|` and `∑_{Bad₁} log`). -/
private lemma round1_T1_bounds {n t_n M₁ : ℕ} {e : ℕ → ℕ}
    (hZ0 : 1000 < Z0 n) (hlogZ0 : 1 ≤ Real.log (Z0 n : ℝ))
    (ht_pos : (1 : ℝ) ≤ (t_n : ℝ)) (hM1_ge2 : 2 ≤ M₁)
    (hM1_lo : (444 / 1000 : ℝ) * (t_n : ℝ) ≤ (M₁ : ℝ))
    (hM1_hi : (M₁ : ℝ) ≤ (905 / 1000 : ℝ) * (t_n : ℝ))
    (he_hi : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (e q : ℝ) ≤ (104 / 100 : ℝ) * (t_n : ℝ) / (q : ℝ))
    (he_le_M1 : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, e q ≤ M₁)
    (hsum_log_div : ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) ≤
      (1025 / 1000 : ℝ) * Real.log (Z0 n : ℝ))
    (hcap_ge : (Z0 n) ^ 30 ≤ ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊)
    (hT1_small : (M₁ : ℝ) / (((1 / 1000000000 : ℝ) * (t_n : ℝ)) ^ 2) < 1 / 5) :
    let qs := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
    ∃ T1 : PackSpace M₁ qs e → ℝ,
      (∀ ω, 0 ≤ T1 ω) ∧
      ((∑ ω, T1 ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) < 1 / 5) ∧
      (∀ ω, T1 ω < 1 → ∀ (S : Finset (Fin M₁)),
        (∀ i ∈ S, ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ < binsOf ω i) →
        (S.card : ℝ) ≤ (2 / 1000000000 : ℝ) * (t_n : ℝ) ∧
        (∑ i ∈ S, Real.log (binsOf ω i : ℝ)) ≤
          (60 / 1000000000 : ℝ) * (t_n : ℝ) * Real.log (Z0 n : ℝ)) := by
  classical
  set qs : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  set cap : ℕ := ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
  let a₁ : ℕ → ℝ := fun q => Real.exp (Real.log (q : ℝ) / Real.log (Z0 n : ℝ))
  let W₁ : PackSpace M₁ qs e → Fin M₁ → ℝ := fun ω i =>
    ∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then a₁ q.1 else 1
  let μ₁ : ℝ := ∏ q ∈ qs, (1 + p q * (a₁ q - 1))
  let μ2₁ : ℝ := ∏ q ∈ qs, (1 + p q * ((a₁ q) ^ 2 - 1))
  have ha₁_ge1 : ∀ q ∈ qs, 1 ≤ a₁ q := fun q hq =>
    Real.one_le_exp (div_nonneg (Real.log_nonneg (by exact_mod_cast (hqs_pr q hq).one_lt.le))
      (by linarith))
  obtain ⟨hμ₁_ub, hμ2₁_ub⟩ := round1_mu1_bounds hlogZ0 hM1_ge2 hM1_lo he_hi hsum_log_div
  let thresh₁ : ℝ := Real.exp 30 * ((1 / 1000000000 : ℝ) * (t_n : ℝ))
  let T1 : PackSpace M₁ qs e → ℝ := fun ω =>
    ((∑ i : Fin M₁, W₁ ω i) - (M₁ : ℝ) * μ₁) ^ 2 / thresh₁ ^ 2
  refine ⟨T1, fun ω => div_nonneg (sq_nonneg _) (sq_nonneg _), ?_, ?_⟩
  · have hvar := avg_prodWeight_variance_le hM1_ge2 he_le_M1 a₁ (fun _ => 1)
      (fun q hq => by linarith [ha₁_ge1 q hq]) (fun _ _ => by norm_num) (Finset.univ : Finset (Fin M₁))
    simp only [Finset.card_univ, Fintype.card_fin, one_pow] at hvar
    have hsum_div : (∑ ω : PackSpace M₁ qs e, T1 ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) =
        ((∑ ω : PackSpace M₁ qs e, ((∑ i : Fin M₁, W₁ ω i) - (M₁ : ℝ) * μ₁) ^ 2) /
          (Fintype.card (PackSpace M₁ qs e) : ℝ)) / thresh₁ ^ 2 := by
      dsimp only [T1]; rw [← Finset.sum_div, div_right_comm]
    rw [hsum_div]
    have hth_sq : thresh₁ ^ 2 = Real.exp 60 * ((1 / 1000000000 : ℝ) * (t_n : ℝ)) ^ 2 := by
      dsimp only [thresh₁]; rw [mul_pow, sq, ← Real.exp_add]; norm_num
    have hμ2₁_60 : μ2₁ ≤ Real.exp 60 := hμ2₁_ub.trans (Real.exp_le_exp.mpr (by norm_num))
    have h1 := div_le_div_of_nonneg_right hvar (sq_nonneg thresh₁)
    have h2 : ((M₁ : ℝ) * μ2₁) / thresh₁ ^ 2 ≤ (M₁ : ℝ) / (((1 / 1000000000 : ℝ) * (t_n : ℝ)) ^ 2) := by
      rw [hth_sq]
      calc ((M₁ : ℝ) * μ2₁) / (Real.exp 60 * ((1 / 1000000000 : ℝ) * (t_n : ℝ)) ^ 2)
        _ ≤ ((M₁ : ℝ) * Real.exp 60) / (Real.exp 60 * ((1 / 1000000000 : ℝ) * (t_n : ℝ)) ^ 2) := by gcongr
        _ = (M₁ : ℝ) / (((1 / 1000000000 : ℝ) * (t_n : ℝ)) ^ 2) := by
            rw [mul_comm (M₁ : ℝ) (Real.exp 60), mul_div_mul_left _ _ (Real.exp_pos 60).ne']
    exact (h1.trans h2).trans_lt hT1_small
  · intro ω hT1 Bad₁ hBad₁
    have hW₁_eq : ∀ i : Fin M₁, W₁ ω i = Real.exp (Real.log (binsOf ω i : ℝ) / Real.log (Z0 n : ℝ)) := by
      intro i
      dsimp only [W₁, a₁]
      have hpt : ∀ q : {q // q ∈ qs},
          (if i ∈ (ω q).1 then Real.exp (Real.log (q.1 : ℝ) / Real.log (Z0 n : ℝ)) else 1) =
          Real.exp (if i ∈ (ω q).1 then Real.log (q.1 : ℝ) / Real.log (Z0 n : ℝ) else 0) :=
        fun q => by split_ifs <;> simp
      simp_rw [hpt, ← Real.exp_sum]
      congr 1
      have hdiv_pt : ∀ q : {q // q ∈ qs},
          (if i ∈ (ω q).1 then Real.log (q.1 : ℝ) / Real.log (Z0 n : ℝ) else 0) =
          (if i ∈ (ω q).1 then Real.log (q.1 : ℝ) else 0) / Real.log (Z0 n : ℝ) :=
        fun q => by split_ifs <;> simp
      simp_rw [hdiv_pt, ← Finset.sum_div]
      congr 1
      dsimp only [binsOf]
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
      · intro q _; split_ifs
        · exact_mod_cast (hqs_pr q.1 q.2).ne_zero
        · norm_num
    have hμ₁_scaled : μ₁ * Real.exp (-30) ≤ 1 / 10000000000 := by
      calc μ₁ * Real.exp (-30)
        _ ≤ Real.exp (481 / 100) * Real.exp (-30) := mul_le_mul_of_nonneg_right hμ₁_ub (Real.exp_pos _).le
        _ = Real.exp (-(2519 / 100)) := by rw [← Real.exp_add]; norm_num
        _ ≤ 1 / 10000000000 := exp_neg_twenty_five_point_one_nine_le
    have hS1_ub : (∑ i : Fin M₁, W₁ ω i) * Real.exp (-30) ≤ (2 / 1000000000 : ℝ) * (t_n : ℝ) := by
      have hth_pos : 0 < thresh₁ := by positivity
      have hlt : ((∑ i : Fin M₁, W₁ ω i) - (M₁ : ℝ) * μ₁) ^ 2 < thresh₁ ^ 2 :=
        (div_lt_one (sq_pos_of_pos hth_pos)).mp hT1
      have habs := sq_lt_sq.mp hlt
      rw [abs_of_pos hth_pos] at habs
      have hsub : (∑ i : Fin M₁, W₁ ω i) - (M₁ : ℝ) * μ₁ < thresh₁ :=
        lt_of_le_of_lt (le_abs_self _) habs
      have hmul := mul_le_mul_of_nonneg_right hsub.le (Real.exp_pos (-30)).le
      have hth_cancel : thresh₁ * Real.exp (-30) = (1 / 1000000000 : ℝ) * (t_n : ℝ) := by
        dsimp only [thresh₁]
        rw [mul_comm (Real.exp 30), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [sub_mul, hth_cancel, mul_assoc] at hmul
      have hμ_nn : 0 ≤ μ₁ := Finset.prod_nonneg fun q hq => by
        have := ha₁_ge1 q hq; have : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le; nlinarith
      have hMμ : (M₁ : ℝ) * (μ₁ * Real.exp (-30)) ≤ (905 / 1000 : ℝ) * (t_n : ℝ) * (1 / 10000000000 : ℝ) :=
        mul_le_mul hM1_hi hμ₁_scaled (mul_nonneg hμ_nn (Real.exp_pos _).le) (by positivity)
      linarith
    have hbad1_log_gt : ∀ i ∈ Bad₁, (30 : ℝ) ≤ Real.log (binsOf ω i : ℝ) / Real.log (Z0 n : ℝ) := by
      intro i hi
      have hpow : (Z0 n) ^ 30 < binsOf ω i := lt_of_le_of_lt hcap_ge (hBad₁ i hi)
      have hZ0_pos : (0 : ℝ) < (Z0 n : ℝ) := by exact_mod_cast (by omega : 0 < Z0 n)
      have hlog_le : Real.log (((Z0 n) ^ 30 : ℕ) : ℝ) ≤ Real.log (binsOf ω i : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpow.le)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog_le
      exact (le_div_iff₀ (by linarith)).mpr hlog_le
    constructor
    · have h1 : (Bad₁.card : ℝ) ≤ ∑ i ∈ Bad₁, W₁ ω i * Real.exp (-30) := by
        calc (Bad₁.card : ℝ) = ∑ _i ∈ Bad₁, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ Bad₁, W₁ ω i * Real.exp (-30) := Finset.sum_le_sum fun i hi => by
              rw [hW₁_eq i, ← Real.exp_add]; exact Real.one_le_exp (by linarith [hbad1_log_gt i hi])
      have h2 : ∑ i ∈ Bad₁, W₁ ω i * Real.exp (-30) ≤ (∑ i : Fin M₁, W₁ ω i) * Real.exp (-30) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_univ_sum_of_nonneg fun i =>
          mul_nonneg (by rw [hW₁_eq i]; exact (Real.exp_pos _).le) (Real.exp_pos _).le
      exact (h1.trans h2).trans hS1_ub
    · have h1 : ∑ i ∈ Bad₁, Real.log (binsOf ω i : ℝ) / Real.log (Z0 n : ℝ) ≤
          30 * ((∑ i : Fin M₁, W₁ ω i) * Real.exp (-30)) := by
        have ha : ∑ i ∈ Bad₁, Real.log (binsOf ω i : ℝ) / Real.log (Z0 n : ℝ) ≤
            ∑ i ∈ Bad₁, 30 * (W₁ ω i * Real.exp (-30)) := Finset.sum_le_sum fun i hi => by
          rw [hW₁_eq i, ← Real.exp_add]
          simpa [sub_eq_add_neg] using self_le_thirty_mul_exp (hbad1_log_gt i hi)
        have hb : ∑ i ∈ Bad₁, 30 * (W₁ ω i * Real.exp (-30)) ≤
            30 * ((∑ i : Fin M₁, W₁ ω i) * Real.exp (-30)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_le_univ_sum_of_nonneg fun i =>
            mul_nonneg (by norm_num) (mul_nonneg (by rw [hW₁_eq i]; exact (Real.exp_pos _).le)
              (Real.exp_pos _).le)
        exact ha.trans hb
      rw [← Finset.sum_div, div_le_iff₀ (by linarith : 0 < Real.log (Z0 n : ℝ))] at h1
      nlinarith

/-- Reindexing a product over `Finset.univ.erase q₀` on subtype `{q // q ∈ qs}` to `{q // q ∈ qs.erase q₀.1}`. -/
private lemma prod_univ_erase_subtype {qs : Finset ℕ} (q₀ : {q // q ∈ qs}) (f : ℕ → ℝ) :
    (∏ q ∈ (Finset.univ : Finset {q // q ∈ qs}).erase q₀, f q.1) =
    ∏ q : {q // q ∈ qs.erase q₀.1}, f q.1 := by
  refine Finset.prod_bij
    (fun q hq => ⟨q.1, Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h), q.2⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => Subtype.ext (Subtype.mk.inj heq))
    (fun q _ => ⟨⟨q.1, Finset.mem_of_mem_erase q.2⟩,
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp q.2).1 (congr_arg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

/-- Helper for Term 2 (per-prime `Bad₁` count `|(ω q).1 ∩ Bad₁|`). -/
private lemma round1_T2_bounds {n t_n M₁ : ℕ} {e : ℕ → ℕ}
    (hZ0 : 1000 < Z0 n) (hlogZ0 : 1 ≤ Real.log (Z0 n : ℝ))
    (ht_pos : (1 : ℝ) ≤ (t_n : ℝ)) (hM1_ge2 : 2 ≤ M₁)
    (hM1_lo : (444 / 1000 : ℝ) * (t_n : ℝ) ≤ (M₁ : ℝ))
    (he_hi : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (e q : ℝ) ≤ (104 / 100 : ℝ) * (t_n : ℝ) / (q : ℝ))
    (he_le_M1 : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, e q ≤ M₁)
    (hsum_log_div : ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) ≤
      (1025 / 1000 : ℝ) * Real.log (Z0 n : ℝ))
    (hcap_ge : (Z0 n) ^ 30 ≤ ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊)
    (hT2_small : (Z0 n : ℝ) * ((104 / 100 : ℝ) * (Z0 n : ℝ)) /
      (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) < 1 / 5) :
    let qs := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
    ∃ T2 : PackSpace M₁ qs e → ℝ,
      (∀ ω, 0 ≤ T2 ω) ∧
      ((∑ ω, T2 ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) < 1 / 5) ∧
      (∀ ω, T2 ω < 1 → ∀ (S : Finset (Fin M₁)),
        (∀ i ∈ S, ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ < binsOf ω i) →
        ∀ q (hq : q ∈ qs), (((ω ⟨q, hq⟩).1 ∩ S).card : ℝ) ≤
          (4 / 1000000000 : ℝ) * (t_n : ℝ) / (q : ℝ)) := by
  classical
  set qs : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  set cap : ℕ := ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hqs_leZ0 : ∀ q ∈ qs, q ≤ Z0 n := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
  let a₁ : ℕ → ℝ := fun q => Real.exp (Real.log (q : ℝ) / Real.log (Z0 n : ℝ))
  let W₁' : ∀ q₀ : {q // q ∈ qs}, PackSpace M₁ qs e → Fin M₁ → ℝ := fun q₀ ω i =>
    ∏ q : {q // q ∈ qs.erase q₀.1},
      if i ∈ (ω ⟨q.1, Finset.mem_of_mem_erase q.2⟩).1 then a₁ q.1 else 1
  let μ₁ : ℝ := ∏ q ∈ qs, (1 + p q * (a₁ q - 1))
  let μ2₁ : ℝ := ∏ q ∈ qs, (1 + p q * ((a₁ q) ^ 2 - 1))
  let μ₁' : ℕ → ℝ := fun q₀ => ∏ q ∈ qs.erase q₀, (1 + p q * (a₁ q - 1))
  let μ2₁' : ℕ → ℝ := fun q₀ => ∏ q ∈ qs.erase q₀, (1 + p q * ((a₁ q) ^ 2 - 1))
  have ha₁_ge1 : ∀ q ∈ qs, 1 ≤ a₁ q := fun q hq =>
    Real.one_le_exp (div_nonneg (Real.log_nonneg (by exact_mod_cast (hqs_pr q hq).one_lt.le))
      (by linarith))
  have ha₁_nn : ∀ q ∈ qs, 0 ≤ a₁ q := fun q hq => by linarith [ha₁_ge1 q hq]
  obtain ⟨hμ₁_ub, hμ2₁_ub⟩ := round1_mu1_bounds hlogZ0 hM1_ge2 hM1_lo he_hi hsum_log_div
  let thresh₂ : ℕ → ℝ := fun q₀ => Real.exp 30 * ((1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ))
  let T2 : PackSpace M₁ qs e → ℝ := fun ω =>
    ∑ q₀ : {q // q ∈ qs},
      ((∑ i ∈ (ω q₀).1, W₁' q₀ ω i) - (e q₀.1 : ℝ) * μ₁' q₀.1) ^ 2 / (thresh₂ q₀.1) ^ 2
  refine ⟨T2, fun ω => Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _), ?_, ?_⟩
  · have hswap : (∑ ω : PackSpace M₁ qs e, T2 ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) =
        ∑ q₀ : {q // q ∈ qs},
          ((∑ ω : PackSpace M₁ qs e,
            ((∑ i ∈ (ω q₀).1, W₁' q₀ ω i) - (e q₀.1 : ℝ) * μ₁' q₀.1) ^ 2) /
            (Fintype.card (PackSpace M₁ qs e) : ℝ)) / (thresh₂ q₀.1) ^ 2 := by
      dsimp only [T2]; rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun q₀ _ => by rw [← Finset.sum_div, div_right_comm]
    rw [hswap]
    have hterm : ∀ q₀ : {q // q ∈ qs},
        ((∑ ω : PackSpace M₁ qs e,
            ((∑ i ∈ (ω q₀).1, W₁' q₀ ω i) - (e q₀.1 : ℝ) * μ₁' q₀.1) ^ 2) /
            (Fintype.card (PackSpace M₁ qs e) : ℝ)) / (thresh₂ q₀.1) ^ 2 ≤
        ((104 / 100 : ℝ) * (Z0 n : ℝ)) / (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := by
      intro q₀
      have hvar := avg_prodWeight_cond_variance_le hM1_ge2 he_le_M1 q₀.2 a₁ (fun _ => 1) ha₁_nn
        (fun _ _ => by norm_num)
      simp only [one_pow] at hvar
      have hμ2'_le : μ2₁' q₀.1 ≤ μ2₁ := by
        dsimp only [μ2₁, μ2₁']; rw [← Finset.mul_prod_erase qs _ q₀.2]
        have hf : 1 ≤ 1 + p q₀.1 * ((a₁ q₀.1) ^ 2 - 1) := by
          have ha := ha₁_ge1 q₀.1 q₀.2
          have hsq : 1 ≤ (a₁ q₀.1) ^ 2 := by nlinarith
          have : 0 ≤ p q₀.1 := div_nonneg (Nat.cast_nonneg _) hM1_pos.le
          nlinarith
        have hnn : 0 ≤ ∏ q ∈ qs.erase q₀.1, (1 + p q * ((a₁ q) ^ 2 - 1)) :=
          Finset.prod_nonneg fun q hq => by
            have ha := ha₁_ge1 q (Finset.mem_of_mem_erase hq)
            have hsq : 1 ≤ (a₁ q) ^ 2 := by nlinarith
            have : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le
            nlinarith
        nlinarith
      have hq0_pos : (0 : ℝ) < (q₀.1 : ℝ) := by exact_mod_cast (hqs_pr q₀.1 q₀.2).pos
      have hq0_le : (q₀.1 : ℝ) ≤ (Z0 n : ℝ) := by exact_mod_cast hqs_leZ0 q₀.1 q₀.2
      have hth_sq : (thresh₂ q₀.1) ^ 2 =
          Real.exp 60 * (((1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) := by
        dsimp only [thresh₂]; rw [mul_pow, sq, ← Real.exp_add]; norm_num
      have hμ2₁_60 : μ2₁ ≤ Real.exp 60 := hμ2₁_ub.trans (Real.exp_le_exp.mpr (by norm_num))
      have h1 := div_le_div_of_nonneg_right hvar (sq_nonneg (thresh₂ q₀.1))
      have h2 : ((e q₀.1 : ℝ) * μ2₁' q₀.1) / (thresh₂ q₀.1) ^ 2 ≤
          (e q₀.1 : ℝ) / (((1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) := by
        rw [hth_sq]
        calc ((e q₀.1 : ℝ) * μ2₁' q₀.1) / (Real.exp 60 * ((1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2)
          _ ≤ ((e q₀.1 : ℝ) * Real.exp 60) /
                (Real.exp 60 * ((1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) := by
              gcongr; exact hμ2'_le.trans hμ2₁_60
          _ = (e q₀.1 : ℝ) / (((1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) := by
              rw [mul_comm (e q₀.1 : ℝ) (Real.exp 60), mul_div_mul_left _ _ (Real.exp_pos 60).ne']
      have hsimp : ((104 / 100 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) /
          (((1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) =
          ((104 / 100 : ℝ) * (q₀.1 : ℝ)) / (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := by
        field_simp [hq0_pos.ne', (by linarith : (t_n : ℝ) ≠ 0)]
      have h3 : (e q₀.1 : ℝ) / (((1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) ≤
          ((104 / 100 : ℝ) * (Z0 n : ℝ)) / (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := by
        calc _ ≤ ((104 / 100 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) /
              (((1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) :=
              div_le_div_of_nonneg_right (he_hi q₀.1 q₀.2) (sq_nonneg _)
          _ = ((104 / 100 : ℝ) * (q₀.1 : ℝ)) / (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := hsimp
          _ ≤ ((104 / 100 : ℝ) * (Z0 n : ℝ)) / (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := by gcongr
      exact (h1.trans h2).trans h3
    have hqs_card : (qs.card : ℝ) ≤ (Z0 n : ℝ) := by
      have hsub : qs ⊆ Finset.Icc 1 (Z0 n) := fun q hq => by
        simp only [qs, Finset.mem_filter, Finset.mem_Icc] at hq ⊢; omega
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    calc _ ≤ ∑ _q₀ : {q // q ∈ qs},
          ((104 / 100 : ℝ) * (Z0 n : ℝ)) / (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) :=
          Finset.sum_le_sum fun q₀ _ => hterm q₀
      _ = (qs.card : ℝ) * (((104 / 100 : ℝ) * (Z0 n : ℝ)) / (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ (Z0 n : ℝ) * (((104 / 100 : ℝ) * (Z0 n : ℝ)) / (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ))) := by gcongr
      _ = (Z0 n : ℝ) * ((104 / 100 : ℝ) * (Z0 n : ℝ)) / (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := by ring
      _ < 1 / 5 := hT2_small
  · intro ω hT2 Bad₁ hBad₁ q₀ hq₀
    set q₀' : {q // q ∈ qs} := ⟨q₀, hq₀⟩
    have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (hqs_pr q₀ hq₀).pos
    have hth_pos : 0 < thresh₂ q₀ := by dsimp only [thresh₂]; positivity
    have hterm_lt : ((∑ i ∈ (ω q₀').1, W₁' q₀' ω i) - (e q₀ : ℝ) * μ₁' q₀) ^ 2 /
        (thresh₂ q₀) ^ 2 < 1 :=
      (Finset.single_le_sum (f := fun r : {q // q ∈ qs} =>
        ((∑ i ∈ (ω r).1, W₁' r ω i) - (e r.1 : ℝ) * μ₁' r.1) ^ 2 / (thresh₂ r.1) ^ 2)
        (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ q₀')).trans_lt hT2
    have hsub : (∑ i ∈ (ω q₀').1, W₁' q₀' ω i) - (e q₀ : ℝ) * μ₁' q₀ < thresh₂ q₀ := by
      have habs := sq_lt_sq.mp ((div_lt_one (sq_pos_of_pos hth_pos)).mp hterm_lt)
      rw [abs_of_pos hth_pos] at habs
      exact lt_of_le_of_lt (le_abs_self _) habs
    have hμ₁'_le : μ₁' q₀ ≤ μ₁ := by
      dsimp only [μ₁, μ₁']; rw [← Finset.mul_prod_erase qs _ hq₀]
      have hf : 1 ≤ 1 + p q₀ * (a₁ q₀ - 1) := by
        have := ha₁_ge1 q₀ hq₀; have : 0 ≤ p q₀ := div_nonneg (Nat.cast_nonneg _) hM1_pos.le; nlinarith
      have hnn : 0 ≤ ∏ q ∈ qs.erase q₀, (1 + p q * (a₁ q - 1)) :=
        Finset.prod_nonneg fun q hq => by
          have := ha₁_ge1 q (Finset.mem_of_mem_erase hq)
          have : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le; nlinarith
      nlinarith
    have hμ₁_scaled : μ₁ * Real.exp (-30) ≤ 1 / 10000000000 := by
      calc μ₁ * Real.exp (-30)
        _ ≤ Real.exp (481 / 100) * Real.exp (-30) := mul_le_mul_of_nonneg_right hμ₁_ub (Real.exp_pos _).le
        _ = Real.exp (-(2519 / 100)) := by rw [← Real.exp_add]; norm_num
        _ ≤ 1 / 10000000000 := exp_neg_twenty_five_point_one_nine_le
    have hS1q : (∑ i ∈ (ω q₀').1, W₁' q₀' ω i) * Real.exp (-30) ≤
        (1104 / 1000000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hsub.le (Real.exp_pos (-30)).le
      have hth_c : thresh₂ q₀ * Real.exp (-30) = (1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) := by
        dsimp only [thresh₂]
        rw [mul_comm (Real.exp 30), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [sub_mul, hth_c, mul_assoc] at hmul
      have hμ's : μ₁' q₀ * Real.exp (-30) ≤ 1 / 10000000000 :=
        (mul_le_mul_of_nonneg_right hμ₁'_le (Real.exp_pos _).le).trans hμ₁_scaled
      have heμ : (e q₀ : ℝ) * (μ₁' q₀ * Real.exp (-30)) ≤
          ((104 / 100 : ℝ) * (t_n : ℝ) / (q₀ : ℝ)) * (1 / 10000000000 : ℝ) :=
        mul_le_mul (he_hi q₀ hq₀) hμ's (mul_nonneg (Finset.prod_nonneg fun q hq => by
          have := ha₁_ge1 q (Finset.mem_of_mem_erase hq)
          have : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le; nlinarith)
          (Real.exp_pos _).le) (by positivity)
      have hadd_eq : ((104 / 100 : ℝ) * (t_n : ℝ) / (q₀ : ℝ)) * (1 / 10000000000 : ℝ) +
          (1 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) = (1104 / 1000000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) := by
        ring
      linarith
    have ha1_le3 : a₁ q₀ ≤ 3 := by
      have hu1 : Real.log (q₀ : ℝ) / Real.log (Z0 n : ℝ) ≤ 1 :=
        (div_le_one (by linarith)).mpr (Real.log_le_log hq0_pos (by exact_mod_cast hqs_leZ0 q₀ hq₀))
      exact (Real.exp_le_exp.mpr hu1).trans (by linarith [Real.exp_one_lt_d9])
    have hfactor : ∀ i ∈ (ω q₀').1,
        Real.exp (Real.log (binsOf ω i : ℝ) / Real.log (Z0 n : ℝ)) = a₁ q₀ * W₁' q₀' ω i := by
      intro i hi
      have hW₁_eq : (∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then a₁ q.1 else 1) =
          Real.exp (Real.log (binsOf ω i : ℝ) / Real.log (Z0 n : ℝ)) := by
        have hpt : ∀ q : {q // q ∈ qs},
            (if i ∈ (ω q).1 then a₁ q.1 else 1) =
            Real.exp (if i ∈ (ω q).1 then Real.log (q.1 : ℝ) / Real.log (Z0 n : ℝ) else 0) :=
          fun q => by dsimp only [a₁]; split_ifs <;> simp
        simp_rw [hpt, ← Real.exp_sum]
        congr 1
        have hdiv_pt : ∀ q : {q // q ∈ qs},
            (if i ∈ (ω q).1 then Real.log (q.1 : ℝ) / Real.log (Z0 n : ℝ) else 0) =
            (if i ∈ (ω q).1 then Real.log (q.1 : ℝ) else 0) / Real.log (Z0 n : ℝ) :=
          fun q => by split_ifs <;> simp
        simp_rw [hdiv_pt, ← Finset.sum_div]
        congr 1; dsimp only [binsOf]; rw [Nat.cast_prod, Real.log_prod]
        · refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
        · intro q _; split_ifs
          · exact_mod_cast (hqs_pr q.1 q.2).ne_zero
          · norm_num
      rw [← hW₁_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀'), ite_eq_left hi]
      congr 1
      dsimp only [W₁']
      exact prod_univ_erase_subtype q₀' (fun r => if h : r ∈ qs then
        (if i ∈ (ω ⟨r, h⟩).1 then a₁ r else 1) else 1) |> fun h => by
          refine Eq.trans ?_ (h.trans ?_)
          · refine Finset.prod_congr rfl fun q _ => by simp [q.2]
          · refine Finset.prod_congr rfl fun q _ => by simp [Finset.mem_of_mem_erase q.2]
    have hcard : (((ω q₀').1 ∩ Bad₁).card : ℝ) ≤
        3 * ((∑ i ∈ (ω q₀').1, W₁' q₀' ω i) * Real.exp (-30)) := by
      have h1 : (((ω q₀').1 ∩ Bad₁).card : ℝ) ≤
          ∑ i ∈ (ω q₀').1 ∩ Bad₁, 3 * (W₁' q₀' ω i * Real.exp (-30)) := by
        have hcard_eq : (((ω q₀').1 ∩ Bad₁).card : ℝ) = ∑ _i ∈ (ω q₀').1 ∩ Bad₁, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcard_eq]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_mem := Finset.mem_inter.mp hi
        have hpow : (Z0 n) ^ 30 < binsOf ω i := lt_of_le_of_lt hcap_ge (hBad₁ i hi_mem.2)
        have hZ0_pos : (0 : ℝ) < (Z0 n : ℝ) := by exact_mod_cast (by omega : 0 < Z0 n)
        have hlog_le : Real.log (((Z0 n) ^ 30 : ℕ) : ℝ) ≤ Real.log (binsOf ω i : ℝ) :=
          Real.log_le_log (pow_pos hZ0_pos 30 |> fun h => by exact_mod_cast h) (by exact_mod_cast hpow.le)
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog_le
        have hgt30 : (30 : ℝ) ≤ Real.log (binsOf ω i : ℝ) / Real.log (Z0 n : ℝ) :=
          (le_div_iff₀ (by linarith only [hlogZ0])).mpr hlog_le
        have hW_ge : (1 : ℝ) ≤ Real.exp (Real.log (binsOf ω i : ℝ) / Real.log (Z0 n : ℝ)) *
            Real.exp (-30) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [hgt30])
        rw [hfactor i hi_mem.1] at hW_ge
        have hW'_nn : 0 ≤ W₁' q₀' ω i * Real.exp (-30) :=
          mul_nonneg (Finset.prod_nonneg fun q _ => by
            split_ifs; exact ha₁_nn q.1 (Finset.mem_of_mem_erase q.2); norm_num)
            (Real.exp_pos _).le
        have h3 : a₁ q₀ * W₁' q₀' ω i * Real.exp (-30) ≤ 3 * (W₁' q₀' ω i * Real.exp (-30)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right ha1_le3 hW'_nn
        exact hW_ge.trans h3
      have h2 : ∑ i ∈ (ω q₀').1 ∩ Bad₁, 3 * (W₁' q₀' ω i * Real.exp (-30)) ≤
          3 * ((∑ i ∈ (ω q₀').1, W₁' q₀' ω i) * Real.exp (-30)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i _ _ =>
          mul_nonneg (by norm_num) (mul_nonneg (Finset.prod_nonneg fun q _ => by
            split_ifs; exact ha₁_nn q.1 (Finset.mem_of_mem_erase q.2); norm_num) (Real.exp_pos _).le)
      exact h1.trans h2
    have hnum : (3 : ℝ) * ((1104 / 1000000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ)) ≤
        (4 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) := by
      have hpos : 0 ≤ (t_n : ℝ) / (q₀ : ℝ) := div_nonneg (by linarith only [ht_pos]) hq0_pos.le
      calc (3 : ℝ) * ((1104 / 1000000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ))
        _ = (3 * (1104 / 1000000000000 : ℝ)) * ((t_n : ℝ) / (q₀ : ℝ)) := by ring
        _ ≤ (4 / 1000000000 : ℝ) * ((t_n : ℝ) / (q₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = (4 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) := by ring
    exact (hcard.trans (mul_le_mul_of_nonneg_left hS1q (by norm_num))).trans hnum

/-- Moment bounds for the Stage A `θ`-excess tilt (`a₂ q = exp(η θ q)` on `(1000, Z0 n]`). -/
private lemma round1_mu2_bounds {n M₁ : ℕ} {e : ℕ → ℕ}
    (hllZ0 : 1 ≤ Real.log (Real.log (Z0 n : ℝ))) (hM1_ge2 : 2 ≤ M₁)
    (hp_hi_all : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100)
    (hlam_bounds : ∀ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime,
      (20 / 100 : ℝ) ≤ (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ∧
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100)
    (hsum_inv_hi : ∑ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      (105 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) :
    let qs := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
    let qs_big := (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime
    let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
    let θ : ℕ → ℝ := fun q => Real.log ((q : ℝ) * p q / (1 - p q))
    let μX : ℝ := ∑ q ∈ qs_big, p q * θ q
    let δX : ℝ := (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
    let a₂ : ℕ → ℝ := fun q => if q ∈ qs_big then Real.exp ((1 / 2000 : ℝ) * θ q) else 1
    (∀ q ∈ qs, 1 / 2 ≤ a₂ q ∧ a₂ q ≤ 2) ∧
    (∀ q ∈ qs, 1 / 2 ≤ 1 + p q * (a₂ q - 1) ∧ 1 / 2 ≤ 1 + p q * ((a₂ q) ^ 2 - 1)) ∧
    (∏ q ∈ qs, (1 + p q * (a₂ q - 1))) ≤
      Real.exp ((1 / 2000 : ℝ) * (μX + δX) - (1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) ∧
    (∏ q ∈ qs, (1 + p q * ((a₂ q) ^ 2 - 1))) ≤
      Real.exp (2 * (1 / 2000 : ℝ) * (μX + δX)) := by
  set qs : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  set qs_big : Finset ℕ := (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime
  let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
  let θ : ℕ → ℝ := fun q => Real.log ((q : ℝ) * p q / (1 - p q))
  let μX : ℝ := ∑ q ∈ qs_big, p q * θ q
  let δX : ℝ := (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
  let η : ℝ := 1 / 2000
  let a₂ : ℕ → ℝ := fun q => if q ∈ qs_big then Real.exp (η * θ q) else 1
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hqs_ge29 : ∀ q ∈ qs, 29 ≤ q := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hqs_big_sub : qs_big ⊆ qs := fun q hq => by
    simp only [qs, qs_big, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hp_le_tenth : ∀ q ∈ qs, p q ≤ 1 / 10 := fun q hq => by
    have h1 := hp_hi_all q hq
    have hq29 : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqs_ge29 q hq
    nlinarith [div_nonneg (Nat.cast_nonneg (e q)) hM1_pos.le]
  have hθ_abs : ∀ q ∈ qs_big, |θ q| ≤ 2 := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := hlam_bounds q hq
    have he2 : (5 : ℝ) ≤ Real.exp 2 := by
      have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith
    have hexp_neg2 : Real.exp (-2) ≤ 20 / 100 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos 2)]; linarith
    rw [abs_le]
    exact ⟨by dsimp only [θ]; rw [Real.le_log_iff_exp_le (by linarith)]; exact hexp_neg2.trans hlo,
      by dsimp only [θ]; rw [Real.log_le_iff_le_exp (by linarith)]; linarith⟩
  have ha₂_bounds : ∀ q ∈ qs, 1 / 2 ≤ a₂ q ∧ a₂ q ≤ 2 := by
    intro q _
    dsimp only [a₂]
    split_ifs with hq
    · have habs := abs_le.mp (hθ_abs q hq)
      constructor
      · have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        exact h1.trans (Real.exp_le_exp.mpr (by dsimp only [η]; linarith))
      · have h1 : Real.exp (1 / 2) ≤ 2 := by
          have := exp_sub_one_le_add_two_sq (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2); linarith
        exact (Real.exp_le_exp.mpr (by dsimp only [η]; linarith)).trans h1
    · norm_num
  have hfac : ∀ q ∈ qs, 1 / 2 ≤ 1 + p q * (a₂ q - 1) ∧ 1 / 2 ≤ 1 + p q * ((a₂ q) ^ 2 - 1) := by
    intro q hq
    have hb := ha₂_bounds q hq
    have hp0 : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le
    have hp1 := hp_le_tenth q hq
    exact ⟨by nlinarith, by nlinarith⟩
  have hsum_p_big : ∑ q ∈ qs_big, p q ≤ (25 / 10 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) := by
    have h1 : ∑ q ∈ qs_big, p q ≤ ∑ q ∈ qs_big, (235 / 100 : ℝ) * ((1 : ℝ) / (q : ℝ)) :=
      Finset.sum_le_sum fun q hq => by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hqs_pr q (hqs_big_sub hq)).pos
        rw [mul_one_div, le_div_iff₀ hq_pos]; linarith [hp_hi_all q (hqs_big_sub hq)]
    rw [← Finset.mul_sum] at h1; nlinarith
  refine ⟨ha₂_bounds, hfac, ?_, ?_⟩
  · have hstep : ∀ q ∈ qs, 1 + p q * (a₂ q - 1) ≤
        1 + (if q ∈ qs_big then p q * (η * θ q + 8 * η ^ 2) else 0) := by
      intro q hq; dsimp only [a₂]; split_ifs with hqb
      · have habs := abs_le.mp (hθ_abs q hqb)
        have hsq_le : (θ q) ^ 2 ≤ 4 := by nlinarith
        have hexp := exp_sub_one_le_add_two_sq (by dsimp only [η]; linarith : η * θ q ≤ 1 / 2)
        have hexp2 : Real.exp (η * θ q) - 1 ≤ η * θ q + 8 * η ^ 2 := by
          have : 2 * (η * θ q) ^ 2 = 2 * η ^ 2 * (θ q) ^ 2 := by ring
          nlinarith [sq_nonneg η]
        have hp_nn : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le
        nlinarith
      · norm_num
    have hprod1 := Finset.prod_le_prod₀ (fun q hq => by linarith [(hfac q hq).1]) hstep
    have hprod2 := prod_one_add_le_exp_sum qs
      (fun q => if q ∈ qs_big then p q * (η * θ q + 8 * η ^ 2) else 0)
      (fun q hq => by linarith [(hfac q hq).1, hstep q hq])
    have hsum_eq : ∑ q ∈ qs, (if q ∈ qs_big then p q * (η * θ q + 8 * η ^ 2) else 0) =
        η * μX + 8 * η ^ 2 * ∑ q ∈ qs_big, p q := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hqs_big_sub]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ q ∈ qs_big, p q * (η * θ q) = η * μX := by
        dsimp only [μX]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ q ∈ qs_big, p q * (8 * η ^ 2) = 8 * η ^ 2 * ∑ q ∈ qs_big, p q := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2]
    exact (hprod1.trans hprod2).trans (Real.exp_le_exp.mpr (by rw [hsum_eq]; dsimp only [η, δX]; nlinarith))
  · have hstep : ∀ q ∈ qs, 1 + p q * ((a₂ q) ^ 2 - 1) ≤
        1 + (if q ∈ qs_big then p q * (2 * η * θ q + 32 * η ^ 2) else 0) := by
      intro q hq; dsimp only [a₂]; split_ifs with hqb
      · have habs := abs_le.mp (hθ_abs q hqb)
        have hsq_le : (θ q) ^ 2 ≤ 4 := by nlinarith
        have hsq_exp : (Real.exp (η * θ q)) ^ 2 = Real.exp (2 * η * θ q) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hsq_exp]
        have hexp := exp_sub_one_le_add_two_sq (by dsimp only [η]; linarith : 2 * η * θ q ≤ 1 / 2)
        have hexp2 : Real.exp (2 * η * θ q) - 1 ≤ 2 * η * θ q + 32 * η ^ 2 := by
          have : 2 * (2 * η * θ q) ^ 2 = 8 * η ^ 2 * (θ q) ^ 2 := by ring
          nlinarith [sq_nonneg η]
        have hp_nn : 0 ≤ p q := div_nonneg (Nat.cast_nonneg _) hM1_pos.le
        nlinarith
      · norm_num
    have hprod1 := Finset.prod_le_prod₀ (fun q hq => by linarith [(hfac q hq).2]) hstep
    have hprod2 := prod_one_add_le_exp_sum qs
      (fun q => if q ∈ qs_big then p q * (2 * η * θ q + 32 * η ^ 2) else 0)
      (fun q hq => by linarith [(hfac q hq).2, hstep q hq])
    have hsum_eq : ∑ q ∈ qs, (if q ∈ qs_big then p q * (2 * η * θ q + 32 * η ^ 2) else 0) =
        2 * η * μX + 32 * η ^ 2 * ∑ q ∈ qs_big, p q := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hqs_big_sub]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ q ∈ qs_big, p q * (2 * η * θ q) = 2 * η * μX := by
        dsimp only [μX]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ q ∈ qs_big, p q * (32 * η ^ 2) = 32 * η ^ 2 * ∑ q ∈ qs_big, p q := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2]
    exact (hprod1.trans hprod2).trans (Real.exp_le_exp.mpr (by rw [hsum_eq]; dsimp only [η, δX]; nlinarith))

/-- Helper for Term 3 (`|Bad₂|` via plain Markov). -/
private lemma round1_T3_bounds {n t_n M₁ : ℕ} {e : ℕ → ℕ}
    (hllZ0 : 1 ≤ Real.log (Real.log (Z0 n : ℝ)))
    (ht_pos : (1 : ℝ) ≤ (t_n : ℝ)) (hM1_ge2 : 2 ≤ M₁)
    (hM1_hi : (M₁ : ℝ) ≤ (905 / 1000 : ℝ) * (t_n : ℝ))
    (he_le_M1 : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, e q ≤ M₁)
    (hp_hi_all : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100)
    (hlam_bounds : ∀ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime,
      (20 / 100 : ℝ) ≤ (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ∧
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100)
    (hsum_inv_hi : ∑ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      (105 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)))
    (hT3_small : (905000000 : ℝ) * Real.exp (-(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) < 1 / 5) :
    let qs := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
    let qs_big := (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime
    let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
    let θ : ℕ → ℝ := fun q => Real.log ((q : ℝ) * p q / (1 - p q))
    let μX : ℝ := ∑ q ∈ qs_big, p q * θ q
    let δX : ℝ := (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
    ∃ T3 : PackSpace M₁ qs e → ℝ,
      (∀ ω, 0 ≤ T3 ω) ∧
      ((∑ ω, T3 ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) < 1 / 5) ∧
      (∀ ω, T3 ω < 1 → ∀ (S : Finset (Fin M₁)),
        (∀ i ∈ S, μX + δX < ∑ q ∈ qs_big, if q ∣ binsOf ω i then θ q else 0) →
        (S.card : ℝ) ≤ (1 / 1000000000 : ℝ) * (t_n : ℝ)) := by
  classical
  set qs : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  set qs_big : Finset ℕ := (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime
  let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
  let θ : ℕ → ℝ := fun q => Real.log ((q : ℝ) * p q / (1 - p q))
  let μX : ℝ := ∑ q ∈ qs_big, p q * θ q
  let δX : ℝ := (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
  let η : ℝ := 1 / 2000
  let a₂ : ℕ → ℝ := fun q => if q ∈ qs_big then Real.exp (η * θ q) else 1
  let W₂ : PackSpace M₁ qs e → Fin M₁ → ℝ := fun ω i =>
    ∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then a₂ q.1 else 1
  let μ₂ : ℝ := ∏ q ∈ qs, (1 + p q * (a₂ q - 1))
  let scale : ℝ := Real.exp (η * (μX + δX))
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hqs_big_sub : qs_big ⊆ qs := fun q hq => by
    simp only [qs, qs_big, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
  obtain ⟨ha₂_bounds, hfac, hμ₂_ub, _⟩ :=
    round1_mu2_bounds hllZ0 hM1_ge2 hp_hi_all hlam_bounds hsum_inv_hi
  have hscale_pos : 0 < scale := Real.exp_pos _
  let T3 : PackSpace M₁ qs e → ℝ := fun ω =>
    (∑ i : Fin M₁, W₂ ω i) / (scale * ((1 / 1000000000 : ℝ) * (t_n : ℝ)))
  refine ⟨T3, fun ω => div_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun q _ => by
    split_ifs; linarith [(ha₂_bounds q.1 q.2).1]; norm_num) (by positivity), ?_, ?_⟩
  · have hlin := avg_packSpace_linear_sum (by omega : 1 ≤ M₁) he_le_M1 a₂ (fun _ => 1)
      (Finset.univ : Finset (Fin M₁))
    simp only [Finset.card_univ, Fintype.card_fin] at hlin
    have heq : (∑ ω, T3 ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) =
        ((M₁ : ℝ) / ((1 / 1000000000 : ℝ) * (t_n : ℝ))) * (μ₂ / scale) := by
      dsimp only [T3]; rw [← Finset.sum_div, div_right_comm, hlin]; ring
    rw [heq]
    have hμ₂_scaled : μ₂ / scale ≤ Real.exp (-(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) := by
      rw [div_le_iff₀ hscale_pos]; dsimp only [scale]; rw [← Real.exp_add]
      have hadd : (1 / 2000 : ℝ) * (μX + δX) - (1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) =
          -(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) + η * (μX + δX) := by
        dsimp only [η]; ring
      exact hμ₂_ub.trans (Real.exp_le_exp.mpr hadd.le)
    have hM1_rat : (M₁ : ℝ) / ((1 / 1000000000 : ℝ) * (t_n : ℝ)) ≤ 905000000 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hμ₂_nn : 0 ≤ μ₂ / scale :=
      div_nonneg (Finset.prod_nonneg fun q hq => by linarith [(hfac q hq).1]) hscale_pos.le
    exact (mul_le_mul hM1_rat hμ₂_scaled hμ₂_nn (by norm_num)).trans_lt hT3_small
  · intro ω hT3 S hS
    have hprops := binsOf_props hqs_pr ω
    have hW₂_eq : ∀ i : Fin M₁,
        W₂ ω i = Real.exp (η * ∑ q ∈ qs_big, if q ∣ binsOf ω i then θ q else 0) := by
      intro i
      dsimp only [W₂, a₂]
      have hpt : ∀ q : {q // q ∈ qs},
          (if i ∈ (ω q).1 then (if q.1 ∈ qs_big then Real.exp (η * θ q.1) else 1) else 1) =
          Real.exp (if q.1 ∈ qs_big then (if q.1 ∣ binsOf ω i then η * θ q.1 else 0) else 0) := by
        intro q
        have hiff := hprops.2.2.1 i q.1 (hqs_pr q.1 q.2)
        by_cases hqb : q.1 ∈ qs_big
        · by_cases hi : i ∈ (ω q).1
          · simp [hqb, hi, hiff.mpr ⟨q.2, hi⟩]
          · have hnd : ¬ q.1 ∣ binsOf ω i := fun hd => hi (hiff.mp hd).2
            simp [hqb, hi, hnd]
        · simp [hqb]
      simp_rw [hpt, ← Real.exp_sum]
      congr 1
      rw [Finset.sum_coe_sort qs (fun q => if q ∈ qs_big then (if q ∣ binsOf ω i then η * θ q else 0) else 0),
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hqs_big_sub,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    have hsum_lt : ∑ i : Fin M₁, W₂ ω i < scale * ((1 / 1000000000 : ℝ) * (t_n : ℝ)) :=
      (div_lt_one (by positivity)).mp hT3
    have h1 : (S.card : ℝ) * scale ≤ ∑ i ∈ S, W₂ ω i := by
      calc (S.card : ℝ) * scale = ∑ _i ∈ S, scale := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, W₂ ω i := Finset.sum_le_sum fun i hi => by
            rw [hW₂_eq i]; dsimp only [scale]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS i hi).le (by dsimp only [η]; norm_num))
    have h2 : ∑ i ∈ S, W₂ ω i ≤ ∑ i : Fin M₁, W₂ ω i :=
      Finset.sum_le_univ_sum_of_nonneg fun i => by rw [hW₂_eq i]; exact (Real.exp_pos _).le
    have h3 : scale * (S.card : ℝ) ≤ scale * ((1 / 1000000000 : ℝ) * (t_n : ℝ)) := by linarith
    exact le_of_mul_le_mul_left h3 hscale_pos

/-- Helper for Term 4 (per-prime `Bad₂` count `|(ω q).1 ∩ Bad₂|`). -/
private lemma round1_T4_bounds {n t_n M₁ : ℕ} {e : ℕ → ℕ}
    (hllZ0 : 1 ≤ Real.log (Real.log (Z0 n : ℝ)))
    (ht_pos : (1 : ℝ) ≤ (t_n : ℝ)) (hM1_ge2 : 2 ≤ M₁)
    (he_hi : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (e q : ℝ) ≤ (104 / 100 : ℝ) * (t_n : ℝ) / (q : ℝ))
    (he_le_M1 : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, e q ≤ M₁)
    (hp_hi_all : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100)
    (hlam_bounds : ∀ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime,
      (20 / 100 : ℝ) ≤ (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ∧
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100)
    (hsum_inv_hi : ∑ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      (105 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)))
    (hμ2_small : Real.exp (-(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) ≤ 1 / 5000000000)
    (hT4_small : (Z0 n : ℝ) * (2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) /
      (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) < 1 / 5) :
    let qs := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
    let qs_big := (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime
    let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
    let θ : ℕ → ℝ := fun q => Real.log ((q : ℝ) * p q / (1 - p q))
    let μX : ℝ := ∑ q ∈ qs_big, p q * θ q
    let δX : ℝ := (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
    ∃ T4 : PackSpace M₁ qs e → ℝ,
      (∀ ω, 0 ≤ T4 ω) ∧
      ((∑ ω, T4 ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) < 1 / 5) ∧
      (∀ ω, T4 ω < 1 → ∀ (S : Finset (Fin M₁)),
        (∀ i ∈ S, μX + δX < ∑ q ∈ qs_big, if q ∣ binsOf ω i then θ q else 0) →
        ∀ q (hq : q ∈ qs), (((ω ⟨q, hq⟩).1 ∩ S).card : ℝ) ≤
          (6 / 1000000000 : ℝ) * (t_n : ℝ) / (q : ℝ)) := by
  classical
  set qs : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  set qs_big : Finset ℕ := (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime
  let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
  let θ : ℕ → ℝ := fun q => Real.log ((q : ℝ) * p q / (1 - p q))
  let μX : ℝ := ∑ q ∈ qs_big, p q * θ q
  let δX : ℝ := (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
  let η : ℝ := 1 / 2000
  let a₂ : ℕ → ℝ := fun q => if q ∈ qs_big then Real.exp (η * θ q) else 1
  let W₂' : ∀ q₀ : {q // q ∈ qs}, PackSpace M₁ qs e → Fin M₁ → ℝ := fun q₀ ω i =>
    ∏ q : {q // q ∈ qs.erase q₀.1},
      if i ∈ (ω ⟨q.1, Finset.mem_of_mem_erase q.2⟩).1 then a₂ q.1 else 1
  let μ₂ : ℝ := ∏ q ∈ qs, (1 + p q * (a₂ q - 1))
  let μ2₂ : ℝ := ∏ q ∈ qs, (1 + p q * ((a₂ q) ^ 2 - 1))
  let μ₂' : ℕ → ℝ := fun q₀ => ∏ q ∈ qs.erase q₀, (1 + p q * (a₂ q - 1))
  let μ2₂' : ℕ → ℝ := fun q₀ => ∏ q ∈ qs.erase q₀, (1 + p q * ((a₂ q) ^ 2 - 1))
  let scale : ℝ := Real.exp (η * (μX + δX))
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hqs_leZ0 : ∀ q ∈ qs, q ≤ Z0 n := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  have hqs_big_sub : qs_big ⊆ qs := fun q hq => by
    simp only [qs, qs_big, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
  obtain ⟨ha₂_bounds, hfac, hμ₂_ub, hμ2₂_ub⟩ :=
    round1_mu2_bounds hllZ0 hM1_ge2 hp_hi_all hlam_bounds hsum_inv_hi
  have ha₂_nn : ∀ q ∈ qs, 0 ≤ a₂ q := fun q hq => by linarith [(ha₂_bounds q hq).1]
  have hscale_pos : 0 < scale := Real.exp_pos _
  let thresh₄ : ℕ → ℝ := fun q₀ => scale * ((2 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ))
  let T4 : PackSpace M₁ qs e → ℝ := fun ω =>
    ∑ q₀ : {q // q ∈ qs},
      ((∑ i ∈ (ω q₀).1, W₂' q₀ ω i) - (e q₀.1 : ℝ) * μ₂' q₀.1) ^ 2 / (thresh₄ q₀.1) ^ 2
  refine ⟨T4, fun ω => Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _), ?_, ?_⟩
  · have hswap : (∑ ω : PackSpace M₁ qs e, T4 ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) =
        ∑ q₀ : {q // q ∈ qs},
          ((∑ ω : PackSpace M₁ qs e,
            ((∑ i ∈ (ω q₀).1, W₂' q₀ ω i) - (e q₀.1 : ℝ) * μ₂' q₀.1) ^ 2) /
            (Fintype.card (PackSpace M₁ qs e) : ℝ)) / (thresh₄ q₀.1) ^ 2 := by
      dsimp only [T4]; rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun q₀ _ => by rw [← Finset.sum_div, div_right_comm]
    rw [hswap]
    have hterm : ∀ q₀ : {q // q ∈ qs},
        ((∑ ω : PackSpace M₁ qs e,
            ((∑ i ∈ (ω q₀).1, W₂' q₀ ω i) - (e q₀.1 : ℝ) * μ₂' q₀.1) ^ 2) /
            (Fintype.card (PackSpace M₁ qs e) : ℝ)) / (thresh₄ q₀.1) ^ 2 ≤
        (2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) / (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := by
      intro q₀
      have hvar := avg_prodWeight_cond_variance_le hM1_ge2 he_le_M1 q₀.2 a₂ (fun _ => 1) ha₂_nn
        (fun _ _ => by norm_num)
      simp only [one_pow] at hvar
      have hμ2'_le : μ2₂' q₀.1 ≤ 2 * scale ^ 2 := by
        have hmul : μ2₂ = (1 + p q₀.1 * ((a₂ q₀.1) ^ 2 - 1)) * μ2₂' q₀.1 :=
          (Finset.mul_prod_erase qs _ q₀.2).symm
        have hf := (hfac q₀.1 q₀.2).2
        have hnn : 0 ≤ μ2₂' q₀.1 := Finset.prod_nonneg fun q hq => by
          linarith [(hfac q (Finset.mem_of_mem_erase hq)).2]
        have hsc2 : scale ^ 2 = Real.exp (2 * (1 / 2000 : ℝ) * (μX + δX)) := by
          dsimp only [scale, η]; rw [sq, ← Real.exp_add]; congr 1; ring
        change 1 / 2 ≤ 1 + p q₀.1 * ((a₂ q₀.1) ^ 2 - 1) at hf
        change μ2₂ ≤ Real.exp (2 * (1 / 2000 : ℝ) * (μX + δX)) at hμ2₂_ub
        nlinarith
      have hq0_pos : (0 : ℝ) < (q₀.1 : ℝ) := by exact_mod_cast (hqs_pr q₀.1 q₀.2).pos
      have hq0_le : (q₀.1 : ℝ) ≤ (Z0 n : ℝ) := by exact_mod_cast hqs_leZ0 q₀.1 q₀.2
      have h1 := div_le_div_of_nonneg_right hvar (sq_nonneg (thresh₄ q₀.1))
      have h2 : ((e q₀.1 : ℝ) * μ2₂' q₀.1) / (thresh₄ q₀.1) ^ 2 ≤
          (2 * (e q₀.1 : ℝ)) / (((2 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) := by
        dsimp only [thresh₄]; rw [mul_pow]
        have hsc2_pos : 0 < scale ^ 2 := sq_pos_of_pos hscale_pos
        calc ((e q₀.1 : ℝ) * μ2₂' q₀.1) / (scale ^ 2 * ((2 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2)
          _ ≤ ((e q₀.1 : ℝ) * (2 * scale ^ 2)) /
                (scale ^ 2 * ((2 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) := by gcongr
          _ = (2 * (e q₀.1 : ℝ)) / (((2 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) := by
              rw [show (e q₀.1 : ℝ) * (2 * scale ^ 2) = scale ^ 2 * (2 * (e q₀.1 : ℝ)) by ring,
                mul_div_mul_left _ _ hsc2_pos.ne']
      have hsimp : (2 * ((104 / 100 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ))) /
          (((2 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) =
          (2 * (104 / 100 : ℝ) * (q₀.1 : ℝ)) / (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := by
        field_simp [hq0_pos.ne', (by linarith : (t_n : ℝ) ≠ 0)]
      have h3 : (2 * (e q₀.1 : ℝ)) / (((2 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) ≤
          (2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) / (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := by
        calc _ ≤ (2 * ((104 / 100 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ))) /
              (((2 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀.1 : ℝ)) ^ 2) := by gcongr; exact he_hi q₀.1 q₀.2
          _ = (2 * (104 / 100 : ℝ) * (q₀.1 : ℝ)) / (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := hsimp
          _ ≤ (2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) / (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := by gcongr
      exact (h1.trans h2).trans h3
    have hqs_card : (qs.card : ℝ) ≤ (Z0 n : ℝ) := by
      have hsub : qs ⊆ Finset.Icc 1 (Z0 n) := fun q hq => by
        simp only [qs, Finset.mem_filter, Finset.mem_Icc] at hq ⊢; omega
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    calc _ ≤ ∑ _q₀ : {q // q ∈ qs},
          (2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) / (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) :=
          Finset.sum_le_sum fun q₀ _ => hterm q₀
      _ = (qs.card : ℝ) * ((2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) / (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ (Z0 n : ℝ) * ((2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) / (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ))) := by gcongr
      _ = (Z0 n : ℝ) * (2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) / (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) := by ring
      _ < 1 / 5 := hT4_small
  · intro ω hT4 S hS q₀ hq₀
    set q₀' : {q // q ∈ qs} := ⟨q₀, hq₀⟩
    have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (hqs_pr q₀ hq₀).pos
    have hth_pos : 0 < thresh₄ q₀ := by dsimp only [thresh₄]; positivity
    have hterm_lt : ((∑ i ∈ (ω q₀').1, W₂' q₀' ω i) - (e q₀ : ℝ) * μ₂' q₀) ^ 2 /
        (thresh₄ q₀) ^ 2 < 1 :=
      (Finset.single_le_sum (f := fun r : {q // q ∈ qs} =>
        ((∑ i ∈ (ω r).1, W₂' r ω i) - (e r.1 : ℝ) * μ₂' r.1) ^ 2 / (thresh₄ r.1) ^ 2)
        (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ q₀')).trans_lt hT4
    have hsub : (∑ i ∈ (ω q₀').1, W₂' q₀' ω i) - (e q₀ : ℝ) * μ₂' q₀ < thresh₄ q₀ := by
      have habs := sq_lt_sq.mp ((div_lt_one (sq_pos_of_pos hth_pos)).mp hterm_lt)
      rw [abs_of_pos hth_pos] at habs
      exact lt_of_le_of_lt (le_abs_self _) habs
    have hμ₂_scaled : μ₂ / scale ≤ Real.exp (-(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) := by
      rw [div_le_iff₀ hscale_pos]; dsimp only [scale]; rw [← Real.exp_add]
      have hadd : (1 / 2000 : ℝ) * (μX + δX) - (1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) =
          -(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) + η * (μX + δX) := by
        dsimp only [η]; ring
      exact hμ₂_ub.trans (Real.exp_le_exp.mpr hadd.le)
    have hμ₂'_scaled : μ₂' q₀ / scale ≤ 4 / 10000000000 := by
      have hmul : μ₂ = (1 + p q₀ * (a₂ q₀ - 1)) * μ₂' q₀ := (Finset.mul_prod_erase qs _ hq₀).symm
      have hf := (hfac q₀ hq₀).1
      have hnn : 0 ≤ μ₂' q₀ := Finset.prod_nonneg fun q hq => by
        linarith [(hfac q (Finset.mem_of_mem_erase hq)).1]
      have hle : μ₂' q₀ ≤ 2 * μ₂ := by nlinarith
      calc μ₂' q₀ / scale
        _ ≤ (2 * μ₂) / scale := div_le_div_of_nonneg_right hle hscale_pos.le
        _ = 2 * (μ₂ / scale) := by ring
        _ ≤ 2 * (1 / 5000000000) := by linarith [hμ₂_scaled, hμ2_small]
        _ = 4 / 10000000000 := by norm_num
    have hS2q : (∑ i ∈ (ω q₀').1, W₂' q₀' ω i) / scale ≤
        (2416 / 1000000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hsub.le hscale_pos.le
      have hth_c : thresh₄ q₀ / scale = (2 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) := by
        dsimp only [thresh₄]; rw [mul_div_cancel_left₀ _ hscale_pos.ne']
      rw [sub_div, hth_c, mul_div_assoc] at hdiv
      have heμ : (e q₀ : ℝ) * (μ₂' q₀ / scale) ≤
          ((104 / 100 : ℝ) * (t_n : ℝ) / (q₀ : ℝ)) * (4 / 10000000000 : ℝ) :=
        mul_le_mul (he_hi q₀ hq₀) hμ₂'_scaled (div_nonneg (Finset.prod_nonneg fun q hq => by
          linarith [(hfac q (Finset.mem_of_mem_erase hq)).1]) hscale_pos.le) (by positivity)
      have hadd_eq : ((104 / 100 : ℝ) * (t_n : ℝ) / (q₀ : ℝ)) * (4 / 10000000000 : ℝ) +
          (2 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) = (2416 / 1000000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) := by
        ring
      linarith
    have hprops := binsOf_props hqs_pr ω
    have hfactor : ∀ i ∈ (ω q₀').1,
        Real.exp (η * ∑ q ∈ qs_big, if q ∣ binsOf ω i then θ q else 0) = a₂ q₀ * W₂' q₀' ω i := by
      intro i hi
      have hW₂_eq : (∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then a₂ q.1 else 1) =
          Real.exp (η * ∑ q ∈ qs_big, if q ∣ binsOf ω i then θ q else 0) := by
        have hpt : ∀ q : {q // q ∈ qs},
            (if i ∈ (ω q).1 then a₂ q.1 else 1) =
            Real.exp (if q.1 ∈ qs_big then (if q.1 ∣ binsOf ω i then η * θ q.1 else 0) else 0) := by
          intro q; dsimp only [a₂]
          have hiff := hprops.2.2.1 i q.1 (hqs_pr q.1 q.2)
          by_cases hqb : q.1 ∈ qs_big
          · by_cases hiq : i ∈ (ω q).1
            · simp [hqb, hiq, hiff.mpr ⟨q.2, hiq⟩]
            · have hnd : ¬ q.1 ∣ binsOf ω i := fun hd => hiq (hiff.mp hd).2
              simp [hqb, hiq, hnd]
          · simp [hqb]
        simp_rw [hpt, ← Real.exp_sum]
        congr 1
        rw [Finset.sum_coe_sort qs (fun q => if q ∈ qs_big then (if q ∣ binsOf ω i then η * θ q else 0) else 0),
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hqs_big_sub,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [← hW₂_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀'), ite_eq_left hi]
      congr 1
      dsimp only [W₂']
      exact prod_univ_erase_subtype q₀' (fun r => if h : r ∈ qs then
        (if i ∈ (ω ⟨r, h⟩).1 then a₂ r else 1) else 1) |> fun h => by
          refine Eq.trans ?_ (h.trans ?_)
          · refine Finset.prod_congr rfl fun q _ => by simp [q.2]
          · refine Finset.prod_congr rfl fun q _ => by simp [Finset.mem_of_mem_erase q.2]
    have hcard : (((ω q₀').1 ∩ S).card : ℝ) ≤ 2 * ((∑ i ∈ (ω q₀').1, W₂' q₀' ω i) / scale) := by
      have h1 : (((ω q₀').1 ∩ S).card : ℝ) ≤
          ∑ i ∈ (ω q₀').1 ∩ S, 2 * (W₂' q₀' ω i / scale) := by
        calc (((ω q₀').1 ∩ S).card : ℝ) = ∑ _i ∈ (ω q₀').1 ∩ S, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ (ω q₀').1 ∩ S, 2 * (W₂' q₀' ω i / scale) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_mem := Finset.mem_inter.mp hi
              have hW_ge : scale ≤ Real.exp (η * ∑ q ∈ qs_big, if q ∣ binsOf ω i then θ q else 0) := by
                dsimp only [scale]
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS i hi_mem.2).le
                  (by dsimp only [η]; norm_num))
              rw [hfactor i hi_mem.1] at hW_ge
              have hW'_nn : 0 ≤ W₂' q₀' ω i := Finset.prod_nonneg fun q _ => by
                split_ifs; exact ha₂_nn q.1 (Finset.mem_of_mem_erase q.2); norm_num
              have h2 : scale ≤ 2 * W₂' q₀' ω i :=
                hW_ge.trans (mul_le_mul_of_nonneg_right (ha₂_bounds q₀ hq₀).2 hW'_nn)
              rw [mul_div_assoc', one_le_div hscale_pos]; exact h2
      have h2 : ∑ i ∈ (ω q₀').1 ∩ S, 2 * (W₂' q₀' ω i / scale) ≤
          2 * ((∑ i ∈ (ω q₀').1, W₂' q₀' ω i) / scale) := by
        rw [Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i _ _ =>
          mul_nonneg (by norm_num) (div_nonneg (Finset.prod_nonneg fun q _ => by
            split_ifs; exact ha₂_nn q.1 (Finset.mem_of_mem_erase q.2); norm_num) hscale_pos.le)
      exact h1.trans h2
    have hnum : (2 : ℝ) * ((2416 / 1000000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ)) ≤
        (6 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) := by
      have hpos : 0 ≤ (t_n : ℝ) / (q₀ : ℝ) := by positivity
      calc (2 : ℝ) * ((2416 / 1000000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ))
        _ = (2 * (2416 / 1000000000000 : ℝ)) * ((t_n : ℝ) / (q₀ : ℝ)) := by ring
        _ ≤ (6 / 1000000000 : ℝ) * ((t_n : ℝ) / (q₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = (6 / 1000000000 : ℝ) * (t_n : ℝ) / (q₀ : ℝ) := by ring
    exact (hcard.trans (mul_le_mul_of_nonneg_left hS2q (by norm_num))).trans hnum

/-- Pointwise lower and upper bounds on `P(u) = ∏_{q ∈ qs} (if q ∣ u then p q else 1 - p q)`
for squarefree `qs`-smooth `u` with bounded `θ`-sum. -/
private lemma round1_P_bounds {n t_n M₁ : ℕ} {e : ℕ → ℕ}
    (hllZ0 : 1 ≤ Real.log (Real.log (Z0 n : ℝ)))
    (_ht_pos : (1 : ℝ) ≤ (t_n : ℝ)) (_hM1_ge2 : 2 ≤ M₁)
    (hM1_hi : (M₁ : ℝ) ≤ (905 / 1000 : ℝ) * (t_n : ℝ))
    (hp_lo_all : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (20 / 100 : ℝ) ≤ (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)))
    (hp_hi_all : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100)
    (hlam_bounds : ∀ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime,
      (20 / 100 : ℝ) ≤ (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ∧
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100)
    (hsum_inv_lo : (99 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) ≤
      ∑ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ))
    (hfib_const : (2 : ℝ) * (905 / 1000 : ℝ) * (3 : ℝ) ^ 1000 *
      Real.exp (-(27 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) ≤
      (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100))
    {u : ℕ} (hu_pos : 0 < u) (hu_sqf : Squarefree u)
    (hu_sub : ∀ q, q.Prime → q ∣ u → q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime)
    (hu_theta : ∑ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime,
        (if q ∣ u then Real.log ((q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ))) else 0) ≤
      (∑ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime,
        ((e q : ℝ) / (M₁ : ℝ)) * Real.log ((q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)))) +
      (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) :
    let qs := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
    let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
    let P_u : ℝ := ∏ q ∈ qs, if q ∣ u then p q else 1 - p q
    1 / ((u : ℝ) ^ 2 * Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ))) ≤ P_u ∧
    2 * (M₁ : ℝ) * P_u ≤ (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ) / (u : ℝ) := by
  classical
  set qs : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  set qs_big : Finset ℕ := (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime
  let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
  let θ : ℕ → ℝ := fun q => Real.log ((q : ℝ) * p q / (1 - p q))
  let μX : ℝ := ∑ q ∈ qs_big, p q * θ q
  let δX : ℝ := (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
  let P_u : ℝ := ∏ q ∈ qs, if q ∣ u then p q else 1 - p q
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hqs_ge29 : ∀ q ∈ qs, 29 ≤ q := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hqs_big_sub : qs_big ⊆ qs := fun q hq => by
    simp only [qs, qs_big, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
  have hp_pos : ∀ q ∈ qs, 0 < p q := fun q hq => by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hqs_pr q hq).pos
    nlinarith [hp_lo_all q hq]
  have hp_le_tenth : ∀ q ∈ qs, p q ≤ 1 / 10 := fun q hq => by
    have hq29 : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqs_ge29 q hq
    nlinarith [hp_hi_all q hq, hp_pos q hq]
  have hfilt : qs.filter (· ∣ u) = u.primeFactors := by
    ext q; simp only [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨hq, hd⟩ => ⟨hqs_pr q hq, hd, hu_pos.ne'⟩, fun ⟨hq, hd, _⟩ => ⟨hu_sub q hq hd, hd⟩⟩
  have hu_pos_r : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have hP_rewrite : P_u = (1 / (u : ℝ)) * (∏ q ∈ qs, (1 - p q)) *
      (∏ q ∈ qs, if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1) := by
    have hu_prod : (∏ q ∈ qs, if q ∣ u then (q : ℝ) else 1) = (u : ℝ) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hu_sqf]
    symm
    rw [one_div, mul_assoc, inv_mul_eq_iff_eq_mul₀ hu_pos_r.ne', ← hu_prod, mul_comm (∏ q ∈ qs, _),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have h1mp_ne : 1 - p q ≠ 0 := by linarith [hp_le_tenth q hq]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (hqs_pr q hq).ne_zero
    by_cases hd : q ∣ u
    · simp only [ite_eq_left hd]; field_simp [h1mp_ne, hq_ne]
    · simp [hd]
  change (1 / ((u : ℝ) ^ 2 * Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ))) ≤ P_u) ∧
    (2 * (M₁ : ℝ) * P_u ≤ (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ) / (u : ℝ))
  rw [hP_rewrite]
  constructor
  · have hprod_1mp : Real.exp (-(2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ))) ≤
        ∏ q ∈ qs, (1 - p q) := by
      have h1 : ∏ q ∈ qs, Real.exp (-(2 * p q)) ≤ ∏ q ∈ qs, (1 - p q) :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun q hq =>
          one_sub_ge_exp_neg_two_mul (hp_pos q hq).le (by linarith [hp_le_tenth q hq])
      rw [← Real.exp_sum] at h1
      have hsum_le : ∑ q ∈ qs, 2 * p q ≤ 2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hqs_pr q hq).pos
        rw [mul_one_div, le_div_iff₀ hq_pos]; linarith [hp_hi_all q hq]
      rw [Finset.sum_neg_distrib] at h1
      exact (Real.exp_le_exp.mpr (by linarith)).trans h1
    have hprod_div : 1 / (u : ℝ) ≤ ∏ q ∈ qs, if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1 := by
      have h1 : ∏ q ∈ qs, (if q ∣ u then (1 : ℝ) / (q : ℝ) else 1) ≤
          ∏ q ∈ qs, (if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1) :=
        Finset.prod_le_prod₀ (fun q _ => by
          split_ifs
          · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
          · exact zero_le_one) fun q hq => by
          split_ifs
          · have hq29 : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqs_ge29 q hq
            have h1mp_pos : 0 < 1 - p q := by linarith only [hp_le_tenth q hq]
            have h1mp_le1 : 1 - p q ≤ 1 := by linarith only [hp_pos q hq]
            calc (1 : ℝ) / (q : ℝ) ≤ 20 / 100 := by rw [div_le_iff₀ (by linarith only [hq29])]; linarith only [hq29]
              _ ≤ (q : ℝ) * p q := hp_lo_all q hq
              _ ≤ (q : ℝ) * p q / (1 - p q) := le_div_self (by linarith only [hp_lo_all q hq]) h1mp_pos h1mp_le1
          · exact le_rfl
      have heq : ∏ q ∈ qs, (if q ∣ u then (1 : ℝ) / (q : ℝ) else 1) = 1 / (u : ℝ) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt]
        simp_rw [one_div]
        rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hu_sqf]
      rwa [heq] at h1
    have hinv_nn : 0 ≤ (1 : ℝ) / (u : ℝ) := div_nonneg zero_le_one hu_pos_r.le
    have hcomb := mul_le_mul (mul_le_mul_of_nonneg_left hprod_1mp hinv_nn) hprod_div
      hinv_nn (mul_nonneg hinv_nn
        (Finset.prod_nonneg fun q hq => by linarith only [hp_le_tenth q hq]))
    have heq_lhs : 1 / ((u : ℝ) ^ 2 * Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ))) =
        (1 / (u : ℝ)) * Real.exp (-(2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ))) *
        (1 / (u : ℝ)) := by
      rw [Real.exp_neg]; field_simp [hu_pos_r.ne', (Real.exp_pos _).ne']
    rw [heq_lhs]; exact hcomb
  · obtain ⟨Csmall, hCsmall_eq, hCsmall_nn⟩ : ∃ C : ℝ, C = (3 : ℝ) ^ 1000 ∧ 0 ≤ C :=
      ⟨(3 : ℝ) ^ 1000, rfl, pow_nonneg (by norm_num) 1000⟩
    rw [← hCsmall_eq] at hfib_const
    have hsplit1 : ∏ q ∈ qs, (1 - p q) ≤ Real.exp (-∑ q ∈ qs_big, p q) := by
      have hsub_le : ∏ q ∈ qs, (1 - p q) ≤ ∏ q ∈ qs_big, (1 - p q) := by
        rw [← Finset.prod_sdiff hqs_big_sub]
        have h1 : ∏ q ∈ qs \ qs_big, (1 - p q) ≤ 1 :=
          Finset.prod_le_one₀ (fun q hq => by linarith only [hp_le_tenth q (Finset.mem_sdiff.mp hq).1])
            (fun q hq => by linarith only [hp_pos q (Finset.mem_sdiff.mp hq).1])
        have h2 : 0 ≤ ∏ q ∈ qs_big, (1 - p q) :=
          Finset.prod_nonneg fun q hq => by linarith only [hp_le_tenth q (hqs_big_sub hq)]
        nlinarith only [h1, h2]
      have hexp := prod_one_add_le_exp_sum qs_big (fun q => -p q)
        (fun q hq => by linarith only [hp_le_tenth q (hqs_big_sub hq)])
      have hsub_eq : ∏ q ∈ qs_big, (1 - p q) = ∏ q ∈ qs_big, (1 + -p q) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [← hsub_eq, Finset.sum_neg_distrib] at hexp
      exact hsub_le.trans hexp
    have hsplit2 : ∏ q ∈ qs, (if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1) ≤
        Csmall * Real.exp (μX + δX) := by
      rw [← Finset.prod_sdiff hqs_big_sub]
      have hsmall : ∏ q ∈ qs \ qs_big, (if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1) ≤
          Csmall := by
        have hle3 : ∏ q ∈ qs \ qs_big, (if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1) ≤
            ∏ _q ∈ qs \ qs_big, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun q hq => by
            split_ifs
            · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp_pos q (Finset.mem_sdiff.mp hq).1).le)
                (by linarith only [hp_le_tenth q (Finset.mem_sdiff.mp hq).1])
            · norm_num) fun q hq => by
            split_ifs
            · have hqp := hp_hi_all q (Finset.mem_sdiff.mp hq).1
              have h1mp : (9 / 10 : ℝ) ≤ 1 - p q := by linarith only [hp_le_tenth q (Finset.mem_sdiff.mp hq).1]
              rw [div_le_iff₀ (by linarith only [h1mp])]; linarith only [hqp, h1mp]
            · norm_num
        rw [Finset.prod_const] at hle3
        have hcard_le : (qs \ qs_big).card ≤ 1000 := by
          have hsub : qs \ qs_big ⊆ Finset.Icc 1 1000 := by
            intro q hq
            have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1
            have h1' := Finset.mem_Icc.mp h1.1
            have hnot2 := (Finset.mem_sdiff.mp hq).2
            rw [Finset.mem_Icc]
            refine ⟨by omega, ?_⟩
            by_contra hgt
            push Not at hgt
            exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, h1'.2⟩, h1.2⟩)
          exact (Finset.card_le_card hsub).trans (by simp)
        rw [hCsmall_eq]
        exact hle3.trans (pow_le_pow_right₀ (by norm_num) hcard_le)
      have hbig : ∏ q ∈ qs_big, (if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1) ≤
          Real.exp (μX + δX) := by
        have heq : ∏ q ∈ qs_big, (if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1) =
            Real.exp (∑ q ∈ qs_big, if q ∣ u then θ q else 0) := by
          rw [Real.exp_sum]; refine Finset.prod_congr rfl fun q hq => ?_
          split_ifs
          · dsimp only [θ]; rw [Real.exp_log (by linarith only [(hlam_bounds q hq).1])]
          · simp
        rw [heq]; exact Real.exp_le_exp.mpr hu_theta
      exact mul_le_mul hsmall hbig (Finset.prod_nonneg fun q hq => by
        split_ifs; linarith only [(hlam_bounds q hq).1]; norm_num) hCsmall_nn
    have hexp_bound : -∑ q ∈ qs_big, p q + (μX + δX) ≤
        -(27 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) := by
      have hsum_neg : ∑ q ∈ qs_big, p q * (θ q - 1) ≤
          -(297 / 1000 : ℝ) * ∑ q ∈ qs_big, (1 : ℝ) / (q : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hlo, hhi⟩ := hlam_bounds q hq
        have hq_gt : (1000 : ℝ) < (q : ℝ) := by
          exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
        have h1mp : (99 / 100 : ℝ) ≤ 1 - p q := by nlinarith only [hp_hi_all q (hqs_big_sub hq), hq_gt]
        have hml := mul_log_sub_one_le hlo hhi
        have h1mp_ne : 1 - p q ≠ 0 := by linarith only [h1mp]
        have hq_mul : (q : ℝ) * (p q * (θ q - 1)) ≤ -(297 / 1000 : ℝ) := by
          calc (q : ℝ) * (p q * (θ q - 1))
            _ = (1 - p q) * (((q : ℝ) * p q / (1 - p q)) * (θ q - 1)) := by
                field_simp [h1mp_ne]
            _ ≤ (1 - p q) * (-(30 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hml (by linarith only [h1mp])
            _ ≤ -(297 / 1000 : ℝ) := by nlinarith only [h1mp]
        rw [mul_one_div, le_div_iff₀ (by linarith only [hq_gt] : (0 : ℝ) < (q : ℝ)), mul_comm]; exact hq_mul
      have hre : -∑ q ∈ qs_big, p q + μX = ∑ q ∈ qs_big, p q * (θ q - 1) := by
        dsimp only [μX]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; ring
      dsimp only [δX]; linarith only [hsum_inv_lo, hsum_neg, hre, hllZ0]
    have hprod_comb : (∏ q ∈ qs, (1 - p q)) *
        (∏ q ∈ qs, if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1) ≤
        Csmall * Real.exp (-(27 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) := by
      have h1 := mul_le_mul hsplit1 hsplit2 (Finset.prod_nonneg fun q hq => by
        split_ifs
        · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp_pos q hq).le)
            (by linarith only [hp_le_tenth q hq])
        · norm_num) (Real.exp_pos _).le
      have h2 : Real.exp (-∑ q ∈ qs_big, p q) * (Csmall * Real.exp (μX + δX)) =
          Csmall * Real.exp (-∑ q ∈ qs_big, p q + (μX + δX)) := by
        rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) hCsmall_nn)
    have hnum_le : 2 * (M₁ : ℝ) * ((∏ q ∈ qs, (1 - p q)) *
          (∏ q ∈ qs, if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1)) ≤
        (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ) := by
      calc 2 * (M₁ : ℝ) * ((∏ q ∈ qs, (1 - p q)) *
            (∏ q ∈ qs, if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1))
        _ ≤ 2 * ((905 / 1000 : ℝ) * (t_n : ℝ)) *
              (Csmall * Real.exp (-(27 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM1_hi (by norm_num)) hprod_comb
              (mul_nonneg (Finset.prod_nonneg fun q hq => by linarith only [hp_le_tenth q hq])
                (Finset.prod_nonneg fun q hq => by
                  split_ifs
                  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp_pos q hq).le)
                      (by linarith only [hp_le_tenth q hq])
                  · norm_num)) (by positivity)
        _ = (2 * (905 / 1000 : ℝ) * Csmall *
              Real.exp (-(27 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)))) * (t_n : ℝ) := by
            rw [← mul_assoc (2 : ℝ), mul_right_comm _ (t_n : ℝ), ← mul_assoc (2 * (905 / 1000 : ℝ))]
        _ ≤ (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ) :=
            mul_le_mul_of_nonneg_right hfib_const (Nat.cast_nonneg _)
    calc 2 * (M₁ : ℝ) * ((1 / (u : ℝ)) * (∏ q ∈ qs, (1 - p q)) *
          (∏ q ∈ qs, if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1))
      _ = (2 * (M₁ : ℝ) * ((∏ q ∈ qs, (1 - p q)) *
            (∏ q ∈ qs, if q ∣ u then (q : ℝ) * p q / (1 - p q) else 1))) / (u : ℝ) := by ring
      _ ≤ (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ) / (u : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hu_pos_r.le

/-- Helper for Term 5 (per-value fiber bound on all good `u ≤ ⌊n^{12/100}⌋₊`). -/
private lemma round1_T5_bounds {n t_n M₁ : ℕ} {e : ℕ → ℕ}
    (hllZ0 : 1 ≤ Real.log (Real.log (Z0 n : ℝ)))
    (ht_pos : (1 : ℝ) ≤ (t_n : ℝ)) (hM1_ge2 : 2 ≤ M₁)
    (hM1_hi : (M₁ : ℝ) ≤ (905 / 1000 : ℝ) * (t_n : ℝ))
    (he_le_M1 : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, e q ≤ M₁)
    (hp_lo_all : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (20 / 100 : ℝ) ≤ (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)))
    (hp_hi_all : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100)
    (hlam_bounds : ∀ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime,
      (20 / 100 : ℝ) ≤ (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ∧
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100)
    (hsum_inv_lo : (99 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) ≤
      ∑ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ))
    (hT5_small : (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) *
      (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ^ 2 *
      Real.exp (2 * (235 / 100 : ℝ) *
        (∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) / (M₁ : ℝ) < 1 / 5)
    (hfib_const : (2 : ℝ) * (905 / 1000 : ℝ) * (3 : ℝ) ^ 1000 *
      Real.exp (-(27 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) ≤
      (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100)) :
    let qs := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
    let qs_big := (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime
    let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
    let θ : ℕ → ℝ := fun q => Real.log ((q : ℝ) * p q / (1 - p q))
    let μX : ℝ := ∑ q ∈ qs_big, p q * θ q
    let δX : ℝ := (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
    ∃ T5 : PackSpace M₁ qs e → ℝ,
      (∀ ω, 0 ≤ T5 ω) ∧
      ((∑ ω, T5 ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) < 1 / 5) ∧
      (∀ ω, T5 ω < 1 → ∀ u, 1 ≤ u → u ≤ ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ →
        Squarefree u → (∀ q, q.Prime → q ∣ u → q ∈ qs) →
        (∑ q ∈ qs_big, if q ∣ u then θ q else 0) ≤ μX + δX →
        (fiberCard (binsOf ω) u : ℝ) ≤
          (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ) / (u : ℝ)) := by
  classical
  set qs : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  set qs_big : Finset ℕ := (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime
  set cap : ℕ := ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊
  let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
  let θ : ℕ → ℝ := fun q => Real.log ((q : ℝ) * p q / (1 - p q))
  let μX : ℝ := ∑ q ∈ qs_big, p q * θ q
  let δX : ℝ := (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
  set GoodInt : Finset ℕ := (Finset.Icc 1 cap).filter fun u =>
    Squarefree u ∧ (∀ q, q.Prime → q ∣ u → q ∈ qs) ∧
    (∑ q ∈ qs_big, if q ∣ u then θ q else 0) ≤ μX + δX
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hqs_ge29 : ∀ q ∈ qs, 29 ≤ q := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hp_pos : ∀ q ∈ qs, 0 < p q := fun q hq => by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hqs_pr q hq).pos
    nlinarith [hp_lo_all q hq]
  have hp_le_tenth : ∀ q ∈ qs, p q ≤ 1 / 10 := fun q hq => by
    have hq29 : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqs_ge29 q hq
    nlinarith [hp_hi_all q hq, hp_pos q hq]
  let P : ℕ → ℝ := fun u => ∏ q ∈ qs, if q ∣ u then p q else 1 - p q
  have hP_pos : ∀ u, 0 < P u := fun u =>
    Finset.prod_pos fun q hq => by split_ifs; exact hp_pos q hq; linarith [hp_le_tenth q hq]
  let T5 : PackSpace M₁ qs e → ℝ := fun ω =>
    ∑ u ∈ GoodInt, ((fiberCard (binsOf ω) u : ℝ) - (M₁ : ℝ) * P u) ^ 2 / ((M₁ : ℝ) * P u) ^ 2
  refine ⟨T5, fun ω => Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _), ?_, ?_⟩
  · have hswap : (∑ ω : PackSpace M₁ qs e, T5 ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) =
        ∑ u ∈ GoodInt,
          ((∑ ω : PackSpace M₁ qs e, ((fiberCard (binsOf ω) u : ℝ) - (M₁ : ℝ) * P u) ^ 2) /
            (Fintype.card (PackSpace M₁ qs e) : ℝ)) / ((M₁ : ℝ) * P u) ^ 2 := by
      dsimp only [T5]; rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_div, div_right_comm]
    rw [hswap]
    have hterm : ∀ u ∈ GoodInt,
        ((∑ ω : PackSpace M₁ qs e, ((fiberCard (binsOf ω) u : ℝ) - (M₁ : ℝ) * P u) ^ 2) /
            (Fintype.card (PackSpace M₁ qs e) : ℝ)) / ((M₁ : ℝ) * P u) ^ 2 ≤
        (cap : ℝ) ^ 2 * Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ)) / (M₁ : ℝ) := by
      intro u hu
      have hu_mem := Finset.mem_filter.mp hu
      have hu_pos : 0 < u := by have := (Finset.mem_Icc.mp hu_mem.1).1; omega
      have hu_le : (u : ℝ) ≤ (cap : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hu_mem.1).2
      let a_u : ℕ → ℝ := fun q => if q ∣ u then 1 else 0
      let b_u : ℕ → ℝ := fun q => if q ∣ u then 0 else 1
      have hvar := avg_prodWeight_variance_le hM1_ge2 he_le_M1 a_u b_u
        (fun q _ => by dsimp only [a_u]; split_ifs <;> norm_num)
        (fun q _ => by dsimp only [b_u]; split_ifs <;> norm_num)
        (Finset.univ : Finset (Fin M₁))
      simp only [Finset.card_univ, Fintype.card_fin] at hvar
      have hfib_eq : ∀ ω : PackSpace M₁ qs e,
          (fiberCard (binsOf ω) u : ℝ) = ∑ i : Fin M₁,
            ∏ q : {q // q ∈ qs}, if i ∈ (ω q).1 then a_u q.1 else b_u q.1 := by
        intro ω; dsimp only [fiberCard]; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ((if binsOf ω i = u then 1 else 0 : ℕ) : ℝ) = if binsOf ω i = u then 1 else 0 := by
          split_ifs <;> simp
        rw [h1]; exact binsOf_eq_iff_indicator hqs_pr ω i hu_pos hu_mem.2.1 hu_mem.2.2.1
      have hμ_eq : ∏ q ∈ qs, (b_u q + ((e q : ℝ) / (M₁ : ℝ)) * (a_u q - b_u q)) = P u :=
        Finset.prod_congr rfl fun q _ => by dsimp only [a_u, b_u, p]; split_ifs <;> ring
      have hμ2_eq : ∏ q ∈ qs, ((b_u q) ^ 2 + ((e q : ℝ) / (M₁ : ℝ)) * ((a_u q) ^ 2 - (b_u q) ^ 2)) =
          P u := Finset.prod_congr rfl fun q _ => by dsimp only [a_u, b_u, p]; split_ifs <;> ring
      simp_rw [← hfib_eq, hμ_eq, hμ2_eq] at hvar
      have hMP_pos : 0 < (M₁ : ℝ) * P u := mul_pos hM1_pos (hP_pos u)
      have h1 : ((∑ ω : PackSpace M₁ qs e, ((fiberCard (binsOf ω) u : ℝ) - (M₁ : ℝ) * P u) ^ 2) /
            (Fintype.card (PackSpace M₁ qs e) : ℝ)) / ((M₁ : ℝ) * P u) ^ 2 ≤
          1 / ((M₁ : ℝ) * P u) := by
        calc _ ≤ ((M₁ : ℝ) * P u) / ((M₁ : ℝ) * P u) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
          _ = 1 / ((M₁ : ℝ) * P u) := by rw [sq]; field_simp [hMP_pos.ne']
      obtain ⟨hPlb, _⟩ := round1_P_bounds hllZ0 ht_pos hM1_ge2 hM1_hi hp_lo_all hp_hi_all hlam_bounds
        hsum_inv_lo hfib_const hu_pos hu_mem.2.1 hu_mem.2.2.1 hu_mem.2.2.2
      have h2 : 1 / ((M₁ : ℝ) * P u) ≤
          (u : ℝ) ^ 2 * Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ)) / (M₁ : ℝ) := by
        rw [div_le_div_iff₀ hMP_pos hM1_pos, one_mul]
        have hu_pos_r : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
        have hpos_den : (0 : ℝ) < (u : ℝ) ^ 2 *
            Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ)) := by positivity
        have h3 := mul_le_mul_of_nonneg_left hPlb (mul_pos hM1_pos hpos_den).le
        have hcancel : (M₁ : ℝ) * ((u : ℝ) ^ 2 * Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ))) *
            (1 / ((u : ℝ) ^ 2 * Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ)))) = (M₁ : ℝ) := by
          field_simp [hpos_den.ne']
        linarith
      exact (h1.trans h2).trans (by gcongr)
    have hcard_le : (GoodInt.card : ℝ) ≤ (cap : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    calc _ ≤ ∑ _u ∈ GoodInt,
          (cap : ℝ) ^ 2 * Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ)) / (M₁ : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (GoodInt.card : ℝ) * ((cap : ℝ) ^ 2 *
            Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ)) / (M₁ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cap : ℝ) * ((cap : ℝ) ^ 2 *
            Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ)) / (M₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le
            (div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hM1_pos.le)
      _ = (cap : ℝ) * (cap : ℝ) ^ 2 *
            Real.exp (2 * (235 / 100 : ℝ) * ∑ q ∈ qs, (1 : ℝ) / (q : ℝ)) / (M₁ : ℝ) := by ring
      _ < 1 / 5 := hT5_small
  · intro ω hT5 u hu1 hucap hu_sqf hu_sub hu_theta
    have hu_mem : u ∈ GoodInt := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hu1, hucap⟩, hu_sqf, hu_sub, hu_theta⟩
    have hMP_pos : 0 < (M₁ : ℝ) * P u := mul_pos hM1_pos (hP_pos u)
    have hterm_lt : ((fiberCard (binsOf ω) u : ℝ) - (M₁ : ℝ) * P u) ^ 2 / ((M₁ : ℝ) * P u) ^ 2 < 1 :=
      (Finset.single_le_sum (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) hu_mem).trans_lt hT5
    have habs := sq_lt_sq.mp ((div_lt_one (sq_pos_of_pos hMP_pos)).mp hterm_lt)
    rw [abs_of_pos hMP_pos] at habs
    have h2MP : (fiberCard (binsOf ω) u : ℝ) ≤ 2 * (M₁ : ℝ) * P u := by
      linarith [lt_of_le_of_lt (le_abs_self _) habs]
    obtain ⟨_, hPub⟩ := round1_P_bounds hllZ0 ht_pos hM1_ge2 hM1_hi hp_lo_all hp_hi_all hlam_bounds
      hsum_inv_lo hfib_const (by omega) hu_sqf hu_sub hu_theta
    exact h2MP.trans hPub

/-- Deterministic Stage A existence on `PackSpace M₁ qs e` combining Terms 1–5. -/
private lemma round1_packSpace_exists_of_bounds {n t_n M₁ : ℕ} {e : ℕ → ℕ}
    (hZ0 : 1000 < Z0 n)
    (hlogZ0 : 1 ≤ Real.log (Z0 n : ℝ))
    (hllZ0 : 1 ≤ Real.log (Real.log (Z0 n : ℝ)))
    (ht_pos : (1 : ℝ) ≤ (t_n : ℝ)) (hM1_ge2 : 2 ≤ M₁)
    (hM1_lo : (444 / 1000 : ℝ) * (t_n : ℝ) ≤ (M₁ : ℝ))
    (hM1_hi : (M₁ : ℝ) ≤ (905 / 1000 : ℝ) * (t_n : ℝ))
    (he_lo : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (199 / 1000 : ℝ) * (t_n : ℝ) / (q : ℝ) ≤ (e q : ℝ))
    (he_hi : ∀ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
      (e q : ℝ) ≤ (104 / 100 : ℝ) * (t_n : ℝ) / (q : ℝ))
    (he_hi_big : ∀ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime,
      (e q : ℝ) ≤ (1002 / 1000 : ℝ) * (t_n : ℝ) / (q : ℝ))
    (hsum_log_div : ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) ≤
      (1025 / 1000 : ℝ) * Real.log (Z0 n : ℝ))
    (hsum_inv_lo : (99 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) ≤
      ∑ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ))
    (hsum_inv_hi : ∑ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      (105 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)))
    (hcap_ge : (Z0 n) ^ 30 ≤ ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊)
    (hcap_le_pow : Real.log (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ≤ 31 * Real.log (Z0 n : ℝ))
    (hT1_small : (M₁ : ℝ) / (((1 / 1000000000 : ℝ) * (t_n : ℝ)) ^ 2) < 1 / 5)
    (hT2_small : (Z0 n : ℝ) * ((104 / 100 : ℝ) * (Z0 n : ℝ)) /
      (((1 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) < 1 / 5)
    (hT3_small : (905000000 : ℝ) * Real.exp (-(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) < 1 / 5)
    (hμ2_small : Real.exp (-(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) ≤ 1 / 5000000000)
    (hT4_small : (Z0 n : ℝ) * (2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) /
      (((2 / 1000000000 : ℝ) ^ 2) * (t_n : ℝ)) < 1 / 5)
    (hT5_small : (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) *
      (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ^ 2 *
      Real.exp (2 * (235 / 100 : ℝ) *
        (∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) / (M₁ : ℝ) < 1 / 5)
    (hfib_const : (2 : ℝ) * (905 / 1000 : ℝ) * (3 : ℝ) ^ 1000 *
      Real.exp (-(27 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) ≤
      (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100)) :
    let qs := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
    ∃ (ω : PackSpace M₁ qs e) (Good : Finset (Fin M₁)),
      let Bad := Finset.univ \ Good
      (Bad.card : ℝ) ≤ (3 / 1000000000 : ℝ) * (t_n : ℝ) ∧
      (∑ i ∈ Bad, Real.log (binsOf ω i : ℝ)) ≤
        (91 / 1000000000 : ℝ) * (t_n : ℝ) * Real.log (Z0 n : ℝ) ∧
      (∀ q (hq : q ∈ qs), (((ω ⟨q, hq⟩).1 ∩ Bad).card : ℝ) ≤
        (1 / 100000000 : ℝ) * (t_n : ℝ) / (q : ℝ)) ∧
      (∀ i ∈ Good, 1 ≤ binsOf ω i ∧ binsOf ω i ≤ ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ ∧
        Squarefree (binsOf ω i) ∧ (∀ r, r.Prime → r ∣ binsOf ω i → r ∈ qs)) ∧
      (∀ a, 1 ≤ a → ((Good.filter fun i => binsOf ω i = a).card : ℝ) ≤
        (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ) / (a : ℝ)) := by
  classical
  set qs : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  set qs_big : Finset ℕ := (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime
  set cap : ℕ := ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hqs_ge29 : ∀ q ∈ qs, 29 ≤ q := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hqs_big_sub : qs_big ⊆ qs := fun q hq => by
    simp only [qs, qs_big, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hp_hi_all : ∀ q ∈ qs, (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100 := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hqs_pr q hq).pos
    have hq_mul : (q : ℝ) * (e q : ℝ) ≤ (104 / 100 : ℝ) * (t_n : ℝ) := by
      have := mul_le_mul_of_nonneg_left (he_hi q hq) hq_pos.le
      rwa [mul_div_cancel₀ _ hq_pos.ne'] at this
    rw [mul_div_assoc', div_le_iff₀ hM1_pos]; nlinarith
  have hp_lo_all : ∀ q ∈ qs, (20 / 100 : ℝ) ≤ (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hqs_pr q hq).pos
    have hq_mul : (199 / 1000 : ℝ) * (t_n : ℝ) ≤ (q : ℝ) * (e q : ℝ) := by
      have := mul_le_mul_of_nonneg_left (he_lo q hq) hq_pos.le
      rwa [mul_div_cancel₀ _ hq_pos.ne'] at this
    rw [mul_div_assoc', le_div_iff₀ hM1_pos]; nlinarith
  have he_le_M1 : ∀ q ∈ qs, e q ≤ M₁ := by
    intro q hq
    have hq29 : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqs_ge29 q hq
    have hle : (e q : ℝ) / (M₁ : ℝ) ≤ 1 := by
      nlinarith [hp_hi_all q hq, div_nonneg (Nat.cast_nonneg (e q)) hM1_pos.le]
    rw [div_le_one hM1_pos] at hle
    exact_mod_cast hle
  have hlam_bounds : ∀ q ∈ qs_big,
      (20 / 100 : ℝ) ≤ (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ∧
      (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) / (1 - (e q : ℝ) / (M₁ : ℝ)) ≤ 235 / 100 := by
    intro q hq
    have hq_qs := hqs_big_sub hq
    have hq_gt : (1000 : ℝ) < (q : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hp_nn : 0 ≤ (e q : ℝ) / (M₁ : ℝ) := div_nonneg (Nat.cast_nonneg _) hM1_pos.le
    have h1mp : (99 / 100 : ℝ) ≤ 1 - (e q : ℝ) / (M₁ : ℝ) := by nlinarith [hp_hi_all q hq_qs]
    constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith [hp_lo_all q hq_qs]
    · rw [div_le_iff₀ (by linarith)]
      have hq_mul : (q : ℝ) * (e q : ℝ) ≤ (1002 / 1000 : ℝ) * (t_n : ℝ) := by
        have := mul_le_mul_of_nonneg_left (he_hi_big q hq) hq_pos.le
        rwa [mul_div_cancel₀ _ hq_pos.ne'] at this
      have hqp : (q : ℝ) * ((e q : ℝ) / (M₁ : ℝ)) ≤ 226 / 100 := by
        rw [mul_div_assoc', div_le_iff₀ hM1_pos]; nlinarith
      nlinarith
  have hne : Nonempty (PackSpace M₁ qs e) :=
    ⟨fun q => ⟨(kSubsets_nonempty (he_le_M1 q.1 q.2)).choose,
      (kSubsets_nonempty (he_le_M1 q.1 q.2)).choose_spec⟩⟩
  obtain ⟨T1, hT1_nn, hT1_avg, h1_ext⟩ :=
    round1_T1_bounds hZ0 hlogZ0 ht_pos hM1_ge2 hM1_lo hM1_hi he_hi he_le_M1
      hsum_log_div hcap_ge hT1_small
  obtain ⟨T2, hT2_nn, hT2_avg, h2_ext⟩ :=
    round1_T2_bounds hZ0 hlogZ0 ht_pos hM1_ge2 hM1_lo he_hi he_le_M1
      hsum_log_div hcap_ge hT2_small
  obtain ⟨T3, hT3_nn, hT3_avg, h3_ext⟩ :=
    round1_T3_bounds hllZ0 ht_pos hM1_ge2 hM1_hi he_le_M1
      hp_hi_all hlam_bounds hsum_inv_hi hT3_small
  obtain ⟨T4, hT4_nn, hT4_avg, h4_ext⟩ :=
    round1_T4_bounds hllZ0 ht_pos hM1_ge2 he_hi he_le_M1
      hp_hi_all hlam_bounds hsum_inv_hi hμ2_small hT4_small
  obtain ⟨T5, hT5_nn, hT5_avg, h5_ext⟩ :=
    round1_T5_bounds hllZ0 ht_pos hM1_ge2 hM1_hi he_le_M1
      hp_lo_all hp_hi_all hlam_bounds hsum_inv_lo hT5_small hfib_const
  let Ttot : PackSpace M₁ qs e → ℝ := fun ω => T1 ω + T2 ω + T3 ω + T4 ω + T5 ω
  have hTtot_avg : (∑ ω, Ttot ω) / (Fintype.card (PackSpace M₁ qs e) : ℝ) < 1 := by
    dsimp only [Ttot]; simp only [Finset.sum_add_distrib, add_div]
    linarith only [hT1_avg, hT2_avg, hT3_avg, hT4_avg, hT5_avg]
  obtain ⟨ω, hω⟩ := exists_of_avg_lt_one Ttot hTtot_avg
  have hT1 : T1 ω < 1 := by dsimp only [Ttot] at hω; linarith only [hω, hT2_nn ω, hT3_nn ω, hT4_nn ω, hT5_nn ω]
  have hT2 : T2 ω < 1 := by dsimp only [Ttot] at hω; linarith only [hω, hT1_nn ω, hT3_nn ω, hT4_nn ω, hT5_nn ω]
  have hT3 : T3 ω < 1 := by dsimp only [Ttot] at hω; linarith only [hω, hT1_nn ω, hT2_nn ω, hT4_nn ω, hT5_nn ω]
  have hT4 : T4 ω < 1 := by dsimp only [Ttot] at hω; linarith only [hω, hT1_nn ω, hT2_nn ω, hT3_nn ω, hT5_nn ω]
  have hT5 : T5 ω < 1 := by dsimp only [Ttot] at hω; linarith only [hω, hT1_nn ω, hT2_nn ω, hT3_nn ω, hT4_nn ω]
  set Bad₁ : Finset (Fin M₁) := Finset.univ.filter fun i => cap < binsOf ω i
  let p : ℕ → ℝ := fun q => (e q : ℝ) / (M₁ : ℝ)
  let θ : ℕ → ℝ := fun q => Real.log ((q : ℝ) * p q / (1 - p q))
  let μX : ℝ := ∑ q ∈ qs_big, p q * θ q
  let δX : ℝ := (2 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))
  set Bad₂ : Finset (Fin M₁) := Finset.univ.filter fun i =>
    μX + δX < ∑ q ∈ qs_big, if q ∣ binsOf ω i then θ q else 0
  have hBad₁_prop : ∀ i ∈ Bad₁, cap < binsOf ω i :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  have hBad₂_prop : ∀ i ∈ Bad₂, μX + δX < ∑ q ∈ qs_big, if q ∣ binsOf ω i then θ q else 0 :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  obtain ⟨hB1_card, hB1_log⟩ := h1_ext ω hT1 Bad₁ hBad₁_prop
  have hB1_q := h2_ext ω hT2 Bad₁ hBad₁_prop
  have hB2_card := h3_ext ω hT3 Bad₂ hBad₂_prop
  have hB2_q := h4_ext ω hT4 Bad₂ hBad₂_prop
  have h5_fib := h5_ext ω hT5
  set Good : Finset (Fin M₁) := Finset.univ \ (Bad₁ ∪ Bad₂)
  have hBad_eq : Finset.univ \ Good = Bad₁ ∪ Bad₂ := by
    ext i; simp only [Good, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  have hprops := binsOf_props hqs_pr ω
  refine ⟨ω, Good, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBad_eq]
    have hcu : ((Bad₁ ∪ Bad₂).card : ℝ) ≤ (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Bad₁ Bad₂
    linarith only [hcu, hB1_card, hB2_card]
  · rw [hBad_eq]
    have hsplit : ∑ i ∈ Bad₁ ∪ Bad₂, Real.log (binsOf ω i : ℝ) =
        (∑ i ∈ Bad₁, Real.log (binsOf ω i : ℝ)) +
        ∑ i ∈ Bad₂ \ Bad₁, Real.log (binsOf ω i : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
    rw [hsplit]
    have hB2_log : ∑ i ∈ Bad₂ \ Bad₁, Real.log (binsOf ω i : ℝ) ≤
        (31 / 1000000000 : ℝ) * (t_n : ℝ) * Real.log (Z0 n : ℝ) := by
      have hpt : ∀ i ∈ Bad₂ \ Bad₁, Real.log (binsOf ω i : ℝ) ≤ 31 * Real.log (Z0 n : ℝ) := by
        intro i hi
        have hnot1 : i ∉ Bad₁ := (Finset.mem_sdiff.mp hi).2
        have hle_cap : binsOf ω i ≤ cap := by
          by_contra hlt; push Not at hlt
          exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        exact (Real.log_le_log (by exact_mod_cast hprops.1 i) (by exact_mod_cast hle_cap)).trans hcap_le_pow
      have hcard_sdiff : ((Bad₂ \ Bad₁).card : ℝ) ≤ (Bad₂.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have h31_nn : 0 ≤ 31 * Real.log (Z0 n : ℝ) := by linarith only [hlogZ0]
      calc ∑ i ∈ Bad₂ \ Bad₁, Real.log (binsOf ω i : ℝ)
        _ ≤ ∑ _i ∈ Bad₂ \ Bad₁, 31 * Real.log (Z0 n : ℝ) := Finset.sum_le_sum hpt
        _ = ((Bad₂ \ Bad₁).card : ℝ) * (31 * Real.log (Z0 n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Bad₂.card : ℝ) * (31 * Real.log (Z0 n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_sdiff h31_nn
        _ ≤ ((1 / 1000000000 : ℝ) * (t_n : ℝ)) * (31 * Real.log (Z0 n : ℝ)) :=
            mul_le_mul_of_nonneg_right hB2_card h31_nn
        _ = (31 / 1000000000 : ℝ) * (t_n : ℝ) * Real.log (Z0 n : ℝ) := by ring
    have hmul_nn : 0 ≤ (t_n : ℝ) * Real.log (Z0 n : ℝ) := by nlinarith only [ht_pos, hlogZ0]
    linarith only [hB1_log, hB2_log, hmul_nn]
  · intro q hq
    rw [hBad_eq, Finset.inter_union_distrib_left]
    have hcu : (((ω ⟨q, hq⟩).1 ∩ Bad₁ ∪ (ω ⟨q, hq⟩).1 ∩ Bad₂).card : ℝ) ≤
        (((ω ⟨q, hq⟩).1 ∩ Bad₁).card : ℝ) + (((ω ⟨q, hq⟩).1 ∩ Bad₂).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hsum_q : (4 / 1000000000 : ℝ) * (t_n : ℝ) / (q : ℝ) +
        (6 / 1000000000 : ℝ) * (t_n : ℝ) / (q : ℝ) = (1 / 100000000 : ℝ) * (t_n : ℝ) / (q : ℝ) := by
      ring
    linarith only [hcu, hB1_q q hq, hB2_q q hq, hsum_q]
  · intro i hi
    have hnotu : i ∉ Bad₁ ∪ Bad₂ := (Finset.mem_sdiff.mp hi).2
    have hnot1 : i ∉ Bad₁ := fun h => hnotu (Finset.mem_union_left _ h)
    have hle_cap : binsOf ω i ≤ cap := by
      by_contra hlt; push Not at hlt
      exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    exact ⟨hprops.1 i, hle_cap, hprops.2.1 i, fun r hr hrd => ((hprops.2.2.1 i r hr).mp hrd).1⟩
  · intro a ha
    by_cases hex : ∃ i ∈ Good, binsOf ω i = a
    · obtain ⟨i₀, hi₀, heq⟩ := hex
      have hnotu : i₀ ∉ Bad₁ ∪ Bad₂ := (Finset.mem_sdiff.mp hi₀).2
      have hnot1 : i₀ ∉ Bad₁ := fun h => hnotu (Finset.mem_union_left _ h)
      have hnot2 : i₀ ∉ Bad₂ := fun h => hnotu (Finset.mem_union_right _ h)
      have hle_cap : a ≤ cap := by
        by_contra hlt; push Not at hlt
        exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, heq.symm ▸ hlt⟩)
      have hth_le : ∑ q ∈ qs_big, (if q ∣ a then θ q else 0) ≤ μX + δX := by
        by_contra hlt; push Not at hlt
        exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, heq.symm ▸ hlt⟩)
      have hsub : Good.filter (fun i => binsOf ω i = a) ⊆ Finset.univ.filter (fun i => binsOf ω i = a) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hle : ((Good.filter fun i => binsOf ω i = a).card : ℝ) ≤ (fiberCard (binsOf ω) a : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (h5_fib a ha hle_cap (heq ▸ hprops.2.1 i₀)
        (fun q hq hd => ((hprops.2.2.1 i₀ q hq).mp (heq.symm ▸ hd)).1) hth_le)
    · push Not at hex
      have hemp : Good.filter (fun i => binsOf ω i = a) = ∅ :=
        Finset.filter_eq_empty_iff.mpr hex
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by
        have h1 : 1 ≤ n := by
          by_contra hn0; push Not at hn0
          have : n = 0 := by omega
          subst this; simp [Z0] at hZ0
        exact_mod_cast h1)) _) (by linarith only [ht_pos])) (Nat.cast_nonneg _)

/-- Convert any `Finset ℕ` into a strictly increasing `List ℕ` with the same elements, product,
and real sum. -/
private lemma finset_to_sorted_list_props (S : Finset ℕ) :
    let l : List ℕ := List.ofFn (S.orderEmbOfFin rfl)
    l.Pairwise (· < ·) ∧
    (∀ x, x ∈ l ↔ x ∈ S) ∧
    (∀ f : ℕ → ℕ, (l.map f).prod = ∏ x ∈ S, f x) ∧
    (∀ f : ℕ → ℝ, (l.map f).sum = ∑ x ∈ S, f x) := by
  intro l
  have hrange : Set.range (S.orderEmbOfFin rfl) = (S : Set ℕ) :=
    Finset.range_orderEmbOfFin S rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact List.pairwise_ofFn.mpr fun i j hij => (S.orderEmbOfFin rfl).strictMono hij
  · intro x
    simp only [l, List.mem_ofFn]
    change x ∈ Set.range (S.orderEmbOfFin rfl) ↔ x ∈ S
    rw [hrange]
    exact Finset.mem_coe
  · intro f
    change ((List.ofFn (S.orderEmbOfFin rfl)).map f).prod = ∏ x ∈ S, f x
    rw [List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_bij (fun i _ => S.orderEmbOfFin rfl i)
      (fun i _ => Finset.orderEmbOfFin_mem S rfl i)
      (fun a _ b _ h => (S.orderEmbOfFin rfl).injective h) ?_ (fun _ _ => rfl)
    intro x hx
    have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [hrange]; exact hx
    rcases hmem with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · intro f
    change ((List.ofFn (S.orderEmbOfFin rfl)).map f).sum = ∑ x ∈ S, f x
    rw [List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_bij (fun i _ => S.orderEmbOfFin rfl i)
      (fun i _ => Finset.orderEmbOfFin_mem S rfl i)
      (fun a _ b _ h => (S.orderEmbOfFin rfl).injective h) ?_ (fun _ _ => rfl)
    intro x hx
    have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [hrange]; exact hx
    rcases hmem with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ _, rfl⟩

/-- Two-sided real power bounds from `microShell x = k`. -/
private lemma microShell_rpow_bounds {x k : ℕ} (hx : 1 ≤ x) (h : microShell x = k) :
    (2 : ℝ) ^ ((k : ℝ) / 20) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * (2 : ℝ) ^ ((k : ℝ) / 20) := by
  have hx20 : x ^ 20 ≠ 0 := pow_ne_zero 20 (by omega)
  have hloN : 2 ^ k ≤ x ^ 20 := by rw [← h]; exact Nat.pow_log_le_self 2 hx20
  have hhiN : x ^ 20 < 2 ^ (k + 1) := by rw [← h]; exact Nat.lt_pow_succ_log_self (by decide) _
  have hloR : (2 : ℝ) ^ (k : ℝ) ≤ ((x : ℝ) ^ (20 : ℝ)) := by
    rw [Real.rpow_natCast, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hloN
  have hhiR : ((x : ℝ) ^ (20 : ℝ)) ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hhiN.le
  have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
  constructor
  · have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hloR (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hx_nn] at hr
    have h1 : (20 : ℝ) * (1 / 20 : ℝ) = 1 := by norm_num
    have h2 : (k : ℝ) * (1 / 20 : ℝ) = (k : ℝ) / 20 := by ring
    rw [h1, Real.rpow_one, h2] at hr
    exact hr
  · have hr := Real.rpow_le_rpow (Real.rpow_nonneg hx_nn _) hhiR (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_mul hx_nn, ← Real.rpow_mul (by norm_num)] at hr
    have h1 : (20 : ℝ) * (1 / 20 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one] at hr
    have hstep : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ)) ≤ 2 * (2 : ℝ) ^ ((k : ℝ) / 20) := by
      have hexp : ((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) = (k : ℝ) / 20 + (1 / 20 : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_add (by norm_num), mul_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
      calc (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact hr.trans hstep

/-- Eventual pointwise upper bounds on `v_p(choose (2n) n * ∏ U)` for all primes `p ∈ [29, 2 * Z n]`. -/
private lemma e_upper_bounds_eventually {c : ℝ} {t : ℕ → ℕ} (hc : 0 < c) (hc_le : c ≤ 1)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop,
      (c / 2) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) ∧
      (t n : ℝ) ≤ (101 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ∧
      (t n ≤ n) ∧
      ∀ (U : Finset ℕ), U ⊆ Finset.Ioc (2 * n) (2 * n + t n) →
        (∀ p, p.Prime → 29 ≤ p → p ≤ 2 * Z n →
          ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ≤
            (104 / 100 : ℝ) * (t n : ℝ) / (p : ℝ)) ∧
        (∀ p, p.Prime → 1000 < p → p ≤ 2 * Z n →
          ((Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p : ℝ) ≤
            (1002 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ)) := by
  have ht_lo : ∀ᶠ n : ℕ in atTop, (c / 2) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) := by
    filter_upwards [ht.eventually (lt_mem_nhds (by linarith : c / 2 < c)),
      eventually_gt_atTop 1] with n hn hn1
    have hden : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn1))
    exact ((lt_div_iff₀ hden).mp hn).le
  have ht_hi : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ (101 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : c < 101 / 100)),
      eventually_gt_atTop 1] with n hn hn1
    have hden : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn1))
    exact ((div_lt_iff₀ hden).mp hn).le
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall_err : Tendsto (fun n : ℕ =>
      (Real.log (3 * (n : ℝ)) / (n : ℝ) ^ ((47 : ℝ) / 100)) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((47 : ℝ) / 100)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 47 / 100)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun n : ℕ => Real.log (3 * (n : ℝ)) / (3 * (n : ℝ)) ^ ((47 : ℝ) / 100))
        atTop (𝓝 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    have h3 := (h2.const_mul ((3 : ℝ) ^ ((47 : ℝ) / 100))).pow 2
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0)] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.mul_rpow (by norm_num) hn_pos.le]
    have hne : (3 : ℝ) ^ ((47 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hmul : (3 : ℝ) ^ ((47 : ℝ) / 100) *
        (Real.log (3 * (n : ℝ)) / ((3 : ℝ) ^ ((47 : ℝ) / 100) * (n : ℝ) ^ ((47 : ℝ) / 100))) =
        Real.log (3 * (n : ℝ)) / (n : ℝ) ^ ((47 : ℝ) / 100) := by
      field_simp [hne]
    rw [hmul]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hthresh : (0 : ℝ) < (c / 4000) * Real.log 2 / 2 := by positivity
  filter_upwards [ht_lo, ht_hi, eventually_ge_atTop 10,
    hlog_top.eventually (eventually_ge_atTop (2 : ℝ)),
    hsmall_err.eventually (gt_mem_nhds hthresh)] with n htlo hthi hn hlog2 herr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog2]
  have ht_le_n : t n ≤ n := by
    have h1 : (t n : ℝ) ≤ (n : ℝ) := by
      have : (101 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (n : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ hlog_pos]; nlinarith
      linarith
    exact_mod_cast h1
  refine ⟨htlo, hthi, ht_le_n, fun U hU => ?_⟩
  have h2err : ∀ p : ℕ, 29 ≤ p → p ≤ 2 * Z n →
      2 * (Nat.log p (2 * n + t n) : ℝ) ≤ (1 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) := by
    intro p hp29 hpZ
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ p))
    have h3n_ge : (2 * n + t n : ℕ) ≤ 3 * n := by omega
    have hlog3n : Real.log ((2 * n + t n : ℕ) : ℝ) ≤ Real.log (3 * (n : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * n + t n)) (by exact_mod_cast h3n_ge)
    have hnat_log : (Nat.log p (2 * n + t n) : ℝ) ≤ Real.log (3 * (n : ℝ)) / Real.log 2 :=
      (nat_log_le_real_log_div (by omega) (by omega)).trans
        (div_le_div₀ (Real.log_nonneg (by linarith only [hn_ge10])) hlog3n hlog2_pos hlogp_ge)
    have hp_le : (p : ℝ) ≤ 2 * (n : ℝ) ^ ((6 : ℝ) / 100) := by
      have h1 : (p : ℝ) ≤ 2 * (Z n : ℝ) := by exact_mod_cast hpZ
      have h2 : (Z n : ℝ) ≤ (n : ℝ) ^ ((6 : ℝ) / 100) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
      linarith
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log (3 * (n : ℝ)) :=
      Real.log_le_log hn_pos (by linarith)
    have hpow_split : (n : ℝ) ^ ((6 : ℝ) / 100) * ((n : ℝ) ^ ((47 : ℝ) / 100)) ^ 2 = (n : ℝ) := by
      rw [sq, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
    have hpow47_pos : 0 < (n : ℝ) ^ ((47 : ℝ) / 100) := Real.rpow_pos_of_pos hn_pos _
    have hsq_le : (Real.log (3 * (n : ℝ))) ^ 2 ≤
        ((c / 4000) * Real.log 2 / 2) * ((n : ℝ) ^ ((47 : ℝ) / 100)) ^ 2 := by
      rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hpow47_pos)] at herr
      exact herr.le
    have hmain : 2 * (Real.log (3 * (n : ℝ)) / Real.log 2) * (p : ℝ) ≤ (1 / 1000 : ℝ) * (t n : ℝ) := by
      have hstep1 : 2 * (Real.log (3 * (n : ℝ)) / Real.log 2) * (p : ℝ) ≤
          4 * (n : ℝ) ^ ((6 : ℝ) / 100) * (Real.log (3 * (n : ℝ)) / Real.log 2) := by
        have hnn : 0 ≤ 2 * (Real.log (3 * (n : ℝ)) / Real.log 2) :=
          mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by linarith only [hn_ge10])) hlog2_pos.le)
        calc 2 * (Real.log (3 * (n : ℝ)) / Real.log 2) * (p : ℝ)
          _ ≤ 2 * (Real.log (3 * (n : ℝ)) / Real.log 2) * (2 * (n : ℝ) ^ ((6 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_left hp_le hnn
          _ = 4 * (n : ℝ) ^ ((6 : ℝ) / 100) * (Real.log (3 * (n : ℝ)) / Real.log 2) := by ring
      have hstep2 : 4 * (n : ℝ) ^ ((6 : ℝ) / 100) * (Real.log (3 * (n : ℝ)) / Real.log 2) ≤
          (1 / 1000 : ℝ) * ((c / 2) * ((n : ℝ) / Real.log (n : ℝ))) := by
        have hcross : 4 * (n : ℝ) ^ ((6 : ℝ) / 100) * Real.log (3 * (n : ℝ)) * Real.log (n : ℝ) ≤
            (c / 2000) * (n : ℝ) * Real.log 2 := by
          calc 4 * (n : ℝ) ^ ((6 : ℝ) / 100) * Real.log (3 * (n : ℝ)) * Real.log (n : ℝ)
            _ ≤ 4 * (n : ℝ) ^ ((6 : ℝ) / 100) * (Real.log (3 * (n : ℝ))) ^ 2 := by
                rw [sq]
                have hnn : 0 ≤ 4 * (n : ℝ) ^ ((6 : ℝ) / 100) * Real.log (3 * (n : ℝ)) :=
                  mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _))
                    (Real.log_nonneg (by linarith only [hn_ge10]))
                nlinarith only [hnn, hlogn_le]
            _ ≤ 4 * (n : ℝ) ^ ((6 : ℝ) / 100) *
                  (((c / 4000) * Real.log 2 / 2) * ((n : ℝ) ^ ((47 : ℝ) / 100)) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _))
            _ = (c / 2000) * ((n : ℝ) ^ ((6 : ℝ) / 100) * ((n : ℝ) ^ ((47 : ℝ) / 100)) ^ 2) * Real.log 2 := by
                ring
            _ = (c / 2000) * (n : ℝ) * Real.log 2 := by rw [hpow_split]
        have haux : 4 * (n : ℝ) ^ ((6 : ℝ) / 100) * (Real.log (3 * (n : ℝ)) / Real.log 2) ≤
            (c / 2000) * (n : ℝ) / Real.log (n : ℝ) := by
          rw [le_div_iff₀ hlog_pos]
          calc 4 * (n : ℝ) ^ ((6 : ℝ) / 100) * (Real.log (3 * (n : ℝ)) / Real.log 2) * Real.log (n : ℝ)
            _ = (4 * (n : ℝ) ^ ((6 : ℝ) / 100) * Real.log (3 * (n : ℝ)) * Real.log (n : ℝ)) / Real.log 2 := by
                ring
            _ ≤ ((c / 2000) * (n : ℝ) * Real.log 2) / Real.log 2 :=
                div_le_div_of_nonneg_right hcross hlog2_pos.le
            _ = (c / 2000) * (n : ℝ) := by field_simp [hlog2_pos.ne']
        have hrew : (1 / 1000 : ℝ) * ((c / 2) * ((n : ℝ) / Real.log (n : ℝ))) =
            (c / 2000) * (n : ℝ) / Real.log (n : ℝ) := by ring
        linarith only [haux, hrew]
      have hstep3 : (1 / 1000 : ℝ) * ((c / 2) * ((n : ℝ) / Real.log (n : ℝ))) ≤ (1 / 1000 : ℝ) * (t n : ℝ) :=
        mul_le_mul_of_nonneg_left htlo (by norm_num)
      exact (hstep1.trans hstep2).trans hstep3
    rw [le_div_iff₀ hp_pos]
    calc 2 * (Nat.log p (2 * n + t n) : ℝ) * (p : ℝ)
      _ ≤ 2 * (Real.log (3 * (n : ℝ)) / Real.log 2) * (p : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnat_log (by norm_num)) hp_pos.le
      _ ≤ (1 / 1000 : ℝ) * (t n : ℝ) := hmain
  constructor
  · intro p hp hp29 hpZ
    have hfac := factorization_choose_mul_U_le hp hU
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_ge29 : (29 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp29
    have hinv : (t n : ℝ) / ((p : ℝ) - 1) ≤ (1036 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hp_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) (t n)]
    have herr' := h2err p hp29 hpZ
    have hsum : (1036 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) + (1 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) ≤
        (104 / 100 : ℝ) * (t n : ℝ) / (p : ℝ) := by
      have hnn : 0 ≤ (t n : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
      have hL : (1036 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) + (1 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) =
          (1037 / 1000 : ℝ) * ((t n : ℝ) / (p : ℝ)) := by ring
      have hR : (104 / 100 : ℝ) * (t n : ℝ) / (p : ℝ) = (104 / 100 : ℝ) * ((t n : ℝ) / (p : ℝ)) := by ring
      rw [hL, hR]; linarith only [hnn]
    linarith only [hfac, hinv, herr', hsum]
  · intro p hp hp1000 hpZ
    have hfac := factorization_choose_mul_U_le hp hU
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_ge : (1001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1001 ≤ p)
    have hinv : (t n : ℝ) / ((p : ℝ) - 1) ≤ (1001 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) := by
      rw [div_le_div_iff₀ (by linarith only [hp_ge]) hp_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) (t n)]
    have herr' := h2err p (by omega) hpZ
    have hsum : (1001 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) + (1 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) =
        (1002 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) := by ring
    linarith only [hfac, hinv, herr', hsum]

/-- Term 5 (`cap^3 * exp(4.7 * ∑ 1/q) / M₁ < 1/5`) helper for Stage A. -/
private lemma round1_T5_small_of_bounds {n t_n M₁ : ℕ} {c E4700 : ℝ}
    (hn : 10 ≤ n) (hc : 0 < c) (hE4700_eq : E4700 = Real.exp 4700) (hE4700_pos : 0 < E4700)
    (hZ0_gt : (2000 : ℝ) < (Z0 n : ℝ))
    (hlog_big : 100000 * Real.log 2 + 1000 ≤ Real.log (n : ℝ))
    (hlogZ0_ge1 : 1 ≤ Real.log (Z0 n : ℝ))
    (hlogZ0_hi : Real.log (Z0 n : ℝ) ≤ (4 / 1000 : ℝ) * Real.log (n : ℝ))
    (ht_lo : (c / 2) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t_n : ℝ))
    (hM1_lo : (444 / 1000 : ℝ) * (t_n : ℝ) ≤ (M₁ : ℝ))
    (hM1_pos : (0 : ℝ) < (M₁ : ℝ))
    (hinv_hi : ∑ q ∈ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      (105 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)))
    (hT5_r : (Real.log (n : ℝ)) ^ 6 / (n : ℝ) ^ ((64 : ℝ) / 100) <
      (444 / 1000 : ℝ) * (c / 2) / (5 * E4700)) :
    (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) *
      (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ^ 2 *
      Real.exp (2 * (235 / 100 : ℝ) *
        (∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) / (M₁ : ℝ) < 1 / 5 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_big, hlog2_pos]
  have hZ0_1000 : 1000 < Z0 n := by exact_mod_cast (by linarith only [hZ0_gt] : (1000 : ℝ) < (Z0 n : ℝ))
  have hsum_tot : ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      1000 + (105 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) := by
    have hsplit : (Finset.Icc 29 (Z0 n)).filter Nat.Prime =
        (Finset.Icc 29 1000).filter Nat.Prime ∪ (Finset.Ioc 1000 (Z0 n)).filter Nat.Prime := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hq⟩
        by_cases hle : q ≤ 1000
        · exact Or.inl ⟨⟨h1, hle⟩, hq⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hq⟩
      · rintro (⟨⟨h1, h2⟩, hq⟩ | ⟨⟨h1, h2⟩, hq⟩) <;> exact ⟨⟨by omega, by omega⟩, hq⟩
    have hdisj : Disjoint ((Finset.Icc 29 1000).filter Nat.Prime)
        ((Finset.Ioc 1000 (Z0 n)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsmall_s : ∑ q ∈ (Finset.Icc 29 1000).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤ 1000 := by
      calc ∑ q ∈ (Finset.Icc 29 1000).filter Nat.Prime, (1 : ℝ) / (q : ℝ)
        _ ≤ ∑ _q ∈ (Finset.Icc 29 1000).filter Nat.Prime, (1 : ℝ) :=
            Finset.sum_le_sum fun q hq => by
              have hq29 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
              rw [div_le_one (by exact_mod_cast (by omega : 0 < q))]
              exact_mod_cast (by omega : 1 ≤ q)
        _ = (((Finset.Icc 29 1000).filter Nat.Prime).card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 1000).card : ℝ) := by
            exact_mod_cast Finset.card_le_card fun q hq => by
              have := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
              exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        _ = 1000 := by simp
    linarith only [hsmall_s, hinv_hi]
  have hexp_ub : Real.exp (2 * (235 / 100 : ℝ) *
      (∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) ≤
      E4700 * (Real.log (n : ℝ)) ^ 5 := by
    have hll_le : Real.log (Real.log (Z0 n : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by linarith only [hlogZ0_ge1]) (by linarith only [hlogZ0_hi, hlog_pos])
    have hlln_nn : 0 ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_nonneg (by linarith only [hlog_big, hlog2_pos])
    have harg : 2 * (235 / 100 : ℝ) *
        (∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) ≤
        4700 + 5 * Real.log (Real.log (n : ℝ)) := by
      nlinarith only [hsum_tot, hll_le, hlln_nn]
    calc Real.exp _ ≤ Real.exp (4700 + 5 * Real.log (Real.log (n : ℝ))) := Real.exp_le_exp.mpr harg
      _ = E4700 * Real.exp (5 * Real.log (Real.log (n : ℝ))) := by rw [Real.exp_add, hE4700_eq]
      _ = E4700 * (Real.log (n : ℝ)) ^ 5 := by
          rw [show (5 : ℝ) * Real.log (Real.log (n : ℝ)) = ((5 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) by norm_num,
            ← Real.log_pow, Real.exp_log (pow_pos hlog_pos 5)]
  have hcap_le : (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ≤ (n : ℝ) ^ ((12 : ℝ) / 100) :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hcap3 : (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) *
      (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ^ 2 ≤ (n : ℝ) ^ ((36 : ℝ) / 100) := by
    calc _ = (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ^ 3 := by ring
      _ ≤ ((n : ℝ) ^ ((12 : ℝ) / 100)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcap_le 3
      _ = (n : ℝ) ^ ((36 : ℝ) / 100) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hM1_n : (444 / 1000 : ℝ) * (c / 2) * (n : ℝ) ≤ (M₁ : ℝ) * Real.log (n : ℝ) := by
    have h1 : (444 / 1000 : ℝ) * ((c / 2) * ((n : ℝ) / Real.log (n : ℝ))) ≤ (M₁ : ℝ) :=
      (mul_le_mul_of_nonneg_left ht_lo (by norm_num)).trans hM1_lo
    have hrew : (444 / 1000 : ℝ) * ((c / 2) * ((n : ℝ) / Real.log (n : ℝ))) =
        ((444 / 1000 : ℝ) * (c / 2) * (n : ℝ)) / Real.log (n : ℝ) := by ring
    rw [hrew] at h1
    exact (div_le_iff₀ hlog_pos).mp h1
  have hpow_sp : (n : ℝ) ^ ((36 : ℝ) / 100) * (n : ℝ) ^ ((64 : ℝ) / 100) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have h64_pos : 0 < (n : ℝ) ^ ((64 : ℝ) / 100) := Real.rpow_pos_of_pos hn_pos _
  have h36_pos : 0 < (n : ℝ) ^ ((36 : ℝ) / 100) := Real.rpow_pos_of_pos hn_pos _
  rw [div_lt_iff₀ h64_pos] at hT5_r
  rw [div_lt_iff₀ hM1_pos]
  have hnum_lt : (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) *
      (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ^ 2 *
      Real.exp (2 * (235 / 100 : ℝ) *
        (∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) * Real.log (n : ℝ) <
      (1 / 5 : ℝ) * ((M₁ : ℝ) * Real.log (n : ℝ)) := by
    have h1 : (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) *
        (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ^ 2 *
        Real.exp (2 * (235 / 100 : ℝ) *
          (∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) ≤
        (n : ℝ) ^ ((36 : ℝ) / 100) * (E4700 * (Real.log (n : ℝ)) ^ 5) :=
      mul_le_mul hcap3 hexp_ub (Real.exp_pos _).le h36_pos.le
    calc _ ≤ (n : ℝ) ^ ((36 : ℝ) / 100) * (E4700 * (Real.log (n : ℝ)) ^ 5) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hlog_pos.le
      _ = E4700 * (n : ℝ) ^ ((36 : ℝ) / 100) * (Real.log (n : ℝ)) ^ 6 := by ring
      _ < E4700 * (n : ℝ) ^ ((36 : ℝ) / 100) *
            (((444 / 1000 : ℝ) * (c / 2) / (5 * E4700)) * (n : ℝ) ^ ((64 : ℝ) / 100)) :=
          mul_lt_mul_of_pos_left hT5_r (mul_pos hE4700_pos h36_pos)
      _ = E4700 * ((444 / 1000 : ℝ) * (c / 2) / (5 * E4700)) *
            ((n : ℝ) ^ ((36 : ℝ) / 100) * (n : ℝ) ^ ((64 : ℝ) / 100)) := by ring
      _ = E4700 * ((444 / 1000 : ℝ) * (c / 2) / (5 * E4700)) * (n : ℝ) := by rw [hpow_sp]
      _ = (1 / 5 : ℝ) * ((444 / 1000 : ℝ) * (c / 2) * (n : ℝ)) := by
          field_simp [hE4700_pos.ne']
      _ ≤ (1 / 5 : ℝ) * ((M₁ : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hM1_n (by norm_num)
  have _ := hZ0_gt; have _ := hc
  nlinarith only [hnum_lt, hlog_pos]

/-- Eventual Stage A (`[29, Z0 n]`) existence on `PackSpace M₁ qs e` for all admissible
`(M₁, U, e)` with `M₁ ∈ [444/1000 * t n, 905/1000 * t n]`. -/
private lemma round1_packSpace_exists_eventually {c : ℝ} {t : ℕ → ℕ} (hc : 0 < c) (hc_le : c ≤ 1)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (M₁ : ℕ) (U : Finset ℕ) (e : ℕ → ℕ),
        (444 / 1000 : ℝ) * (t n : ℝ) ≤ (M₁ : ℝ) →
        (M₁ : ℝ) ≤ (905 / 1000 : ℝ) * (t n : ℝ) →
        U ⊆ Finset.Ioc (2 * n) (2 * n + t n) →
        (∀ q, q.Prime → 29 ≤ q → q ≤ Z0 n →
          e q ≤ (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization q) →
        (∀ q, q.Prime → 29 ≤ q → q ≤ Z0 n →
          (199 / 1000 : ℝ) * (t n : ℝ) / (q : ℝ) ≤ (e q : ℝ)) →
        let qs := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
        ∃ (ω : PackSpace M₁ qs e) (Good : Finset (Fin M₁)),
          let Bad := Finset.univ \ Good
          (Bad.card : ℝ) ≤ (3 / 1000000000 : ℝ) * (t n : ℝ) ∧
          (∑ i ∈ Bad, Real.log (binsOf ω i : ℝ)) ≤
            (91 / 1000000000 : ℝ) * (t n : ℝ) * Real.log (Z0 n : ℝ) ∧
          (∀ q (hq : q ∈ qs),
            (((ω ⟨q, hq⟩).1 ∩ Bad).card : ℝ) ≤ (1 / 100000000 : ℝ) * (t n : ℝ) / (q : ℝ)) ∧
          (∀ i ∈ Good, 1 ≤ binsOf ω i ∧ binsOf ω i ≤ ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ ∧
            Squarefree (binsOf ω i) ∧ (∀ r, r.Prime → r ∣ binsOf ω i → r ∈ qs)) ∧
          (∀ a, 1 ≤ a → ((Good.filter fun i => binsOf ω i = a).card : ℝ) ≤
            (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t n : ℝ) / (a : ℝ)) := by
  have he_ub := e_upper_bounds_eventually hc hc_le ht
  have hsum_ld := sum_prime_log_div_Icc_le_eventually (α := (4 : ℝ) / 1000) (ε := (5 : ℝ) / 100000)
    (by norm_num) (by norm_num)
  have hsum_inv := sum_prime_inv_Ioc_bounds_eventually
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hZ0_top : Tendsto (fun n : ℕ => (Z0 n : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 1000)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun n => by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((4 : ℝ) / 1000))
      change (n : ℝ) ^ ((4 : ℝ) / 1000) < (Z0 n : ℝ) + 1 at hlt
      linarith only [hlt])
      (hpow.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hllZ0_top : Tendsto (fun n : ℕ => Real.log (Real.log (Z0 n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hZ0_top)
  have ht_top : Tendsto (fun n : ℕ => (t n : ℝ)) atTop atTop := by
    have hnl : Tendsto (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
      refine tendsto_atTop_mono' atTop ?_ h1
      filter_upwards [eventually_gt_atTop 1, h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hlt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      have hsq : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hlt' : Real.log (n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) :=
        (div_lt_one (Real.rpow_pos_of_pos hn_pos _)).mp hlt
      rw [le_div_iff₀ hlog_pos]; nlinarith only [hsq, hlt', Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 2)]
    refine tendsto_atTop_mono' atTop ?_ (hnl.const_mul_atTop (by positivity : (0 : ℝ) < c / 2))
    filter_upwards [he_ub] with n hn; exact hn.1
  have hT5_ratio : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 6 / (n : ℝ) ^ ((64 : ℝ) / 100)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ 6) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
      simpa using h0.pow 6
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) 6)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
      refine div_le_div_of_nonneg_left (pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) 6)
        (Real.rpow_pos_of_pos hn_pos _) ?_
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hT2_ratio : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ((992 : ℝ) / 1000)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 992 / 1000)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  obtain ⟨E4700, hE4700_eq, hE4700_pos⟩ : ∃ E : ℝ, E = Real.exp 4700 ∧ 0 < E :=
    ⟨Real.exp 4700, rfl, Real.exp_pos 4700⟩
  obtain ⟨Cfib, hCfib_eq, hCfib_pos⟩ : ∃ C : ℝ, C = (2 : ℝ) * (905 / 1000 : ℝ) * (3 : ℝ) ^ 1000 ∧ 0 < C :=
    ⟨(2 : ℝ) * (905 / 1000 : ℝ) * (3 : ℝ) ^ 1000, rfl,
      mul_pos (by norm_num) (pow_pos (by norm_num) 1000)⟩
  have hT5_thresh : (0 : ℝ) < (444 / 1000 : ℝ) * (c / 2) / (5 * E4700) := by positivity
  have hT2_thresh : (0 : ℝ) < (c / 2) * ((1 / 1000000000 : ℝ) ^ 2) / (5 * (2 * (104 / 100 : ℝ))) := by
    positivity
  have hlog_pow_top : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ ((1 : ℝ) / 100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp hlog_top
  filter_upwards [he_ub, hsum_ld, hsum_inv, eventually_ge_atTop 10,
    hZ0_top.eventually (eventually_gt_atTop (2000 : ℝ)),
    hlog_top.eventually (eventually_ge_atTop (100000 * Real.log 2 + 1000)),
    hllZ0_top.eventually (eventually_ge_atTop (200000 * (Real.log 5000000000 + 20) + 10)),
    ht_top.eventually (eventually_ge_atTop (5 * (905 / 1000 : ℝ) / ((1 / 1000000000 : ℝ) ^ 2) + 100)),
    hT2_ratio.eventually (gt_mem_nhds hT2_thresh),
    hT5_ratio.eventually (gt_mem_nhds hT5_thresh),
    hlog_pow_top.eventually (eventually_ge_atTop (Cfib * (1000 : ℝ) ^ ((27 : ℝ) / 100) + 1))] with
    n h_eub h_ld h_inv hn hZ0_gt hlog_big hllZ0_big ht_big hT2_r hT5_r hfib_r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_big, hlog2_pos]
  have hZ0_gt1000 : 1000 < Z0 n := by
    have : (1000 : ℝ) < (Z0 n : ℝ) := by linarith only [hZ0_gt]
    exact_mod_cast this
  have hZ0_le_2Z : Z0 n ≤ 2 * Z n := by
    have h1 : (n : ℝ) ^ ((4 : ℝ) / 1000) ≤ (n : ℝ) ^ ((6 : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h2 : Z0 n ≤ Z n := Nat.floor_mono h1
    omega
  have hZ0_half : (1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000) ≤ (Z0 n : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((4 : ℝ) / 1000))
    change (n : ℝ) ^ ((4 : ℝ) / 1000) < (Z0 n : ℝ) + 1 at hlt
    linarith only [hlt, hZ0_gt]
  have hZ0_le_rpow : (Z0 n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hlogZ0_lo : (399 / 100000 : ℝ) * Real.log (n : ℝ) ≤ Real.log (Z0 n : ℝ) := by
    have h1 : Real.log ((1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000)) ≤ Real.log (Z0 n : ℝ) :=
      Real.log_le_log (by positivity) hZ0_half
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos, one_div, Real.log_inv] at h1
    linarith only [h1, hlog_big, hlog2_pos]
  have hlogZ0_hi : Real.log (Z0 n : ℝ) ≤ (4 / 1000 : ℝ) * Real.log (n : ℝ) := by
    have h1 : Real.log (Z0 n : ℝ) ≤ Real.log ((n : ℝ) ^ ((4 : ℝ) / 1000)) :=
      Real.log_le_log (by linarith only [hZ0_gt]) hZ0_le_rpow
    rwa [Real.log_rpow hn_pos] at h1
  have hlogZ0_ge1 : 1 ≤ Real.log (Z0 n : ℝ) := by linarith only [hlogZ0_lo, hlog_big, hlog2_pos]
  have hllZ0_ge1 : 1 ≤ Real.log (Real.log (Z0 n : ℝ)) := by
    have hnn : 0 ≤ Real.log 5000000000 := Real.log_nonneg (by norm_num)
    linarith only [hllZ0_big, hnn]
  have ht_ge1 : (1 : ℝ) ≤ (t n : ℝ) := by linarith only [ht_big]
  have hsum_log_div : ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) ≤
      (1025 / 1000 : ℝ) * Real.log (Z0 n : ℝ) := by
    change ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) ≤ _ at h_ld
    linarith only [h_ld, hlogZ0_lo, hlog_pos]
  have hcap_ge : (Z0 n) ^ 30 ≤ ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_pow]
    calc (Z0 n : ℝ) ^ 30 ≤ ((n : ℝ) ^ ((4 : ℝ) / 1000)) ^ 30 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hZ0_le_rpow 30
      _ = (n : ℝ) ^ ((12 : ℝ) / 100) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hcap_le_pow : Real.log (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ≤ 31 * Real.log (Z0 n : ℝ) := by
    have hcap_pos : (0 : ℝ) < (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) := by
      have : 1 ≤ (Z0 n) ^ 30 := Nat.one_le_pow 30 _ (by omega)
      exact_mod_cast (this.trans hcap_ge)
    have hle : Real.log (⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ : ℝ) ≤ Real.log ((n : ℝ) ^ ((12 : ℝ) / 100)) :=
      Real.log_le_log hcap_pos (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
    rw [Real.log_rpow hn_pos] at hle
    linarith only [hle, hlogZ0_lo, hlog_pos]
  have hμ2_small : Real.exp (-(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) ≤ 1 / 5000000000 := by
    have hexp_le : -(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ)) ≤ -Real.log 5000000000 := by
      linarith only [hllZ0_big]
    calc Real.exp (-(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ)))
      _ ≤ Real.exp (-Real.log 5000000000) := Real.exp_le_exp.mpr hexp_le
      _ = 1 / 5000000000 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hT3_small : (905000000 : ℝ) *
      Real.exp (-(1 / 200000 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) < 1 / 5 := by
    linarith only [hμ2_small]
  have hT2_small : (Z0 n : ℝ) * ((104 / 100 : ℝ) * (Z0 n : ℝ)) /
      (((1 / 1000000000 : ℝ) ^ 2) * (t n : ℝ)) < 1 / 5 := by
    have hZ0_sq : (Z0 n : ℝ) * (Z0 n : ℝ) ≤ (n : ℝ) ^ ((8 : ℝ) / 1000) := by
      calc (Z0 n : ℝ) * (Z0 n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) * (n : ℝ) ^ ((4 : ℝ) / 1000) :=
            mul_le_mul hZ0_le_rpow hZ0_le_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ ((8 : ℝ) / 1000) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hpow_sp : (n : ℝ) ^ ((8 : ℝ) / 1000) * (n : ℝ) ^ ((992 : ℝ) / 1000) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h992_pos : 0 < (n : ℝ) ^ ((992 : ℝ) / 1000) := Real.rpow_pos_of_pos hn_pos _
    rw [div_lt_iff₀ h992_pos] at hT2_r
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((1 / 1000000000 : ℝ) ^ 2) * (t n : ℝ))]
    have ht_lo_mul : (c / 2) * (n : ℝ) ≤ (t n : ℝ) * Real.log (n : ℝ) := by
      have h1 := h_eub.1
      rw [← mul_div_assoc] at h1
      exact (div_le_iff₀ hlog_pos).mp h1
    have h1 : (Z0 n : ℝ) * ((104 / 100 : ℝ) * (Z0 n : ℝ)) * Real.log (n : ℝ) <
        (1 / 5 : ℝ) * (((1 / 1000000000 : ℝ) ^ 2) * ((c / 2) * (n : ℝ))) := by
      calc (Z0 n : ℝ) * ((104 / 100 : ℝ) * (Z0 n : ℝ)) * Real.log (n : ℝ)
        _ = (104 / 100 : ℝ) * ((Z0 n : ℝ) * (Z0 n : ℝ)) * Real.log (n : ℝ) := by ring
        _ ≤ (104 / 100 : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 1000) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ0_sq (by norm_num)) hlog_pos.le
        _ < (104 / 100 : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 1000) *
              (((c / 2) * ((1 / 1000000000 : ℝ) ^ 2) / (5 * (2 * (104 / 100 : ℝ)))) * (n : ℝ) ^ ((992 : ℝ) / 1000)) :=
            mul_lt_mul_of_pos_left hT2_r (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _))
        _ = (104 / 100 : ℝ) * ((c / 2) * ((1 / 1000000000 : ℝ) ^ 2) / (5 * (2 * (104 / 100 : ℝ)))) *
              ((n : ℝ) ^ ((8 : ℝ) / 1000) * (n : ℝ) ^ ((992 : ℝ) / 1000)) := by ring
        _ = (104 / 100 : ℝ) * ((c / 2) * ((1 / 1000000000 : ℝ) ^ 2) / (5 * (2 * (104 / 100 : ℝ)))) * (n : ℝ) := by
            rw [hpow_sp]
        _ < (1 / 5 : ℝ) * (((1 / 1000000000 : ℝ) ^ 2) * ((c / 2) * (n : ℝ))) := by
            have hcn : 0 < c * (n : ℝ) := mul_pos hc hn_pos
            have hcoeff : (104 / 100 : ℝ) * ((1 / 2 : ℝ) * ((1 / 1000000000 : ℝ) ^ 2) / (5 * (2 * (104 / 100 : ℝ)))) <
                (1 / 5 : ℝ) * (((1 / 1000000000 : ℝ) ^ 2) * (1 / 2 : ℝ)) := by norm_num
            have hL : (104 / 100 : ℝ) * ((c / 2) * ((1 / 1000000000 : ℝ) ^ 2) / (5 * (2 * (104 / 100 : ℝ)))) * (n : ℝ) =
                ((104 / 100 : ℝ) * ((1 / 2 : ℝ) * ((1 / 1000000000 : ℝ) ^ 2) / (5 * (2 * (104 / 100 : ℝ))))) * (c * (n : ℝ)) := by ring
            have hR : (1 / 5 : ℝ) * (((1 / 1000000000 : ℝ) ^ 2) * ((c / 2) * (n : ℝ))) =
                ((1 / 5 : ℝ) * (((1 / 1000000000 : ℝ) ^ 2) * (1 / 2 : ℝ))) * (c * (n : ℝ)) := by ring
            rw [hL, hR]; exact mul_lt_mul_of_pos_right hcoeff hcn
    have h2 : (1 / 5 : ℝ) * (((1 / 1000000000 : ℝ) ^ 2) * ((c / 2) * (n : ℝ))) ≤
        (1 / 5 : ℝ) * (((1 / 1000000000 : ℝ) ^ 2) * ((t n : ℝ) * Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_lo_mul (by norm_num)) (by norm_num)
    nlinarith only [h1, h2, hlog_pos]
  have hT4_small : (Z0 n : ℝ) * (2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) /
      (((2 / 1000000000 : ℝ) ^ 2) * (t n : ℝ)) < 1 / 5 := by
    have heq : (Z0 n : ℝ) * (2 * (104 / 100 : ℝ) * (Z0 n : ℝ)) /
        (((2 / 1000000000 : ℝ) ^ 2) * (t n : ℝ)) =
        (1 / 2 : ℝ) * ((Z0 n : ℝ) * ((104 / 100 : ℝ) * (Z0 n : ℝ)) /
          (((1 / 1000000000 : ℝ) ^ 2) * (t n : ℝ))) := by ring
    rw [heq]; linarith only [hT2_small]
  have hfib_const : (2 : ℝ) * (905 / 1000 : ℝ) * (3 : ℝ) ^ 1000 *
      Real.exp (-(27 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) ≤
      (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) := by
    rw [← hCfib_eq]
    have hlogZ0_pos : 0 < Real.log (Z0 n : ℝ) := by linarith only [hlogZ0_ge1]
    have hexp_eq : Real.exp (-(27 / 100 : ℝ) * Real.log (Real.log (Z0 n : ℝ))) =
        (Real.log (Z0 n : ℝ)) ^ (-(27 / 100 : ℝ)) := by
      rw [Real.rpow_def_of_pos hlogZ0_pos, mul_comm]
    rw [hexp_eq]
    have hge_m : (1 / 1000 : ℝ) * Real.log (n : ℝ) ≤ Real.log (Z0 n : ℝ) := by
      linarith only [hlogZ0_lo, hlog_pos]
    have hrpow_le : (Real.log (Z0 n : ℝ)) ^ (-(27 / 100 : ℝ)) ≤
        ((1 / 1000 : ℝ) * Real.log (n : ℝ)) ^ (-(27 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hge_m (by norm_num)
    have hsplit : ((1 / 1000 : ℝ) * Real.log (n : ℝ)) ^ (-(27 / 100 : ℝ)) =
        (1000 : ℝ) ^ ((27 : ℝ) / 100) * (Real.log (n : ℝ)) ^ (-(27 / 100 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hlog_pos.le, one_div, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
    have hsplit2 : (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) =
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 100) * (Real.log (n : ℝ)) ^ (-(27 / 100 : ℝ)) := by
      rw [← Real.rpow_add hlog_pos]; norm_num
    rw [hsplit] at hrpow_le
    rw [hsplit2]
    have hprod_le : Cfib * (1000 : ℝ) ^ ((27 : ℝ) / 100) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 100) := by
      linarith only [hfib_r]
    calc Cfib * (Real.log (Z0 n : ℝ)) ^ (-(27 / 100 : ℝ))
      _ ≤ Cfib * ((1000 : ℝ) ^ ((27 : ℝ) / 100) * (Real.log (n : ℝ)) ^ (-(27 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow_le hCfib_pos.le
      _ = (Cfib * (1000 : ℝ) ^ ((27 : ℝ) / 100)) * (Real.log (n : ℝ)) ^ (-(27 / 100 : ℝ)) := by ring
      _ ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 100) * (Real.log (n : ℝ)) ^ (-(27 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg hlog_pos.le _)
  intro M₁ U e hM1_lo hM1_hi hU he_ub_hyp he_lo_hyp
  have hM1_ge2 : 2 ≤ M₁ := by
    have : (2 : ℝ) ≤ (M₁ : ℝ) := by linarith only [hM1_lo, ht_big]
    exact_mod_cast this
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by linarith only [hM1_lo, ht_big]
  have hT1_small : (M₁ : ℝ) / (((1 / 1000000000 : ℝ) * (t n : ℝ)) ^ 2) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (905 / 1000 : ℝ) < (1 / 5 : ℝ) * ((1 / 1000000000 : ℝ) ^ 2) * (t n : ℝ) := by
      have hlt : 5 * (905 / 1000 : ℝ) / ((1 / 1000000000 : ℝ) ^ 2) < (t n : ℝ) := by
        linarith only [ht_big]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < (1 / 1000000000 : ℝ) ^ 2)).mp hlt
      linarith only [this]
    nlinarith only [hM1_hi, ht_ge1, h1]
  have hT5_small := round1_T5_small_of_bounds hn hc hE4700_eq hE4700_pos hZ0_gt hlog_big
    hlogZ0_ge1 hlogZ0_hi h_eub.1 hM1_lo hM1_pos h_inv.2 hT5_r
  have hfac_ub := h_eub.2.2.2 U hU
  refine round1_packSpace_exists_of_bounds hZ0_gt1000 hlogZ0_ge1 hllZ0_ge1 ht_ge1 hM1_ge2
    hM1_lo hM1_hi ?_ ?_ ?_ hsum_log_div h_inv.1 h_inv.2 hcap_ge hcap_le_pow
    hT1_small hT2_small hT3_small hμ2_small hT4_small hT5_small hfib_const
  · intro q hq
    have hqf := Finset.mem_filter.mp hq
    have hqi := Finset.mem_Icc.mp hqf.1
    exact he_lo_hyp q hqf.2 hqi.1 hqi.2
  · intro q hq
    have hqf := Finset.mem_filter.mp hq
    have hqi := Finset.mem_Icc.mp hqf.1
    exact (Nat.cast_le.mpr (he_ub_hyp q hqf.2 hqi.1 hqi.2)).trans
      (hfac_ub.1 q hqf.2 hqi.1 (hqi.2.trans hZ0_le_2Z))
  · intro q hq
    have hqf := Finset.mem_filter.mp hq
    have hqi := Finset.mem_Ioc.mp hqf.1
    exact (Nat.cast_le.mpr (he_ub_hyp q hqf.2 (by omega) hqi.2)).trans
      (hfac_ub.2 q hqf.2 hqi.1 (hqi.2.trans hZ0_le_2Z))

/-! ### Section 5c: Round 2 Bad-Bin Repacking and `T_round2` Construction -/

/-- Exact log-sum identity over `Bad` bins in `PackSpace`. -/
private lemma round2_log_bad_eq {M₁ : ℕ} {qs : Finset ℕ} {e_A : ℕ → ℕ}
    (hqs_pr : ∀ q ∈ qs, q.Prime) (ω : PackSpace M₁ qs e_A) (Bad : Finset (Fin M₁)) :
    let e_bad : ℕ → ℕ := fun q => if hq : q ∈ qs then ((ω ⟨q, hq⟩).1 ∩ Bad).card else 0
    ∑ q ∈ qs.filter (fun q => 0 < e_bad q), (e_bad q : ℝ) * Real.log (q : ℝ) =
      ∑ i ∈ Bad, Real.log (binsOf ω i : ℝ) := by
  classical
  intro e_bad
  have h1 : ∑ q ∈ qs.filter (fun q => 0 < e_bad q), (e_bad q : ℝ) * Real.log (q : ℝ) =
      ∑ q ∈ qs, (e_bad q : ℝ) * Real.log (q : ℝ) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
    have he0 : e_bad q = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hq, Nat.pos_of_ne_zero hne⟩)
    simp [he0]
  rw [h1]
  have hbi : ∀ i ∈ Bad, Real.log (binsOf ω i : ℝ) =
      ∑ q ∈ qs, if hq : q ∈ qs then (if i ∈ (ω ⟨q, hq⟩).1 then Real.log (q : ℝ) else 0) else 0 := by
    intro i _
    have hprod_i : (binsOf ω i : ℝ) = ∏ q ∈ qs.attach,
        (if i ∈ (ω q).1 then (q.1 : ℝ) else 1) := by
      simp only [binsOf, Nat.cast_prod]
      refine Finset.prod_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [hprod_i, Real.log_prod (fun q _ => by
      split_ifs
      · exact_mod_cast (hqs_pr q.1 q.2).ne_zero
      · norm_num)]
    rw [← Finset.sum_attach qs (fun q =>
      if hq : q ∈ qs then (if i ∈ (ω ⟨q, hq⟩).1 then Real.log (q : ℝ) else 0) else 0)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [q.2, ↓reduceDIte]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hbi, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hcard : (Bad.filter fun i => i ∈ (ω ⟨q, hq⟩).1).card = ((ω ⟨q, hq⟩).1 ∩ Bad).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  simp only [hq, ↓reduceDIte, e_bad, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero, hcard]

/-- Fiber bound for `bins₂' i = (if i.val < r_cut then 29^3 else 29^2) * bins₂ i`. -/
private lemma round2_fiberCard_shift {M₂_total M₂_cap r_cut : ℕ}
    (hM2_le : M₂_total ≤ M₂_cap) (bins₂ : Fin M₂_total → ℕ)
    (hb2_fib : ∀ a, 1 ≤ a → fiberCard bins₂ a ≤ M₂_total / a + 2) :
    let bins₂' : Fin M₂_total → ℕ := fun i => (if i.val < r_cut then 29 ^ 3 else 29 ^ 2) * bins₂ i
    ∀ x, 1 ≤ x → (fiberCard bins₂' x : ℝ) ≤ (25230 : ℝ) * (M₂_cap : ℝ) / (x : ℝ) + 4 := by
  intro bins₂' x hx
  set S1 : Finset (Fin M₂_total) := Finset.univ.filter fun i => i.val < r_cut ∧ 29 ^ 3 * bins₂ i = x
  set S2 : Finset (Fin M₂_total) := Finset.univ.filter fun i => ¬(i.val < r_cut) ∧ 29 ^ 2 * bins₂ i = x
  have hsub : (Finset.univ.filter fun i : Fin M₂_total => bins₂' i = x) ⊆ S1 ∪ S2 := by
    intro i hi
    have heq := (Finset.mem_filter.mp hi).2
    dsimp only [bins₂'] at heq
    by_cases hlt : i.val < r_cut
    · rw [ite_eq_left hlt] at heq
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩)
    · rw [ite_eq_right hlt] at heq
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩)
  have hcard_le : (fiberCard bins₂' x : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
    have h1 : fiberCard bins₂' x ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    exact_mod_cast h1.trans (Finset.card_union_le S1 S2)
  have hS1 : (S1.card : ℝ) ≤ (29 : ℝ) ^ 3 * (M₂_cap : ℝ) / (x : ℝ) + 2 := by
    by_cases hd : 29 ^ 3 ∣ x
    · obtain ⟨y, rfl⟩ := hd
      have hy1 : 1 ≤ y := by
        by_contra hy0; push Not at hy0
        have : y = 0 := by omega
        subst this; simp at hx
      have hsub1 : S1 ⊆ Finset.univ.filter fun i => bins₂ i = y := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.eq_of_mul_eq_mul_left (by norm_num) (Finset.mem_filter.mp hi).2.2⟩
      have hf := (Finset.card_le_card hsub1).trans (hb2_fib y hy1)
      have hdiv : ((M₂_total / y : ℕ) : ℝ) ≤ (M₂_cap : ℝ) / (y : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < y))]
        exact_mod_cast (Nat.div_mul_le_self M₂_total y).trans hM2_le
      have heq_rhs : (29 : ℝ) ^ 3 * (M₂_cap : ℝ) / ((29 ^ 3 * y : ℕ) : ℝ) = (M₂_cap : ℝ) / (y : ℝ) := by
        push_cast; field_simp; ring
      rw [heq_rhs]
      have hfR : (S1.card : ℝ) ≤ ((M₂_total / y : ℕ) : ℝ) + 2 := by exact_mod_cast hf
      linarith only [hfR, hdiv]
    · have hemp : S1 = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _ h; exact hd ⟨bins₂ i, h.2.symm⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hS2 : (S2.card : ℝ) ≤ (29 : ℝ) ^ 2 * (M₂_cap : ℝ) / (x : ℝ) + 2 := by
    by_cases hd : 29 ^ 2 ∣ x
    · obtain ⟨y, rfl⟩ := hd
      have hy1 : 1 ≤ y := by
        by_contra hy0; push Not at hy0
        have : y = 0 := by omega
        subst this; simp at hx
      have hsub2 : S2 ⊆ Finset.univ.filter fun i => bins₂ i = y := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.eq_of_mul_eq_mul_left (by norm_num) (Finset.mem_filter.mp hi).2.2⟩
      have hf := (Finset.card_le_card hsub2).trans (hb2_fib y hy1)
      have hdiv : ((M₂_total / y : ℕ) : ℝ) ≤ (M₂_cap : ℝ) / (y : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < y))]
        exact_mod_cast (Nat.div_mul_le_self M₂_total y).trans hM2_le
      have heq : (29 : ℝ) ^ 2 * (M₂_cap : ℝ) / ((29 ^ 2 * y : ℕ) : ℝ) = (M₂_cap : ℝ) / (y : ℝ) := by
        push_cast; field_simp; ring
      rw [heq]
      have hfR : (S2.card : ℝ) ≤ ((M₂_total / y : ℕ) : ℝ) + 2 := by exact_mod_cast hf
      linarith only [hfR, hdiv]
    · have hemp : S2 = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _ h; exact hd ⟨bins₂ i, h.2.symm⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have h2 : (29 : ℝ) ^ 3 * (M₂_cap : ℝ) / (x : ℝ) + (29 : ℝ) ^ 2 * (M₂_cap : ℝ) / (x : ℝ) =
      (25230 : ℝ) * (M₂_cap : ℝ) / (x : ℝ) := by ring
  linarith only [hcard_le, hS1, hS2, h2]

/-- Deterministic Round 2 bin packing: repacks `Bad` primes from Stage A together with `2 * M₂_cap`
reserved copies of prime `29` into `M₂_total = M₂_base + Bad.card` bins `bins₂'` with `29^2 ∣ bins₂' i`,
uniform log bound, fiber bound, and exact `[29, Z0 n]` factorization conservation. -/
private lemma round2_bins_pack_and_bounds {n t_n M₁ M₂_base M₂_cap : ℕ}
    {e e_A : ℕ → ℕ}
    (hZ0 : 1000 < Z0 n) (hlogZ0 : 1 ≤ Real.log (Z0 n : ℝ))
    (ht_ge : (10000000000 : ℝ) ≤ (t_n : ℝ))
    (hM2_base_lo : (21 / 1000000000 : ℝ) * (t_n : ℝ) ≤ (M₂_base : ℝ))
    (hM2_base_hi : (M₂_base : ℝ) ≤ (22 / 1000000000 : ℝ) * (t_n : ℝ))
    (hM2_cap_lo : (25 / 1000000000 : ℝ) * (t_n : ℝ) ≤ (M₂_cap : ℝ))
    (hM2_cap_hi : (M₂_cap : ℝ) ≤ (26 / 1000000000 : ℝ) * (t_n : ℝ))
    (he29_ge : 2 * M₂_cap ≤ e 29)
    (he_A_def : ∀ q, e_A q = if q = 29 then e 29 - 2 * M₂_cap else e q)
    (ω : PackSpace M₁ ((Finset.Icc 29 (Z0 n)).filter Nat.Prime) e_A)
    (Good : Finset (Fin M₁))
    (hBad_card : ((Finset.univ \ Good).card : ℝ) ≤ (3 / 1000000000 : ℝ) * (t_n : ℝ))
    (hBad_log : (∑ i ∈ Finset.univ \ Good, Real.log (binsOf ω i : ℝ)) ≤
      (91 / 1000000000 : ℝ) * (t_n : ℝ) * Real.log (Z0 n : ℝ))
    (hBad_q : ∀ q (hq : q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime),
      (((ω ⟨q, hq⟩).1 ∩ (Finset.univ \ Good)).card : ℝ) ≤ (1 / 100000000 : ℝ) * (t_n : ℝ) / (q : ℝ)) :
    let M₂_total := M₂_base + (Finset.univ \ Good).card
    ∃ bins₂' : Fin M₂_total → ℕ,
      Good.card + M₂_total = M₁ + M₂_base ∧
      M₂_total ≤ M₂_cap ∧
      (∀ i : Fin M₂_total, 29 ^ 2 ∣ bins₂' i) ∧
      (∀ i : Fin M₂_total, 1 < bins₂' i) ∧
      (∀ i : Fin M₂_total, ∀ r, r.Prime → r ∣ bins₂' i → 29 ≤ r ∧ r ≤ Z0 n) ∧
      (∀ i : Fin M₂_total, Real.log (bins₂' i : ℝ) ≤ 12 * Real.log (Z0 n : ℝ) + 3 * Real.log 29) ∧
      (∀ x, 1 ≤ x → (fiberCard bins₂' x : ℝ) ≤ (25230 : ℝ) * (M₂_cap : ℝ) / (x : ℝ) + 4) ∧
      (∀ p, p.Prime → 29 ≤ p → p ≤ Z0 n →
        (∏ i ∈ Good, binsOf ω i).factorization p +
          (∏ j : Fin M₂_total, bins₂' j).factorization p = e p) := by
  classical
  let qs : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  let Bad : Finset (Fin M₁) := Finset.univ \ Good
  set M₂_total : ℕ := M₂_base + Bad.card
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun _ hq => (Finset.mem_filter.mp hq).2
  have hprops := binsOf_props hqs_pr ω
  have hsum_card : Good.card + M₂_total = M₁ + M₂_base := by
    have hdisj : Disjoint Good Bad := Finset.disjoint_sdiff
    have hunion : Good ∪ Bad = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hGB : Good.card + Bad.card = M₁ := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    omega
  have hM2_le_cap : M₂_total ≤ M₂_cap := by
    have hR : (M₂_total : ℝ) ≤ (M₂_cap : ℝ) := by
      push_cast [M₂_total]; linarith only [hM2_base_hi, hBad_card, hM2_cap_lo]
    exact_mod_cast hR
  have hM2_ge_lo : (21 / 1000000000 : ℝ) * (t_n : ℝ) ≤ (M₂_total : ℝ) := by
    have : (M₂_base : ℝ) ≤ (M₂_total : ℝ) := by exact_mod_cast Nat.le_add_right M₂_base Bad.card
    linarith only [hM2_base_lo, this]
  have hM2_pos : 10 ≤ M₂_total := by
    have : (10 : ℝ) ≤ (M₂_total : ℝ) := by linarith only [hM2_ge_lo, ht_ge]
    exact_mod_cast this
  set M₂' : ℕ := 55 * M₂_total / 100
  have hM2'_lt : M₂' < M₂_total := by omega
  have hM2'_ge : (11 / 1000000000 : ℝ) * (t_n : ℝ) ≤ (M₂' : ℝ) := by
    have h1 : 55 * M₂_total ≤ 100 * M₂' + 99 := by omega
    have h1R : (55 : ℝ) * (M₂_total : ℝ) ≤ 100 * (M₂' : ℝ) + 99 := by exact_mod_cast h1
    linarith only [h1R, hM2_ge_lo, ht_ge]
  have hM2_diff_ge : (9 / 1000000000 : ℝ) * (t_n : ℝ) ≤ ((M₂_total - M₂' : ℕ) : ℝ) := by
    have h1 : 100 * M₂' ≤ 55 * M₂_total := by omega
    have h1R : (100 : ℝ) * (M₂' : ℝ) ≤ 55 * (M₂_total : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub hM2'_lt.le]
    linarith only [h1R, hM2_ge_lo, ht_ge]
  let e_bad : ℕ → ℕ := fun q => if hq : q ∈ qs then ((ω ⟨q, hq⟩).1 ∩ Bad).card else 0
  set S_bad : Finset ℕ := qs.filter fun q => 0 < e_bad q
  obtain ⟨hbad_pw, hbad_mem, hbad_prod, hbad_sum⟩ := finset_to_sorted_list_props S_bad
  set qs_bad : List ℕ := List.ofFn (S_bad.orderEmbOfFin rfl)
  have hbad_pr : ∀ q ∈ qs_bad, q.Prime := fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp ((hbad_mem q).mp hq)).1).2
  have hbad_leZ : ∀ q ∈ qs_bad, q ≤ Z0 n := fun q hq =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ((hbad_mem q).mp hq)).1).1).2
  have hbad_ge29 : ∀ q ∈ qs_bad, 29 ≤ q := fun q hq =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ((hbad_mem q).mp hq)).1).1).1
  have hbad_epos : ∀ q ∈ qs_bad, 0 < e_bad q := fun q hq =>
    (Finset.mem_filter.mp ((hbad_mem q).mp hq)).2
  have hbad_ele : ∀ q ∈ qs_bad, e_bad q * q ≤ M₂' := by
    intro q hq
    have hq_qs : q ∈ qs := (Finset.mem_filter.mp ((hbad_mem q).mp hq)).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hbad_pr q hq).pos
    have hbd := hBad_q q hq_qs
    have he_eq : (e_bad q : ℝ) = (((ω ⟨q, hq_qs⟩).1 ∩ Bad).card : ℝ) := by simp [e_bad, hq_qs]
    rw [← he_eq, le_div_iff₀ hq_pos] at hbd
    have hR : ((e_bad q * q : ℕ) : ℝ) ≤ (M₂' : ℝ) := by
      push_cast; linarith only [hbd, hM2'_ge, ht_ge]
    exact_mod_cast hR
  set bins₂ : Fin M₂_total → ℕ := partialStridePack M₂_total M₂' qs_bad e_bad
  obtain ⟨hb2_pos, _, hb2_supp, hb2_prod, hb2_fib, hb2_log⟩ :=
    partialStridePack_spec hM2'_lt (by omega : 1 ≤ Z0 n) qs_bad e_bad
      hbad_pw hbad_pr hbad_leZ hbad_epos hbad_ele
  have hr_le : 2 * (M₂_cap - M₂_total) ≤ M₂_total := by
    have hR : (2 * ((M₂_cap : ℝ) - (M₂_total : ℝ))) ≤ (M₂_total : ℝ) := by
      linarith only [hM2_cap_hi, hM2_ge_lo, ht_ge]
    have hR' : ((2 * (M₂_cap - M₂_total) : ℕ) : ℝ) ≤ (M₂_total : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hM2_le_cap]; exact hR
    exact_mod_cast hR'
  set r_cut : ℕ := 2 * (M₂_cap - M₂_total)
  let bins₂' : Fin M₂_total → ℕ := fun i =>
    (if i.val < r_cut then 29 ^ 3 else 29 ^ 2) * bins₂ i
  have hlog_bad_eq : ∑ q ∈ S_bad, (e_bad q : ℝ) * Real.log (q : ℝ) =
      ∑ i ∈ Bad, Real.log (binsOf ω i : ℝ) :=
    round2_log_bad_eq hqs_pr ω Bad
  refine ⟨bins₂', hsum_card, hM2_le_cap, ?_, ?_, ?_, ?_,
    round2_fiberCard_shift hM2_le_cap bins₂ hb2_fib, ?_⟩
  · intro i; dsimp only [bins₂']; split_ifs
    · exact dvd_mul_of_dvd_left ⟨29, by norm_num⟩ _
    · exact dvd_mul_right (29 ^ 2) _
  · intro i; have hpos := hb2_pos i; dsimp only [bins₂']; split_ifs <;> nlinarith only [hpos]
  · intro i r hr hrd
    dsimp only [bins₂'] at hrd
    rcases hr.dvd_mul.mp hrd with h29 | hbin
    · have hd29 : r ∣ 29 := by
        split_ifs at h29
        · exact hr.dvd_of_dvd_pow h29
        · exact hr.dvd_of_dvd_pow h29
      have heq : r = 29 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd29
      omega
    · have hmem := hb2_supp i r hr hbin
      exact ⟨hbad_ge29 r hmem, hbad_leZ r hmem⟩
  · intro i
    have hpos_i : (0 : ℝ) < (bins₂ i : ℝ) := by exact_mod_cast hb2_pos i
    have hfac_le : (if i.val < r_cut then (29 ^ 3 : ℕ) else (29 ^ 2 : ℕ)) ≤ 29 ^ 3 := by
      split_ifs <;> norm_num
    have hfac_pos : 0 < (if i.val < r_cut then (29 ^ 3 : ℕ) else (29 ^ 2 : ℕ)) := by
      split_ifs <;> norm_num
    have hlog_i : Real.log (bins₂' i : ℝ) ≤ 3 * Real.log 29 + Real.log (bins₂ i : ℝ) := by
      dsimp only [bins₂']
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hfac_pos.ne') hpos_i.ne']
      refine add_le_add ?_ le_rfl
      calc Real.log ((if i.val < r_cut then 29 ^ 3 else 29 ^ 2 : ℕ) : ℝ)
        _ ≤ Real.log ((29 : ℝ) ^ 3) :=
            Real.log_le_log (by exact_mod_cast hfac_pos) (by exact_mod_cast hfac_le)
        _ = 3 * Real.log 29 := by rw [Real.log_pow, Nat.cast_ofNat]
    have hlog_b2 := hb2_log i
    rw [hbad_sum (fun q => (e_bad q : ℝ) * Real.log (q : ℝ)), hlog_bad_eq] at hlog_b2
    have hden_pos : (0 : ℝ) < ((M₂_total - M₂' : ℕ) : ℝ) := by
      have : 0 < M₂_total - M₂' := by omega
      exact_mod_cast this
    have hdiv_le : (∑ j ∈ Bad, Real.log (binsOf ω j : ℝ)) / ((M₂_total - M₂' : ℕ) : ℝ) ≤
        11 * Real.log (Z0 n : ℝ) := by
      rw [div_le_iff₀ hden_pos]
      have h1 : (91 / 1000000000 : ℝ) * (t_n : ℝ) * Real.log (Z0 n : ℝ) ≤
          11 * Real.log (Z0 n : ℝ) * ((9 / 1000000000 : ℝ) * (t_n : ℝ)) := by
        nlinarith only [ht_ge, hlogZ0]
      have h2 : 11 * Real.log (Z0 n : ℝ) * ((9 / 1000000000 : ℝ) * (t_n : ℝ)) ≤
          11 * Real.log (Z0 n : ℝ) * ((M₂_total - M₂' : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hM2_diff_ge (by linarith only [hlogZ0])
      linarith only [hBad_log, h1, h2]
    linarith only [hlog_i, hlog_b2, hdiv_le]
  · intro p hp hp29 hpZ
    have hp_qs : p ∈ qs := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp29, hpZ⟩, hp⟩
    have hprod_tot : ∏ i : Fin M₁, binsOf ω i =
        (∏ i ∈ Good, binsOf ω i) * ∏ i ∈ Bad, binsOf ω i := by
      have hdisj : Disjoint Good Bad := Finset.disjoint_sdiff
      have hunion : Good ∪ Bad = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [← Finset.prod_union hdisj, hunion]
    have hGood_ne : (∏ i ∈ Good, binsOf ω i) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro i _; exact (hprops.1 i).ne'
    have hBad_ne : (∏ i ∈ Bad, binsOf ω i) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro i _; exact (hprops.1 i).ne'
    have hfac_tot : (∏ i ∈ Good, binsOf ω i).factorization p +
        (∏ i ∈ Bad, binsOf ω i).factorization p = e_A p := by
      rw [← Finsupp.add_apply, ← Nat.factorization_mul hGood_ne hBad_ne, ← hprod_tot,
        hprops.2.2.2, Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hqs_pr q hq).ne_zero),
        Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro q hq hne
        rw [Nat.factorization_pow, Finsupp.smul_apply, (hqs_pr q hq).factorization,
          Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
      · intro h; exact absurd hp_qs h
    have hfac_bad : (∏ i ∈ Bad, binsOf ω i).factorization p = e_bad p := by
      rw [Nat.factorization_prod_apply (fun i _ => (hprops.1 i).ne')]
      have hpt : ∀ i ∈ Bad, (binsOf ω i).factorization p = if i ∈ (ω ⟨p, hp_qs⟩).1 then 1 else 0 := by
        intro i _
        by_cases hi : i ∈ (ω ⟨p, hp_qs⟩).1
        · rw [ite_eq_left hi]
          have hdvd : p ∣ binsOf ω i := (hprops.2.2.1 i p hp).mpr ⟨hp_qs, hi⟩
          have hge1 : 1 ≤ (binsOf ω i).factorization p :=
            Nat.Prime.factorization_pos_of_dvd hp (hprops.1 i).ne' hdvd
          have hle1 : (binsOf ω i).factorization p ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hd2 : p ^ 2 ∣ binsOf ω i :=
              (hp.pow_dvd_iff_le_factorization (hprops.1 i).ne').mpr hgt
            exact hp.not_isUnit ((hprops.2.1 i) p (by simpa [sq] using hd2))
          omega
        · rw [ite_eq_right hi, Nat.factorization_eq_zero_of_not_dvd]
          intro hdvd; exact hi ((hprops.2.2.1 i p hp).mp hdvd).2
      rw [Finset.sum_congr rfl hpt, Finset.sum_boole, Nat.cast_id]
      simp only [e_bad, hp_qs, ↓reduceDIte]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
    have hfac_b2 : (∏ j : Fin M₂_total, bins₂ j).factorization p = e_bad p := by
      rw [hb2_prod, hbad_prod (fun q => q ^ e_bad q),
        Nat.factorization_prod_apply (fun q hq => pow_ne_zero _
          (hqs_pr q (Finset.mem_filter.mp hq).1).ne_zero)]
      by_cases hp_in : p ∈ S_bad
      · rw [Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
        · intro q hq hne
          rw [Nat.factorization_pow, Finsupp.smul_apply,
            (hqs_pr q (Finset.mem_filter.mp hq).1).factorization,
            Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
        · intro h; exact absurd hp_in h
      · have he0 : e_bad p = 0 := by
          by_contra hne; exact hp_in (Finset.mem_filter.mpr ⟨hp_qs, Nat.pos_of_ne_zero hne⟩)
        rw [he0]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hne : p ≠ q := fun h => hp_in (h ▸ hq)
        rw [Nat.factorization_pow, Finsupp.smul_apply,
          (hqs_pr q (Finset.mem_filter.mp hq).1).factorization,
          Finsupp.single_eq_of_ne hne, smul_eq_mul, mul_zero]
    have hprod_29 : (∏ j : Fin M₂_total, if j.val < r_cut then 29 ^ 3 else 29 ^ 2) = 29 ^ (2 * M₂_cap) := by
      have hrew : (∏ j : Fin M₂_total, if j.val < r_cut then 29 ^ 3 else 29 ^ 2) =
          ∏ j : Fin M₂_total, 29 ^ (if j.val < r_cut then 3 else 2) :=
        Finset.prod_congr rfl fun _ _ => by split_ifs <;> rfl
      rw [hrew, Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum_ite : ∑ j : Fin M₂_total, (if j.val < r_cut then 3 else 2) =
          ∑ j : Fin M₂_total, (2 + if j.val < r_cut then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> norm_num
      rw [hsum_ite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
        Finset.sum_boole, Nat.cast_id]
      have hcard_r : (Finset.univ.filter fun j : Fin M₂_total => j.val < r_cut).card = r_cut := by
        have hbij : (Finset.univ.filter fun j : Fin M₂_total => j.val < r_cut).card =
            (Finset.range r_cut).card := by
          refine Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h) ?_
          intro k hk
          have hk_lt := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_of_lt_of_le hk_lt hr_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩, rfl⟩
        rw [hbij, Finset.card_range]
      rw [hcard_r]; omega
    have hprod_b2' : (∏ j : Fin M₂_total, bins₂' j) = 29 ^ (2 * M₂_cap) * ∏ j : Fin M₂_total, bins₂ j := by
      simp only [bins₂', Finset.prod_mul_distrib, hprod_29]
    have hb2_prod_ne : (∏ j : Fin M₂_total, bins₂ j) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro j _; exact (hb2_pos j).ne'
    rw [hprod_b2', Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hb2_prod_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, (by norm_num : Nat.Prime 29).factorization,
      Finsupp.single_apply, smul_eq_mul, hfac_b2]
    rw [hfac_bad] at hfac_tot
    have heA := he_A_def p
    by_cases hp29_eq : 29 = p
    · subst hp29_eq; simp only [↓reduceIte, mul_one] at heA ⊢; omega
    · have hp29_ne : p ≠ 29 := Ne.symm hp29_eq
      simp only [hp29_eq, hp29_ne, ↓reduceIte, mul_zero] at heA ⊢; omega

/-- Eventual Round 2 shell geometry: bounds on `T0 n`, `Smax`, `K_lo`, `W`, `microPrimes`, and
Band 3 shell separation. -/
private lemma round2_shell_geometry_eventually {c : ℝ} {t : ℕ → ℕ} (hc : 0 < c) (hc_le : c ≤ 1)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop,
      let Smax := 55 * T0 n / 1000
      let K_lo := 354 * T0 n / 1000
      let W := 115 * T0 n / 1000
      1000 ≤ n ∧
      (10000 : ℝ) ≤ Real.log (n : ℝ) ∧
      (c / 2) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) ∧
      (t n : ℝ) ≤ (101 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ∧
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ ((35 : ℝ) / 100) < min (c / 2000000) (1 / 1000000) ∧
      20 * Real.log (n : ℝ) / Real.log 2 ≤ (T0 n : ℝ) ∧
      (50000 : ℝ) ≤ (T0 n : ℝ) ∧
      0 < W ∧
      2 * (K_lo + W - 1) + Smax < T0 n ∧
      (33 / 10 : ℝ) * Real.log (n : ℝ) ≤ (W : ℝ) ∧
      ((Smax + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) ∧
      (∀ k, K_lo ≤ k → k ≤ T0 n - K_lo →
        (342 / 10000 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 20) / Real.log (n : ℝ) ≤ ((microPrimes k).card : ℝ)) ∧
      microShell (2 * (n / Y n)) < K_lo ∧
      T0 n - K_lo < microShell (Y n / 2) ∧
      Z0 n < 2 * (n / Y n) := by
  obtain ⟨K₂, hK₂_ge, hK₂⟩ := exists_microPrimes_card_bounds
  have he_ub := e_upper_bounds_eventually hc hc_le ht
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 694 / 1000 := by linarith only [Real.log_two_lt_d9]
  have hq_ratio : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ ((35 : ℝ) / 100))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ ((175 : ℝ) / 1000)) ^ 2)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ((175 : ℝ) / 1000)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 175 / 1000)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
      simpa using h0.pow 2
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
  have hlog_thresh : (0 : ℝ) < min (c / 2000000) (1 / 1000000) := by positivity
  filter_upwards [he_ub, eventually_ge_atTop 1000,
    hlog_top.eventually (eventually_ge_atTop (1000 * ((K₂ : ℝ) + 100) + 10000)),
    hq_ratio.eventually (gt_mem_nhds hlog_thresh)] with n h_eub hn hlog_big hqr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK2_nn : (0 : ℝ) ≤ (K₂ : ℝ) := Nat.cast_nonneg _
  have hlog_10k : (10000 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlog_big, hK2_nn]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_10k]
  have hT0_lo : 20 * Real.log (n : ℝ) / Real.log 2 ≤ (T0 n : ℝ) := by
    have hlt : n ^ 20 < 2 ^ T0 n := Nat.lt_pow_succ_log_self (by decide) (n ^ 20)
    have hltR : (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (T0 n) := by exact_mod_cast hlt
    have hlg := Real.log_lt_log (pow_pos hn_pos 20) hltR
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg
    exact (div_le_iff₀ hlog2_pos).mpr (by linarith only [hlg])
  have hT0_hi : (T0 n : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 + 1 := by
    have hle : 2 ^ (T0 n - 1) ≤ n ^ 20 := by
      dsimp only [T0]; simp only [Nat.add_sub_cancel]
      exact Nat.pow_log_le_self 2 (pow_ne_zero 20 (by omega))
    have hleR : (2 : ℝ) ^ (T0 n - 1) ≤ (n : ℝ) ^ (20 : ℕ) := by exact_mod_cast hle
    have hlg := Real.log_le_log (pow_pos (by norm_num) _) hleR
    rw [Real.log_pow, Real.log_pow] at hlg
    have hT0_ge1 : 1 ≤ T0 n := by dsimp only [T0]; omega
    rw [Nat.cast_sub hT0_ge1, Nat.cast_one] at hlg; push_cast at hlg
    have hdiv := (le_div_iff₀ hlog2_pos).mpr (by linarith only [hlg] : ((T0 n : ℝ) - 1) * Real.log 2 ≤ 20 * Real.log (n : ℝ))
    linarith only [hdiv]
  have hT0_mul_lo : 20 * Real.log (n : ℝ) ≤ (T0 n : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hT0_lo
  have hT0_mul_hi : (T0 n : ℝ) * Real.log 2 ≤ 20 * Real.log (n : ℝ) + Real.log 2 := by
    have h1 := (le_div_iff₀ hlog2_pos).mp (by linarith only [hT0_hi] : (T0 n : ℝ) - 1 ≤ 20 * Real.log (n : ℝ) / Real.log 2)
    linarith only [h1]
  have hT0_ge28 : (288 / 10 : ℝ) * Real.log (n : ℝ) ≤ (T0 n : ℝ) := by
    nlinarith only [hT0_mul_lo, hlog2_hi, hlog_pos]
  have hT0_le29 : (T0 n : ℝ) ≤ (29 / 1 : ℝ) * Real.log (n : ℝ) + 1 := by
    nlinarith only [hT0_mul_hi, hlog2_lo, hlog2_hi, hlog_pos]
  have hT0_50k : (50000 : ℝ) ≤ (T0 n : ℝ) := by linarith only [hT0_ge28, hlog_10k]
  have hT0_K2 : 1000 * (K₂ + 100) ≤ T0 n := by
    have hR : (1000 * (K₂ + 100) : ℝ) ≤ (T0 n : ℝ) := by
      linarith only [hT0_ge28, hlog_big, hK2_nn]
    exact_mod_cast hR
  set Smax : ℕ := 55 * T0 n / 1000
  set K_lo : ℕ := 354 * T0 n / 1000
  set W : ℕ := 115 * T0 n / 1000
  have hW_ge : (33 / 10 : ℝ) * Real.log (n : ℝ) ≤ (W : ℝ) := by
    have h1 : 115 * T0 n ≤ 1000 * W + 999 := by omega
    have h1R : (115 : ℝ) * (T0 n : ℝ) ≤ 1000 * (W : ℝ) + 999 := by exact_mod_cast h1
    linarith only [h1R, hT0_ge28, hlog_10k]
  have hSmax_le : ((Smax + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : 1000 * Smax ≤ 55 * T0 n := by omega
    have h1R : (1000 : ℝ) * (Smax : ℝ) ≤ 55 * (T0 n : ℝ) := by exact_mod_cast h1
    push_cast; linarith only [h1R, hT0_le29, hlog_10k]
  have hY_pow_big : (20 : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := by
    have hlog20 : Real.log 20 ≤ 4 := by
      have h20 : (20 : ℝ) ≤ Real.exp 4 := by
        have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h4 : (5 / 2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h25 4
        rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
      calc Real.log 20 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h20
        _ = 4 := Real.log_exp 4
    have h1 := Real.exp_le_exp.mpr (by linarith only [hlog20, hlog_10k] : Real.log 20 ≤ (13 / 20 : ℝ) * Real.log (n : ℝ))
    rwa [Real.exp_log (by norm_num), mul_comm, ← Real.rpow_def_of_pos hn_pos] at h1
  have hY_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) ≤ (Y n : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((13 : ℝ) / 20))
    change (n : ℝ) ^ ((13 : ℝ) / 20) < (Y n : ℝ) + 1 at hlt
    linarith only [hlt, hY_pow_big]
  have hY_pos : (0 : ℝ) < (Y n : ℝ) := by linarith only [hY_ge, hY_pow_big]
  refine ⟨hn, hlog_10k, h_eub.1, h_eub.2.1, hqr, hT0_lo, hT0_50k, by omega, by omega,
    hW_ge, hSmax_le, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    have hk_K2 : K₂ ≤ k := by omega
    have hbd := (hK₂ k hk_K2).1
    have hkk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog_k_pos : 0 < Real.log ((2 : ℝ) ^ ((k : ℝ) / 20)) := by
      rw [Real.log_rpow (by norm_num)]; exact mul_pos (div_pos hkk_pos (by norm_num)) hlog2_pos
    have hlog_k_le : Real.log ((2 : ℝ) ^ ((k : ℝ) / 20)) ≤ Real.log (n : ℝ) := by
      rw [Real.log_rpow (by norm_num)]
      have h1 : (10 : ℝ) * (k : ℝ) ≤ 7 * (T0 n : ℝ) := by exact_mod_cast (by omega : 10 * k ≤ 7 * T0 n)
      nlinarith only [h1, hT0_mul_hi, hlog2_pos, hlog2_hi, hlog_10k]
    exact (div_le_div_of_nonneg_left (by positivity) hlog_k_pos hlog_k_le).trans hbd
  · have hdiv_le : ((2 * (n / Y n) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ ((7 : ℝ) / 20) := by
      have h1 : ((n / Y n : ℕ) : ℝ) ≤ (n : ℝ) / (Y n : ℝ) := by
        rw [le_div_iff₀ hY_pos]; exact_mod_cast Nat.div_mul_le_self n (Y n)
      have h2 : (n : ℝ) / (Y n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 20) := by
        rw [div_le_iff₀ hY_pos]
        have hsp : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hY_ge, hsp, Real.rpow_pos_of_pos hn_pos ((7 : ℝ) / 20)]
      push_cast; linarith only [h1, h2]
    by_cases h0 : 2 * (n / Y n) = 0
    · rw [h0]; simp [microShell]; omega
    · have h20 : (2 * (n / Y n)) ^ 20 ≠ 0 := pow_ne_zero 20 h0
      have hle_ms : (microShell (2 * (n / Y n)) : ℝ) ≤
          20 * Real.log (4 * (n : ℝ) ^ ((7 : ℝ) / 20)) / Real.log 2 := by
        have h1 := nat_log_le_real_log_div (q := 2) (m := (2 * (n / Y n)) ^ 20) (by decide) (Nat.pos_of_ne_zero h20)
        have h2 : Real.log (((2 * (n / Y n)) ^ 20 : ℕ) : ℝ) ≤
            20 * Real.log (4 * (n : ℝ) ^ ((7 : ℝ) / 20)) := by
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) hdiv_le) (by norm_num)
        exact h1.trans (div_le_div_of_nonneg_right h2 hlog2_pos.le)
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos] at hle_ms
      have hlog4 : Real.log 4 ≤ 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; push_cast; linarith only []
      have h42 : Real.log 4 / Real.log 2 ≤ 2 := (div_le_iff₀ hlog2_pos).mpr hlog4
      have hrew : 20 * (Real.log 4 + 7 / 20 * Real.log (n : ℝ)) / Real.log 2 =
          (7 / 20 : ℝ) * (20 * Real.log (n : ℝ) / Real.log 2) + 20 * (Real.log 4 / Real.log 2) := by
        field_simp [hlog2_pos.ne']; ring
      have hK_ge : (354 / 1000 : ℝ) * (T0 n : ℝ) - 1 ≤ (K_lo : ℝ) := by
        have : 354 * T0 n ≤ 1000 * K_lo + 999 := by omega
        have hR : (354 : ℝ) * (T0 n : ℝ) ≤ 1000 * (K_lo : ℝ) + 999 := by exact_mod_cast this
        linarith only [hR]
      have hlt_R : (microShell (2 * (n / Y n)) : ℝ) < (K_lo : ℝ) := by
        linarith only [hle_ms, hrew, h42, hT0_lo, hK_ge, hT0_50k]
      exact_mod_cast hlt_R
  · have hY2_ge : (1 / 5 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) ≤ ((Y n / 2 : ℕ) : ℝ) := by
      have h1 : Y n ≤ 2 * (Y n / 2) + 1 := by omega
      have h1R : (Y n : ℝ) ≤ 2 * ((Y n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith only [h1R, hY_ge, hY_pow_big]
    have hms_ge : 20 * Real.log ((1 / 5 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) / Real.log 2 - 1 ≤
        (microShell (Y n / 2) : ℝ) := by
      have hlt : (Y n / 2) ^ 20 < 2 ^ (microShell (Y n / 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      have hltR : ((Y n / 2 : ℕ) : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (microShell (Y n / 2) + 1) := by
        exact_mod_cast hlt
      have hY2_pos : (0 : ℝ) < ((Y n / 2 : ℕ) : ℝ) := by linarith only [hY2_ge, hY_pow_big]
      have hlg := Real.log_lt_log (pow_pos hY2_pos 20) hltR
      rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at hlg; push_cast at hlg
      have h1 : 20 * Real.log ((1 / 5 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ≤
          20 * Real.log ((Y n / 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hY2_ge) (by norm_num)
      have h2 := (div_le_iff₀ hlog2_pos).mpr
        (by linarith only [h1, hlg] : 20 * Real.log ((1 / 5 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ≤ ((microShell (Y n / 2) : ℝ) + 1) * Real.log 2)
      linarith only [h2]
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos,
      one_div, Real.log_inv] at hms_ge
    have hlog5 : Real.log 5 ≤ 3 * Real.log 2 := by
      have : (5 : ℝ) ≤ 2 ^ (3 : ℕ) := by norm_num
      have h1 := Real.log_le_log (by norm_num) this
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have h52 : Real.log 5 / Real.log 2 ≤ 3 := (div_le_iff₀ hlog2_pos).mpr hlog5
    have hrew : 20 * (-Real.log 5 + 13 / 20 * Real.log (n : ℝ)) / Real.log 2 =
        (13 / 20 : ℝ) * (20 * Real.log (n : ℝ) / Real.log 2) - 20 * (Real.log 5 / Real.log 2) := by
      field_simp [hlog2_pos.ne']; ring
    have hK_R : ((T0 n - K_lo : ℕ) : ℝ) ≤ (647 / 1000 : ℝ) * (T0 n : ℝ) + 1 := by
      have h1 : 1000 * (T0 n - K_lo) ≤ 647 * T0 n + 1000 := by omega
      have h1R : (1000 : ℝ) * ((T0 n - K_lo : ℕ) : ℝ) ≤ 647 * (T0 n : ℝ) + 1000 := by exact_mod_cast h1
      linarith only [h1R]
    have hlt_R : ((T0 n - K_lo : ℕ) : ℝ) < (microShell (Y n / 2) : ℝ) := by
      linarith only [hms_ge, hrew, h52, hT0_hi, hK_R, hT0_50k]
    exact_mod_cast hlt_R
  · have hY_le : (Y n : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hdiv_ge : (n : ℝ) ^ ((7 : ℝ) / 20) - 1 ≤ ((n / Y n : ℕ) : ℝ) := by
      have h1 : n < Y n * (n / Y n + 1) := Nat.lt_mul_div_succ n (by exact_mod_cast hY_pos)
      have h1R : (n : ℝ) < (Y n : ℝ) * (((n / Y n : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      have hsp : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [h1R, hY_le, hsp, Real.rpow_pos_of_pos hn_pos ((7 : ℝ) / 20)]
    have hZ0_le : (Z0 n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have h4_le : (n : ℝ) ^ ((4 : ℝ) / 1000) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h7_gt : (10 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := by
      have hlog10 : Real.log 10 ≤ 4 := by
        have h10 : (10 : ℝ) ≤ Real.exp 4 := by
          have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have h4 : (5 / 2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h25 4
          rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
        calc Real.log 10 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h10
          _ = 4 := Real.log_exp 4
      have h1 := Real.exp_le_exp.mpr (by linarith only [hlog10, hlog_10k] : Real.log 10 ≤ (7 / 20 : ℝ) * Real.log (n : ℝ))
      rwa [Real.exp_log (by norm_num), mul_comm, ← Real.rpow_def_of_pos hn_pos] at h1
    have hR : (Z0 n : ℝ) < ((2 * (n / Y n) : ℕ) : ℝ) := by
      push_cast; linarith only [hdiv_ge, hZ0_le, h4_le, h7_gt]
    exact_mod_cast hR

/-- Deterministic Round 2 flow condition for `build_T_round2`. -/
private lemma round2_flow_cond_of_geom {n t_n M₂_cap M₂_total : ℕ} {bins₂' : Fin M₂_total → ℕ}
    (hn : 1000 ≤ n) (hlog_10k : (10000 : ℝ) ≤ Real.log (n : ℝ))
    (ht_hi : (t_n : ℝ) ≤ (101 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))
    (hqr1 : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ ((35 : ℝ) / 100) < 1 / 1000000)
    (hT0_lo : 20 * Real.log (n : ℝ) / Real.log 2 ≤ (T0 n : ℝ))
    (hW_pos : 0 < 115 * T0 n / 1000)
    (hK_sep : 2 * (354 * T0 n / 1000 + 115 * T0 n / 1000 - 1) + 55 * T0 n / 1000 < T0 n)
    (hW_ge : (33 / 10 : ℝ) * Real.log (n : ℝ) ≤ ((115 * T0 n / 1000 : ℕ) : ℝ))
    (hq_range : ∀ k, 354 * T0 n / 1000 ≤ k → k ≤ T0 n - 354 * T0 n / 1000 →
      (342 / 10000 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 20) / Real.log (n : ℝ) ≤ ((microPrimes k).card : ℝ))
    (hM2_cap_ub : (M₂_cap : ℝ) ≤ (26 / 1000000000 : ℝ) * (t_n : ℝ))
    (hfib_b2 : ∀ x, 1 ≤ x → (fiberCard bins₂' x : ℝ) ≤ (25230 : ℝ) * (M₂_cap : ℝ) / (x : ℝ) + 4) :
    let Smax := 55 * T0 n / 1000
    let K_lo := 354 * T0 n / 1000
    let W := 115 * T0 n / 1000
    ∀ s ≤ Smax, ∀ r < W, ∀ (m : ℕ),
      m ≤ (Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card / W + 1 →
      m ≤ (microPrimes (K_lo + r)).card * (microPrimes (T0 n - s - (K_lo + r))).card ∨
      ∀ u, 1 < u → microShell u = s →
        (fiberCard bins₂' u / W + 1) *
          (m / ((microPrimes (K_lo + r)).card * (microPrimes (T0 n - s - (K_lo + r))).card) + 2) ≤ m := by
  intro Smax K_lo W s hs r hr m _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_10k]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_hi : Real.log 2 ≤ 694 / 1000 := by linarith only [Real.log_two_lt_d9]
  set q₁ := (microPrimes (K_lo + r)).card
  set q₂ := (microPrimes (T0 n - s - (K_lo + r))).card
  by_cases hle : m ≤ q₁ * q₂
  · exact Or.inl hle
  · refine Or.inr fun u hu1 hus => ?_
    push Not at hle
    have hq₁_lb := hq_range (K_lo + r) (by omega) (by omega)
    have hq₂_lb := hq_range (T0 n - s - (K_lo + r)) (by omega) (by omega)
    have hq₁_pos : 0 < q₁ := by
      have : (0 : ℝ) < (q₁ : ℝ) := lt_of_lt_of_le (by positivity) hq₁_lb
      exact_mod_cast this
    have hq₂_pos : 0 < q₂ := by
      have : (0 : ℝ) < (q₂ : ℝ) := lt_of_lt_of_le (by positivity) hq₂_lb
      exact_mod_cast this
    have hqq_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁_pos hq₂_pos
    have hm_div_ge1 : 1 ≤ m / (q₁ * q₂) := (Nat.le_div_iff_mul_le hqq_pos).mpr (by omega)
    have hfac2_le : ((m / (q₁ * q₂) + 2 : ℕ) : ℝ) ≤ 3 * (m : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      have h1 : m / (q₁ * q₂) + 2 ≤ 3 * (m / (q₁ * q₂)) := by omega
      have h2 : ((m / (q₁ * q₂) : ℕ) : ℝ) ≤ (m : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
        rw [le_div_iff₀ (by exact_mod_cast hqq_pos)]
        exact_mod_cast Nat.div_mul_le_self m (q₁ * q₂)
      have h1R : ((m / (q₁ * q₂) + 2 : ℕ) : ℝ) ≤ 3 * ((m / (q₁ * q₂) : ℕ) : ℝ) := by exact_mod_cast h1
      have hrew : 3 * ((m : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) = 3 * (m : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
      linarith only [h1R, h2, hrew]
    have hfib_div : ((fiberCard bins₂' u / W + 1 : ℕ) : ℝ) ≤
        (25230 : ℝ) * (M₂_cap : ℝ) / ((W : ℝ) * (u : ℝ)) + 2 := by
      have hW_ge4 : (4 : ℝ) ≤ (W : ℝ) := by linarith only [hW_ge, hlog_10k]
      have h1 : ((fiberCard bins₂' u / W : ℕ) : ℝ) ≤ (fiberCard bins₂' u : ℝ) / (W : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hW_pos)]
        exact_mod_cast Nat.div_mul_le_self _ _
      have h2 : (fiberCard bins₂' u : ℝ) / (W : ℝ) ≤
          ((25230 : ℝ) * (M₂_cap : ℝ) / (u : ℝ) + 4) / (W : ℝ) :=
        div_le_div_of_nonneg_right (hfib_b2 u (by omega)) (Nat.cast_nonneg _)
      have h3 : (4 : ℝ) / (W : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hW_pos)).mpr hW_ge4
      have h4 : ((25230 : ℝ) * (M₂_cap : ℝ) / (u : ℝ) + 4) / (W : ℝ) =
          (25230 : ℝ) * (M₂_cap : ℝ) / ((W : ℝ) * (u : ℝ)) + 4 / (W : ℝ) := by ring
      push_cast; linarith only [h1, h2, h3, h4]
    have hu_lb : (2 : ℝ) ^ ((s : ℝ) / 20) ≤ (u : ℝ) := (microShell_rpow_bounds (by omega) hus).1
    have hpow_T0 : (n : ℝ) ≤ (2 : ℝ) ^ ((T0 n : ℝ) / 20) := by
      have hlt : n ^ 20 < 2 ^ T0 n := Nat.lt_pow_succ_log_self (by decide) (n ^ 20)
      have hltR : (n : ℝ) ^ (20 : ℝ) ≤ (2 : ℝ) ^ ((T0 n : ℕ) : ℝ) := by
        rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        exact_mod_cast hlt.le
      have hr' := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hltR (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul (by norm_num)] at hr'
      have h1 : (20 : ℝ) * (1 / 20 : ℝ) = 1 := by norm_num
      have h2 : ((T0 n : ℕ) : ℝ) * (1 / 20 : ℝ) = (T0 n : ℝ) / 20 := by ring
      rw [h1, Real.rpow_one, h2] at hr'; exact hr'
    have huqq_lb : (342 / 10000 : ℝ) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤
        (u : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by
      have hsum_exp : (s : ℝ) / 20 + ((K_lo + r : ℕ) : ℝ) / 20 +
          ((T0 n - s - (K_lo + r) : ℕ) : ℝ) / 20 = (T0 n : ℝ) / 20 := by
        have hN : s + (K_lo + r) + (T0 n - s - (K_lo + r)) = T0 n := by omega
        have hR : (s : ℝ) + ((K_lo + r : ℕ) : ℝ) + ((T0 n - s - (K_lo + r) : ℕ) : ℝ) = (T0 n : ℝ) := by
          exact_mod_cast hN
        linarith only [hR]
      have hprod_2 : (2 : ℝ) ^ ((s : ℝ) / 20) * (2 : ℝ) ^ (((K_lo + r : ℕ) : ℝ) / 20) *
          (2 : ℝ) ^ (((T0 n - s - (K_lo + r) : ℕ) : ℝ) / 20) = (2 : ℝ) ^ ((T0 n : ℝ) / 20) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), hsum_exp]
      have hq₁_nn : 0 ≤ (342 / 10000 : ℝ) * (2 : ℝ) ^ (((K_lo + r : ℕ) : ℝ) / 20) / Real.log (n : ℝ) := by positivity
      have hq₂_nn : 0 ≤ (342 / 10000 : ℝ) * (2 : ℝ) ^ (((T0 n - s - (K_lo + r) : ℕ) : ℝ) / 20) / Real.log (n : ℝ) := by positivity
      calc (342 / 10000 : ℝ) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2
        _ ≤ (342 / 10000 : ℝ) ^ 2 * (2 : ℝ) ^ ((T0 n : ℝ) / 20) / (Real.log (n : ℝ)) ^ 2 := by
            gcongr
        _ = (2 : ℝ) ^ ((s : ℝ) / 20) *
            ((342 / 10000 : ℝ) * (2 : ℝ) ^ (((K_lo + r : ℕ) : ℝ) / 20) / Real.log (n : ℝ)) *
            ((342 / 10000 : ℝ) * (2 : ℝ) ^ (((T0 n - s - (K_lo + r) : ℕ) : ℝ) / 20) / Real.log (n : ℝ)) := by
            rw [← hprod_2]; ring
        _ ≤ (u : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) :=
            mul_le_mul (mul_le_mul hu_lb hq₁_lb hq₁_nn (Nat.cast_nonneg _)) hq₂_lb hq₂_nn
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hWuqq : (33 / 10 : ℝ) * (342 / 10000 : ℝ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (W : ℝ) * (u : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by
      calc (33 / 10 : ℝ) * (342 / 10000 : ℝ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ))
        _ = ((33 / 10 : ℝ) * Real.log (n : ℝ)) *
              ((342 / 10000 : ℝ) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
            field_simp [hlog_pos.ne']
        _ ≤ (W : ℝ) * ((u : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) :=
            mul_le_mul hW_ge huqq_lb (by positivity) (Nat.cast_nonneg _)
        _ = (W : ℝ) * (u : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by ring
    have hqq_big : (1000 : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := by
      have hT0m := (div_le_iff₀ hlog2_pos).mp hT0_lo
      have hK1 : (354 / 1000 : ℝ) * (T0 n : ℝ) - 1 ≤ ((K_lo + r : ℕ) : ℝ) := by
        have : 354 * T0 n ≤ 1000 * K_lo + 999 := by omega
        have hR : (354 : ℝ) * (T0 n : ℝ) ≤ 1000 * (K_lo : ℝ) + 999 := by exact_mod_cast this
        push_cast; linarith only [hR, Nat.cast_nonneg (α := ℝ) r]
      have hexp : (35 : ℝ) / 100 * Real.log (n : ℝ) ≤ (((K_lo + r : ℕ) : ℝ) / 20) * Real.log 2 := by
        nlinarith only [hK1, hT0m, hlog2_pos, hlog2_hi, hlog_10k]
      have hrp : (n : ℝ) ^ ((35 : ℝ) / 100) ≤ (2 : ℝ) ^ (((K_lo + r : ℕ) : ℝ) / 20) := by
        rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num)]
        exact Real.exp_le_exp.mpr (by linarith only [hexp])
      have hq₁_ge : (342 / 10000 : ℝ) * (n : ℝ) ^ ((35 : ℝ) / 100) / Real.log (n : ℝ) ≤ (q₁ : ℝ) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by norm_num)) hlog_pos.le).trans hq₁_lb
      have hpow35 : 0 < (n : ℝ) ^ ((35 : ℝ) / 100) := Real.rpow_pos_of_pos hn_pos _
      rw [div_lt_iff₀ hpow35] at hqr1
      have hq1_1000 : (1000 : ℝ) ≤ (q₁ : ℝ) := by
        have h1 : 1000 * Real.log (n : ℝ) ≤ (342 / 10000 : ℝ) * (n : ℝ) ^ ((35 : ℝ) / 100) := by
          nlinarith only [hqr1, hlog_10k]
        exact ((le_div_iff₀ hlog_pos).mpr h1).trans hq₁_ge
      have hq₂_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_pos
      nlinarith only [hq1_1000, hq₂_ge1]
    have hterm1 : 3 * (25230 : ℝ) * (M₂_cap : ℝ) / ((W : ℝ) * (u : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ≤ 9 / 10 := by
      have hden_pos : (0 : ℝ) < (W : ℝ) * (u : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by
        have hu_p : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
        have hW_p : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
        have hq1_p : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
        have hq2_p : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂_pos
        positivity
      rw [div_le_iff₀ hden_pos]
      have hM2_n : (M₂_cap : ℝ) ≤ (26 / 1000000000 : ℝ) * ((101 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) :=
        hM2_cap_ub.trans (mul_le_mul_of_nonneg_left ht_hi (by norm_num))
      have hnl_pos : (0 : ℝ) < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
      have hcoef : 3 * (25230 : ℝ) * ((26 / 1000000000 : ℝ) * (101 / 100 : ℝ)) ≤
          (9 / 10 : ℝ) * ((33 / 10 : ℝ) * (342 / 10000 : ℝ) ^ 2) := by norm_num
      calc 3 * (25230 : ℝ) * (M₂_cap : ℝ)
        _ ≤ 3 * (25230 : ℝ) * ((26 / 1000000000 : ℝ) * ((101 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hM2_n (by norm_num)
        _ = (3 * (25230 : ℝ) * ((26 / 1000000000 : ℝ) * (101 / 100 : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
        _ ≤ ((9 / 10 : ℝ) * ((33 / 10 : ℝ) * (342 / 10000 : ℝ) ^ 2)) * ((n : ℝ) / Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef hnl_pos.le
        _ = (9 / 10 : ℝ) * ((33 / 10 : ℝ) * (342 / 10000 : ℝ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ))) := by ring
        _ ≤ (9 / 10 : ℝ) * ((W : ℝ) * (u : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left hWuqq (by norm_num)
    have hterm2 : 6 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by exact_mod_cast hqq_pos)]; linarith only [hqq_big]
    have hprod_R : ((fiberCard bins₂' u / W + 1 : ℕ) : ℝ) * ((m / (q₁ * q₂) + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      calc ((fiberCard bins₂' u / W + 1 : ℕ) : ℝ) * ((m / (q₁ * q₂) + 2 : ℕ) : ℝ)
        _ ≤ ((25230 : ℝ) * (M₂_cap : ℝ) / ((W : ℝ) * (u : ℝ)) + 2) *
              (3 * (m : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) :=
            mul_le_mul hfib_div hfac2_le (Nat.cast_nonneg _) (by positivity)
        _ = (3 * (25230 : ℝ) * (M₂_cap : ℝ) / ((W : ℝ) * (u : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) +
              6 / ((q₁ : ℝ) * (q₂ : ℝ))) * (m : ℝ) := by ring
        _ ≤ (9 / 10 + 1 / 10 : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hterm1, hterm2]) hm_nn
        _ = (m : ℝ) := by ring
    exact_mod_cast hprod_R

/-- Deterministic Band 3 consumption bound `≤ (1 / 1000) * t_n / p` for `T_round2`. -/
private lemma round2_band3_of_geom {n t_n M₂_cap M₂_total Y_eff : ℕ} {c : ℝ}
    {bins₂' : Fin M₂_total → ℕ} {T : Finset ℕ} {U₁ U₂ : ℕ → ℕ}
    (hn : 1000 ≤ n) (hc : 0 < c) (hc_le : c ≤ 1)
    (hlog_10k : (10000 : ℝ) ≤ Real.log (n : ℝ))
    (ht_lo : (c / 2) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t_n : ℝ))
    (hqr_c : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ ((35 : ℝ) / 100) < c / 2000000)
    (hW_pos : 0 < 115 * T0 n / 1000)
    (hK_sep : 2 * (354 * T0 n / 1000 + 115 * T0 n / 1000 - 1) + 55 * T0 n / 1000 < T0 n)
    (hW_ge : (33 / 10 : ℝ) * Real.log (n : ℝ) ≤ ((115 * T0 n / 1000 : ℕ) : ℝ))
    (hSmax_le : ((55 * T0 n / 1000 + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hq_range : ∀ k, 354 * T0 n / 1000 ≤ k → k ≤ T0 n - 354 * T0 n / 1000 →
      (342 / 10000 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 20) / Real.log (n : ℝ) ≤ ((microPrimes k).card : ℝ))
    (hZ0_lt_band : Z0 n < 2 * (n / Y n))
    (hM2_cap_ub : (M₂_cap : ℝ) ≤ (26 / 1000000000 : ℝ) * (t_n : ℝ))
    (hM2_le : M₂_total ≤ M₂_cap) (hYeff_hi : Y_eff ≤ Y n)
    (hgt1 : ∀ i : Fin M₂_total, 1 < bins₂' i)
    (hshell_le : ∀ i : Fin M₂_total, microShell (bins₂' i) ≤ 55 * T0 n / 1000)
    (hU1_ub : ∀ r < 115 * T0 n / 1000, U₁ (354 * T0 n / 1000 + r) ≤ M₂_total / (115 * T0 n / 1000) + 1)
    (hT_k1 : ∀ r < 115 * T0 n / 1000, ∀ p ∈ microPrimes (354 * T0 n / 1000 + r),
      (∏ b ∈ T, b).factorization p ≤
        U₁ (354 * T0 n / 1000 + r) / (microPrimes (354 * T0 n / 1000 + r)).card +
        (∑ s ∈ Finset.Icc 0 (55 * T0 n / 1000),
          ((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card /
              (115 * T0 n / 1000) + 1) /
            (microPrimes (T0 n - s - (354 * T0 n / 1000 + r))).card) +
        (55 * T0 n / 1000 + 1))
    (hU2_ub : ∀ k₂ ∈ Finset.Icc (T0 n - 55 * T0 n / 1000 - (354 * T0 n / 1000 + 115 * T0 n / 1000 - 1))
        (T0 n - 354 * T0 n / 1000),
      U₂ k₂ ≤ M₂_total / (115 * T0 n / 1000) + (55 * T0 n / 1000 + 1))
    (hT_k2 : ∀ k₂ ∈ Finset.Icc (T0 n - 55 * T0 n / 1000 - (354 * T0 n / 1000 + 115 * T0 n / 1000 - 1))
        (T0 n - 354 * T0 n / 1000),
      ∀ p ∈ microPrimes k₂,
        (∏ b ∈ T, b).factorization p ≤ U₂ k₂ / (microPrimes k₂).card + (55 * T0 n / 1000 + 1))
    (hT_zero : ∀ p, p.Prime → Z0 n < p →
      (∀ r < 115 * T0 n / 1000, p ∉ microPrimes (354 * T0 n / 1000 + r)) →
      (∀ k₂ ∈ Finset.Icc (T0 n - 55 * T0 n / 1000 - (354 * T0 n / 1000 + 115 * T0 n / 1000 - 1))
        (T0 n - 354 * T0 n / 1000), p ∉ microPrimes k₂) →
      (∏ b ∈ T, b).factorization p = 0) :
    ∀ p, p.Prime → 2 * (n / Y n) < p → p ≤ Y_eff →
      ((∏ b ∈ T, b).factorization p : ℝ) ≤ (1 / 1000 : ℝ) * (t_n : ℝ) / (p : ℝ) := by
  set Smax : ℕ := 55 * T0 n / 1000
  set K_lo : ℕ := 354 * T0 n / 1000
  set W : ℕ := 115 * T0 n / 1000
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_10k]
  have h35_pos : 0 < (n : ℝ) ^ ((35 : ℝ) / 100) := Real.rpow_pos_of_pos hn_pos _
  rw [div_lt_iff₀ h35_pos] at hqr_c
  have hpow_sp : (n : ℝ) ^ ((65 : ℝ) / 100) * (n : ℝ) ^ ((35 : ℝ) / 100) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have ht_mul : (c / 2) * (n : ℝ) ≤ (t_n : ℝ) * Real.log (n : ℝ) := by
    have h1 := ht_lo; rw [← mul_div_assoc] at h1; exact (div_le_iff₀ hlog_pos).mp h1
  have hSmax_log : (((Smax + 1 : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ≤ (3 / 1000000 : ℝ) * (t_n : ℝ) := by
    have hpow_le : (n : ℝ) ^ ((35 : ℝ) / 100) ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have h35_65 : (n : ℝ) ^ ((35 : ℝ) / 100) ≤ (n : ℝ) ^ ((65 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have hlog_le35 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((35 : ℝ) / 100) := by
        nlinarith only [hqr_c, hlog_10k, hc_le, h35_pos]
      nlinarith only [h35_65, hlog_le35, hpow_sp, h35_pos]
    have h1 : (((Smax + 1 : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
      nlinarith only [hSmax_le, hlog_10k]
    have h2 : 3 * (Real.log (n : ℝ)) ^ 2 ≤ (3 / 1000000 : ℝ) * ((c / 2) * (n : ℝ) ^ ((35 : ℝ) / 100)) := by
      nlinarith only [hqr_c]
    have h3 : (c / 2) * (n : ℝ) ^ ((35 : ℝ) / 100) ≤ (t_n : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans ht_lo
    nlinarith only [h1, h2, h3]
  have hM2_log : ((M₂_cap : ℝ) / (W : ℝ)) * Real.log (n : ℝ) ≤ (1 / 100000000 : ℝ) * (t_n : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hW_pos)]
    have h33 : (33 / 10 : ℝ) * Real.log (n : ℝ) * ((1 / 100000000 : ℝ) * (t_n : ℝ)) ≤
        (1 / 100000000 : ℝ) * (t_n : ℝ) * (W : ℝ) := by
      nlinarith only [hW_ge, Nat.cast_nonneg (α := ℝ) t_n]
    nlinarith only [hM2_cap_ub, h33, hlog_pos]
  intro p hp hplo hphi
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_le_n65 : (p : ℝ) ≤ (n : ℝ) ^ ((65 : ℝ) / 100) := by
    rw [show ((65 : ℝ) / 100) = (13 : ℝ) / 20 by norm_num]
    exact (Nat.cast_le.mpr (hphi.trans hYeff_hi)).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
  have hSmax_p : ((Smax + 1 : ℕ) : ℝ) * (p : ℝ) ≤ (1 / 10000 : ℝ) * (t_n : ℝ) := by
    have h1 : ((Smax + 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (n : ℝ) ≤
        (1 / 10000 : ℝ) * ((t_n : ℝ) * Real.log (n : ℝ)) := by
      calc ((Smax + 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (n : ℝ)
        _ ≤ (2 * Real.log (n : ℝ)) * (n : ℝ) ^ ((65 : ℝ) / 100) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hSmax_le hp_le_n65 hp_pos.le (by positivity)) hlog_pos.le
        _ = 2 * (n : ℝ) ^ ((65 : ℝ) / 100) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ 2 * (n : ℝ) ^ ((65 : ℝ) / 100) * ((c / 2000000) * (n : ℝ) ^ ((35 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_left hqr_c.le (by positivity)
        _ = (c / 1000000) * ((n : ℝ) ^ ((65 : ℝ) / 100) * (n : ℝ) ^ ((35 : ℝ) / 100)) := by ring
        _ = (c / 1000000) * (n : ℝ) := by rw [hpow_sp]
        _ ≤ (1 / 10000 : ℝ) * ((c / 2) * (n : ℝ)) := by nlinarith only [hc, hn_pos]
        _ ≤ (1 / 10000 : ℝ) * ((t_n : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left ht_mul (by norm_num)
    nlinarith only [h1, hlog_pos]
  have hq_of_k : ∀ k : ℕ, K_lo ≤ k → k ≤ T0 n - K_lo → microShell p ≤ k →
      (17 / 1000 : ℝ) * (p : ℝ) / Real.log (n : ℝ) ≤ ((microPrimes k).card : ℝ) := by
    intro k hk1 hk2 hms_le
    have hp_ub : (p : ℝ) ≤ 2 * (2 : ℝ) ^ ((k : ℝ) / 20) := by
      have h1 := (microShell_rpow_bounds hp.one_lt.le rfl).2
      have h2 : (2 : ℝ) ^ ((microShell p : ℝ) / 20) ≤ (2 : ℝ) ^ ((k : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (by exact_mod_cast hms_le) (by norm_num))
      linarith only [h1, h2]
    have hstep : (17 / 1000 : ℝ) * (p : ℝ) / Real.log (n : ℝ) ≤
        (342 / 10000 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 20) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right
        (by nlinarith only [hp_ub, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((k : ℝ) / 20)])
        hlog_pos.le
    exact hstep.trans (hq_range k hk1 hk2)
  have hdiv_core : ∀ (A Q : ℝ), 0 ≤ A →
      (17 / 1000 : ℝ) * (p : ℝ) / Real.log (n : ℝ) ≤ Q →
      A ≤ (M₂_cap : ℝ) / (W : ℝ) + ((Smax + 1 : ℕ) : ℝ) + 1 →
      A / Q ≤ (1 / 4000 : ℝ) * (t_n : ℝ) / (p : ℝ) := by
    intro A Q _ hQ_lb hA_ub
    have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ_lb
    rw [div_le_div_iff₀ hQ_pos hp_pos]
    have hA_log : A * Real.log (n : ℝ) ≤ (4 / 1000000 : ℝ) * (t_n : ℝ) := by
      nlinarith only [hA_ub, hM2_log, hSmax_log, hlog_pos, Nat.cast_nonneg (α := ℝ) t_n]
    have hQp : (17 / 1000 : ℝ) * (p : ℝ) ≤ Q * Real.log (n : ℝ) := (div_le_iff₀ hlog_pos).mp hQ_lb
    have ht_nn : 0 ≤ (t_n : ℝ) := Nat.cast_nonneg _
    have hmul : A * (p : ℝ) * Real.log (n : ℝ) ≤ (1 / 4000 : ℝ) * (t_n : ℝ) * (Q * Real.log (n : ℝ)) := by
      calc A * (p : ℝ) * Real.log (n : ℝ)
        _ = (A * Real.log (n : ℝ)) * (p : ℝ) := by ring
        _ ≤ ((4 / 1000000 : ℝ) * (t_n : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_right hA_log hp_pos.le
        _ ≤ (1 / 4000 : ℝ) * (t_n : ℝ) * ((17 / 1000 : ℝ) * (p : ℝ)) := by nlinarith only [ht_nn, hp_pos]
        _ ≤ (1 / 4000 : ℝ) * (t_n : ℝ) * (Q * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hQp (by positivity)
    nlinarith only [hmul, hlog_pos]
  by_cases h1 : ∃ r < W, p ∈ microPrimes (K_lo + r)
  · obtain ⟨r, hr, hpm⟩ := h1
    have hbd := hT_k1 r hr p hpm
    have hms_eq : microShell p = K_lo + r := (mem_microPrimes_iff.mp hpm).2
    have hq1_lb := hq_of_k (K_lo + r) (by omega) (by omega) hms_eq.le
    have hq1_pos : 0 < (microPrimes (K_lo + r)).card := by
      have : (0 : ℝ) < ((microPrimes (K_lo + r)).card : ℝ) := lt_of_lt_of_le (by positivity) hq1_lb
      exact_mod_cast this
    have hterm1 : ((U₁ (K_lo + r) / (microPrimes (K_lo + r)).card : ℕ) : ℝ) ≤
        (1 / 4000 : ℝ) * (t_n : ℝ) / (p : ℝ) := by
      have hdiv : ((U₁ (K_lo + r) / (microPrimes (K_lo + r)).card : ℕ) : ℝ) ≤
          (U₁ (K_lo + r) : ℝ) / ((microPrimes (K_lo + r)).card : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hq1_pos)]; exact_mod_cast Nat.div_mul_le_self _ _
      have hU1_le : (U₁ (K_lo + r) : ℝ) ≤ (M₂_cap : ℝ) / (W : ℝ) + ((Smax + 1 : ℕ) : ℝ) + 1 := by
        have ha : (U₁ (K_lo + r) : ℝ) ≤ ((M₂_total / W : ℕ) : ℝ) + 1 := by exact_mod_cast hU1_ub r hr
        have hb : ((M₂_total / W : ℕ) : ℝ) ≤ (M₂_cap : ℝ) / (W : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hW_pos)]
          exact_mod_cast (Nat.div_mul_le_self M₂_total W).trans hM2_le
        linarith only [ha, hb, Nat.cast_nonneg (α := ℝ) (Smax + 1)]
      exact hdiv.trans (hdiv_core _ _ (Nat.cast_nonneg _) hq1_lb hU1_le)
    have hterm2 : ((∑ s ∈ Finset.Icc 0 Smax,
          ((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card / W + 1) /
            (microPrimes (T0 n - s - (K_lo + r))).card : ℕ) : ℝ) ≤
        (1 / 4000 : ℝ) * (t_n : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sum]
      set q_low : ℝ := (17 / 1000 : ℝ) * (p : ℝ) / Real.log (n : ℝ)
      have hq_low_pos : 0 < q_low := by positivity
      have hsum_step : ∑ s ∈ Finset.Icc 0 Smax,
          ((((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card / W + 1) /
            (microPrimes (T0 n - s - (K_lo + r))).card : ℕ) : ℝ) ≤
          (∑ s ∈ Finset.Icc 0 Smax,
            (((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card : ℝ) / (W : ℝ) + 1)) / q_low := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun s hs => ?_
        have hs' := (Finset.mem_Icc.mp hs).2
        have hq2_lb := hq_of_k (T0 n - s - (K_lo + r)) (by omega) (by omega) (by omega)
        have hq2_pos : 0 < (microPrimes (T0 n - s - (K_lo + r))).card := by
          have : (0 : ℝ) < ((microPrimes (T0 n - s - (K_lo + r))).card : ℝ) :=
            lt_of_lt_of_le hq_low_pos hq2_lb
          exact_mod_cast this
        have h1 : ((((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card / W + 1) /
            (microPrimes (T0 n - s - (K_lo + r))).card : ℕ) : ℝ) ≤
            (((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card / W + 1 : ℕ) : ℝ) /
            ((microPrimes (T0 n - s - (K_lo + r))).card : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hq2_pos)]; exact_mod_cast Nat.div_mul_le_self _ _
        have h2 : (((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card / W + 1 : ℕ) : ℝ) ≤
            ((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card : ℝ) / (W : ℝ) + 1 := by
          push_cast
          have hd : (((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card / W : ℕ) : ℝ) ≤
              ((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card : ℝ) / (W : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hW_pos)]; exact_mod_cast Nat.div_mul_le_self _ _
          linarith only [hd]
        exact h1.trans (div_le_div₀ (by positivity) h2 hq_low_pos hq2_lb)
      have hsum_cards : ∑ s ∈ Finset.Icc 0 Smax,
          (Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card = M₂_total := by
        rw [← Finset.card_biUnion]
        · have heq : (Finset.Icc 0 Smax).biUnion (fun s =>
              Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s) =
              Finset.univ := by
            ext i; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true, zero_le]
            exact ⟨microShell (bins₂' i), hshell_le i, hgt1 i, rfl⟩
          rw [heq, Finset.card_fin]
        · intro s₁ _ s₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.2.symm.trans h2.2.2)
      have hnum_le : ∑ s ∈ Finset.Icc 0 Smax,
          (((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card : ℝ) / (W : ℝ) + 1) ≤
          (M₂_cap : ℝ) / (W : ℝ) + ((Smax + 1 : ℕ) : ℝ) + 1 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Nat.cast_sum, hsum_cards,
          Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.sub_zero]
        have : (M₂_total : ℝ) / (W : ℝ) ≤ (M₂_cap : ℝ) / (W : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hM2_le) (Nat.cast_nonneg _)
        linarith only [this]
      exact (hsum_step.trans (div_le_div_of_nonneg_right hnum_le hq_low_pos.le)).trans
        (hdiv_core _ q_low (by positivity) le_rfl le_rfl)
    have hterm3 : ((Smax + 1 : ℕ) : ℝ) ≤ (1 / 10000 : ℝ) * (t_n : ℝ) / (p : ℝ) :=
      (le_div_iff₀ hp_pos).mpr hSmax_p
    have hbdR : ((∏ b ∈ T, b).factorization p : ℝ) ≤
        ((U₁ (K_lo + r) / (microPrimes (K_lo + r)).card : ℕ) : ℝ) +
        ((∑ s ∈ Finset.Icc 0 Smax,
          ((Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i ∧ microShell (bins₂' i) = s).card / W + 1) /
            (microPrimes (T0 n - s - (K_lo + r))).card : ℕ) : ℝ) +
        ((Smax + 1 : ℕ) : ℝ) := by exact_mod_cast hbd
    have ht_nn : 0 ≤ (t_n : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
    have hsum3 : (1 / 4000 : ℝ) * (t_n : ℝ) / (p : ℝ) + (1 / 4000 : ℝ) * (t_n : ℝ) / (p : ℝ) +
        (1 / 10000 : ℝ) * (t_n : ℝ) / (p : ℝ) ≤ (1 / 1000 : ℝ) * (t_n : ℝ) / (p : ℝ) := by
      have hL : (1 / 4000 : ℝ) * (t_n : ℝ) / (p : ℝ) + (1 / 4000 : ℝ) * (t_n : ℝ) / (p : ℝ) +
          (1 / 10000 : ℝ) * (t_n : ℝ) / (p : ℝ) = (6 / 10000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) := by ring
      have hR : (1 / 1000 : ℝ) * (t_n : ℝ) / (p : ℝ) = (1 / 1000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) := by ring
      rw [hL, hR]; linarith only [ht_nn]
    linarith only [hbdR, hterm1, hterm2, hterm3, hsum3]
  · by_cases h2 : ∃ k₂ ∈ Finset.Icc (T0 n - Smax - (K_lo + W - 1)) (T0 n - K_lo), p ∈ microPrimes k₂
    · obtain ⟨k₂, hk₂, hpm⟩ := h2
      have hk₂' := Finset.mem_Icc.mp hk₂
      have hbd := hT_k2 k₂ hk₂ p hpm
      have hms_eq : microShell p = k₂ := (mem_microPrimes_iff.mp hpm).2
      have hq2_lb := hq_of_k k₂ (by omega) (by omega) hms_eq.le
      have hq2_pos : 0 < (microPrimes k₂).card := by
        have : (0 : ℝ) < ((microPrimes k₂).card : ℝ) := lt_of_lt_of_le (by positivity) hq2_lb
        exact_mod_cast this
      have hterm1 : ((U₂ k₂ / (microPrimes k₂).card : ℕ) : ℝ) ≤
          (1 / 4000 : ℝ) * (t_n : ℝ) / (p : ℝ) := by
        have hdiv : ((U₂ k₂ / (microPrimes k₂).card : ℕ) : ℝ) ≤
            (U₂ k₂ : ℝ) / ((microPrimes k₂).card : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hq2_pos)]; exact_mod_cast Nat.div_mul_le_self _ _
        have hU2_le : (U₂ k₂ : ℝ) ≤ (M₂_cap : ℝ) / (W : ℝ) + ((Smax + 1 : ℕ) : ℝ) + 1 := by
          have ha : (U₂ k₂ : ℝ) ≤ ((M₂_total / W : ℕ) : ℝ) + ((Smax + 1 : ℕ) : ℝ) := by
            exact_mod_cast hU2_ub k₂ hk₂
          have hb : ((M₂_total / W : ℕ) : ℝ) ≤ (M₂_cap : ℝ) / (W : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hW_pos)]
            exact_mod_cast (Nat.div_mul_le_self M₂_total W).trans hM2_le
          linarith only [ha, hb]
        exact hdiv.trans (hdiv_core _ _ (Nat.cast_nonneg _) hq2_lb hU2_le)
      have hterm2 : ((Smax + 1 : ℕ) : ℝ) ≤ (1 / 10000 : ℝ) * (t_n : ℝ) / (p : ℝ) :=
        (le_div_iff₀ hp_pos).mpr hSmax_p
      have hbdR : ((∏ b ∈ T, b).factorization p : ℝ) ≤
          ((U₂ k₂ / (microPrimes k₂).card : ℕ) : ℝ) + ((Smax + 1 : ℕ) : ℝ) := by
        exact_mod_cast hbd
      have ht_nn : 0 ≤ (t_n : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
      have hsum2 : (1 / 4000 : ℝ) * (t_n : ℝ) / (p : ℝ) + (1 / 10000 : ℝ) * (t_n : ℝ) / (p : ℝ) ≤
          (1 / 1000 : ℝ) * (t_n : ℝ) / (p : ℝ) := by
        have hL : (1 / 4000 : ℝ) * (t_n : ℝ) / (p : ℝ) + (1 / 10000 : ℝ) * (t_n : ℝ) / (p : ℝ) =
            (35 / 100000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) := by ring
        have hR : (1 / 1000 : ℝ) * (t_n : ℝ) / (p : ℝ) = (1 / 1000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) := by ring
        rw [hL, hR]; linarith only [ht_nn]
      linarith only [hbdR, hterm1, hterm2, hsum2]
    · push Not at h1 h2
      rw [hT_zero p hp (by omega) h1 h2, Nat.cast_zero]; positivity

/-- Eventual Round 2 construction: packs `bins₂' : Fin M₂_total → ℕ` via `build_T_round2` into
`T_round2 ⊆ Ioc n (2n)` with exact `[29, Z0 n]` factorization, `29^2 ∣ b` for every `b ∈ T_round2`,
zero usage outside `(2 * (n / Y n), Y_eff]`, and Band 3 consumption `≤ (1 / 1000) * t n / p`. -/
private lemma round2_build_T_eventually {c : ℝ} {t : ℕ → ℕ} (hc : 0 < c) (hc_le : c ≤ 1)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (M₂_cap M₂_total Y_eff : ℕ) (bins₂' : Fin M₂_total → ℕ),
        (M₂_cap : ℝ) ≤ (26 / 1000000000 : ℝ) * (t n : ℝ) →
        M₂_total ≤ M₂_cap →
        Y n / 2 ≤ Y_eff → Y_eff ≤ Y n →
        (∀ i : Fin M₂_total, 29 ^ 2 ∣ bins₂' i) →
        (∀ i : Fin M₂_total, 1 < bins₂' i) →
        (∀ i : Fin M₂_total, ∀ r, r.Prime → r ∣ bins₂' i → 29 ≤ r ∧ r ≤ Z0 n) →
        (∀ i : Fin M₂_total, Real.log (bins₂' i : ℝ) ≤ 12 * Real.log (Z0 n : ℝ) + 3 * Real.log 29) →
        (∀ x, 1 ≤ x → (fiberCard bins₂' x : ℝ) ≤ (25230 : ℝ) * (M₂_cap : ℝ) / (x : ℝ) + 4) →
        ∃ T : Finset ℕ,
          T ⊆ Finset.Ioc n (2 * n) ∧
          T.card = M₂_total ∧
          (∀ b ∈ T, 29 ^ 2 ∣ b) ∧
          (∀ p, p.Prime → p ≤ Z0 n →
            (∏ b ∈ T, b).factorization p = (∏ i : Fin M₂_total, bins₂' i).factorization p) ∧
          (∀ p, p.Prime → Z0 n < p → p ≤ 2 * (n / Y n) → (∏ b ∈ T, b).factorization p = 0) ∧
          (∀ p, p.Prime → Y_eff < p → (∏ b ∈ T, b).factorization p = 0) ∧
          (∀ p, p.Prime → 2 * (n / Y n) < p → p ≤ Y_eff →
            ((∏ b ∈ T, b).factorization p : ℝ) ≤ (1 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ)) := by
  filter_upwards [round2_shell_geometry_eventually hc hc_le ht] with n hgeom
  rcases hgeom with ⟨hn, hlog_10k, ht_lo, ht_hi, hqr, hT0_lo, hT0_50k, hW_pos, hK_sep,
    hW_ge, hSmax_le, hq_range, hms_lo_band, hms_hi_band, hZ0_lt_band⟩
  set Smax : ℕ := 55 * T0 n / 1000
  set K_lo : ℕ := 354 * T0 n / 1000
  set W : ℕ := 115 * T0 n / 1000
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_10k]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro M₂_cap M₂_total Y_eff bins₂' hM2_cap_ub hM2_le hYeff_lo hYeff_hi h29_dvd hgt1 hsmooth hlog_b2 hfib_b2
  have hshell_le : ∀ i : Fin M₂_total, microShell (bins₂' i) ≤ Smax := by
    intro i
    have hZ0_le : (Z0 n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hZ0_pos : (0 : ℝ) < (Z0 n : ℝ) := by
      have := hsmooth i 29 (by norm_num) (dvd_trans (by norm_num : 29 ∣ 29 ^ 2) (h29_dvd i))
      exact_mod_cast (by omega : 0 < Z0 n)
    have hlogZ0 : Real.log (Z0 n : ℝ) ≤ (4 / 1000 : ℝ) * Real.log (n : ℝ) := by
      calc Real.log (Z0 n : ℝ) ≤ Real.log ((n : ℝ) ^ ((4 : ℝ) / 1000)) := Real.log_le_log hZ0_pos hZ0_le
        _ = (4 / 1000 : ℝ) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
    have hlog29 : Real.log 29 ≤ 5 * Real.log 2 := by
      have : (29 : ℝ) ≤ 2 ^ (5 : ℕ) := by norm_num
      have h1 := Real.log_le_log (by norm_num) this; rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hms_ub : (microShell (bins₂' i) : ℝ) ≤
        20 * (12 * ((4 / 1000 : ℝ) * Real.log (n : ℝ)) + 3 * (5 * Real.log 2)) / Real.log 2 := by
      have h1 := nat_log_le_real_log_div (q := 2) (m := (bins₂' i) ^ 20) (by decide)
        (Nat.pos_of_ne_zero (pow_ne_zero 20 (by have := hgt1 i; omega)))
      have h2 : Real.log (((bins₂' i) ^ 20 : ℕ) : ℝ) ≤
          20 * (12 * ((4 / 1000 : ℝ) * Real.log (n : ℝ)) + 3 * (5 * Real.log 2)) := by
        rw [Nat.cast_pow, Real.log_pow]; push_cast
        linarith only [hlog_b2 i, hlogZ0, hlog29]
      exact h1.trans (div_le_div_of_nonneg_right h2 hlog2_pos.le)
    have hrew : 20 * (12 * ((4 / 1000 : ℝ) * Real.log (n : ℝ)) + 3 * (5 * Real.log 2)) / Real.log 2 =
        (48 / 1000 : ℝ) * (20 * Real.log (n : ℝ) / Real.log 2) + 300 := by
      field_simp [hlog2_pos.ne']; ring
    have hSmax_ge : (55 / 1000 : ℝ) * (T0 n : ℝ) - 1 ≤ (Smax : ℝ) := by
      have : 55 * T0 n ≤ 1000 * Smax + 999 := by omega
      have hR : (55 : ℝ) * (T0 n : ℝ) ≤ 1000 * (Smax : ℝ) + 999 := by exact_mod_cast this
      linarith only [hR]
    have hR : (microShell (bins₂' i) : ℝ) ≤ (Smax : ℝ) := by
      linarith only [hms_ub, hrew, hT0_lo, hSmax_ge, hT0_50k]
    exact_mod_cast hR
  have hq₁ : ∀ r < W, 0 < (microPrimes (K_lo + r)).card := fun r hr => by
    have : (0 : ℝ) < ((microPrimes (K_lo + r)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) (hq_range (K_lo + r) (by omega) (by omega))
    exact_mod_cast this
  have hq₂ : ∀ s ≤ Smax, ∀ r < W, 0 < (microPrimes (T0 n - s - (K_lo + r))).card := fun s hs r hr => by
    have : (0 : ℝ) < ((microPrimes (T0 n - s - (K_lo + r))).card : ℝ) :=
      lt_of_lt_of_le (by positivity) (hq_range (T0 n - s - (K_lo + r)) (by omega) (by omega))
    exact_mod_cast this
  have hp_in_band : ∀ k : ℕ, K_lo ≤ k → k ≤ T0 n - K_lo → ∀ p ∈ microPrimes k,
      2 * (n / Y n) < p ∧ p < Y n / 2 := fun k hk1 hk2 p hp => by
    have hms := (mem_microPrimes_iff.mp hp).2
    exact ⟨lt_of_microShell_lt (by omega), lt_of_microShell_lt (by omega)⟩
  have hZ₁ : ∀ r < W, ∀ p ∈ microPrimes (K_lo + r), Z0 n < p := fun r hr p hp =>
    lt_trans hZ0_lt_band (hp_in_band (K_lo + r) (by omega) (by omega) p hp).1
  have hZ₂ : ∀ s ≤ Smax, ∀ r < W, ∀ p ∈ microPrimes (T0 n - s - (K_lo + r)), Z0 n < p :=
    fun s hs r hr p hp => lt_trans hZ0_lt_band (hp_in_band (T0 n - s - (K_lo + r)) (by omega) (by omega) p hp).1
  have hflow_cond := round2_flow_cond_of_geom hn hlog_10k ht_hi (lt_of_lt_of_le hqr (min_le_right _ _))
    hT0_lo hW_pos hK_sep hW_ge hq_range hM2_cap_ub hfib_b2
  obtain ⟨T, U₁, U₂, hT_sub, hT_card, hT_dvd, hT_facZ, hU1_ub, hT_k1, _, hU2_ub, hT_k2, hT_zero⟩ :=
    build_T_round2 (by omega : 1 ≤ n) hW_pos bins₂' (fun i => by have := hgt1 i; omega)
      (fun i r hr hd => (hsmooth i r hr hd).2) hshell_le hK_sep hq₁ hq₂ hZ₁ hZ₂ hflow_cond
  have hall_gt1 : (Finset.univ.filter fun i : Fin M₂_total => 1 < bins₂' i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => hgt1 i
  rw [hall_gt1, Finset.card_fin] at hT_card hU1_ub hU2_ub
  refine ⟨T, hT_sub, hT_card, ?_, hT_facZ, ?_, ?_, ?_⟩
  · intro b hb; obtain ⟨i, hi_dvd⟩ := hT_dvd b hb; exact dvd_trans (h29_dvd i) hi_dvd
  · intro p hp hpZ hple
    refine hT_zero p hp hpZ ?_ ?_
    · intro r hr hmem; have := (hp_in_band (K_lo + r) (by omega) (by omega) p hmem).1; omega
    · intro k₂ hk₂ hmem; have hk₂' := Finset.mem_Icc.mp hk₂
      have := (hp_in_band k₂ (by omega) (by omega) p hmem).1; omega
  · intro p hp hpgt
    have hband_lt_Y2 : 2 * (n / Y n) < Y n / 2 := lt_of_microShell_lt (by omega)
    refine hT_zero p hp (by omega) ?_ ?_
    · intro r hr hmem; have := (hp_in_band (K_lo + r) (by omega) (by omega) p hmem).2; omega
    · intro k₂ hk₂ hmem; have hk₂' := Finset.mem_Icc.mp hk₂
      have := (hp_in_band k₂ (by omega) (by omega) p hmem).2; omega
  · exact round2_band3_of_geom hn hc hc_le hlog_10k ht_lo (lt_of_lt_of_le hqr (min_le_left _ _))
      hW_pos hK_sep hW_ge hSmax_le hq_range hZ0_lt_band hM2_cap_ub hM2_le hYeff_hi hgt1 hshell_le
      hU1_ub hT_k1 hU2_ub hT_k2 hT_zero


/-! ### Section 5d: Stage B (`(Z0 n, Z_cut]`) Stride Fold and Master Stage 4.2a Theorem -/

/-- Any subset of `x.primeFactors` has product dividing `x`. -/
private lemma prod_primeFactors_subset_dvd {x : ℕ} {S : Finset ℕ} (hS : S ⊆ x.primeFactors) :
    (∏ q ∈ S, q) ∣ x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.prod_insert hq]
    have hq_mem : q ∈ x.primeFactors := hS (Finset.mem_insert_self q s)
    have hq_pr : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ x := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hs_sub : s ⊆ x.primeFactors := fun r hr => hS (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime q (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hr_pr : r.Prime := (Nat.mem_primeFactors.mp (hs_sub hr)).1
      have hne : q ≠ r := fun h => hq (h ▸ hr)
      exact (hq_pr.coprime_iff_not_dvd).mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hq_pr hr_pr).mp hd)
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd (ih hs_sub)

/-- Helper: stride lower bound `q ≤ 25 * (M'_top / e q)` for Stage B primes `q > 1000`. -/
private lemma stageB_stride_bound {t_n M'_top q eq : ℕ}
    (ht_ge : (10000 : ℝ) ≤ (t_n : ℝ))
    (hM'_top_ge : (443 / 8000 : ℝ) * (t_n : ℝ) - 1 ≤ (M'_top : ℝ))
    (hq_gt : 1000 < q) (heq_pos : 0 < eq)
    (heq_ub : (eq : ℝ) ≤ (1002 / 1000 : ℝ) * (t_n : ℝ) / (q : ℝ)) :
    (q : ℝ) ≤ (25 : ℝ) * ((M'_top / eq : ℕ) : ℝ) := by
  have hq_gtR : (1000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_gtR]
  have ht_pos : (0 : ℝ) < (t_n : ℝ) := by linarith only [ht_ge]
  have h1 : (M'_top : ℝ) < (eq : ℝ) * (((M'_top / eq : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ M'_top heq_pos
  have h2 : (44 / 1000 : ℝ) * (t_n : ℝ) ≤ (M'_top : ℝ) := by linarith only [hM'_top_ge, ht_ge]
  have h3 : (eq : ℝ) * (((M'_top / eq : ℕ) : ℝ) + 1) ≤
      ((1002 / 1000 : ℝ) * (t_n : ℝ) / (q : ℝ)) * (((M'_top / eq : ℕ) : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right heq_ub (by positivity)
  have h4 : (44 / 1000 : ℝ) * (t_n : ℝ) ≤
      ((((M'_top / eq : ℕ) : ℝ) + 1) * ((1002 / 1000 : ℝ) * (t_n : ℝ))) / (q : ℝ) := by
    have hrew : ((1002 / 1000 : ℝ) * (t_n : ℝ) / (q : ℝ)) * (((M'_top / eq : ℕ) : ℝ) + 1) =
        ((((M'_top / eq : ℕ) : ℝ) + 1) * ((1002 / 1000 : ℝ) * (t_n : ℝ))) / (q : ℝ) := by ring
    linarith only [h1, h2, h3, hrew]
  have hmul : (44 / 1000 : ℝ) * (t_n : ℝ) * (q : ℝ) ≤
      (((M'_top / eq : ℕ) : ℝ) + 1) * ((1002 / 1000 : ℝ) * (t_n : ℝ)) :=
    (le_div_iff₀ hq_pos).mp h4
  have h5 : (44 / 1000 : ℝ) * (q : ℝ) ≤ (((M'_top / eq : ℕ) : ℝ) + 1) * (1002 / 1000 : ℝ) := by
    nlinarith only [hmul, ht_pos]
  linarith only [h5, hq_gtR]

/-- Helper: Stage B fiber bound `fiberCard u x ≤ (log n)^{-24/100} * t_n / x + 2` from
`partialStridePackFrom_spec` and `u i ≤ ⌊n^{25/100}⌋₊`. -/
private lemma stageB_fiber_bound {n t_n M' : ℕ} {qs_B : List ℕ} {u : Fin M' → ℕ}
    (hn : 2 ≤ n) (hZ0_big : 1000 < Z0 n)
    (hZ0_63 : (n : ℝ) ^ ((25 : ℝ) / 100) < (Z0 n : ℝ) ^ 63)
    (hlog_25 : (25 : ℝ) ^ 62 * (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) ≤
      (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100))
    (hB_gtZ0 : ∀ q ∈ qs_B, Z0 n < q)
    (hu_le_cap : ∀ i : Fin M', u i ≤ ⌊(n : ℝ) ^ ((25 : ℝ) / 100)⌋₊)
    (hu_fib : ∀ x, 1 ≤ x → (fiberCard u x : ℝ) ≤
      (25 : ℝ) ^ (x.primeFactors.filter (· ∈ qs_B)).card *
        ((Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ)) / (x : ℝ) + 2) :
    ∀ x, 1 ≤ x → (fiberCard u x : ℝ) ≤
      (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100) * (t_n : ℝ) / (x : ℝ) + 2 := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  intro x hx
  by_cases hx_cap : x ≤ ⌊(n : ℝ) ^ ((25 : ℝ) / 100)⌋₊
  · have hf := hu_fib x hx
    set S_x : Finset ℕ := x.primeFactors.filter (· ∈ qs_B)
    have hcard_le62 : S_x.card ≤ 62 := by
      by_contra hgt; push Not at hgt
      have h63 : 63 ≤ S_x.card := by omega
      have hdvd : (∏ q ∈ S_x, q) ∣ x := prod_primeFactors_subset_dvd (Finset.filter_subset _ _)
      have hprod_le : (∏ q ∈ S_x, q) ≤ x := Nat.le_of_dvd (by omega) hdvd
      have hpow_le : (Z0 n) ^ S_x.card ≤ ∏ q ∈ S_x, q := by
        calc (Z0 n) ^ S_x.card = ∏ _q ∈ S_x, Z0 n := by rw [Finset.prod_const]
          _ ≤ ∏ q ∈ S_x, q := Finset.prod_le_prod fun q hq =>
              (hB_gtZ0 q (Finset.mem_filter.mp hq).2).le
      have h63_le : (Z0 n) ^ 63 ≤ x := (Nat.pow_le_pow_right (by omega) h63).trans (hpow_le.trans hprod_le)
      have h63_R : (Z0 n : ℝ) ^ 63 ≤ (x : ℝ) := by exact_mod_cast h63_le
      have hx_R : (x : ℝ) ≤ (n : ℝ) ^ ((25 : ℝ) / 100) :=
        (Nat.cast_le.mpr hx_cap).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
      linarith only [hZ0_63, h63_R, hx_R]
    have hpow25 : (25 : ℝ) ^ S_x.card ≤ (25 : ℝ) ^ 62 := pow_le_pow_right₀ (by norm_num) hcard_le62
    have hcoef_le : (25 : ℝ) ^ S_x.card * ((Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ)) ≤
        (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100) * (t_n : ℝ) := by
      calc (25 : ℝ) ^ S_x.card * ((Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ))
        _ ≤ (25 : ℝ) ^ 62 * ((Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow25 (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (Nat.cast_nonneg _))
        _ = ((25 : ℝ) ^ 62 * (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100)) * (t_n : ℝ) := by ring
        _ ≤ (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100) * (t_n : ℝ) :=
            mul_le_mul_of_nonneg_right hlog_25 (Nat.cast_nonneg _)
    have hdiv_le : (25 : ℝ) ^ S_x.card * ((Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ)) / (x : ℝ) ≤
        (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100) * (t_n : ℝ) / (x : ℝ) :=
      div_le_div_of_nonneg_right hcoef_le (Nat.cast_nonneg _)
    linarith only [hf, hdiv_le]
  · push Not at hx_cap
    have hemp : (Finset.univ.filter fun i : Fin M' => u i = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _ h; have := hu_le_cap i; omega
    unfold fiberCard; rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hnn : 0 ≤ (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100) * (t_n : ℝ) / (x : ℝ) :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith only [hnn]

/-- Deterministic Stage B (`(Z0 n, Z_cut]`) stride fold on top of Stage A's `Good` bins. -/
private lemma stageB_pack_of_stageA {n t_n M₁ Z_cut : ℕ} {e e_A : ℕ → ℕ}
    (hn : 2 ≤ n) (hZ0_lt : Z0 n < Z_cut)
    (ht_ge : (10000 : ℝ) ≤ (t_n : ℝ))
    (hZ0_63 : (n : ℝ) ^ ((25 : ℝ) / 100) < (Z0 n : ℝ) ^ 63)
    (hlog_25 : (25 : ℝ) ^ 62 * (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) ≤
      (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100))
    (hWA_ub : ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (e_A q : ℝ) * Real.log (q : ℝ) ≤
      (5 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ))
    (hWB_ub : ∑ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime, (e q : ℝ) * Real.log (q : ℝ) ≤
      (63 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ))
    (hlogZcut : Real.log (Z_cut : ℝ) ≤ (65 / 1000 : ℝ) * Real.log (n : ℝ))
    (heB_pos : ∀ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime, 0 < e q)
    (heB_hi : ∀ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime,
      (e q : ℝ) ≤ (1002 / 1000 : ℝ) * (t_n : ℝ) / (q : ℝ))
    (hZ0_big : 1000 < Z0 n)
    (ω : PackSpace M₁ ((Finset.Icc 29 (Z0 n)).filter Nat.Prime) e_A)
    (Good : Finset (Fin M₁))
    (hGood_lo : (443 / 1000 : ℝ) * (t_n : ℝ) ≤ (Good.card : ℝ))
    (hGood_prop : ∀ i ∈ Good, 1 ≤ binsOf ω i ∧ binsOf ω i ≤ ⌊(n : ℝ) ^ ((12 : ℝ) / 100)⌋₊ ∧
      Squarefree (binsOf ω i) ∧ (∀ r, r.Prime → r ∣ binsOf ω i → r ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime))
    (hGood_fib : ∀ a, 1 ≤ a → ((Good.filter fun i => binsOf ω i = a).card : ℝ) ≤
      (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ) / (a : ℝ)) :
    let M' := Good.card
    ∃ u : Fin M' → ℕ,
      (∀ i : Fin M', 1 ≤ u i ∧ u i ≤ ⌊(n : ℝ) ^ ((25 : ℝ) / 100)⌋₊ ∧
        Squarefree (u i) ∧ (∀ q, q.Prime → q ∣ u i → 29 ≤ q ∧ q ≤ Z_cut)) ∧
      (∀ x, 1 ≤ x → (fiberCard u x : ℝ) ≤
        (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100) * (t_n : ℝ) / (x : ℝ) + 2) ∧
      (∏ i : Fin M', u i =
        (∏ i ∈ Good, binsOf ω i) * ∏ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime, q ^ e q) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let qsA : Finset ℕ := (Finset.Icc 29 (Z0 n)).filter Nat.Prime
  let qsB_set : Finset ℕ := (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime
  set M' : ℕ := Good.card
  let eG := Good.orderEmbOfFin rfl
  let u₀ : Fin M' → ℕ := fun i => binsOf ω (eG i)
  have heG_surj : ∀ j ∈ Good, ∃ i : Fin M', eG i = j := fun j hj => by
    have hrange : Set.range eG = (Good : Set (Fin M₁)) := Finset.range_orderEmbOfFin Good rfl
    have hmem : j ∈ Set.range eG := by rw [hrange]; exact hj
    exact hmem
  have hu₀_prod : ∏ i : Fin M', u₀ i = ∏ i ∈ Good, binsOf ω i :=
    Finset.prod_bij (fun i _ => eG i) (fun i _ => Finset.orderEmbOfFin_mem Good rfl i)
      (fun _ _ _ _ h => eG.injective h)
      (fun j hj => by rcases heG_surj j hj with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hu₀_log_sum : ∑ i : Fin M', Real.log (u₀ i : ℝ) ≤
      (5 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) := by
    have hsum_G : ∑ i : Fin M', Real.log (u₀ i : ℝ) = ∑ i ∈ Good, Real.log (binsOf ω i : ℝ) :=
      Finset.sum_bij (fun i _ => eG i) (fun i _ => Finset.orderEmbOfFin_mem Good rfl i)
        (fun _ _ _ _ h => eG.injective h)
        (fun j hj => by rcases heG_surj j hj with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_G]
    have hprops := binsOf_props (fun _ hq => (Finset.mem_filter.mp hq).2) ω
    have hle_all : ∑ i ∈ Good, Real.log (binsOf ω i : ℝ) ≤ ∑ i : Fin M₁, Real.log (binsOf ω i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Real.log_nonneg (by exact_mod_cast hprops.1 i)
    have hall_eq : ∑ i : Fin M₁, Real.log (binsOf ω i : ℝ) =
        ∑ q ∈ qsA, (e_A q : ℝ) * Real.log (q : ℝ) := by
      rw [← Real.log_prod (fun i _ => by exact_mod_cast (hprops.1 i).ne'), ← Nat.cast_prod,
        hprops.2.2.2, Nat.cast_prod, Real.log_prod (fun q hq => by
          exact_mod_cast pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero)]
      exact Finset.sum_congr rfl fun q _ => by rw [Nat.cast_pow, Real.log_pow]
    linarith only [hle_all, hall_eq, hWA_ub]
  have hu₀_fib : ∀ a, 1 ≤ a →
      (fiberCard u₀ a : ℝ) ≤ (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) * (t_n : ℝ) / (a : ℝ) + 2 := by
    intro a ha
    have hcard_eq : fiberCard u₀ a = (Good.filter fun i => binsOf ω i = a).card := by
      unfold fiberCard
      refine Finset.card_bij (fun i _ => eG i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem Good rfl i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => eG.injective h) ?_
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      rcases heG_surj j hj'.1 with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.2⟩, rfl⟩
    rw [hcard_eq]; linarith only [hGood_fib a ha]
  have hM'_ge : 100 ≤ M' := by
    have : (100 : ℝ) ≤ (M' : ℝ) := by linarith only [hGood_lo, ht_ge]
    exact_mod_cast this
  set M'_top : ℕ := M' / 8
  have hM'_top_lt : M'_top < M' := by omega
  have hM'_top_ge : (443 / 8000 : ℝ) * (t_n : ℝ) - 1 ≤ (M'_top : ℝ) := by
    have h1R : (M' : ℝ) ≤ 8 * (M'_top : ℝ) + 7 := by exact_mod_cast (by omega : M' ≤ 8 * M'_top + 7)
    linarith only [h1R, hGood_lo]
  have hM'_diff_ge : (38 / 100 : ℝ) * (t_n : ℝ) ≤ ((M' - M'_top : ℕ) : ℝ) := by
    have h1R : (8 : ℝ) * (M'_top : ℝ) ≤ (M' : ℝ) := by exact_mod_cast (by omega : 8 * M'_top ≤ M')
    rw [Nat.cast_sub hM'_top_lt.le]; linarith only [h1R, hGood_lo, ht_ge]
  obtain ⟨hB_pw, hB_mem, hB_prod, hB_sum⟩ := finset_to_sorted_list_props qsB_set
  set qs_B : List ℕ := List.ofFn (qsB_set.orderEmbOfFin rfl)
  have hB_pr : ∀ q ∈ qs_B, q.Prime := fun q hq => (Finset.mem_filter.mp ((hB_mem q).mp hq)).2
  have hB_leZ : ∀ q ∈ qs_B, q ≤ Z_cut := fun q hq =>
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((hB_mem q).mp hq)).1).2
  have hB_gtZ0 : ∀ q ∈ qs_B, Z0 n < q := fun q hq =>
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((hB_mem q).mp hq)).1).1
  have hB_lt₀ : ∀ q ∈ qs_B, ∀ i : Fin M', ∀ r, r.Prime → r ∣ u₀ i → r < q := fun q hq i r hr hrd => by
    have hr_qsA := (hGood_prop (eG i) (Finset.orderEmbOfFin_mem Good rfl i)).2.2.2 r hr hrd
    exact lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_qsA).1).2 (hB_gtZ0 q hq)
  have hB_epos : ∀ q ∈ qs_B, 0 < e q := fun q hq => heB_pos q ((hB_mem q).mp hq)
  have hB_eM' : ∀ q ∈ qs_B, e q ≤ M'_top := fun q hq => by
    have hq_gt : (1000 : ℝ) < (q : ℝ) := by exact_mod_cast lt_trans hZ0_big (hB_gtZ0 q hq)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_gt]
    have h1 : (1002 / 1000 : ℝ) * (t_n : ℝ) / (q : ℝ) ≤ (1002 / 1000000 : ℝ) * (t_n : ℝ) := by
      rw [div_le_iff₀ hq_pos]; nlinarith only [hq_gt, ht_ge]
    have he_lt := (heB_hi q ((hB_mem q).mp hq)).trans h1
    exact_mod_cast (by linarith only [he_lt, hM'_top_ge, ht_ge] : (e q : ℝ) ≤ (M'_top : ℝ))
  have hB_stride : ∀ q ∈ qs_B, (q : ℝ) ≤ (25 : ℝ) * ((M'_top / e q : ℕ) : ℝ) := fun q hq =>
    stageB_stride_bound ht_ge hM'_top_ge (lt_trans hZ0_big (hB_gtZ0 q hq))
      (hB_epos q hq) (heB_hi q ((hB_mem q).mp hq))
  have hlog₀ : ∀ i : Fin M', Real.log (u₀ i : ℝ) ≤ (12 / 100 : ℝ) * Real.log (n : ℝ) := fun i => by
    have hp := hGood_prop (eG i) (Finset.orderEmbOfFin_mem Good rfl i)
    have hu₀_ge1 : 1 ≤ u₀ i := hp.1
    have hpos : (0 : ℝ) < (u₀ i : ℝ) := by exact_mod_cast (by omega : 0 < u₀ i)
    have hle : (u₀ i : ℝ) ≤ (n : ℝ) ^ ((12 : ℝ) / 100) :=
      (Nat.cast_le.mpr hp.2.1).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
    calc Real.log (u₀ i : ℝ) ≤ Real.log ((n : ℝ) ^ ((12 : ℝ) / 100)) := Real.log_le_log hpos hle
      _ = (12 / 100 : ℝ) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  obtain ⟨hu_pos, hu_sqf, hu_supp, hu_prod, hu_fib, hu_log⟩ :=
    partialStridePackFrom_spec hM'_top_lt (by omega : 1 ≤ Z_cut)
      (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (Nat.cast_nonneg _)) (by norm_num : (1 : ℝ) ≤ 25)
      (fun i => (hGood_prop (eG i) (Finset.orderEmbOfFin_mem Good rfl i)).1)
      (fun i => (hGood_prop (eG i) (Finset.orderEmbOfFin_mem Good rfl i)).2.2.1)
      hlog₀ hu₀_fib hB_pw hB_pr hB_leZ hB_lt₀ hB_epos hB_eM' hB_stride
  set u : Fin M' → ℕ := partialStridePackFrom M'_top qs_B e u₀
  have hu_le_cap : ∀ i : Fin M', u i ≤ ⌊(n : ℝ) ^ ((25 : ℝ) / 100)⌋₊ := fun i => by
    have hl := hu_log i
    rw [hB_sum (fun q => (e q : ℝ) * Real.log (q : ℝ))] at hl
    have hden_pos : (0 : ℝ) < ((M' - M'_top : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M' - M'_top)
    have hdiv_le : ((∑ j : Fin M', Real.log (u₀ j : ℝ)) +
        ∑ q ∈ qsB_set, (e q : ℝ) * Real.log (q : ℝ)) / ((M' - M'_top : ℕ) : ℝ) ≤
        (18 / 100 : ℝ) * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hden_pos]
      have hnum : (∑ j : Fin M', Real.log (u₀ j : ℝ)) +
          ∑ q ∈ qsB_set, (e q : ℝ) * Real.log (q : ℝ) ≤
          (68 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) := by linarith only [hu₀_log_sum, hWB_ub]
      have hden : (18 / 100 : ℝ) * Real.log (n : ℝ) * ((38 / 100 : ℝ) * (t_n : ℝ)) ≤
          (18 / 100 : ℝ) * Real.log (n : ℝ) * ((M' - M'_top : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hM'_diff_ge (by positivity)
      have hcoef : (68 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) ≤
          (18 / 100 : ℝ) * Real.log (n : ℝ) * ((38 / 100 : ℝ) * (t_n : ℝ)) := by
        nlinarith only [ht_ge, hlog_pos]
      linarith only [hnum, hden, hcoef]
    have hlog_ub : Real.log (u i : ℝ) ≤ (25 / 100 : ℝ) * Real.log (n : ℝ) :=
      hl.trans (max_le (by linarith only [hlog_pos]) (by linarith only [hdiv_le, hlogZcut, hlog_pos]))
    rw [← Real.log_rpow hn_pos] at hlog_ub
    exact Nat.le_floor ((Real.log_le_log_iff (by exact_mod_cast hu_pos i) (Real.rpow_pos_of_pos hn_pos _)).mp hlog_ub)
  refine ⟨u, ?_, stageB_fiber_bound hn hZ0_big hZ0_63 hlog_25 hB_gtZ0 hu_le_cap hu_fib, ?_⟩
  · intro i
    refine ⟨hu_pos i, hu_le_cap i, hu_sqf i, fun q hq hqd => ?_⟩
    rcases hu_supp i q hq hqd with ⟨j, hjd⟩ | hqB
    · have hqA := (hGood_prop (eG j) (Finset.orderEmbOfFin_mem Good rfl j)).2.2.2 q hq hjd
      have hqi := Finset.mem_Icc.mp (Finset.mem_filter.mp hqA).1
      exact ⟨hqi.1, hqi.2.trans hZ0_lt.le⟩
    · have hqi := Finset.mem_Ioc.mp (Finset.mem_filter.mp ((hB_mem q).mp hqB)).1
      exact ⟨by omega, hqi.2⟩
  · rw [hu_prod, hu₀_prod, hB_prod (fun q => q ^ e q)]

/-- Eventual arithmetic thresholds for `stage4_tiny_pack_eventually`. -/
private lemma stage4_tiny_arith_eventually {c : ℝ} {t : ℕ → ℕ} (hc : 0 < c) (hc_le : c ≤ 1)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop,
      1000 ≤ n ∧
      200 * Real.log 2 + 100 ≤ Real.log (n : ℝ) ∧
      (4000 : ℝ) ≤ (t n : ℝ) / (n : ℝ) ^ ((65 : ℝ) / 100) ∧
      (10000000000 : ℝ) ≤ (t n : ℝ) ∧
      1000 < Z0 n ∧
      1 ≤ Real.log (Z0 n : ℝ) ∧
      Z0 n < Z n ∧
      2 * Z n ≤ ⌊(n : ℝ) ^ ((61 : ℝ) / 1000)⌋₊ ∧
      2 * Z n ≤ 2 * (n / Y n) ∧
      2 * (n / Y n) ≤ Y n / 2 ∧
      (n : ℝ) ^ ((25 : ℝ) / 100) < (Z0 n : ℝ) ^ 63 ∧
      (25 : ℝ) ^ 62 * (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) ≤ (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100) := by
  have he_ub := e_upper_bounds_eventually hc hc_le ht
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow001_top : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 1000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hpow002_top : Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 1000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog02_top : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ ((2 : ℝ) / 100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 100)).comp hlog_top
  have hratio_Y : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ((35 : ℝ) / 100)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 35 / 100)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hY_thresh : (0 : ℝ) < c / 40000 := by positivity
  filter_upwards [he_ub, eventually_ge_atTop 1000,
    hlog_top.eventually (eventually_ge_atTop (200 * Real.log 2 + 100)),
    hpow001_top.eventually (eventually_ge_atTop (10000 : ℝ)),
    hpow002_top.eventually (eventually_ge_atTop ((2 : ℝ) ^ 63 + 1)),
    hlog02_top.eventually (eventually_ge_atTop ((25 : ℝ) ^ 62 + 1)),
    hratio_Y.eventually (gt_mem_nhds hY_thresh)] with
    n h_eub hn hlog_big hpow001 hpow002 hlog02 hratY
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_big, hlog2_pos]
  have hpow35_pos : 0 < (n : ℝ) ^ ((35 : ℝ) / 100) := Real.rpow_pos_of_pos hn_pos _
  have hpow65_pos : 0 < (n : ℝ) ^ ((65 : ℝ) / 100) := Real.rpow_pos_of_pos hn_pos _
  have hsp35_65 : (n : ℝ) ^ ((35 : ℝ) / 100) * (n : ℝ) ^ ((13 : ℝ) / 20) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  rw [div_lt_iff₀ hpow35_pos] at hratY
  have htn_div_Y : (4000 : ℝ) ≤ (t n : ℝ) / (n : ℝ) ^ ((65 : ℝ) / 100) := by
    rw [le_div_iff₀ hpow65_pos]
    have h1 : (c / 2) * (n : ℝ) ≤ (t n : ℝ) * Real.log (n : ℝ) :=
      (div_le_iff₀ hlog_pos).mp (by have := h_eub.1; rwa [← mul_div_assoc] at this)
    have hsp : (n : ℝ) ^ ((65 : ℝ) / 100) * (n : ℝ) ^ ((35 : ℝ) / 100) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : 4000 * (n : ℝ) ^ ((65 : ℝ) / 100) * Real.log (n : ℝ) ≤ (c / 2) * (n : ℝ) := by
      calc 4000 * (n : ℝ) ^ ((65 : ℝ) / 100) * Real.log (n : ℝ)
        _ ≤ 4000 * (n : ℝ) ^ ((65 : ℝ) / 100) * ((c / 40000) * (n : ℝ) ^ ((35 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_left hratY.le (by positivity)
        _ = (c / 10) * ((n : ℝ) ^ ((65 : ℝ) / 100) * (n : ℝ) ^ ((35 : ℝ) / 100)) := by ring
        _ = (c / 10) * (n : ℝ) := by rw [hsp]
        _ ≤ (c / 2) * (n : ℝ) := by nlinarith only [hc, hn_pos]
    nlinarith only [h1, h2, hlog_pos]
  have ht_huge : (10000000000 : ℝ) ≤ (t n : ℝ) := by
    have h001_pow : ((n : ℝ) ^ ((1 : ℝ) / 1000)) ^ 2 ≤ (n : ℝ) ^ ((65 : ℝ) / 100) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have h65_big : (10000000 : ℝ) ≤ (n : ℝ) ^ ((65 : ℝ) / 100) := by nlinarith only [hpow001, h001_pow]
    have h1 := (le_div_iff₀ hpow65_pos).mp htn_div_Y
    nlinarith only [h1, h65_big]
  have hZ0_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000) ≤ (Z0 n : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((4 : ℝ) / 1000))
    change (n : ℝ) ^ ((4 : ℝ) / 1000) < (Z0 n : ℝ) + 1 at hlt
    have hge := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 : ℝ) / 1000 ≤ 4 / 1000)
    linarith only [hlt, hge, hpow001]
  have hZ0_gt1000 : 1000 < Z0 n := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 : ℝ) / 1000 ≤ 4 / 1000)
    exact_mod_cast (by linarith only [hZ0_ge_half, h1, hpow001] : (1000 : ℝ) < (Z0 n : ℝ))
  have hlogZ0_ge1 : 1 ≤ Real.log (Z0 n : ℝ) := by
    have h1 : Real.exp 1 ≤ (Z0 n : ℝ) := by
      have h2 : (1000 : ℝ) < (Z0 n : ℝ) := by exact_mod_cast hZ0_gt1000
      linarith only [Real.exp_one_lt_d9, h2]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Z0 n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
  have hZ0_lt_Z : Z0 n < Z n := by
    have h1 : (n : ℝ) ^ ((4 : ℝ) / 1000) * (n : ℝ) ^ ((1 : ℝ) / 1000) ≤ (n : ℝ) ^ ((6 : ℝ) / 100) := by
      rw [← Real.rpow_add hn_pos]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) := Real.one_le_rpow hn_ge1 (by norm_num)
    have h3 : (Z0 n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have h4 := Nat.lt_floor_add_one ((n : ℝ) ^ ((6 : ℝ) / 100))
    change (n : ℝ) ^ ((6 : ℝ) / 100) < (Z n : ℝ) + 1 at h4
    exact_mod_cast (by nlinarith only [h1, h2, h3, h4, hpow001] : (Z0 n : ℝ) < (Z n : ℝ))
  have h2Z_le_61 : 2 * Z n ≤ ⌊(n : ℝ) ^ ((61 : ℝ) / 1000)⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : (Z n : ℝ) ≤ (n : ℝ) ^ ((6 : ℝ) / 100) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hsp : (n : ℝ) ^ ((6 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 1000) = (n : ℝ) ^ ((61 : ℝ) / 1000) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    push_cast; nlinarith only [h1, hsp, hpow001, Real.rpow_pos_of_pos hn_pos ((6 : ℝ) / 100)]
  have hY_le : (Y n : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hY_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) ≤ (Y n : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((13 : ℝ) / 20))
    change (n : ℝ) ^ ((13 : ℝ) / 20) < (Y n : ℝ) + 1 at hlt
    have hge := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 : ℝ) / 1000 ≤ 13 / 20)
    linarith only [hlt, hge, hpow001]
  have hY_pos : 0 < Y n := by
    have hge := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 : ℝ) / 1000 ≤ 13 / 20)
    exact_mod_cast (by linarith only [hY_ge, hge, hpow001] : (0 : ℝ) < (Y n : ℝ))
  have h2Z_le_band : 2 * Z n ≤ 2 * (n / Y n) := by
    have hdiv_ge : (n : ℝ) ^ ((35 : ℝ) / 100) - 1 ≤ ((n / Y n : ℕ) : ℝ) := by
      have h1R : (n : ℝ) < (Y n : ℝ) * (((n / Y n : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ n hY_pos
      nlinarith only [h1R, hY_le, hsp35_65, hpow35_pos]
    have h1 : ((2 * Z n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((61 : ℝ) / 1000) :=
      (Nat.cast_le.mpr h2Z_le_61).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
    have h2 : (n : ℝ) ^ ((61 : ℝ) / 1000) * (n : ℝ) ^ ((1 : ℝ) / 1000) ≤ (n : ℝ) ^ ((35 : ℝ) / 100) := by
      rw [← Real.rpow_add hn_pos]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ((61 : ℝ) / 1000) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hR : ((2 * Z n : ℕ) : ℝ) ≤ ((2 * (n / Y n) : ℕ) : ℝ) := by
      push_cast at h1 ⊢; nlinarith only [h1, h2, h3, hdiv_ge, hpow001]
    exact_mod_cast hR
  have hband_le_Y2 : 2 * (n / Y n) ≤ Y n / 2 := by
    have hY_posR : (0 : ℝ) < (Y n : ℝ) := by exact_mod_cast hY_pos
    have hdiv_le : ((2 * (n / Y n) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ ((35 : ℝ) / 100) := by
      have h1 : ((n / Y n : ℕ) : ℝ) ≤ (n : ℝ) / (Y n : ℝ) := by
        rw [le_div_iff₀ hY_posR]; exact_mod_cast Nat.div_mul_le_self n (Y n)
      have h2 : (n : ℝ) / (Y n : ℝ) ≤ 2 * (n : ℝ) ^ ((35 : ℝ) / 100) := by
        rw [div_le_iff₀ hY_posR]; nlinarith only [hY_ge, hsp35_65, hpow35_pos]
      push_cast; linarith only [h1, h2]
    have h35_65 : 20 * (n : ℝ) ^ ((35 : ℝ) / 100) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := by
      have h1 : (n : ℝ) ^ ((35 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 1000) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := by
        rw [← Real.rpow_add hn_pos]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      nlinarith only [h1, hpow001, hpow35_pos]
    have hY2_ge : (1 / 4 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) - 1 ≤ ((Y n / 2 : ℕ) : ℝ) := by
      have hR : (Y n : ℝ) ≤ 2 * ((Y n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : Y n ≤ 2 * (Y n / 2) + 1)
      linarith only [hR, hY_ge]
    have h35_big : (10000 : ℝ) ≤ (n : ℝ) ^ ((35 : ℝ) / 100) :=
      hpow001.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
    exact_mod_cast (by linarith only [hdiv_le, h35_65, hY2_ge, h35_big] :
      ((2 * (n / Y n) : ℕ) : ℝ) ≤ ((Y n / 2 : ℕ) : ℝ))
  have hZ0_63 : (n : ℝ) ^ ((25 : ℝ) / 100) < (Z0 n : ℝ) ^ 63 := by
    have h1 : ((1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000)) ^ 63 ≤ (Z0 n : ℝ) ^ 63 :=
      pow_le_pow_left₀ (by positivity) hZ0_ge_half 63
    have h2 : ((1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000)) ^ 63 =
        (n : ℝ) ^ ((252 : ℝ) / 1000) / (2 : ℝ) ^ 63 := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le, one_div, inv_pow,
        inv_mul_eq_div]
      norm_num
    have hsp : (n : ℝ) ^ ((25 : ℝ) / 100) * (n : ℝ) ^ ((2 : ℝ) / 1000) = (n : ℝ) ^ ((252 : ℝ) / 1000) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h3 : (n : ℝ) ^ ((25 : ℝ) / 100) < (n : ℝ) ^ ((252 : ℝ) / 1000) / (2 : ℝ) ^ 63 := by
      rw [lt_div_iff₀ (pow_pos (by norm_num) 63), ← hsp]
      nlinarith only [hpow002, Real.rpow_pos_of_pos hn_pos ((25 : ℝ) / 100)]
    linarith only [h1, h2, h3]
  have hlog_25 : (25 : ℝ) ^ 62 * (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) ≤
      (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100) := by
    have hsp : (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100) =
        (Real.log (n : ℝ)) ^ ((2 : ℝ) / 100) * (Real.log (n : ℝ)) ^ ((-26 : ℝ) / 100) := by
      rw [← Real.rpow_add hlog_pos]; norm_num
    rw [hsp]
    exact mul_le_mul_of_nonneg_right (by linarith only [hlog02]) (Real.rpow_nonneg hlog_pos.le _)
  exact ⟨hn, hlog_big, htn_div_Y, ht_huge, hZ0_gt1000, hlogZ0_ge1, hZ0_lt_Z,
    h2Z_le_61, h2Z_le_band, hband_le_Y2, hZ0_63, hlog_25⟩

/-- Helper: exact prime-factorization and product conservation combining `u`, `T_round2`, and `e'`. -/
private lemma stage4_tiny_product_eq {M' Z_cut Y_eff : ℕ}
    {u : Fin M' → ℕ} {T_round2 : Finset ℕ} {e e' : ℕ → ℕ}
    (hZcut_ge29 : 29 ≤ Z_cut) (hZcut_le_Yeff : Z_cut ≤ Y_eff)
    (he'_def : ∀ p, e' p = if p.Prime ∧ Z_cut < p ∧ p ≤ Y_eff then e p - (∏ b ∈ T_round2, b).factorization p else 0)
    (hu_pos : ∀ i : Fin M', 1 ≤ u i)
    (hu_supp : ∀ i : Fin M', ∀ q, q.Prime → q ∣ u i → 29 ≤ q ∧ q ≤ Z_cut)
    (hT_pos : ∀ b ∈ T_round2, 0 < b)
    (hT_lt29 : ∀ p, p.Prime → p < 29 → (∏ b ∈ T_round2, b).factorization p = 0)
    (hT_zero_hi : ∀ p, p.Prime → Y_eff < p → (∏ b ∈ T_round2, b).factorization p = 0)
    (hfac_uT : ∀ p, p.Prime → 29 ≤ p → p ≤ Y_eff →
      ((∏ i : Fin M', u i) * ∏ b ∈ T_round2, b).factorization p = e p - e' p) :
    (∏ b ∈ T_round2, b) * (∏ i : Fin M', u i) *
        (∏ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, p ^ e' p) =
      ∏ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, p ^ e p := by
  have hu_prod_ne : (∏ i : Fin M', u i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro i _; have := hu_pos i; omega
  have hT_prod_ne : (∏ b ∈ T_round2, b) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro b hb; exact (hT_pos b hb).ne'
  have hP1_ne : (∏ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, p ^ e' p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p hp; exact pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero
  have hP2_ne : (∏ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, p ^ e p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p hp; exact pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero
  refine Nat.eq_of_factorization_eq (mul_ne_zero (mul_ne_zero hT_prod_ne hu_prod_ne) hP1_ne) hP2_ne fun p => ?_
  rw [Nat.factorization_mul (mul_ne_zero hT_prod_ne hu_prod_ne) hP1_ne, Finsupp.add_apply,
    mul_comm (∏ b ∈ T_round2, b) (∏ i : Fin M', u i)]
  have h_prod_fac : ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ q ∈ S, q.Prime) →
      (∏ q ∈ S, q ^ f q).factorization p = if p ∈ S then f p else 0 := fun S f hS => by
    rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hS q hq).ne_zero)]
    split_ifs with hpS
    · rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, (hS p hpS).factorization,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro q hq hne
        rw [Nat.factorization_pow, Finsupp.smul_apply, (hS q hq).factorization,
          Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
      · intro h; exact absurd hpS h
    · refine Finset.sum_eq_zero fun q hq => ?_
      have hne : p ≠ q := fun h => hpS (h ▸ hq)
      rw [Nat.factorization_pow, Finsupp.smul_apply, (hS q hq).factorization,
        Finsupp.single_eq_of_ne hne, smul_eq_mul, mul_zero]
  by_cases hp : p.Prime
  · rw [h_prod_fac _ e' (fun _ hq => (Finset.mem_filter.mp hq).2),
      h_prod_fac _ e (fun _ hq => (Finset.mem_filter.mp hq).2)]
    by_cases hrange : 29 ≤ p ∧ p ≤ Y_eff
    · rw [hfac_uT p hp hrange.1 hrange.2,
        ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hrange, hp⟩)]
      by_cases hgt : Z_cut < p
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hrange.2⟩, hp⟩)]
        have he'_le : e' p ≤ e p := by rw [he'_def, ite_eq_left ⟨hp, hgt, hrange.2⟩]; exact Nat.sub_le _ _
        omega
      · rw [ite_eq_right (by simp only [Finset.mem_filter, Finset.mem_Ioc]; omega)]
        have he'0 : e' p = 0 := by rw [he'_def, ite_eq_right]; omega
        rw [he'0]; omega
    · rw [ite_eq_right (by simp only [Finset.mem_filter, Finset.mem_Ioc]; omega),
        ite_eq_right (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
      have hu_0 : (∏ i : Fin M', u i).factorization p = 0 := by
        rw [Nat.factorization_prod_apply (fun i _ => by have := hu_pos i; omega)]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Nat.factorization_eq_zero_of_not_dvd]
        intro hdvd; have hmem := hu_supp i p hp hdvd
        exact hrange ⟨hmem.1, hmem.2.trans hZcut_le_Yeff⟩
      have hT_0 : (∏ b ∈ T_round2, b).factorization p = 0 := by
        by_cases hlt29 : p < 29
        · exact hT_lt29 p hp hlt29
        · exact hT_zero_hi p hp (by omega)
      rw [Nat.factorization_mul hu_prod_ne hT_prod_ne, Finsupp.add_apply, hu_0, hT_0]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp,
      Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Master Stage 4.2a (`[29, Z_cut]`) packing theorem: for all sufficiently large `n` and any
admissible `(M, Z_cut, Y_eff, U, e)`, packs all prime powers in `[29, Z_cut]` into `M'` squarefree
seeds `u : Fin M' → ℕ` (`u i ≤ ⌊n^{25/100}⌋₊` with uniform fiber bound
`(log n)^{-24/100} * t n / x + 2`) and `T_round2 ⊆ Ioc n (2n)` (`M' + T_round2.card = M`,
`T_round2.card ≤ (1 / 1000) * t n`, `29^2 ∣ b` for all `b ∈ T_round2`), consuming at most
`(1 / 1000) * t n / p` from Band 3 `(2 * (n / Y n), Y_eff]` and zero from Band 1
`(Z_cut, 2 * (n / Y n)]`, with exact product/factorization conservation and direct disjointness
from `u i * m`. -/
theorem stage4_tiny_pack_eventually {c : ℝ} {t : ℕ → ℕ} (hc : 0 < c) (hc_le : c ≤ 1)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (M Z_cut Y_eff : ℕ) (U : Finset ℕ) (e : ℕ → ℕ),
        (445 / 1000 : ℝ) * (t n : ℝ) ≤ (M : ℝ) →
        (M : ℝ) ≤ (90 / 100 : ℝ) * (t n : ℝ) →
        Z n ≤ Z_cut → Z_cut ≤ 2 * Z n →
        Y n / 2 ≤ Y_eff → Y_eff ≤ Y n →
        U ⊆ Finset.Ioc (2 * n) (2 * n + t n) →
        (∀ p, p.Prime → 29 ≤ p → p ≤ Y_eff →
          e p ≤ (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p) →
        (∀ p, p.Prime → 29 ≤ p → p ≤ Y_eff →
          ⌊(1 / 5 : ℝ) * (t n : ℝ) / (p : ℝ)⌋₊ ≤ e p) →
        ∃ (M' : ℕ) (u : Fin M' → ℕ) (T_round2 : Finset ℕ) (e' : ℕ → ℕ),
          M' + T_round2.card = M ∧
          (T_round2.card : ℝ) ≤ (1 / 1000 : ℝ) * (t n : ℝ) ∧
          (∀ i : Fin M', 1 ≤ u i ∧ u i ≤ ⌊(n : ℝ) ^ ((25 : ℝ) / 100)⌋₊ ∧
            Squarefree (u i) ∧ (∀ q, q.Prime → q ∣ u i → 29 ≤ q ∧ q ≤ Z_cut)) ∧
          (∀ x, 1 ≤ x → (fiberCard u x : ℝ) ≤
            (Real.log (n : ℝ)) ^ ((-24 : ℝ) / 100) * (t n : ℝ) / (x : ℝ) + 2) ∧
          T_round2 ⊆ Finset.Ioc n (2 * n) ∧
          (∀ b ∈ T_round2, 29 ^ 2 ∣ b) ∧
          (∀ b ∈ T_round2, ∀ i : Fin M', ∀ m : ℕ,
            (∀ p, p.Prime → p ∣ m → Z_cut < p) → b ≠ u i * m) ∧
          (∀ p, ¬(p.Prime ∧ Z_cut < p ∧ p ≤ Y_eff) → e' p = 0) ∧
          (∀ p, p.Prime → Z_cut < p → p ≤ 2 * (n / Y n) → e' p = e p) ∧
          (∀ p, p.Prime → 2 * (n / Y n) < p → p ≤ Y_eff →
            e' p ≤ e p ∧ ((e p - e' p : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ)) ∧
          ((∏ b ∈ T_round2, b) * (∏ i : Fin M', u i) *
              (∏ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, p ^ e' p) =
            ∏ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, p ^ e p) ∧
          (∀ p, p.Prime → 29 ≤ p → p ≤ Y_eff →
            ((∏ i : Fin M', u i) * ∏ b ∈ T_round2, b).factorization p = e p - e' p) := by
  classical
  have hA := round1_packSpace_exists_eventually hc hc_le ht
  have hR2 := round2_build_T_eventually hc hc_le ht
  have he_ub := e_upper_bounds_eventually hc hc_le ht
  have harith := stage4_tiny_arith_eventually hc hc_le ht
  have hld_A := sum_prime_log_div_Icc_le_eventually (α := (4 : ℝ) / 1000) (ε := (5 : ℝ) / 100000)
    (by norm_num) (by norm_num)
  have hld_B := sum_prime_log_div_Icc_le_eventually (α := (61 : ℝ) / 1000) (ε := (1 : ℝ) / 1000)
    (by norm_num) (by norm_num)
  filter_upwards [hA, hR2, he_ub, harith, hld_A, hld_B] with n hA_n hR2_n h_eub h_ar hldA_n hldB_n
  rcases h_ar with ⟨hn, hlog_big, htn_div_Y, ht_huge, hZ0_gt1000, hlogZ0_ge1, hZ0_lt_Z,
    h2Z_le_61, h2Z_le_band, hband_le_Y2, hZ0_63, hlog_25⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_big, hlog2_pos]
  intro M Z_cut Y_eff U e hM_lo hM_hi hZcut_lo hZcut_hi hYeff_lo hYeff_hi hU he_ub_h he_lo_h
  have hZ0_lt_Zcut : Z0 n < Z_cut := lt_of_lt_of_le hZ0_lt_Z hZcut_lo
  have hZcut_le_band : Z_cut ≤ 2 * (n / Y n) := hZcut_hi.trans h2Z_le_band
  have hband_le_Yeff : 2 * (n / Y n) ≤ Y_eff := hband_le_Y2.trans hYeff_lo
  have hZcut_le_Yeff : Z_cut ≤ Y_eff := hZcut_le_band.trans hband_le_Yeff
  set M₂_base : ℕ := ⌊(22 / 1000000000 : ℝ) * (t n : ℝ)⌋₊
  set M₂_cap : ℕ := ⌊(26 / 1000000000 : ℝ) * (t n : ℝ)⌋₊
  have hM2_base_hi : (M₂_base : ℝ) ≤ (22 / 1000000000 : ℝ) * (t n : ℝ) := Nat.floor_le (by positivity)
  have hM2_base_lo : (21 / 1000000000 : ℝ) * (t n : ℝ) ≤ (M₂_base : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((22 / 1000000000 : ℝ) * (t n : ℝ))
    change (22 / 1000000000 : ℝ) * (t n : ℝ) < (M₂_base : ℝ) + 1 at hlt; linarith only [hlt, ht_huge]
  have hM2_cap_hi : (M₂_cap : ℝ) ≤ (26 / 1000000000 : ℝ) * (t n : ℝ) := Nat.floor_le (by positivity)
  have hM2_cap_lo : (25 / 1000000000 : ℝ) * (t n : ℝ) ≤ (M₂_cap : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((26 / 1000000000 : ℝ) * (t n : ℝ))
    change (26 / 1000000000 : ℝ) * (t n : ℝ) < (M₂_cap : ℝ) + 1 at hlt; linarith only [hlt, ht_huge]
  have hM2_le_M : M₂_base ≤ M := by
    exact_mod_cast (by linarith only [hM2_base_hi, hM_lo, ht_huge] : (M₂_base : ℝ) ≤ (M : ℝ))
  set M₁ : ℕ := M - M₂_base
  have hM1_lo : (444 / 1000 : ℝ) * (t n : ℝ) ≤ (M₁ : ℝ) := by
    rw [Nat.cast_sub hM2_le_M]; linarith only [hM_lo, hM2_base_hi, ht_huge]
  have hM1_hi : (M₁ : ℝ) ≤ (905 / 1000 : ℝ) * (t n : ℝ) := by
    rw [Nat.cast_sub hM2_le_M]; linarith only [hM_hi, hM2_base_lo, ht_huge]
  have he_lo_real : ∀ p : ℕ, p.Prime → 29 ≤ p → p ≤ Y_eff →
      (1995 / 10000 : ℝ) * (t n : ℝ) / (p : ℝ) ≤ (e p : ℝ) := fun p hp hp29 hpY => by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlt := Nat.lt_floor_add_one ((1 / 5 : ℝ) * (t n : ℝ) / (p : ℝ))
    have hp_le65 : (p : ℝ) ≤ (n : ℝ) ^ ((65 : ℝ) / 100) := by
      rw [show ((65 : ℝ) / 100) = (13 : ℝ) / 20 by norm_num]
      exact (Nat.cast_le.mpr (hpY.trans hYeff_hi)).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
    have ht_p : (4000 : ℝ) ≤ (t n : ℝ) / (p : ℝ) :=
      htn_div_Y.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp_pos hp_le65)
    have hflR : (⌊(1 / 5 : ℝ) * (t n : ℝ) / (p : ℝ)⌋₊ : ℝ) ≤ (e p : ℝ) := by
      exact_mod_cast he_lo_h p hp hp29 hpY
    have hrew1 : (1 / 5 : ℝ) * (t n : ℝ) / (p : ℝ) = (1 / 5 : ℝ) * ((t n : ℝ) / (p : ℝ)) := by ring
    have hrew2 : (1995 / 10000 : ℝ) * (t n : ℝ) / (p : ℝ) = (1995 / 10000 : ℝ) * ((t n : ℝ) / (p : ℝ)) := by ring
    rw [hrew1] at hlt hflR; rw [hrew2]; linarith only [hlt, ht_p, hflR]
  have he29_ge : 2 * M₂_cap ≤ e 29 := by
    have h29 := he_lo_real 29 (by norm_num) le_rfl (by omega)
    have hR : ((2 * M₂_cap : ℕ) : ℝ) ≤ (e 29 : ℝ) := by
      push_cast; linarith only [h29, hM2_cap_hi, ht_huge]
    exact_mod_cast hR
  let e_A : ℕ → ℕ := fun q => if q = 29 then e 29 - 2 * M₂_cap else e q
  have he_A_ub : ∀ q, q.Prime → 29 ≤ q → q ≤ Z0 n →
      e_A q ≤ (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization q := fun q hq hq29 hqZ => by
    have h1 := he_ub_h q hq hq29 (hqZ.trans (hZ0_lt_Zcut.le.trans hZcut_le_Yeff))
    dsimp only [e_A]; split_ifs with hq29_eq
    · subst hq29_eq; exact (Nat.sub_le _ _).trans h1
    · exact h1
  have he_A_lo : ∀ q, q.Prime → 29 ≤ q → q ≤ Z0 n →
      (199 / 1000 : ℝ) * (t n : ℝ) / (q : ℝ) ≤ (e_A q : ℝ) := fun q hq hq29 hqZ => by
    have h1 := he_lo_real q hq hq29 (hqZ.trans (hZ0_lt_Zcut.le.trans hZcut_le_Yeff))
    dsimp only [e_A]; split_ifs with hq29_eq
    · subst hq29_eq; rw [Nat.cast_sub he29_ge, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [h1, hM2_cap_hi, ht_huge]
    · have hnn : 0 ≤ (t n : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hrew1 : (199 / 1000 : ℝ) * (t n : ℝ) / (q : ℝ) = (199 / 1000 : ℝ) * ((t n : ℝ) / (q : ℝ)) := by ring
      have hrew2 : (1995 / 10000 : ℝ) * (t n : ℝ) / (q : ℝ) = (1995 / 10000 : ℝ) * ((t n : ℝ) / (q : ℝ)) := by ring
      rw [hrew1]; rw [hrew2] at h1; linarith only [h1, hnn]
  obtain ⟨ω, Good, hBad_card, hBad_log, hBad_q, hGood_prop, hGood_fib⟩ :=
    hA_n M₁ U e_A hM1_lo hM1_hi hU he_A_ub he_A_lo
  obtain ⟨bins₂', hsum_card, hM2_le_cap, h29_dvd, hb2_gt1, hb2_smooth, hb2_log, hb2_fib, hb2_fac⟩ :=
    round2_bins_pack_and_bounds hZ0_gt1000 hlogZ0_ge1 ht_huge
      hM2_base_lo hM2_base_hi hM2_cap_lo hM2_cap_hi he29_ge (fun _ => rfl)
      ω Good hBad_card hBad_log hBad_q
  obtain ⟨T_round2, hT_sub, hT_card, hT_29, hT_facZ, hT_zero_mid, hT_zero_hi, hT_band3⟩ :=
    hR2_n M₂_cap (M₂_base + (Finset.univ \ Good).card) Y_eff bins₂'
      hM2_cap_hi hM2_le_cap hYeff_lo hYeff_hi h29_dvd hb2_gt1 hb2_smooth hb2_log hb2_fib
  have hGood_lo : (443 / 1000 : ℝ) * (t n : ℝ) ≤ (Good.card : ℝ) := by
    have hGB : Good.card + (Finset.univ \ Good).card = M₁ := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    have hGBR : (Good.card : ℝ) + ((Finset.univ \ Good).card : ℝ) = (M₁ : ℝ) := by exact_mod_cast hGB
    linarith only [hGBR, hM1_lo, hBad_card, ht_huge]
  have hfac_ub := h_eub.2.2.2 U hU
  have hWA_ub : ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (e_A q : ℝ) * Real.log (q : ℝ) ≤
      (5 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
    calc ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, (e_A q : ℝ) * Real.log (q : ℝ)
      _ ≤ ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime,
            (104 / 100 : ℝ) * (t n : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) := Finset.sum_le_sum fun q hq => by
          have hqf := Finset.mem_filter.mp hq; have hqi := Finset.mem_Icc.mp hqf.1
          have hub := (Nat.cast_le.mpr (he_A_ub q hqf.2 hqi.1 hqi.2)).trans
            (hfac_ub.1 q hqf.2 hqi.1 (hqi.2.trans (hZ0_lt_Zcut.le.trans hZcut_hi)))
          have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
          have hmul := mul_le_mul_of_nonneg_right hub (Real.log_nonneg hq1R)
          linarith only [hmul, show (104 / 100 : ℝ) * (t n : ℝ) / (q : ℝ) * Real.log (q : ℝ) =
            (104 / 100 : ℝ) * (t n : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) by ring]
      _ = (104 / 100 : ℝ) * (t n : ℝ) *
            ∑ q ∈ (Finset.Icc 29 (Z0 n)).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (104 / 100 : ℝ) * (t n : ℝ) * ((4 / 1000 + 5 / 100000 : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hldA_n (by positivity)
      _ ≤ (5 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by nlinarith only [ht_huge, hlog_pos]
  have hWB_ub : ∑ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime, (e q : ℝ) * Real.log (q : ℝ) ≤
      (63 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
    have hsum_sub : ∑ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) ≤
        ∑ q ∈ (Finset.Icc 29 ⌊(n : ℝ) ^ ((61 : ℝ) / 1000)⌋₊).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by
        have hqf := Finset.mem_filter.mp hq; have hqi := Finset.mem_Ioc.mp hqf.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (hqi.2.trans hZcut_hi).trans h2Z_le_61⟩, hqf.2⟩)
        (fun q hq _ => div_nonneg (Real.log_nonneg (by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; exact_mod_cast (by omega : 1 ≤ q)))
          (Nat.cast_nonneg _))
    calc ∑ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime, (e q : ℝ) * Real.log (q : ℝ)
      _ ≤ ∑ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime,
            (1002 / 1000 : ℝ) * (t n : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) := Finset.sum_le_sum fun q hq => by
          have hqf := Finset.mem_filter.mp hq; have hqi := Finset.mem_Ioc.mp hqf.1
          have hub := (Nat.cast_le.mpr (he_ub_h q hqf.2 (by omega) (hqi.2.trans hZcut_le_Yeff))).trans
            (hfac_ub.2 q hqf.2 (by omega) (hqi.2.trans hZcut_hi))
          have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
          have hmul := mul_le_mul_of_nonneg_right hub (Real.log_nonneg hq1R)
          linarith only [hmul, show (1002 / 1000 : ℝ) * (t n : ℝ) / (q : ℝ) * Real.log (q : ℝ) =
            (1002 / 1000 : ℝ) * (t n : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) by ring]
      _ = (1002 / 1000 : ℝ) * (t n : ℝ) *
            ∑ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (1002 / 1000 : ℝ) * (t n : ℝ) * ((61 / 1000 + 1 / 1000 : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum_sub.trans hldB_n) (by positivity)
      _ ≤ (63 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by nlinarith only [ht_huge, hlog_pos]
  have hlogZcut : Real.log (Z_cut : ℝ) ≤ (65 / 1000 : ℝ) * Real.log (n : ℝ) := by
    have h1 : (Z_cut : ℝ) ≤ 2 * (Z n : ℝ) := by exact_mod_cast hZcut_hi
    have h2 : (Z n : ℝ) ≤ (n : ℝ) ^ ((6 : ℝ) / 100) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hZcut_pos : (0 : ℝ) < (Z_cut : ℝ) := by exact_mod_cast (by omega : 0 < Z_cut)
    have hZcut_le : (Z_cut : ℝ) ≤ 2 * (n : ℝ) ^ ((6 : ℝ) / 100) := by linarith only [h1, h2]
    have hlg := Real.log_le_log hZcut_pos hZcut_le
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos] at hlg
    linarith only [hlg, hlog_big]
  have heB_pos : ∀ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime, 0 < e q := fun q hq => by
    have hqf := Finset.mem_filter.mp hq; have hqi := Finset.mem_Ioc.mp hqf.1
    have h1 := he_lo_real q hqf.2 (by omega) (hqi.2.trans hZcut_le_Yeff)
    have hq_le65 : (q : ℝ) ≤ (n : ℝ) ^ ((65 : ℝ) / 100) := by
      rw [show ((65 : ℝ) / 100) = (13 : ℝ) / 20 by norm_num]
      exact (Nat.cast_le.mpr ((hqi.2.trans hZcut_le_Yeff).trans hYeff_hi)).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
    have htp : (4000 : ℝ) ≤ (t n : ℝ) / (q : ℝ) :=
      htn_div_Y.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hqf.2.pos) hq_le65)
    have hrew : (1995 / 10000 : ℝ) * (t n : ℝ) / (q : ℝ) = (1995 / 10000 : ℝ) * ((t n : ℝ) / (q : ℝ)) := by ring
    rw [hrew] at h1; exact_mod_cast (by linarith only [h1, htp] : (0 : ℝ) < (e q : ℝ))
  have heB_hi : ∀ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime,
      (e q : ℝ) ≤ (1002 / 1000 : ℝ) * (t n : ℝ) / (q : ℝ) := fun q hq => by
    have hqf := Finset.mem_filter.mp hq; have hqi := Finset.mem_Ioc.mp hqf.1
    exact (Nat.cast_le.mpr (he_ub_h q hqf.2 (by omega) (hqi.2.trans hZcut_le_Yeff))).trans
      (hfac_ub.2 q hqf.2 (by omega) (hqi.2.trans hZcut_hi))
  obtain ⟨u, hu_prop, hu_fib, hu_prod⟩ :=
    stageB_pack_of_stageA (by omega) hZ0_lt_Zcut (by linarith only [ht_huge])
      hZ0_63 hlog_25 hWA_ub hWB_ub hlogZcut heB_pos heB_hi hZ0_gt1000 ω Good hGood_lo hGood_prop hGood_fib
  let e' : ℕ → ℕ := fun p =>
    if p.Prime ∧ Z_cut < p ∧ p ≤ Y_eff then e p - (∏ b ∈ T_round2, b).factorization p else 0
  have hT_le_e : ∀ p, p.Prime → 2 * (n / Y n) < p → p ≤ Y_eff →
      (∏ b ∈ T_round2, b).factorization p ≤ e p := fun p hp hplo hphi => by
    have h1 := hT_band3 p hp hplo hphi
    have h2 := he_lo_real p hp (by omega) hphi
    have hnn : 0 ≤ (t n : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hrew1 : (1 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) = (1 / 1000 : ℝ) * ((t n : ℝ) / (p : ℝ)) := by ring
    have hrew2 : (1995 / 10000 : ℝ) * (t n : ℝ) / (p : ℝ) = (1995 / 10000 : ℝ) * ((t n : ℝ) / (p : ℝ)) := by ring
    rw [hrew1] at h1; rw [hrew2] at h2
    exact_mod_cast (by linarith only [h1, h2, hnn] : ((∏ b ∈ T_round2, b).factorization p : ℝ) ≤ (e p : ℝ))
  have hfac_uT : ∀ p, p.Prime → 29 ≤ p → p ≤ Y_eff →
      ((∏ i : Fin Good.card, u i) * ∏ b ∈ T_round2, b).factorization p = e p - e' p := by
    intro p hp hp29 hpY
    have hu_ne : (∏ i : Fin Good.card, u i) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro i _; have := (hu_prop i).1; omega
    have hT_ne : (∏ b ∈ T_round2, b) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro b hb; have := (Finset.mem_Ioc.mp (hT_sub hb)).1; omega
    have hG_ne : (∏ i ∈ Good, binsOf ω i) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro i hi; have := (hGood_prop i hi).1; omega
    have hB_ne : (∏ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime, q ^ e q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro q hq; exact pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero
    rw [Nat.factorization_mul hu_ne hT_ne, Finsupp.add_apply, hu_prod,
      Nat.factorization_mul hG_ne hB_ne, Finsupp.add_apply]
    have hB_fac : (∏ q ∈ (Finset.Ioc (Z0 n) Z_cut).filter Nat.Prime, q ^ e q).factorization p =
        if Z0 n < p ∧ p ≤ Z_cut then e p else 0 := by
      rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero)]
      split_ifs with hB
      · rw [Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        · intro q hq hne; rw [Nat.factorization_pow, Finsupp.smul_apply, (Finset.mem_filter.mp hq).2.factorization,
            Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hB, hp⟩) h
      · refine Finset.sum_eq_zero fun q hq => ?_
        have hqf := Finset.mem_filter.mp hq; have hqi := Finset.mem_Ioc.mp hqf.1
        rw [Nat.factorization_pow, Finsupp.smul_apply, hqf.2.factorization,
          Finsupp.single_eq_of_ne (by omega : p ≠ q), smul_eq_mul, mul_zero]
    by_cases hpZ0 : p ≤ Z0 n
    · have he'0 : e' p = 0 := by dsimp only [e']; rw [ite_eq_right]; omega
      rw [he'0, Nat.sub_zero, hB_fac, ite_eq_right (by omega), add_zero, hT_facZ p hp hpZ0, hb2_fac p hp hp29 hpZ0]
    · have hGood0 : (∏ i ∈ Good, binsOf ω i).factorization p = 0 := by
        rw [Nat.factorization_prod_apply (fun i hi => by have := (hGood_prop i hi).1; omega)]
        refine Finset.sum_eq_zero fun i hi => Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((hGood_prop i hi).2.2.2 p hp hdvd)).1).2; omega
      by_cases hpZcut : p ≤ Z_cut
      · have he'0 : e' p = 0 := by dsimp only [e']; rw [ite_eq_right]; omega
        rw [he'0, Nat.sub_zero, hGood0, zero_add, hB_fac, ite_eq_left ⟨by omega, hpZcut⟩,
          hT_zero_mid p hp (by omega) (hpZcut.trans hZcut_le_band), add_zero]
      · have he'_eq : e' p = e p - (∏ b ∈ T_round2, b).factorization p := by
          dsimp only [e']; rw [ite_eq_left ⟨hp, by omega, hpY⟩]
        have hT_le : (∏ b ∈ T_round2, b).factorization p ≤ e p := by
          by_cases hmid : p ≤ 2 * (n / Y n)
          · rw [hT_zero_mid p hp (by omega) hmid]; exact Nat.zero_le _
          · exact hT_le_e p hp (by omega) hpY
        rw [hGood0, hB_fac, ite_eq_right (by omega), zero_add, zero_add, he'_eq]; omega
  refine ⟨Good.card, u, T_round2, e', ?_, ?_, hu_prop, hu_fib, hT_sub, hT_29, ?_, ?_, ?_, ?_, ?_, hfac_uT⟩
  · rw [hT_card, hsum_card]; omega
  · rw [hT_card]
    have hR : ((M₂_base + (Finset.univ \ Good).card : ℕ) : ℝ) ≤ (M₂_cap : ℝ) := by exact_mod_cast hM2_le_cap
    linarith only [hR, hM2_cap_hi, ht_huge]
  · intro b hb i m hm heq
    have h29_b : 29 ^ 2 ∣ b := hT_29 b hb; rw [heq] at h29_b
    have hnot_m : ¬(29 ∣ m) := fun hdvd => by have := hm 29 (by norm_num) hdvd; omega
    have h29_u : 29 ^ 2 ∣ u i :=
      (((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnot_m).pow_left 2).dvd_of_dvd_mul_right h29_b
    exact (by norm_num : ¬IsUnit (29 : ℕ)) ((hu_prop i).2.2.1 29 (by simpa [sq] using h29_u))
  · intro p hnot; dsimp only [e']; rw [ite_eq_right hnot]
  · intro p hp hpZ hpmid
    dsimp only [e']
    rw [ite_eq_left ⟨hp, hpZ, hpmid.trans hband_le_Yeff⟩, hT_zero_mid p hp (lt_trans hZ0_lt_Zcut hpZ) hpmid, Nat.sub_zero]
  · intro p hp hplo hphi
    have he'_eq : e' p = e p - (∏ b ∈ T_round2, b).factorization p := by
      dsimp only [e']; rw [ite_eq_left ⟨hp, by omega, hphi⟩]
    have hle := hT_le_e p hp hplo hphi
    refine ⟨by rw [he'_eq]; exact Nat.sub_le _ _, ?_⟩
    rw [he'_eq, Nat.sub_sub_self hle]; exact hT_band3 p hp hplo hphi
  · refine stage4_tiny_product_eq (by omega : 29 ≤ Z_cut) hZcut_le_Yeff (fun _ => rfl)
      (fun i => (hu_prop i).1) (fun i => (hu_prop i).2.2.2)
      (fun b hb => by have := (Finset.mem_Ioc.mp (hT_sub hb)).1; omega)
      (fun p hp hlt29 => by
        rw [hT_facZ p hp (by omega),
          Nat.factorization_prod_apply (fun i _ => by have := hb2_gt1 i; omega)]
        refine Finset.sum_eq_zero fun i _ => Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
        have := (hb2_smooth i p hp hdvd).1; omega)
      hT_zero_hi hfac_uT

end Erdos390Stage4Tiny
