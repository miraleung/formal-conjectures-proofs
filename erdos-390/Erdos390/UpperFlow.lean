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
# Stage 1 and Stage 2 Upper-Bound Prime Flow for Erdős Problem 390

This file constructs the top-prime set `T_top n` (`p ∈ (n, 2n]`) and the Stage 2
LP-assigned set `T_LP n` (covering primes `p ∈ (n/(k+1), 2n/(2k+1)]` for `1 ≤ k ≤ 13`
via multipliers `q ∈ P9 = {2, 3, 5, 7, 11, 13, 17, 19, 23}`), proves exact prime
factorization identities matching `Nat.choose (2 * n) n` for all primes `p > n / 14`,
and establishes the PNT asymptotic `(∏ b ∈ T_12 n, b).factorization q ~ (C0 / (q - 1)) * (n / log n)`
for every `q ∈ P9`.
-/

@[expose] public section

open Filter Asymptotics Topology

namespace Erdos390UpperFlow

/-! ### Section 1: Constants and Exact 21-Entry Rational LP Flow -/

/-- Exact rational constant `C₀ = 4029639598 / 25970038185` for Erdős Problem 390. -/
def C0_rat : ℚ := 4029639598 / 25970038185

/-- Real-valued constant `C₀`. -/
noncomputable def C0 : ℝ := (C0_rat : ℝ)

theorem C0_pos : 0 < C0 := by
  unfold C0 C0_rat
  norm_num

/-- The 9 small primes `{2, 3, 5, 7, 11, 13, 17, 19, 23}` used in Stage 2. -/
def P9 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23}

theorem P9_spec : ∀ q ∈ P9, q.Prime ∧ 2 ≤ q ∧ q ≤ 23 := by
  intro q hq
  simp only [P9, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem prime_le_23_mem_P9 {p : ℕ} (hp : p.Prime) (hle : p ≤ 23) : p ∈ P9 := by
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p <;> first | exact absurd hp (by decide) | (simp [P9])

/-- The exact 21-entry greedy LP flow `f(k, q)` for `k ∈ [1, 13]` and `q ∈ P9`. -/
def lpFlow (k q : ℕ) : ℚ :=
  match k, q with
  | 1, 2 => 4029639598 / 25970038185
  | 1, 3 => 597400199 / 51940076370
  | 2, 3 => 3432239399 / 51940076370
  | 2, 5 => 30432359 / 51940076370
  | 3, 5 => 1 / 28
  | 4, 5 => 17251295 / 6925343516
  | 4, 7 => 6149035241 / 311640458220
  | 5, 7 => 5536939 / 903305676
  | 5, 11 => 29881539 / 3312120812
  | 6, 11 => 37106416381 / 5713408400700
  | 6, 13 => 25678291319 / 5713408400700
  | 7, 13 => 1 / 120
  | 8, 13 => 3520187831 / 34280450404200
  | 8, 17 => 220535043569 / 34280450404200
  | 9, 17 => 55955111633 / 17140225202100
  | 9, 19 => 34256599957 / 17140225202100
  | 10, 19 => 1 / 231
  | 11, 19 => 117890228609 / 51420675606300
  | 11, 23 => 34208283533 / 25710337803150
  | 12, 23 => 1 / 325
  | 13, 23 => 1 / 378
  | _, _ => 0

theorem lpFlow_nonneg (k q : ℕ) : 0 ≤ lpFlow k q := by
  unfold lpFlow
  split <;> norm_num

theorem lpFlow_support {k q : ℕ} (h : 0 < lpFlow k q) :
    k ∈ Finset.Icc 1 13 ∧ q ∈ P9 ∧ k + 1 ≤ q ∧ q ≤ 2 * k + 1 := by
  unfold lpFlow at h
  split at h <;> first
    | (exfalso; linarith)
    | exact ⟨by simp, by simp [P9], by omega, by omega⟩

private lemma Icc_1_13_eq :
    Finset.Icc 1 13 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset ℕ) := by
  decide

private lemma sum_P9 (f : ℕ → ℚ) :
    ∑ q ∈ P9, f q = f 2 + f 3 + f 5 + f 7 + f 11 + f 13 + f 17 + f 19 + f 23 := by
  simp [P9]
  ring

private lemma sum_Icc_1_13 (f : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 13, f k =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [Icc_1_13_eq]
  simp
  ring

theorem lpFlow_row_sum :
    ∀ k ∈ Finset.Icc 1 13,
      ∑ q ∈ P9, lpFlow k q = 1 / (((k : ℚ) + 1) * (2 * (k : ℚ) + 1)) := by
  intro k hk
  rw [sum_P9]
  rw [Icc_1_13_eq] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [lpFlow]; norm_num)

theorem lpFlow_col_sum :
    ∀ q ∈ P9, ∑ k ∈ Finset.Icc 1 13, lpFlow k q = C0_rat / ((q : ℚ) - 1) := by
  intro q hq
  rw [sum_Icc_1_13]
  simp only [P9, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [lpFlow, C0_rat]; norm_num)

/-- Normalized row weight `lpWeight k q = lpFlow k q * (k + 1) * (2 * k + 1)`. -/
def lpWeight (k q : ℕ) : ℚ :=
  lpFlow k q * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1)

theorem lpWeight_nonneg (k q : ℕ) : 0 ≤ lpWeight k q := by
  unfold lpWeight
  have h1 : 0 ≤ lpFlow k q := lpFlow_nonneg k q
  have h2 : (0 : ℚ) ≤ (k : ℚ) + 1 := by positivity
  have h3 : (0 : ℚ) ≤ 2 * (k : ℚ) + 1 := by positivity
  exact mul_nonneg (mul_nonneg h1 h2) h3

theorem lpWeight_row_sum {k : ℕ} (hk : k ∈ Finset.Icc 1 13) :
    ∑ q ∈ P9, lpWeight k q = 1 := by
  unfold lpWeight
  have hfac : ∑ q ∈ P9, lpFlow k q * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) =
      (∑ q ∈ P9, lpFlow k q) * (((k : ℚ) + 1) * (2 * (k : ℚ) + 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hfac, lpFlow_row_sum k hk]
  have hpos : (((k : ℚ) + 1) * (2 * (k : ℚ) + 1)) ≠ 0 := by positivity
  exact div_mul_cancel₀ 1 hpos

theorem lpWeight_le_one {k q : ℕ} (hk : k ∈ Finset.Icc 1 13) (hq : q ∈ P9) :
    lpWeight k q ≤ 1 := by
  rw [← lpWeight_row_sum hk]
  exact Finset.single_le_sum (fun r _ ↦ lpWeight_nonneg k r) hq

/-! ### Section 2: Stage 1 (`T_top`) and Stage 2 (`T_LP`) Finset Construction -/

/-- Stage 1 set: primes in `(n, 2n]`. -/
def T_top (n : ℕ) : Finset ℕ :=
  (Finset.Ioc n (2 * n)).filter Nat.Prime

/-- The `k`-th interval of primes `p ∈ (n/(k+1), 2n/(2k+1)]`. -/
def I_k (n k : ℕ) : Finset ℕ :=
  (Finset.Ioc (n / (k + 1)) (2 * n / (2 * k + 1))).filter Nat.Prime

/-- Active prime pair `(q₁, q₂)` for row `k ∈ [1, 13]` (with `q₁ = q₂` for single-prime rows). -/
def rowPrimes (k : ℕ) : ℕ × ℕ :=
  match k with
  | 1 => (2, 3)
  | 2 => (3, 5)
  | 3 => (5, 5)
  | 4 => (5, 7)
  | 5 => (7, 11)
  | 6 => (11, 13)
  | 7 => (13, 13)
  | 8 => (13, 17)
  | 9 => (17, 19)
  | 10 => (19, 19)
  | 11 => (19, 23)
  | 12 => (23, 23)
  | 13 => (23, 23)
  | _ => (0, 0)

/-- Partition of `I_k n k` across `q ∈ P9` according to the 21-entry LP weights. -/
def S_kq (n k q : ℕ) : Finset ℕ :=
  if k ∈ Finset.Icc 1 13 then
    let qp := rowPrimes k
    if qp.1 = qp.2 then
      if q = qp.1 then I_k n k else ∅
    else
      let L := (I_k n k).sort (· ≤ ·)
      let cut := ⌊lpWeight k qp.1 * ((I_k n k).card : ℚ)⌋₊
      if q = qp.1 then (L.take cut).toFinset
      else if q = qp.2 then (L.drop cut).toFinset
      else ∅
  else ∅

/-- Stage 2 set: multiples `q * p` with `k ∈ [1, 13]`, `q ∈ P9`, `p ∈ S_kq n k q`. -/
def T_LP (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 13).biUnion fun k ↦
    P9.biUnion fun q ↦ (S_kq n k q).image (fun p ↦ q * p)

/-- Combined Stage 1 + Stage 2 set `T_top n ∪ T_LP n`. -/
def T_12 (n : ℕ) : Finset ℕ :=
  T_top n ∪ T_LP n

private lemma rowPrimes_spec {k : ℕ} (hk : k ∈ Finset.Icc 1 13) :
    let qp := rowPrimes k
    qp.1 ∈ P9 ∧ qp.2 ∈ P9 ∧
    k + 1 ≤ qp.1 ∧ qp.1 ≤ 2 * k + 1 ∧
    k + 1 ≤ qp.2 ∧ qp.2 ≤ 2 * k + 1 ∧
    (∀ q ∈ P9, q ≠ qp.1 → q ≠ qp.2 → lpWeight k q = 0) ∧
    (qp.1 = qp.2 → lpWeight k qp.1 = 1) ∧
    (qp.1 ≠ qp.2 → lpWeight k qp.1 + lpWeight k qp.2 = 1) := by
  rw [Icc_1_13_eq] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by simp [rowPrimes, P9], by simp [rowPrimes, P9],
      by simp [rowPrimes], by simp [rowPrimes],
      by simp [rowPrimes], by simp [rowPrimes], ?_, ?_, ?_⟩
    · intro q hq h1 h2
      simp only [P9, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2 | (simp [lpWeight, lpFlow])
    · intro h
      first
      | (simp [rowPrimes] at h; done)
      | (simp [rowPrimes, lpWeight, lpFlow]; norm_num)
    · intro h
      first
      | (simp [rowPrimes] at h; done)
      | (simp [rowPrimes, lpWeight, lpFlow]; norm_num)

lemma S_kq_subset_I_k (n k q : ℕ) : S_kq n k q ⊆ I_k n k := by
  unfold S_kq
  by_cases hk : k ∈ Finset.Icc 1 13
  · rw [ite_eq_left hk]
    dsimp only
    by_cases hsame : (rowPrimes k).1 = (rowPrimes k).2
    · rw [ite_eq_left hsame]
      by_cases hq1 : q = (rowPrimes k).1
      · rw [ite_eq_left hq1]
      · rw [ite_eq_right hq1]; exact Finset.empty_subset _
    · rw [ite_eq_right hsame]
      by_cases hq1 : q = (rowPrimes k).1
      · rw [ite_eq_left hq1]
        intro x hx
        rw [List.mem_toFinset] at hx
        exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)
      · rw [ite_eq_right hq1]
        by_cases hq2 : q = (rowPrimes k).2
        · rw [ite_eq_left hq2]
          intro x hx
          rw [List.mem_toFinset] at hx
          exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hx)
        · rw [ite_eq_right hq2]; exact Finset.empty_subset _
  · rw [ite_eq_right hk]; exact Finset.empty_subset _

lemma S_kq_mem_bounds {n k q p : ℕ} (hp : p ∈ S_kq n k q) :
    k ∈ Finset.Icc 1 13 ∧ q ∈ P9 ∧ k + 1 ≤ q ∧ q ≤ 2 * k + 1 ∧ p ∈ I_k n k := by
  have hpI : p ∈ I_k n k := S_kq_subset_I_k n k q hp
  unfold S_kq at hp
  by_cases hk : k ∈ Finset.Icc 1 13
  · rw [ite_eq_left hk] at hp
    dsimp only at hp
    have hs := rowPrimes_spec hk
    by_cases hsame : (rowPrimes k).1 = (rowPrimes k).2
    · rw [ite_eq_left hsame] at hp
      by_cases hq1 : q = (rowPrimes k).1
      · subst hq1
        exact ⟨hk, hs.1, hs.2.2.1, hs.2.2.2.1, hpI⟩
      · rw [ite_eq_right hq1] at hp; simp at hp
    · rw [ite_eq_right hsame] at hp
      by_cases hq1 : q = (rowPrimes k).1
      · subst hq1
        exact ⟨hk, hs.1, hs.2.2.1, hs.2.2.2.1, hpI⟩
      · rw [ite_eq_right hq1] at hp
        by_cases hq2 : q = (rowPrimes k).2
        · subst hq2
          exact ⟨hk, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hpI⟩
        · rw [ite_eq_right hq2] at hp; simp at hp
  · rw [ite_eq_right hk] at hp; simp at hp

lemma S_kq_pairwiseDisjoint (n k : ℕ) :
    (P9 : Set ℕ).PairwiseDisjoint (fun q ↦ S_kq n k q) := by
  intro q₁ _ q₂ _ hne
  change Disjoint (S_kq n k q₁) (S_kq n k q₂)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  unfold S_kq at hp₁ hp₂
  by_cases hk : k ∈ Finset.Icc 1 13
  · rw [ite_eq_left hk] at hp₁ hp₂
    dsimp only at hp₁ hp₂
    by_cases hsame : (rowPrimes k).1 = (rowPrimes k).2
    · rw [ite_eq_left hsame] at hp₁ hp₂
      by_cases h1 : q₁ = (rowPrimes k).1
      · have h2 : q₂ ≠ (rowPrimes k).1 := fun h ↦ hne (h1.trans h.symm)
        rw [ite_eq_right h2] at hp₂; simp at hp₂
      · rw [ite_eq_right h1] at hp₁; simp at hp₁
    · rw [ite_eq_right hsame] at hp₁ hp₂
      set L := (I_k n k).sort (· ≤ ·)
      set cut := ⌊lpWeight k (rowPrimes k).1 * ((I_k n k).card : ℚ)⌋₊
      have hnodup : L.Nodup := Finset.sort_nodup (I_k n k) (· ≤ ·)
      have hsplit : L.take cut ++ L.drop cut = L := List.take_append_drop cut L
      rw [← hsplit, List.nodup_append] at hnodup
      by_cases h1 : q₁ = (rowPrimes k).1
      · rw [ite_eq_left h1, List.mem_toFinset] at hp₁
        have h2a : q₂ ≠ (rowPrimes k).1 := fun h ↦ hne (h1.trans h.symm)
        rw [ite_eq_right h2a] at hp₂
        by_cases h2b : q₂ = (rowPrimes k).2
        · rw [ite_eq_left h2b, List.mem_toFinset] at hp₂
          exact hnodup.2.2 p hp₁ p hp₂ rfl
        · rw [ite_eq_right h2b] at hp₂; simp at hp₂
      · rw [ite_eq_right h1] at hp₁
        by_cases h1b : q₁ = (rowPrimes k).2
        · rw [ite_eq_left h1b, List.mem_toFinset] at hp₁
          by_cases h2a : q₂ = (rowPrimes k).1
          · rw [ite_eq_left h2a, List.mem_toFinset] at hp₂
            exact hnodup.2.2 p hp₂ p hp₁ rfl
          · have h2b : q₂ ≠ (rowPrimes k).2 := fun h ↦ hne (h1b.trans h.symm)
            rw [ite_eq_right h2a, ite_eq_right h2b] at hp₂; simp at hp₂
        · rw [ite_eq_right h1b] at hp₁; simp at hp₁
  · rw [ite_eq_right hk] at hp₁; simp at hp₁

lemma biUnion_S_kq {n k : ℕ} (hk : k ∈ Finset.Icc 1 13) :
    P9.biUnion (fun q ↦ S_kq n k q) = I_k n k := by
  have hs := rowPrimes_spec hk
  ext p
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, _, hp⟩
    exact S_kq_subset_I_k n k q hp
  · intro hp
    by_cases hsame : (rowPrimes k).1 = (rowPrimes k).2
    · refine ⟨(rowPrimes k).1, hs.1, ?_⟩
      simp [S_kq, hk, hsame, hp]
    · set L := (I_k n k).sort (· ≤ ·)
      set cut := ⌊lpWeight k (rowPrimes k).1 * ((I_k n k).card : ℚ)⌋₊
      have hpL : p ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hp
      rw [← List.take_append_drop cut L, List.mem_append] at hpL
      rcases hpL with htake | hdrop
      · refine ⟨(rowPrimes k).1, hs.1, ?_⟩
        dsimp only [S_kq]
        rw [ite_eq_left hk, ite_eq_right hsame, ite_eq_left rfl, List.mem_toFinset]
        exact htake
      · refine ⟨(rowPrimes k).2, hs.2.1, ?_⟩
        have hne : (rowPrimes k).2 ≠ (rowPrimes k).1 := Ne.symm hsame
        dsimp only [S_kq]
        rw [ite_eq_left hk, ite_eq_right hsame, ite_eq_right hne, ite_eq_left rfl, List.mem_toFinset]
        exact hdrop

lemma I_k_pairwiseDisjoint (n : ℕ) :
    ((Finset.Icc 1 13 : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun k ↦ I_k n k) := by
  intro k₁ hk₁ k₂ hk₂ hne
  change Disjoint (I_k n k₁) (I_k n k₂)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [I_k, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hstep : 2 * (k₁ + 1) ≤ 2 * k₂ + 1 := by omega
    have hmul : (2 * k₂ + 1) * p ≤ 2 * n := by
      simpa [mul_comm] using Nat.mul_le_of_le_div (2 * k₂ + 1) p (2 * n) hp₂.1.2
    have hmul2 : 2 * (k₁ + 1) * p ≤ 2 * n := le_trans (Nat.mul_le_mul_right p hstep) hmul
    have hmul3 : (k₁ + 1) * p ≤ n := by nlinarith
    have hdiv : p ≤ n / (k₁ + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul3)
    omega
  · have hstep : 2 * (k₂ + 1) ≤ 2 * k₁ + 1 := by omega
    have hmul : (2 * k₁ + 1) * p ≤ 2 * n := by
      simpa [mul_comm] using Nat.mul_le_of_le_div (2 * k₁ + 1) p (2 * n) hp₁.1.2
    have hmul2 : 2 * (k₂ + 1) * p ≤ 2 * n := le_trans (Nat.mul_le_mul_right p hstep) hmul
    have hmul3 : (k₂ + 1) * p ≤ n := by nlinarith
    have hdiv : p ≤ n / (k₂ + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul3)
    omega

lemma I_k_gt_23 {n k p : ℕ} (hn : 400 ≤ n) (hk : k ∈ Finset.Icc 1 13) (hp : p ∈ I_k n k) :
    23 < p := by
  simp only [I_k, Finset.mem_filter, Finset.mem_Ioc] at hp
  simp only [Finset.mem_Icc] at hk
  have h1 : n / 14 ≤ n / (k + 1) := Nat.div_le_div_left (by omega) (by omega)
  have h2 : 28 ≤ n / 14 := by omega
  omega

theorem T_top_subset (n : ℕ) : T_top n ⊆ Finset.Ioc n (2 * n) :=
  Finset.filter_subset _ _

theorem T_LP_subset (n : ℕ) : T_LP n ⊆ Finset.Ioc n (2 * n) := by
  intro b hb
  simp only [T_LP, Finset.mem_biUnion, Finset.mem_image] at hb
  rcases hb with ⟨k, _, q, _, p, hp, rfl⟩
  have ⟨hk, _, hqlo, hqhi, hpI⟩ := S_kq_mem_bounds hp
  simp only [I_k, Finset.mem_filter, Finset.mem_Ioc] at hpI
  simp only [Finset.mem_Ioc]
  constructor
  · have hlt : n < (k + 1) * p := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mp hpI.1.1
      linarith
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right p hqlo)
  · have hle : (2 * k + 1) * p ≤ 2 * n := by
      simpa [mul_comm] using Nat.mul_le_of_le_div (2 * k + 1) p (2 * n) hpI.1.2
    exact le_trans (Nat.mul_le_mul_right p hqhi) hle

theorem T_12_subset (n : ℕ) : T_12 n ⊆ Finset.Ioc n (2 * n) :=
  Finset.union_subset (T_top_subset n) (T_LP_subset n)

theorem disjoint_T_top_T_LP {n : ℕ} (hn : 400 ≤ n) : Disjoint (T_top n) (T_LP n) := by
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  simp only [T_top, Finset.mem_filter] at hb1
  simp only [T_LP, Finset.mem_biUnion, Finset.mem_image] at hb2
  rcases hb2 with ⟨k, _, q, _, p, hp, rfl⟩
  have ⟨hk, hqP, _, _, hpI⟩ := S_kq_mem_bounds hp
  have hq_ge2 : 2 ≤ q := (P9_spec q hqP).2.1
  have hp_gt23 : 23 < p := I_k_gt_23 hn hk hpI
  have hnotprime : ¬ (q * p).Prime := Nat.not_prime_mul (by omega) (by omega)
  exact hnotprime hb1.2

/-! ### Section 3: Exact Prime Factorizations of `∏ T_top`, `∏ T_LP`, `∏ T_12`, and `choose (2n) n` -/

lemma T_LP_prod_eq {n : ℕ} (hn : 400 ≤ n) :
    ∏ b ∈ T_LP n, b =
      ∏ k ∈ Finset.Icc 1 13, ∏ q ∈ P9, ∏ p ∈ S_kq n k q, (q * p) := by
  unfold T_LP
  -- Disjointness across k
  have hdisj_k : ((Finset.Icc 1 13 : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ P9.biUnion fun q ↦ (S_kq n k q).image (fun p ↦ q * p)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [Finset.mem_biUnion, Finset.mem_image] at hb₁ hb₂
    rcases hb₁ with ⟨q₁, hq₁, p₁, hp₁, rfl⟩
    rcases hb₂ with ⟨q₂, hq₂, p₂, hp₂, heq⟩
    have hp₁I : p₁ ∈ I_k n k₁ := S_kq_subset_I_k n k₁ q₁ hp₁
    have hp₂I : p₂ ∈ I_k n k₂ := S_kq_subset_I_k n k₂ q₂ hp₂
    have hp₁P : p₁.Prime := (Finset.mem_filter.mp hp₁I).2
    have hp₂P : p₂.Prime := (Finset.mem_filter.mp hp₂I).2
    have hq₂P := P9_spec q₂ hq₂
    have hp₁_gt : 23 < p₁ := I_k_gt_23 hn hk₁ hp₁I
    have hdvd : p₁ ∣ q₂ * p₂ := ⟨q₁, by linarith⟩
    rcases hp₁P.dvd_mul.mp hdvd with hdq | hdp
    · have hle : p₁ ≤ q₂ := Nat.le_of_dvd (by omega) hdq
      omega
    · have hpeq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁P hp₂P).mp hdp
      subst hpeq
      exact Finset.disjoint_left.mp (I_k_pairwiseDisjoint n hk₁ hk₂ hne) hp₁I hp₂I
  rw [Finset.prod_biUnion hdisj_k]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  -- Disjointness across q for fixed k
  have hdisj_q : (P9 : Set ℕ).PairwiseDisjoint (fun q ↦ (S_kq n k q).image (fun p ↦ q * p)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [Finset.mem_image] at hb₁ hb₂
    rcases hb₁ with ⟨p₁, hp₁, rfl⟩
    rcases hb₂ with ⟨p₂, hp₂, heq⟩
    have hp₁I : p₁ ∈ I_k n k := S_kq_subset_I_k n k q₁ hp₁
    have hp₂I : p₂ ∈ I_k n k := S_kq_subset_I_k n k q₂ hp₂
    have hp₁P : p₁.Prime := (Finset.mem_filter.mp hp₁I).2
    have hp₂P : p₂.Prime := (Finset.mem_filter.mp hp₂I).2
    have hq₂P := P9_spec q₂ hq₂
    have hp₁_gt : 23 < p₁ := I_k_gt_23 hn hk hp₁I
    have hdvd : p₁ ∣ q₂ * p₂ := ⟨q₁, by linarith⟩
    rcases hp₁P.dvd_mul.mp hdvd with hdq | hdp
    · have hle : p₁ ≤ q₂ := Nat.le_of_dvd (by omega) hdq
      omega
    · have hpeq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁P hp₂P).mp hdp
      subst hpeq
      have hqeq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₁) heq.symm
      exact hne hqeq
  rw [Finset.prod_biUnion hdisj_q]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hqpos : 0 < q := by have := (P9_spec q hq).2.1; omega
  rw [Finset.prod_image]
  intro p₁ _ p₂ _ h
  exact Nat.eq_of_mul_eq_mul_left hqpos h

theorem factorization_prod_T_top (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (∏ b ∈ T_top n, b).factorization p = if n < p ∧ p ≤ 2 * n then 1 else 0 := by
  have hnz : ∀ b ∈ T_top n, b ≠ 0 := fun b hb ↦ (Finset.mem_filter.mp hb).2.ne_zero
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
  have hterm : ∀ b ∈ T_top n, b.factorization p = if b = p then 1 else 0 := by
    intro b hb
    have hbP : b.Prime := (Finset.mem_filter.mp hb).2
    rw [hbP.factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases h : n < p ∧ p ≤ 2 * n
  · have hmem : p ∈ T_top n := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr h, hp⟩
    simp [h, hmem]
  · have hmem : p ∉ T_top n := fun hm ↦ h (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1)
    simp [h, hmem]

open scoped Classical in
theorem factorization_prod_T_LP_large {n : ℕ} (hn : 400 ≤ n) {p : ℕ} (hp : p.Prime) (hp23 : 23 < p) :
    (∏ b ∈ T_LP n, b).factorization p =
      if ∃ k ∈ Finset.Icc 1 13, n / (k + 1) < p ∧ p ≤ 2 * n / (2 * k + 1) then 1 else 0 := by
  rw [T_LP_prod_eq hn]
  have hnz_outer : ∀ k ∈ Finset.Icc 1 13, (∏ q ∈ P9, ∏ r ∈ S_kq n k q, (q * r)) ≠ 0 := by
    intro k hk
    refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
    have hq0 : q ≠ 0 := (P9_spec q hq).1.ne_zero
    have hr0 : r ≠ 0 := (Finset.mem_filter.mp (S_kq_subset_I_k n k q hr)).2.ne_zero
    exact mul_ne_zero hq0 hr0
  rw [Nat.factorization_prod hnz_outer, Finsupp.finsetSum_apply]
  have hrow : ∀ k ∈ Finset.Icc 1 13,
      (∏ q ∈ P9, ∏ r ∈ S_kq n k q, (q * r)).factorization p =
        if p ∈ I_k n k then 1 else 0 := by
    intro k hk
    have hnz_mid : ∀ q ∈ P9, (∏ r ∈ S_kq n k q, (q * r)) ≠ 0 := by
      intro q hq
      refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
      exact mul_ne_zero (P9_spec q hq).1.ne_zero
        (Finset.mem_filter.mp (S_kq_subset_I_k n k q hr)).2.ne_zero
    rw [Nat.factorization_prod hnz_mid, Finsupp.finsetSum_apply]
    have hinner : ∀ q ∈ P9,
        (∏ r ∈ S_kq n k q, (q * r)).factorization p = if p ∈ S_kq n k q then 1 else 0 := by
      intro q hq
      have hqP := P9_spec q hq
      have hnz_in : ∀ r ∈ S_kq n k q, q * r ≠ 0 := fun r hr ↦
        mul_ne_zero hqP.1.ne_zero (Finset.mem_filter.mp (S_kq_subset_I_k n k q hr)).2.ne_zero
      rw [Nat.factorization_prod hnz_in, Finsupp.finsetSum_apply]
      have hqp : ∀ r ∈ S_kq n k q, (q * r).factorization p = if r = p then 1 else 0 := by
        intro r hr
        have hrP : r.Prime := (Finset.mem_filter.mp (S_kq_subset_I_k n k q hr)).2
        rw [Nat.factorization_mul hqP.1.ne_zero hrP.ne_zero, Finsupp.add_apply,
          hqP.1.factorization, hrP.factorization, Finsupp.single_apply, Finsupp.single_apply]
        have hqp_ne : q ≠ p := by omega
        simp [hqp_ne]
      rw [Finset.sum_congr rfl hqp, Finset.sum_ite_eq']
    rw [Finset.sum_congr rfl hinner]
    by_cases hpI : p ∈ I_k n k
    · rw [← biUnion_S_kq hk, Finset.mem_biUnion] at hpI
      rcases hpI with ⟨q₀, hq₀, hpq₀⟩
      have hmemI : p ∈ I_k n k := S_kq_subset_I_k n k q₀ hpq₀
      rw [ite_eq_left hmemI, Finset.sum_eq_single q₀]
      · simp [hpq₀]
      · intro q hq hne
        have hnot : p ∉ S_kq n k q := fun hpq ↦
          Finset.disjoint_left.mp (S_kq_pairwiseDisjoint n k hq₀ hq hne.symm) hpq₀ hpq
        simp [hnot]
      · intro hnot; exact absurd hq₀ hnot
    · rw [ite_eq_right hpI]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hnot : p ∉ S_kq n k q := fun hpq ↦ hpI (S_kq_subset_I_k n k q hpq)
      simp [hnot]
  rw [Finset.sum_congr rfl hrow]
  by_cases hex : ∃ k ∈ Finset.Icc 1 13, n / (k + 1) < p ∧ p ≤ 2 * n / (2 * k + 1)
  · rcases hex with ⟨k₀, hk₀, hlo, hhi⟩
    have hpI₀ : p ∈ I_k n k₀ := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hp⟩
    rw [ite_eq_left ⟨k₀, hk₀, hlo, hhi⟩, Finset.sum_eq_single k₀]
    · simp [hpI₀]
    · intro k hk hne
      have hnot : p ∉ I_k n k := fun hpI ↦
        Finset.disjoint_left.mp (I_k_pairwiseDisjoint n hk₀ hk hne.symm) hpI₀ hpI
      simp [hnot]
    · intro hnot; exact absurd hk₀ hnot
  · rw [ite_eq_right hex]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot : p ∉ I_k n k := fun hpI ↦ by
      have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpI).1
      exact hex ⟨k, hk, hb.1, hb.2⟩
    simp [hnot]

theorem factorization_prod_T_LP_P9 {n : ℕ} (hn : 400 ≤ n) {q : ℕ} (hq : q ∈ P9) :
    (∏ b ∈ T_LP n, b).factorization q = ∑ k ∈ Finset.Icc 1 13, (S_kq n k q).card := by
  have hqP := P9_spec q hq
  rw [T_LP_prod_eq hn]
  have hnz_outer : ∀ k ∈ Finset.Icc 1 13, (∏ r ∈ P9, ∏ p ∈ S_kq n k r, (r * p)) ≠ 0 := by
    intro k _
    refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    exact mul_ne_zero (P9_spec r hr).1.ne_zero
      (Finset.mem_filter.mp (S_kq_subset_I_k n k r hp)).2.ne_zero
  rw [Nat.factorization_prod hnz_outer, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnz_mid : ∀ r ∈ P9, (∏ p ∈ S_kq n k r, (r * p)) ≠ 0 := by
    intro r hr
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    exact mul_ne_zero (P9_spec r hr).1.ne_zero
      (Finset.mem_filter.mp (S_kq_subset_I_k n k r hp)).2.ne_zero
  rw [Nat.factorization_prod hnz_mid, Finsupp.finsetSum_apply]
  have hinner : ∀ r ∈ P9,
      (∏ p ∈ S_kq n k r, (r * p)).factorization q = if r = q then (S_kq n k r).card else 0 := by
    intro r hr
    have hrP := P9_spec r hr
    have hnz_in : ∀ p ∈ S_kq n k r, r * p ≠ 0 := fun p hp ↦
      mul_ne_zero hrP.1.ne_zero (Finset.mem_filter.mp (S_kq_subset_I_k n k r hp)).2.ne_zero
    rw [Nat.factorization_prod hnz_in, Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ S_kq n k r, (r * p).factorization q = if r = q then 1 else 0 := by
      intro p hp
      have hpI := S_kq_subset_I_k n k r hp
      have hpP : p.Prime := (Finset.mem_filter.mp hpI).2
      have hp_gt : 23 < p := I_k_gt_23 hn hk hpI
      rw [Nat.factorization_mul hrP.1.ne_zero hpP.ne_zero, Finsupp.add_apply,
        hrP.1.factorization, hpP.factorization, Finsupp.single_apply, Finsupp.single_apply]
      have hpq_ne : p ≠ q := by omega
      simp [hpq_ne]
    rw [Finset.sum_congr rfl hterm]
    by_cases hreq : r = q
    · simp [hreq]
    · simp [hreq]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [hq]

theorem factorization_prod_T_12_P9 {n : ℕ} (hn : 400 ≤ n) {q : ℕ} (hq : q ∈ P9) :
    (∏ b ∈ T_12 n, b).factorization q = ∑ k ∈ Finset.Icc 1 13, (S_kq n k q).card := by
  have hqP := P9_spec q hq
  have hnz1 : (∏ b ∈ T_top n, b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ (Finset.mem_filter.mp hb).2.ne_zero
  have hnz2 : (∏ b ∈ T_LP n, b) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_
    have := T_LP_subset n hb
    simp only [Finset.mem_Ioc] at this
    omega
  rw [T_12, Finset.prod_union (disjoint_T_top_T_LP hn),
    Nat.factorization_mul hnz1 hnz2, Finsupp.add_apply,
    factorization_prod_T_top n hqP.1, factorization_prod_T_LP_P9 hn hq]
  have hnot : ¬ (n < q ∧ q ≤ 2 * n) := by omega
  simp [hnot]

theorem factorization_prod_T_12_small_nonP9 {n : ℕ} (hn : 400 ≤ n) {p : ℕ}
    (hp : p.Prime) (hple : p ≤ n / 14) (hpnot : p ∉ P9) :
    (∏ b ∈ T_12 n, b).factorization p = 0 := by
  have hp23 : 23 < p := by
    by_contra hle
    exact hpnot (prime_le_23_mem_P9 hp (by omega))
  have hnz1 : (∏ b ∈ T_top n, b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ (Finset.mem_filter.mp hb).2.ne_zero
  have hnz2 : (∏ b ∈ T_LP n, b) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_
    have := T_LP_subset n hb
    simp only [Finset.mem_Ioc] at this
    omega
  rw [T_12, Finset.prod_union (disjoint_T_top_T_LP hn),
    Nat.factorization_mul hnz1 hnz2, Finsupp.add_apply,
    factorization_prod_T_top n hp, factorization_prod_T_LP_large hn hp hp23]
  have h1 : ¬ (n < p ∧ p ≤ 2 * n) := by omega
  have h2 : ¬ ∃ k ∈ Finset.Icc 1 13, n / (k + 1) < p ∧ p ≤ 2 * n / (2 * k + 1) := by
    rintro ⟨k, hk, hlo, _⟩
    simp only [Finset.mem_Icc] at hk
    have hdiv : n / 14 ≤ n / (k + 1) := Nat.div_le_div_left (by omega) (by omega)
    omega
  rw [ite_eq_right h1, ite_eq_right h2]

/-- For `n ≥ 400` and prime `p > n / 14`, `v_p(choose (2n) n) = (2n)/p - 2*(n/p)`. -/
private lemma factorization_choose_eq_div_sub {n p : ℕ} (hn : 400 ≤ n)
    (hp : p.Prime) (hpgt : n / 14 < p) :
    ((2 * n).choose n).factorization p = (2 * n) / p - 2 * (n / p) := by
  have hp29 : 29 ≤ p := by
    have h1 : 28 ≤ n / 14 := by omega
    omega
  have hn_lt : n < 14 * p := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 14)).mp hpgt
    linarith
  have hp2_gt : 2 * n < p ^ 2 := by
    nlinarith
  -- Use Legendre's formula on (2n)! and n! via `choose (2n) n * n! * n! = (2n)!`
  have hfac_eq : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    exact h
  have hne_ch : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hne_f : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hmul_fac : ((2 * n).choose n).factorization p + n.factorial.factorization p +
      n.factorial.factorization p = (2 * n).factorial.factorization p := by
    have h1 := congrArg (fun x ↦ x.factorization p) hfac_eq
    rw [Nat.factorization_mul (mul_ne_zero hne_ch hne_f) hne_f,
      Nat.factorization_mul hne_ch hne_f, Finsupp.add_apply, Finsupp.add_apply] at h1
    exact h1
  -- Compute factorial factorizations when p^2 > m > 0
  have hfact_val : ∀ m : ℕ, m ≠ 0 → m < p ^ 2 → m.factorial.factorization p = m / p := by
    intro m hm0 hm
    have hlog : Nat.log p m < 2 := Nat.log_lt_of_lt_pow hm0 hm
    rw [Nat.factorization_factorial hp hlog]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco]
    simp
  have hf2 : (2 * n).factorial.factorization p = (2 * n) / p := hfact_val (2 * n) (by omega) hp2_gt
  have hf1 : n.factorial.factorization p = n / p := hfact_val n (by omega) (by omega)
  omega

open scoped Classical in
/-- Exact factorization of `choose (2n) n` at primes `p ∈ (n/14, n]` for `n ≥ 400`. -/
theorem factorization_choose_stage2 {n p : ℕ} (hn : 400 ≤ n) (hp : p.Prime)
    (hpgt : n / 14 < p) (hple : p ≤ n) :
    ((2 * n).choose n).factorization p =
      if ∃ k ∈ Finset.Icc 1 13, n / (k + 1) < p ∧ p ≤ 2 * n / (2 * k + 1) then 1 else 0 := by
  rw [factorization_choose_eq_div_sub hn hp hpgt]
  set k := n / p
  have hn_lt : n < 14 * p := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 14)).mp hpgt
    linarith
  have hk_ge1 : 1 ≤ k := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hple)
  have hk_le13 : k ≤ 13 := by
    have : n / p < 14 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
    omega
  have hk_mem : k ∈ Finset.Icc 1 13 := Finset.mem_Icc.mpr ⟨hk_ge1, hk_le13⟩
  have hkp_le : k * p ≤ n := Nat.div_mul_le_self n p
  have hn_lt_kp1 : n < (k + 1) * p := by
    have h : n < k * p + p := Nat.lt_div_mul_add hp.pos (a := n)
    linarith
  have h2_ge : 2 * k ≤ (2 * n) / p :=
    (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
  have h2_lt : (2 * n) / p < 2 * k + 2 :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
  by_cases hcond : (2 * k + 1) * p ≤ 2 * n
  · have hdiv_eq : (2 * n) / p = 2 * k + 1 := by
      have hge : 2 * k + 1 ≤ (2 * n) / p := (Nat.le_div_iff_mul_le hp.pos).mpr hcond
      omega
    have hex : ∃ j ∈ Finset.Icc 1 13, n / (j + 1) < p ∧ p ≤ 2 * n / (2 * j + 1) := by
      refine ⟨k, hk_mem, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr (by linarith)
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k + 1)).mpr (by linarith)
    rw [ite_eq_left hex]
    omega
  · push Not at hcond
    have hdiv_eq : (2 * n) / p = 2 * k := by
      have hlt : (2 * n) / p < 2 * k + 1 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hcond
      omega
    have hnotex : ¬ ∃ j ∈ Finset.Icc 1 13, n / (j + 1) < p ∧ p ≤ 2 * n / (2 * j + 1) := by
      rintro ⟨j, hj, hlo, hhi⟩
      simp only [Finset.mem_Icc] at hj
      have hj1 : n < (j + 1) * p := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < j + 1)).mp hlo
        linarith
      have hj2 : (2 * j + 1) * p ≤ 2 * n := by
        simpa [mul_comm] using Nat.mul_le_of_le_div (2 * j + 1) p (2 * n) hhi
      have hjp_le : j * p ≤ n := by nlinarith
      have hjeq : j = k := by
        have h1 : j ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr hjp_le
        have h2 : n / p < j + 1 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hj1
        omega
      subst hjeq
      omega
    rw [ite_eq_right hnotex]
    omega

/-- Combined exactness theorem: for `n ≥ 400` and EVERY prime `p > n / 14`,
`T_12 n = T_top n ∪ T_LP n` matches `choose (2n) n` at `p`. -/
theorem factorization_prod_T_12_large {n p : ℕ} (hn : 400 ≤ n) (hp : p.Prime)
    (hpgt : n / 14 < p) :
    (∏ b ∈ T_12 n, b).factorization p = ((2 * n).choose n).factorization p := by
  have hp23 : 23 < p := by
    have : 28 ≤ n / 14 := by omega
    omega
  have hnz1 : (∏ b ∈ T_top n, b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ (Finset.mem_filter.mp hb).2.ne_zero
  have hnz2 : (∏ b ∈ T_LP n, b) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_
    have := T_LP_subset n hb
    simp only [Finset.mem_Ioc] at this
    omega
  rw [T_12, Finset.prod_union (disjoint_T_top_T_LP hn),
    Nat.factorization_mul hnz1 hnz2, Finsupp.add_apply,
    factorization_prod_T_top n hp, factorization_prod_T_LP_large hn hp hp23]
  by_cases hpn : p ≤ n
  · have htop : ¬ (n < p ∧ p ≤ 2 * n) := by omega
    rw [ite_eq_right htop, zero_add, factorization_choose_stage2 hn hp hpgt hpn]
  · push Not at hpn
    have hnotLP : ¬ ∃ k ∈ Finset.Icc 1 13, n / (k + 1) < p ∧ p ≤ 2 * n / (2 * k + 1) := by
      rintro ⟨k, hk, _, hhi⟩
      simp only [Finset.mem_Icc] at hk
      have hmul : (2 * k + 1) * p ≤ 2 * n := by
        simpa [mul_comm] using Nat.mul_le_of_le_div (2 * k + 1) p (2 * n) hhi
      have : 3 * p ≤ 2 * n := le_trans (Nat.mul_le_mul_right p (by omega)) hmul
      omega
    rw [ite_eq_right hnotLP, add_zero, factorization_choose_eq_div_sub hn hp hpgt]
    have hdiv0 : n / p = 0 := Nat.div_eq_of_lt hpn
    rw [hdiv0, mul_zero, Nat.sub_zero]
    by_cases hp2n : p ≤ 2 * n
    · have hge1 : 1 ≤ (2 * n) / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hp2n)
      have hlt2 : (2 * n) / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      rw [ite_eq_left ⟨hpn, hp2n⟩]
      omega
    · push Not at hp2n
      rw [ite_eq_right (by omega), Nat.div_eq_of_lt hp2n]

/-! ### Section 4: Cardinality Approximation for `S_kq` and PNT Asymptotic -/

lemma card_S_kq_sub_bound {n k q : ℕ} (hk : k ∈ Finset.Icc 1 13) (hq : q ∈ P9) :
    |((S_kq n k q).card : ℝ) - (lpWeight k q : ℝ) * ((I_k n k).card : ℝ)| ≤ 1 := by
  have hs := rowPrimes_spec hk
  unfold S_kq
  rw [ite_eq_left hk]
  set qp := rowPrimes k
  by_cases hsame : qp.1 = qp.2
  · rw [ite_eq_left hsame]
    by_cases hq1 : q = qp.1
    · rw [ite_eq_left hq1, hq1, hs.2.2.2.2.2.2.2.1 hsame]
      simp
    · rw [ite_eq_right hq1]
      have hq2 : q ≠ qp.2 := hsame ▸ hq1
      rw [hs.2.2.2.2.2.2.1 q hq hq1 hq2]
      simp
  · rw [ite_eq_right hsame]
    set L := (I_k n k).sort (· ≤ ·)
    set cut := ⌊lpWeight k qp.1 * ((I_k n k).card : ℚ)⌋₊
    have hlen : L.length = (I_k n k).card := Finset.length_sort (· ≤ ·)
    have hnodup : L.Nodup := Finset.sort_nodup (I_k n k) (· ≤ ·)
    have hw1_nn : 0 ≤ lpWeight k qp.1 := lpWeight_nonneg k qp.1
    have hw1_le1 : lpWeight k qp.1 ≤ 1 := lpWeight_le_one hk hs.1
    have hcut_le : cut ≤ (I_k n k).card := by
      refine Nat.floor_le_of_le ?_
      have hcard_nn : (0 : ℚ) ≤ ((I_k n k).card : ℚ) := Nat.cast_nonneg _
      nlinarith
    have hcut_real_le : (cut : ℝ) ≤ (lpWeight k qp.1 : ℝ) * ((I_k n k).card : ℝ) := by
      have hq_le : (cut : ℚ) ≤ lpWeight k qp.1 * ((I_k n k).card : ℚ) :=
        Nat.floor_le (mul_nonneg hw1_nn (Nat.cast_nonneg _))
      exact_mod_cast hq_le
    have hcut_real_lt : (lpWeight k qp.1 : ℝ) * ((I_k n k).card : ℝ) < (cut : ℝ) + 1 := by
      have hq_lt : lpWeight k qp.1 * ((I_k n k).card : ℚ) < (cut : ℚ) + 1 :=
        Nat.lt_floor_add_one _
      exact_mod_cast hq_lt
    by_cases hq1 : q = qp.1
    · rw [ite_eq_left hq1, hq1]
      have hcard : (L.take cut).toFinset.card = cut := by
        rw [List.toFinset_card_of_nodup (hnodup.take), List.length_take, hlen, min_eq_left hcut_le]
      rw [hcard, abs_le]
      constructor <;> linarith
    · rw [ite_eq_right hq1]
      by_cases hq2 : q = qp.2
      · rw [ite_eq_left hq2, hq2]
        have hcard : (L.drop cut).toFinset.card = (I_k n k).card - cut := by
          rw [List.toFinset_card_of_nodup (hnodup.drop), List.length_drop, hlen]
        rw [hcard, Nat.cast_sub hcut_le]
        have hsum1 : (lpWeight k qp.1 : ℝ) + (lpWeight k qp.2 : ℝ) = 1 := by
          exact_mod_cast hs.2.2.2.2.2.2.2.2 hsame
        rw [abs_le]
        constructor <;> nlinarith
      · rw [ite_eq_right hq2, hs.2.2.2.2.2.2.1 q hq hq1 hq2]
        simp

/-- Relation between `Finset.Ioc` prime counts and `Nat.primeCounting`. -/
lemma card_filter_prime_Ioc (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hpc : ∀ m : ℕ, Nat.primeCounting m = ((Finset.range (m + 1)).filter Nat.Prime).card := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hpc b, hpc a]
  have hsub : (Finset.range (a + 1)).filter Nat.Prime ⊆ (Finset.range (b + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  have hsdiff : (Finset.Ioc a b).filter Nat.Prime =
      (Finset.range (b + 1)).filter Nat.Prime \ (Finset.range (a + 1)).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨by omega, hp⟩, fun h ↦ by omega⟩
    · rintro ⟨⟨h1, hp⟩, h2⟩
      refine ⟨⟨?_, by omega⟩, hp⟩
      by_contra hle
      exact h2 ⟨by omega, hp⟩
  rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

private lemma tendsto_primeCounting_floor_mul (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (Nat.primeCounting ⌊c * (n : ℝ)⌋₊ : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 c) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    simp
  · have hmul_atTop : Tendsto (fun n : ℕ ↦ c * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hcpos
    have hPNT := Erdos390PNT.primeCounting_real_isEquivalent.comp_tendsto hmul_atTop
    have hratio1 : Tendsto (fun n : ℕ ↦
        (Nat.primeCounting ⌊c * (n : ℝ)⌋₊ : ℝ) / ((c * (n : ℝ)) / Real.log (c * (n : ℝ))))
        atTop (𝓝 1) := by
      refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hPNT
      filter_upwards [eventually_gt_atTop 1, hmul_atTop.eventually_gt_atTop 1] with n _ hcn
      exact (div_pos (by linarith) (Real.log_pos hcn)).ne'
    have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (c * (n : ℝ)))
        atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ) + 1) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using h0.add tendsto_const_nhds
      have hrecip := hinv.inv₀ one_ne_zero
      rw [inv_one] at hrecip
      refine hrecip.congr' ?_
      filter_upwards [eventually_gt_atTop 1, hmul_atTop.eventually_gt_atTop 1] with n hn hcn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
      have hlogcn_ne : Real.log (c * (n : ℝ)) ≠ 0 := (Real.log_pos hcn).ne'
      rw [Real.log_mul hcpos.ne' hn_pos.ne']
      field_simp [hlogn_ne, hlogcn_ne]
    have hprod := (hratio1.mul hlog_ratio).const_mul c
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 1, hmul_atTop.eventually_gt_atTop 1] with n hn hcn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    have hlogcn_ne : Real.log (c * (n : ℝ)) ≠ 0 := (Real.log_pos hcn).ne'
    field_simp [hcpos.ne', hn_ne, hlogn_ne, hlogcn_ne]

/-- PNT asymptotic for the number of primes in `(⌊a*n⌋, ⌊b*n⌋]`. -/
theorem tendsto_primeCounting_interval (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto
      (fun n : ℕ ↦
        (((Finset.Ioc ⌊a * (n : ℝ)⌋₊ ⌊b * (n : ℝ)⌋₊).filter Nat.Prime).card : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (b - a)) := by
  have hb : 0 ≤ b := le_trans ha hab
  have hsub := (tendsto_primeCounting_floor_mul b hb).sub (tendsto_primeCounting_floor_mul a ha)
  refine hsub.congr fun n ↦ ?_
  have hle : ⌊a * (n : ℝ)⌋₊ ≤ ⌊b * (n : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n))
  have hpc_le : Nat.primeCounting ⌊a * (n : ℝ)⌋₊ ≤ Nat.primeCounting ⌊b * (n : ℝ)⌋₊ :=
    Nat.monotone_primeCounting hle
  rw [card_filter_prime_Ioc _ _ hle, Nat.cast_sub hpc_le, sub_div]

private lemma floor_nat_div_mul (a b n : ℕ) :
    ⌊((a : ℝ) / (b : ℝ)) * (n : ℝ)⌋₊ = (a * n) / b := by
  have h1 : ((a : ℝ) / (b : ℝ)) * (n : ℝ) = ((a * n : ℕ) : ℝ) / (b : ℝ) := by
    push_cast
    ring
  rw [h1]
  exact Nat.floor_div_eq_div (K := ℝ) (a * n) b

/-- PNT asymptotic for `(I_k n k).card / (n / log n)`. -/
theorem tendsto_I_k_card (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦ ((I_k n k).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)))) := by
  have ha : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hab : (1 : ℝ) / ((k : ℝ) + 1) ≤ 2 / (2 * (k : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlim := tendsto_primeCounting_interval (1 / ((k : ℝ) + 1)) (2 / (2 * (k : ℝ) + 1)) ha hab
  have heq_lim : (2 : ℝ) / (2 * (k : ℝ) + 1) - 1 / ((k : ℝ) + 1) =
      1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  rw [heq_lim] at hlim
  refine hlim.congr fun n ↦ ?_
  have hlo : ⌊(1 / ((k : ℝ) + 1)) * (n : ℝ)⌋₊ = n / (k + 1) := by
    have h := floor_nat_div_mul 1 (k + 1) n
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hhi : ⌊(2 / (2 * (k : ℝ) + 1)) * (n : ℝ)⌋₊ = 2 * n / (2 * k + 1) := by
    have h := floor_nat_div_mul 2 (2 * k + 1) n
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using h
  rw [hlo, hhi]
  rfl

private lemma tendsto_inv_n_div_log_zero :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) := by
    have ho := isLittleO_log_rpow_atTop (zero_lt_one : (0 : ℝ) < 1)
    rw [Asymptotics.isLittleO_iff_tendsto' (by filter_upwards [eventually_gt_atTop 0] with x hx h; simp at h; linarith)] at ho
    exact ho
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  simp only [Function.comp_apply, Real.rpow_one, one_div_div]

/-- PNT asymptotic for `(S_kq n k q).card / (n / log n)`. -/
theorem tendsto_S_kq_card {k q : ℕ} (hk : k ∈ Finset.Icc 1 13) (hq : q ∈ P9) :
    Tendsto
      (fun n : ℕ ↦ ((S_kq n k q).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (lpFlow k q : ℝ)) := by
  have hmain : Tendsto
      (fun n : ℕ ↦ (lpWeight k q : ℝ) * (((I_k n k).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ))))
      atTop (𝓝 (lpFlow k q : ℝ)) := by
    have h := (tendsto_I_k_card k).const_mul (lpWeight k q : ℝ)
    have hval : (lpWeight k q : ℝ) * (1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) = (lpFlow k q : ℝ) := by
      unfold lpWeight
      push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
    rwa [hval] at h
  have herr : Tendsto
      (fun n : ℕ ↦ (((S_kq n k q).card : ℝ) - (lpWeight k q : ℝ) * ((I_k n k).card : ℝ)) /
        ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_n_div_log_zero
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (by exact_mod_cast (by omega : 0 < n)) (Real.log_pos (by exact_mod_cast hn))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right (card_S_kq_sub_bound hk hq) hden_pos.le
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  ring

/-- Main PNT asymptotic for Stage 1 + Stage 2 at every `q ∈ P9`:
`v_q(∏ T_12 n) / (n / log n) → C0 / (q - 1)`. -/
theorem tendsto_T_LP_factorization (q : ℕ) (hq : q ∈ P9) :
    Tendsto
      (fun n : ℕ ↦
        (((∏ b ∈ T_12 n, b).factorization q : ℕ) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (C0 / ((q : ℝ) - 1))) := by
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 13,
        ((S_kq n k q).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (∑ k ∈ Finset.Icc 1 13, (lpFlow k q : ℝ))) :=
    tendsto_finsetSum (Finset.Icc 1 13) fun k hk ↦ tendsto_S_kq_card hk hq
  have hcol : ∑ k ∈ Finset.Icc 1 13, (lpFlow k q : ℝ) = C0 / ((q : ℝ) - 1) := by
    have hq_rat := lpFlow_col_sum q hq
    have hcast : ((∑ k ∈ Finset.Icc 1 13, lpFlow k q : ℚ) : ℝ) = ((C0_rat / ((q : ℚ) - 1) : ℚ) : ℝ) :=
      congrArg (Rat.cast : ℚ → ℝ) hq_rat
    push_cast at hcast
    exact hcast
  rw [hcol] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 400] with n hn
  rw [factorization_prod_T_12_P9 hn hq, Nat.cast_sum, Finset.sum_div]

end Erdos390UpperFlow
