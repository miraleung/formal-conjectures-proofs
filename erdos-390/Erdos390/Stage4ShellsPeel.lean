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

/-!
# Stage 4.2 Shell Solver — Module 1: Bad-Shell Peeling

This file implements Module 1 of `Erdos390Stage4Shells` for Erdős Problem 390.
Given a target shell `T ∈ [⌊0.75 T0⌋, T0 + 13]` and a smooth micro-shell mass profile
`R : ℕ → ℝ` on `[A, B]` (with `A ≈ 0.06 T0`, `B ≈ 0.65 T0`, transition around
`k_split ≈ 0.35 T0`), we construct an explicit finite collection of strict-max tuples
`Ω_peel ⊆ List ℕ × ℕ` of length `r ∈ {2, 3}` and nonnegative weights `W_peel` that:
1. Exactly cancels `R` on the symmetric bad set `S_bad` (transition zone, endpoints,
   midpoint `T / 2`, and their `T - k` reflections, `|S_bad| ≤ 40`).
2. Leaves a nonnegative residual `R'` on the strictly symmetric good set
   `U' = Icc A B \ S_bad` with tiny shift `k * (R k - R' k) ≤ 250 / T0`.
3. Satisfies the scale-invariant weight bound `W_peel t ≤ 600 * T0 ^ (-(t.1.length : ℤ))`
   and finishing-shell lower bound `fin ≥ ⌊0.25 T0⌋`.
-/

@[expose] public section

open Finset

namespace Erdos390Stage4ShellsPeel

/-! ### Section 1: Definitions of Bad/Good Sets and Tuple Peeling -/

/-- Canonical lower shell cutoff `⌊0.06 T0⌋`. -/
def peelA0 (T0 : ℕ) : ℕ := 6 * T0 / 100

/-- Canonical upper shell cutoff `⌊0.65 T0⌋`. -/
def peelB0 (T0 : ℕ) : ℕ := 65 * T0 / 100

/-- Transition zone around `k_split`. -/
def S_trans (k_split : ℕ) : Finset ℕ := Finset.Icc (k_split - 2) (k_split + 8)

/-- Lower endpoint fringe `[A, A0 + 2)`. -/
def S_end_lo (T0 A B : ℕ) : Finset ℕ := (Finset.Icc A B).filter (fun k => k < peelA0 T0 + 2)

/-- Upper endpoint fringe `(B0 - 2, B]`. -/
def S_end_hi (T0 A B : ℕ) : Finset ℕ := (Finset.Icc A B).filter (fun k => peelB0 T0 - 2 < k)

/-- Midpoint `{T / 2}` if `T` is even, else `∅`. -/
def S_mid_pt (T : ℕ) : Finset ℕ := if 2 ∣ T then {T / 2} else ∅

/-- Raw bad shells before symmetrizing under `k ↦ T - k`. -/
def S_bad_raw (T0 T A B k_split : ℕ) : Finset ℕ :=
  (S_trans k_split ∪ S_end_lo T0 A B ∪ S_end_hi T0 A B ∪ S_mid_pt T) ∩ Finset.Icc A B

/-- Symmetric bad shells inside `Finset.Icc A B` (`|S_bad| ≤ 40`). -/
def S_bad (T0 T A B k_split : ℕ) : Finset ℕ :=
  (S_bad_raw T0 T A B k_split ∪ (S_bad_raw T0 T A B k_split).image (fun k => T - k)) ∩
    Finset.Icc A B

/-- Good shells `U' = Icc A B \ S_bad`, strictly symmetric under `k ↦ T - k`. -/
def U_good (T0 T A B k_split : ℕ) : Finset ℕ :=
  Finset.Icc A B \ S_bad T0 T A B k_split

/-- Lower halves of symmetric `r = 2` pairs inside `S_bad`. -/
def S_pair_lo (T0 T A B k_split : ℕ) : Finset ℕ :=
  (S_bad T0 T A B k_split).filter (fun k => k < T - k ∧ T - k ∈ S_bad T0 T A B k_split)

/-- Bad shells remaining for `r = 3` peeling (those with `T - k ≥ ⌊0.22 T0⌋`). -/
def S_rem (T0 T A B k_split : ℕ) : Finset ℕ :=
  (S_bad T0 T A B k_split).filter (fun k => 22 * T0 / 100 ≤ T - k)

/-- Valid `y₁` partners in `U'` for `r = 3` triples peeling `k` (with `y₂ = T - k - y₁ > y₁`).
When `k ≤ T / 3 + T0 / 100`, we additionally restrict `y₁ ≤ T - 2 * k - 1` so that
`y₂ = T - k - y₁ ≥ k + 1 > k`, guaranteeing `k` is never the strict maximum of an `r = 3` tuple
in the dangerous `k ≈ T / 3` zone. -/
def Y_set (T0 T A B k_split k : ℕ) : Finset ℕ :=
  let S := T - k
  let lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
  let hi := if k ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * k - 1) else (S - 1) / 2
  (Finset.Icc lo hi).filter
    (fun y₁ => y₁ ∈ U_good T0 T A B k_split ∧ S - y₁ ∈ U_good T0 T A B k_split)

/-- Canonical strict-max sorting of 3 natural numbers into `(mid, fin)` with `mid.length = 2`. -/
def sort3 (a b c : ℕ) : List ℕ × ℕ :=
  if c < a ∧ b < a then (if b ≤ c then [b, c] else [c, b], a)
  else if c < b then (if a ≤ c then [a, c] else [c, a], b)
  else (if a ≤ b then [a, b] else [b, a], c)

/-- Unnormalized `1 / y₂` weight with a `4/3` boost on `y₂ > C_cut` for `k ∈ S_end_lo` when `T > 0.88 T0`. -/
noncomputable def phi (T0 T k_split k y₁ : ℕ) : ℝ :=
  let A0 := peelA0 T0
  let C_cut := T - (k_split - 2) - (A0 + 2)
  let y₂ := T - k - y₁
  (if 88 * T0 / 100 < T ∧ k < A0 + 2 ∧ C_cut < y₂ then (4 : ℝ) / 3 else 1) / (y₂ : ℝ)

/-- Normalization sum `Z_k = ∑_{y₁ ∈ Y_k} phi k y₁`. -/
noncomputable def Z_val (T0 T A B k_split k : ℕ) : ℝ :=
  ∑ y₁ ∈ Y_set T0 T A B k_split k, phi T0 T k_split k y₁

/-- Symmetric `r = 2` pair weight: full `min` when `k < ⌊0.22 T0⌋` (so `T - k ∉ S_rem` has
exact zero residual and full `r = 2` finishing mass), and `(9 / 10) * min` otherwise so every
paired shell in `S_rem` retains at least `(1 / 10) * R` for `r = 3` finishing-shell coverage. -/
noncomputable def pair_w (T0 : ℕ) (R : ℕ → ℝ) (k1 k2 : ℕ) : ℝ :=
  if k1 < 22 * T0 / 100 then min (R k1) (R k2)
  else ((9 : ℝ) / 10) * min (R k1) (R k2)

/-- Residual mass on `S_bad` after Step 1 (`r = 2` symmetric pairing). -/
noncomputable def R1_val (T0 T A B k_split : ℕ) (R : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ∈ S_pair_lo T0 T A B k_split then R k - pair_w T0 R k (T - k)
  else if T - k ∈ S_pair_lo T0 T A B k_split then R k - pair_w T0 R (T - k) k
  else R k

/-- Step 1 (`r = 2`) tuple set. -/
def Ω_2 (T0 T A B k_split : ℕ) : Finset (List ℕ × ℕ) :=
  (S_pair_lo T0 T A B k_split).image (fun k => ([k], T - k))

/-- Step 2 (`r = 3`) tuple set. -/
def Ω_3 (T0 T A B k_split : ℕ) : Finset (List ℕ × ℕ) :=
  ((S_rem T0 T A B k_split).sigma (fun k => Y_set T0 T A B k_split k)).image
    (fun p => sort3 p.1 p.2 (T - p.1 - p.2))

/-- Combined peeling tuple set `Ω_peel = Ω_2 ∪ Ω_3`. -/
def Ω_peel (T0 T A B k_split : ℕ) : Finset (List ℕ × ℕ) :=
  Ω_2 T0 T A B k_split ∪ Ω_3 T0 T A B k_split

/-- Peeling weight function on `List ℕ × ℕ`. -/
noncomputable def W_peel (T0 T A B k_split : ℕ) (R : ℕ → ℝ) (t : List ℕ × ℕ) : ℝ :=
  match t with
  | ([k], fin) =>
      if k ∈ S_pair_lo T0 T A B k_split ∧ fin = T - k then pair_w T0 R k fin else 0
  | ([a, b], fin) =>
      let Sb := S_bad T0 T A B k_split
      let k := if a ∈ Sb then a else if b ∈ Sb then b else fin
      let y₁ := if a ∈ Sb then min b fin else if b ∈ Sb then min a fin else min a b
      if k ∈ S_rem T0 T A B k_split ∧ y₁ ∈ Y_set T0 T A B k_split k ∧
          t = sort3 k y₁ (T - k - y₁) then
        R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k
      else 0
  | _ => 0

/-! ### Section 2: Combinatorial Properties of `S_bad`, `U_good`, and `sort3` -/

lemma S_bad_raw_card_le {T0 T A B k_split : ℕ}
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2) :
    (S_bad_raw T0 T A B k_split).card ≤ 20 := by
  have htr : (S_trans k_split).card ≤ 11 := by
    simp only [S_trans, Nat.card_Icc]
    omega
  have hlo : (S_end_lo T0 A B).card ≤ 4 := by
    have hsub : S_end_lo T0 A B ⊆ Finset.Icc (peelA0 T0 - 2) (peelA0 T0 + 1) := by
      intro k hk
      rw [S_end_lo, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      dsimp only [peelA0] at hk ⊢
      omega
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)
  have hhi : (S_end_hi T0 A B).card ≤ 4 := by
    have hsub : S_end_hi T0 A B ⊆ Finset.Icc (peelB0 T0 - 1) (peelB0 T0 + 2) := by
      intro k hk
      rw [S_end_hi, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      dsimp only [peelB0] at hk ⊢
      omega
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)
  have hmid : (S_mid_pt T).card ≤ 1 := by
    unfold S_mid_pt
    split_ifs <;> simp
  calc (S_bad_raw T0 T A B k_split).card
      ≤ (S_trans k_split ∪ S_end_lo T0 A B ∪ S_end_hi T0 A B ∪ S_mid_pt T).card :=
        Finset.card_le_card Finset.inter_subset_left
    _ ≤ (S_trans k_split).card + (S_end_lo T0 A B).card +
        (S_end_hi T0 A B).card + (S_mid_pt T).card := by
        calc _ ≤ (S_trans k_split ∪ S_end_lo T0 A B ∪ S_end_hi T0 A B).card +
              (S_mid_pt T).card := Finset.card_union_le _ _
          _ ≤ (S_trans k_split ∪ S_end_lo T0 A B).card + (S_end_hi T0 A B).card +
              (S_mid_pt T).card := by
              linarith [Finset.card_union_le (S_trans k_split ∪ S_end_lo T0 A B) (S_end_hi T0 A B)]
          _ ≤ _ := by linarith [Finset.card_union_le (S_trans k_split) (S_end_lo T0 A B)]
    _ ≤ 20 := by omega

lemma S_bad_card_le {T0 T A B k_split : ℕ}
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2) :
    (S_bad T0 T A B k_split).card ≤ 40 := by
  have hraw := S_bad_raw_card_le (T := T) (k_split := k_split) hA_lo hB_hi
  calc (S_bad T0 T A B k_split).card
      ≤ (S_bad_raw T0 T A B k_split ∪
          (S_bad_raw T0 T A B k_split).image (fun k => T - k)).card :=
        Finset.card_le_card Finset.inter_subset_left
    _ ≤ (S_bad_raw T0 T A B k_split).card +
        ((S_bad_raw T0 T A B k_split).image (fun k => T - k)).card :=
        Finset.card_union_le _ _
    _ ≤ (S_bad_raw T0 T A B k_split).card + (S_bad_raw T0 T A B k_split).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ ≤ 40 := by omega

lemma S_bad_symm {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hk : k ∈ S_bad T0 T A B k_split) (hTk : T - k ∈ Finset.Icc A B) :
    T - k ∈ S_bad T0 T A B k_split := by
  simp only [S_bad, Finset.mem_inter, Finset.mem_union, Finset.mem_image] at hk ⊢
  refine ⟨?_, hTk⟩
  rcases hk.1 with hraw | ⟨m, hm, hmk⟩
  · exact Or.inr ⟨k, hraw, rfl⟩
  · have hmB : m ≤ B := (Finset.mem_Icc.mp (Finset.mem_inter.mp hm).2).2
    have hTm : T - (T - m) = m := by omega
    rw [← hmk, hTm]
    exact Or.inl hm

lemma U_good_symm {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hk : k ∈ U_good T0 T A B k_split) (hTk : T - k ∈ Finset.Icc A B) :
    T - k ∈ U_good T0 T A B k_split := by
  rw [U_good, Finset.mem_sdiff] at hk ⊢
  refine ⟨hTk, fun hbad => hk.2 ?_⟩
  have hkB : k ≤ B := (Finset.mem_Icc.mp hk.1).2
  have hTTk : T - (T - k) = k := by omega
  have := S_bad_symm hT0 hT_lo hB_hi hbad (by rw [hTTk]; exact hk.1)
  rwa [hTTk] at this

lemma U_good_props {T0 T A B k_split k : ℕ}
    (hk : k ∈ U_good T0 T A B k_split) :
    A ≤ k ∧ k ≤ B ∧ peelA0 T0 + 2 ≤ k ∧ k ≤ peelB0 T0 - 2 ∧ 2 * k ≠ T ∧
      (k < k_split - 2 ∨ k_split + 8 < k) := by
  rw [U_good, Finset.mem_sdiff] at hk
  have hkIcc := Finset.mem_Icc.mp hk.1
  have hnotRaw : k ∉ S_bad_raw T0 T A B k_split := fun hr =>
    hk.2 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hr, hk.1⟩)
  have hnotU : k ∉ S_trans k_split ∪ S_end_lo T0 A B ∪ S_end_hi T0 A B ∪ S_mid_pt T :=
    fun hu => hnotRaw (Finset.mem_inter.mpr ⟨hu, hk.1⟩)
  simp only [Finset.mem_union, not_or] at hnotU
  have h1 : peelA0 T0 + 2 ≤ k := by
    by_contra hlt
    push Not at hlt
    exact hnotU.1.1.2 (Finset.mem_filter.mpr ⟨hk.1, hlt⟩)
  have h2 : k ≤ peelB0 T0 - 2 := by
    by_contra hlt
    push Not at hlt
    exact hnotU.1.2 (Finset.mem_filter.mpr ⟨hk.1, hlt⟩)
  have h3 : 2 * k ≠ T := by
    intro heq
    have hdvd : 2 ∣ T := ⟨k, by omega⟩
    have hdiv : T / 2 = k := by omega
    apply hnotU.2
    simp [S_mid_pt, hdvd, hdiv]
  have h4 : k < k_split - 2 ∨ k_split + 8 < k := by
    have hnt := hnotU.1.1.1
    simp only [S_trans, Finset.mem_Icc, not_and_or, not_le] at hnt
    exact hnt
  exact ⟨hkIcc.1, hkIcc.2, h1, h2, h3, h4⟩

lemma sort3_spec {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let t := sort3 a b c
    t.1.length = 2 ∧
    (∀ s ∈ t.1, s < t.2) ∧
    t.1.sum + t.2 = a + b + c ∧
    t.2 = max a (max b c) ∧
    (∀ x : ℕ, t.1.count x + (if t.2 = x then 1 else 0) =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0)) := by
  unfold sort3
  split_ifs <;>
  · refine ⟨rfl, ?_, by simp only [List.sum_cons, List.sum_nil]; omega, by omega, ?_⟩
    · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> omega
    · intro x
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega

/-! ### Section 3: Elementary Harmonic Sum Lower Bounds (No `log` / No `sqrt`) -/

lemma sum_Icc_cast_eq (a b : ℕ) (hab : a ≤ b) :
    ∑ z ∈ Finset.Icc a b, (z : ℝ) = ((b - a + 1 : ℕ) : ℝ) * ((a : ℝ) + (b : ℝ)) / 2 := by
  have h2 : 2 * ∑ z ∈ Finset.Icc a b, (z : ℝ) =
      ((b - a + 1 : ℕ) : ℝ) * ((a : ℝ) + (b : ℝ)) := by
    have hrev : ∑ z ∈ Finset.Icc a b, ((a + b - z : ℕ) : ℝ) =
        ∑ z ∈ Finset.Icc a b, (z : ℝ) := by
      refine Finset.sum_nbij (fun z => a + b - z) ?_ ?_ ?_ ?_
      · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; omega
      · intro z1 hz1 z2 hz2 heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hz1 hz2
        dsimp only at heq; omega
      · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
        exact ⟨a + b - y, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
      · intro z _; rfl
    calc 2 * ∑ z ∈ Finset.Icc a b, (z : ℝ)
        = (∑ z ∈ Finset.Icc a b, (z : ℝ)) + ∑ z ∈ Finset.Icc a b, ((a + b - z : ℕ) : ℝ) := by
          rw [hrev, two_mul]
      _ = ∑ z ∈ Finset.Icc a b, ((z : ℝ) + ((a + b - z : ℕ) : ℝ)) := by rw [Finset.sum_add_distrib]
      _ = ∑ _z ∈ Finset.Icc a b, ((a : ℝ) + (b : ℝ)) := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have hz' := Finset.mem_Icc.mp hz
          have hle : z ≤ a + b := by omega
          rw [Nat.cast_sub hle, Nat.cast_add]; ring
      _ = ((b - a + 1 : ℕ) : ℝ) * ((a : ℝ) + (b : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : b + 1 - a = b - a + 1 := by omega
          rw [hcard]
  linarith

lemma sum_inv_Icc_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    2 * ((b - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b : ℝ)) ≤
      ∑ z ∈ Finset.Icc a b, (1 : ℝ) / (z : ℝ) := by
  set m : ℝ := ((a : ℝ) + (b : ℝ)) / 2
  have hm_pos : 0 < m := by positivity
  have hpt : ∀ z ∈ Finset.Icc a b, 2 * m - (z : ℝ) ≤ m ^ 2 * ((1 : ℝ) / (z : ℝ)) := by
    intro z hz
    have hz_pos : (0 : ℝ) < (z : ℝ) := by
      have : 1 ≤ z := le_trans ha (Finset.mem_Icc.mp hz).1
      positivity
    have hsq : 0 ≤ ((z : ℝ) - m) ^ 2 / (z : ℝ) := div_nonneg (sq_nonneg _) hz_pos.le
    have hident : ((z : ℝ) - m) ^ 2 / (z : ℝ) =
        (z : ℝ) - 2 * m + m ^ 2 * ((1 : ℝ) / (z : ℝ)) := by
      field_simp; ring
    linarith
  have hsum : ∑ z ∈ Finset.Icc a b, (2 * m - (z : ℝ)) ≤
      ∑ z ∈ Finset.Icc a b, m ^ 2 * ((1 : ℝ) / (z : ℝ)) :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    sum_Icc_cast_eq a b hab, ← Finset.mul_sum] at hsum
  have hcard : b + 1 - a = b - a + 1 := by omega
  rw [hcard] at hsum
  have hlhs : ((b - a + 1 : ℕ) : ℝ) * (2 * m) -
      ((b - a + 1 : ℕ) : ℝ) * ((a : ℝ) + (b : ℝ)) / 2 =
      ((b - a + 1 : ℕ) : ℝ) * m := by
    dsimp only [m]; ring
  rw [hlhs] at hsum
  have hdiv : ((b - a + 1 : ℕ) : ℝ) / m ≤ ∑ z ∈ Finset.Icc a b, (1 : ℝ) / (z : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    have h2 : ((b - a + 1 : ℕ) : ℝ) * m ≤ (∑ z ∈ Finset.Icc a b, (1 : ℝ) / (z : ℝ)) * m * m := by
      nlinarith
    exact le_of_mul_le_mul_right h2 hm_pos
  calc 2 * ((b - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b : ℝ))
      = ((b - a + 1 : ℕ) : ℝ) / m := by dsimp only [m]; field_simp
    _ ≤ ∑ z ∈ Finset.Icc a b, (1 : ℝ) / (z : ℝ) := hdiv

lemma sum_inv_subset_Icc_ge {a b D : ℕ} {F : Finset ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hF : F ⊆ Finset.Icc a b)
    (hdiff : (Finset.Icc a b \ F).card ≤ D) :
    2 * ((b - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b : ℝ)) - (D : ℝ) / (a : ℝ) ≤
      ∑ z ∈ F, (1 : ℝ) / (z : ℝ) := by
  have hfull := sum_inv_Icc_ge ha hab
  have hsplit : ∑ z ∈ Finset.Icc a b, (1 : ℝ) / (z : ℝ) =
      (∑ z ∈ F, (1 : ℝ) / (z : ℝ)) + ∑ z ∈ Finset.Icc a b \ F, (1 : ℝ) / (z : ℝ) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hF]
  have herr : ∑ z ∈ Finset.Icc a b \ F, (1 : ℝ) / (z : ℝ) ≤ (D : ℝ) / (a : ℝ) := by
    calc ∑ z ∈ Finset.Icc a b \ F, (1 : ℝ) / (z : ℝ)
        ≤ ∑ _z ∈ Finset.Icc a b \ F, (1 : ℝ) / (a : ℝ) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hza : a ≤ z := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hz).1).1
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hza)
      _ = ((Finset.Icc a b \ F).card : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * ((1 : ℝ) / (a : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff) (by positivity)
      _ = (D : ℝ) / (a : ℝ) := by ring
  linarith

/-! ### Section 4: `Z_val` Lower Bounds and Band 1 / Band 2 Estimates -/

lemma Y_set_image_sub_spec {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hk : k ∈ S_rem T0 T A B k_split) :
    let S := T - k
    let lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
    let hi := if k ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * k - 1) else (S - 1) / 2
    let a := S - hi
    let b := S - lo
    let F := (Y_set T0 T A B k_split k).image (fun y₁ => S - y₁)
    1 ≤ a ∧ a ≤ b ∧ b ≤ peelB0 T0 - 2 ∧
    F ⊆ Finset.Icc a b ∧
    (Finset.Icc a b \ F).card ≤ 80 ∧
    (∀ y₁ ∈ Y_set T0 T A B k_split k, y₁ < S - y₁ ∧ S - y₁ ∈ F) := by
  intro S lo hi a b F
  have hk_mem := Finset.mem_filter.mp hk
  have hk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hk_mem.1).2
  have hS_lo : 22 * T0 / 100 ≤ S := hk_mem.2
  have hS_hi : S ≤ T - A := Nat.sub_le_sub_left hk_Icc.1 T
  have hhi_le : hi ≤ (S - 1) / 2 := by
    dsimp only [hi]
    split_ifs
    · exact Nat.min_le_left _ _
    · exact le_rfl
  have hlo_le_hi : lo ≤ hi := by
    dsimp only [lo, hi, peelA0, peelB0]
    split_ifs with hkle <;> omega
  have ha_pos : 1 ≤ a := by dsimp only [a]; omega
  have hab : a ≤ b := by dsimp only [a, b]; omega
  have hb_le : b ≤ peelB0 T0 - 2 := by dsimp only [b, lo, peelA0, peelB0]; omega
  have hF_sub : F ⊆ Finset.Icc a b := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y₁, hy₁, rfl⟩
    have hy_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hy₁).1
    exact Finset.mem_Icc.mpr (by dsimp only [a, b, hi, lo, S] at hy_Icc ⊢; omega)
  have hdiff_le : (Finset.Icc a b \ F).card ≤ 80 := by
    have hsub : Finset.Icc a b \ F ⊆
        S_bad T0 T A B k_split ∪ (S_bad T0 T A B k_split).image (fun m => S - m) := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hz_Icc := Finset.mem_Icc.mp hz.1
      set y₁ := S - z
      have hy₁_Icc : y₁ ∈ Finset.Icc lo hi := by
        refine Finset.mem_Icc.mpr ?_
        dsimp only [y₁, a, b] at hz_Icc ⊢
        omega
      have hSy₁ : S - y₁ = z := by
        dsimp only [y₁, a, b] at hz_Icc ⊢
        omega
      have hy₁_AB : y₁ ∈ Finset.Icc A B := by
        refine Finset.mem_Icc.mpr ?_
        dsimp only [lo, peelA0, peelB0] at hy₁_Icc
        rw [Finset.mem_Icc] at hy₁_Icc
        omega
      have hz_AB : z ∈ Finset.Icc A B := by
        refine Finset.mem_Icc.mpr ?_
        dsimp only [a, b, lo, peelA0, peelB0] at hz_Icc ⊢
        omega
      by_cases hzU : z ∈ U_good T0 T A B k_split
      · by_cases hyU : y₁ ∈ U_good T0 T A B k_split
        · exfalso
          apply hz.2
          exact Finset.mem_image.mpr ⟨y₁,
            Finset.mem_filter.mpr ⟨hy₁_Icc, hyU, by rwa [hSy₁]⟩, hSy₁⟩
        · rw [U_good, Finset.mem_sdiff, not_and_or, not_not] at hyU
          have hy_bad : y₁ ∈ S_bad T0 T A B k_split := hyU.resolve_left (not_not.mpr hy₁_AB)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y₁, hy_bad, hSy₁⟩)
      · rw [U_good, Finset.mem_sdiff, not_and_or, not_not] at hzU
        exact Finset.mem_union_left _ (hzU.resolve_left (not_not.mpr hz_AB))
    have hcard_bad := S_bad_card_le (T := T) (k_split := k_split) hA_lo hB_hi
    calc (Finset.Icc a b \ F).card
        ≤ (S_bad T0 T A B k_split ∪ (S_bad T0 T A B k_split).image (fun m => S - m)).card :=
          Finset.card_le_card hsub
      _ ≤ (S_bad T0 T A B k_split).card +
          ((S_bad T0 T A B k_split).image (fun m => S - m)).card := Finset.card_union_le _ _
      _ ≤ (S_bad T0 T A B k_split).card + (S_bad T0 T A B k_split).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 80 := by omega
  refine ⟨ha_pos, hab, hb_le, hF_sub, hdiff_le, fun y₁ hy₁ => ?_⟩
  rw [Y_set, Finset.mem_filter, Finset.mem_Icc] at hy₁
  refine ⟨?_, Finset.mem_image.mpr ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hy₁.1, hy₁.2⟩, rfl⟩⟩
  have hy₁_le : y₁ ≤ hi := hy₁.1.2
  dsimp only [S]
  omega

lemma Z_val_ge_base {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hk : k ∈ S_rem T0 T A B k_split) :
    let S := T - k
    let lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
    let hi := if k ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * k - 1) else (S - 1) / 2
    let a := S - hi
    let b := S - lo
    2 * ((b - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b : ℝ)) - (80 : ℝ) / (a : ℝ) ≤
      Z_val T0 T A B k_split k := by
  intro S lo hi a b
  have hspec := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
  rcases hspec with ⟨ha_pos, hab, _, hF_sub, hdiff_le, hlt_spec⟩
  set F := (Y_set T0 T A B k_split k).image (fun y₁ => S - y₁)
  have hphi_ge : ∀ y₁ ∈ Y_set T0 T A B k_split k,
      (1 : ℝ) / ((S - y₁ : ℕ) : ℝ) ≤ phi T0 T k_split k y₁ := by
    intro y₁ _
    unfold phi
    change (1 : ℝ) / ((S - y₁ : ℕ) : ℝ) ≤
      (if 88 * T0 / 100 < T ∧ k < peelA0 T0 + 2 ∧ T - (k_split - 2) - (peelA0 T0 + 2) < S - y₁
       then (4 : ℝ) / 3 else 1) / ((S - y₁ : ℕ) : ℝ)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    split_ifs <;> norm_num
  have hsum_eq : ∑ y₁ ∈ Y_set T0 T A B k_split k, (1 : ℝ) / ((S - y₁ : ℕ) : ℝ) =
      ∑ z ∈ F, (1 : ℝ) / (z : ℝ) := by
    refine Finset.sum_nbij (fun y₁ => S - y₁) ?_ ?_ ?_ ?_
    · intro y₁ hy₁; exact Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
    · intro y1 hy1 y2 hy2 heq
      have h1 := (hlt_spec y1 (Finset.mem_coe.mp hy1)).1
      have h2 := (hlt_spec y2 (Finset.mem_coe.mp hy2)).1
      dsimp only [S] at heq h1 h2
      omega
    · intro z hz
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨y₁, hy₁, rfl⟩
      exact ⟨y₁, Finset.mem_coe.mpr hy₁, rfl⟩
    · intro y₁ _; rfl
  calc 2 * ((b - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b : ℝ)) - (80 : ℝ) / (a : ℝ)
      ≤ ∑ z ∈ F, (1 : ℝ) / (z : ℝ) := sum_inv_subset_Icc_ge ha_pos hab hF_sub hdiff_le
    _ = ∑ y₁ ∈ Y_set T0 T A B k_split k, (1 : ℝ) / ((S - y₁ : ℕ) : ℝ) := hsum_eq.symm
    _ ≤ Z_val T0 T A B k_split k := Finset.sum_le_sum hphi_ge

lemma Z_val_ge_boosted {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hT88 : 88 * T0 / 100 < T)
    (hk : k ∈ S_rem T0 T A B k_split) (hk_lo : k < peelA0 T0 + 2) :
    let S := T - k
    let lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
    let hi := (S - 1) / 2
    let a := S - hi
    let b := S - lo
    let C_cut := T - (k_split - 2) - (peelA0 T0 + 2)
    let a2 := max a (C_cut + 1)
    a2 ≤ b →
    (2 * ((b - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b : ℝ)) - (80 : ℝ) / (a : ℝ)) +
      ((1 : ℝ) / 3) * (2 * ((b - a2 + 1 : ℕ) : ℝ) / ((a2 : ℝ) + (b : ℝ)) - (80 : ℝ) / (a2 : ℝ)) ≤
      Z_val T0 T A B k_split k := by
  intro S lo hi a b C_cut a2 ha2b
  have hspec := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
  have hhi_eq : (if k ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * k - 1) else (S - 1) / 2) =
      (S - 1) / 2 := by
    split_ifs
    · exact Nat.min_eq_left (by dsimp only [S, peelA0] at hk_lo ⊢; omega)
    · rfl
  dsimp only at hspec
  rw [hhi_eq] at hspec
  rcases hspec with ⟨ha_pos, hab, _, hF_sub, hdiff_le, hlt_spec⟩
  set F := (Y_set T0 T A B k_split k).image (fun y₁ => S - y₁)
  set F2 := F.filter (fun z => a2 ≤ z)
  have hsum_phi : Z_val T0 T A B k_split k =
      (∑ z ∈ F, (1 : ℝ) / (z : ℝ)) + ((1 : ℝ) / 3) * ∑ z ∈ F2, (1 : ℝ) / (z : ℝ) := by
    have hpt : ∀ y₁ ∈ Y_set T0 T A B k_split k,
        phi T0 T k_split k y₁ =
          (1 : ℝ) / ((S - y₁ : ℕ) : ℝ) +
            if a2 ≤ S - y₁ then ((1 : ℝ) / 3) * ((1 : ℝ) / ((S - y₁ : ℕ) : ℝ)) else 0 := by
      intro y₁ hy₁
      have hmemF : S - y₁ ∈ F := Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
      have hge_a : a ≤ S - y₁ := (Finset.mem_Icc.mp (hF_sub hmemF)).1
      unfold phi
      change (if 88 * T0 / 100 < T ∧ k < peelA0 T0 + 2 ∧ C_cut < S - y₁ then (4 : ℝ) / 3 else 1) /
          ((S - y₁ : ℕ) : ℝ) = _
      have hiff : (88 * T0 / 100 < T ∧ k < peelA0 T0 + 2 ∧ C_cut < S - y₁) ↔ a2 ≤ S - y₁ := by
        dsimp only [a2, C_cut]; omega
      simp only [hiff]
      split_ifs <;> ring
    rw [Z_val, Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have h1 : ∑ y₁ ∈ Y_set T0 T A B k_split k, (1 : ℝ) / ((S - y₁ : ℕ) : ℝ) =
        ∑ z ∈ F, (1 : ℝ) / (z : ℝ) := by
      refine Finset.sum_nbij (fun y₁ => S - y₁) ?_ ?_ ?_ ?_
      · intro y₁ hy₁; exact Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
      · intro y1 hy1 y2 hy2 heq
        have h1 := (hlt_spec y1 (Finset.mem_coe.mp hy1)).1
        have h2 := (hlt_spec y2 (Finset.mem_coe.mp hy2)).1
        dsimp only [S] at heq h1 h2; omega
      · intro z hz
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨y₁, hy₁, rfl⟩
        exact ⟨y₁, Finset.mem_coe.mpr hy₁, rfl⟩
      · intro _ _; rfl
    have h2 : ∑ y₁ ∈ Y_set T0 T A B k_split k,
          (if a2 ≤ S - y₁ then ((1 : ℝ) / 3) * ((1 : ℝ) / ((S - y₁ : ℕ) : ℝ)) else 0) =
        ((1 : ℝ) / 3) * ∑ z ∈ F2, (1 : ℝ) / (z : ℝ) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_nbij (fun y₁ => S - y₁) ?_ ?_ ?_ ?_
      · intro y₁ hy₁
        rw [Finset.mem_filter] at hy₁
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y₁, hy₁.1, rfl⟩, hy₁.2⟩
      · intro y1 hy1 y2 hy2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
        have h1 := (hlt_spec y1 hy1.1).1
        have h2 := (hlt_spec y2 hy2.1).1
        dsimp only [S] at heq h1 h2; omega
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_filter] at hz
        rcases Finset.mem_image.mp hz.1 with ⟨y₁, hy₁, rfl⟩
        exact ⟨y₁, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hy₁, hz.2⟩), rfl⟩
      · intro _ _; rfl
    rw [h1, h2]
  have hF2_sub : F2 ⊆ Finset.Icc a2 b := by
    intro z hz
    rw [Finset.mem_filter] at hz
    exact Finset.mem_Icc.mpr ⟨hz.2, (Finset.mem_Icc.mp (hF_sub hz.1)).2⟩
  have hF2_diff : (Finset.Icc a2 b \ F2).card ≤ 80 := by
    have hsub : Finset.Icc a2 b \ F2 ⊆ Finset.Icc a b \ F := by
      intro z hz
      rw [Finset.mem_sdiff] at hz ⊢
      have hz2 := Finset.mem_Icc.mp hz.1
      refine ⟨Finset.mem_Icc.mpr ⟨le_trans (le_max_left _ _) hz2.1, hz2.2⟩, fun hzF => ?_⟩
      exact hz.2 (Finset.mem_filter.mpr ⟨hzF, hz2.1⟩)
    exact (Finset.card_le_card hsub).trans hdiff_le
  have ha2_pos : 1 ≤ a2 := le_trans ha_pos (le_max_left _ _)
  have h1 := sum_inv_subset_Icc_ge ha_pos hab hF_sub hdiff_le
  have h2 := sum_inv_subset_Icc_ge ha2_pos ha2b hF2_sub hF2_diff
  rw [hsum_phi]
  linarith

/-- Helper: elementary rational lower bound on `2 * (b - a + 1) / (a + b) - 80 / a`. -/
lemma harmonic_ratio_ge {a b : ℕ} {c : ℝ} (ha : 1 ≤ a)
    (h : (c + (80 : ℝ) / (a : ℝ)) * ((a : ℝ) + (b : ℝ)) ≤ 2 * ((b - a + 1 : ℕ) : ℝ)) :
    c ≤ 2 * ((b - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b : ℝ)) - (80 : ℝ) / (a : ℝ) := by
  have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by positivity
  have h1 : c + (80 : ℝ) / (a : ℝ) ≤ 2 * ((b - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b : ℝ)) :=
    (le_div_iff₀ hab_pos).mpr h
  linarith

/-- Helper: monotonicity of `2 * (b - x + 1) / (x + b) - 80 / x` in `x` and `b`. -/
lemma harmonic_ratio_mono {x b : ℕ} {x_hi b_lo : ℝ}
    (hx_pos : 1 ≤ x) (hxb : x ≤ b) (hx_le : (x : ℝ) ≤ x_hi) (hb_ge : b_lo ≤ (b : ℝ))
    (hx_posR : (0 : ℝ) < x_hi) (hxlb : x_hi ≤ b_lo) :
    2 * (b_lo - x_hi) / (x_hi + b_lo) - (80 : ℝ) / (x : ℝ) ≤
      2 * ((b - x + 1 : ℕ) : ℝ) / ((x : ℝ) + (b : ℝ)) - (80 : ℝ) / (x : ℝ) := by
  have hxb1 : ((b - x + 1 : ℕ) : ℝ) = (b : ℝ) - (x : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hxb, Nat.cast_one]
  rw [hxb1]
  have hden1 : (0 : ℝ) < x_hi + b_lo := by linarith
  have hden2 : (0 : ℝ) < (x : ℝ) + (b : ℝ) := by positivity
  have h1 : 2 * (b_lo - x_hi) / (x_hi + b_lo) ≤
      2 * ((b : ℝ) - (x : ℝ) + 1) / ((x : ℝ) + (b : ℝ)) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have hx_nn : (0 : ℝ) ≤ (x : ℝ) := by positivity
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := by positivity
    have hmul : x_hi * (b : ℝ) ≥ (x : ℝ) * b_lo :=
      mul_le_mul hx_le hb_ge (by linarith) hx_posR.le
    nlinarith
  linarith

/-- Reusable lower bound on `Z_val` when `S = T - k ∈ [p * T0 / 100 - 20, 66 * T0 / 100]`
and the `Y_set` upper cutoff is unclipped (`T / 3 + T0 / 100 < k ∨ 3 * k + 1 ≤ T`). -/
lemma Z_val_ge_of_S_band {T0 T A B k_split k : ℕ} {p : ℕ} {c : ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hk : k ∈ S_rem T0 T A B k_split)
    (hhi_std : T / 3 + T0 / 100 < k ∨ 3 * k + 1 ≤ T)
    (hp_lo : 22 ≤ p) (hS_lo : p * T0 / 100 - 20 ≤ T - k) (hS_hi : T - k ≤ 66 * T0 / 100)
    (hc_nn : 0 ≤ c)
    (hineq : (c + 321 / ((p : ℝ) * 1000)) * (3 * (p : ℝ) - 12) ≤ 2 * ((p : ℝ) - 12) - 1 / 10) :
    c ≤ Z_val T0 T A B k_split k := by
  have hbase_raw := Z_val_ge_base hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
  set S := T - k
  set lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
  set hi := (S - 1) / 2
  set a := S - hi
  set b := S - lo
  have hhi_eq : (if k ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * k - 1) else (S - 1) / 2) =
      hi := by
    dsimp only [hi]
    split_ifs with hkle
    · refine Nat.min_eq_left ?_
      rcases hhi_std with hgt | h3k
      · omega
      · dsimp only [S]; omega
    · rfl
  have hbase : 2 * ((b - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b : ℝ)) - 80 / (a : ℝ) ≤
      Z_val T0 T A B k_split k := by
    dsimp only at hbase_raw
    dsimp only [a, b, hi, lo, S]
    dsimp only [hi, S] at hhi_eq
    rw [hhi_eq] at hbase_raw
    exact hbase_raw
  clear hbase_raw
  have hS_pos : 22 * T0 / 100 ≤ S := (Finset.mem_filter.mp hk).2
  have hlo_eq : lo = peelA0 T0 + 2 := by
    dsimp only [lo, peelA0, peelB0]; omega
  have ha_ge : S ≤ 2 * a ∧ 2 * a ≤ S + 2 := by dsimp only [a, hi]; omega
  have hb_eq : b + (peelA0 T0 + 2) = S := by
    have : lo ≤ S := by rw [hlo_eq]; dsimp only [peelA0]; omega
    dsimp only [b]; rw [hlo_eq]; omega
  have ha_pos : 1 ≤ a := by omega
  have hab : a ≤ b := by dsimp only [peelA0] at hb_eq; omega
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hpR : (22 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_lo
  have hSR_lo : (p : ℝ) * (T0 : ℝ) / 100 - 21 ≤ (S : ℝ) := by
    have h1 : p * T0 ≤ (S + 20) * 100 + 99 := by omega
    have h1R : (p : ℝ) * (T0 : ℝ) ≤ ((S : ℝ) + 20) * 100 + 99 := by exact_mod_cast h1
    linarith
  have hA0R_le : (peelA0 T0 : ℝ) ≤ 6 * (T0 : ℝ) / 100 := by
    have h1 : peelA0 T0 * 100 ≤ 6 * T0 := by dsimp only [peelA0]; omega
    have h1R : (peelA0 T0 : ℝ) * 100 ≤ 6 * (T0 : ℝ) := by exact_mod_cast h1
    linarith
  have hA0R_ge : 6 * (T0 : ℝ) / 100 - 1 ≤ (peelA0 T0 : ℝ) := by
    have h1' : 6 * T0 ≤ peelA0 T0 * 100 + 99 := by dsimp only [peelA0]; omega
    have h1R : 6 * (T0 : ℝ) ≤ (peelA0 T0 : ℝ) * 100 + 99 := by exact_mod_cast h1'
    linarith
  have haR_lo : (S : ℝ) / 2 ≤ (a : ℝ) := by
    have : (S : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_ge.1
    linarith
  have haR_hi : (a : ℝ) ≤ (S : ℝ) / 2 + 1 := by
    have : 2 * (a : ℝ) ≤ (S : ℝ) + 2 := by exact_mod_cast ha_ge.2
    linarith
  have hbR : (b : ℝ) = (S : ℝ) - (peelA0 T0 : ℝ) - 2 := by
    have : (b : ℝ) + ((peelA0 T0 : ℝ) + 2) = (S : ℝ) := by exact_mod_cast hb_eq
    linarith
  have h80 : (80 : ℝ) / (a : ℝ) ≤ 321 / ((p : ℝ) * 1000) := by
    have ha_posR : (0 : ℝ) < (a : ℝ) := by positivity
    rw [div_le_div_iff₀ ha_posR (by positivity)]
    have ha_lo' : (p : ℝ) * (T0 : ℝ) / 200 - 21 / 2 ≤ (a : ℝ) := by linarith
    have h321 : 321 * ((p : ℝ) * (T0 : ℝ) / 200 - 21 / 2) ≤ 321 * (a : ℝ) := by linarith
    have hpT : (p : ℝ) * 50000 ≤ (p : ℝ) * (T0 : ℝ) :=
      mul_le_mul_of_nonneg_left hT0R (by positivity)
    linarith
  have hba1 : ((b - a + 1 : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]
  refine le_trans ?_ hbase
  refine harmonic_ratio_ge ha_pos ?_
  rw [hba1]
  set c' : ℝ := c + 321 / ((p : ℝ) * 1000)
  have hc'_nn : 0 ≤ c' := by dsimp only [c']; positivity
  have hden' : (a : ℝ) + (b : ℝ) ≤ 3 * (S : ℝ) / 2 - 6 * (T0 : ℝ) / 100 := by linarith
  have hden_nn : 0 ≤ (a : ℝ) + (b : ℝ) := by positivity
  have h1 : (c + (80 : ℝ) / (a : ℝ)) * ((a : ℝ) + (b : ℝ)) ≤
      c' * (3 * (S : ℝ) / 2 - 6 * (T0 : ℝ) / 100) := by
    calc (c + (80 : ℝ) / (a : ℝ)) * ((a : ℝ) + (b : ℝ))
        ≤ c' * ((a : ℝ) + (b : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [c']; linarith) hden_nn
      _ ≤ c' * (3 * (S : ℝ) / 2 - 6 * (T0 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left hden' hc'_nn
  have hcoeff_lt : c' ≤ 2 / 3 := by
    have hpos : (0 : ℝ) < 3 * (p : ℝ) - 12 := by linarith
    have h3 : c' * (3 * (p : ℝ) - 12) ≤ (2 / 3) * (3 * (p : ℝ) - 12) := by
      have h4 : c' * (3 * (p : ℝ) - 12) ≤ 2 * ((p : ℝ) - 12) - 1 / 10 := hineq
      linarith
    exact le_of_mul_le_mul_right h3 hpos
  set S0 : ℝ := (p : ℝ) * (T0 : ℝ) / 100 - 21
  have hS_step : c' * (3 * ((S : ℝ) - S0) / 2) ≤ (S : ℝ) - S0 := by
    have hdiff_nn : 0 ≤ (S : ℝ) - S0 := sub_nonneg.mpr hSR_lo
    have h32 : 3 * c' / 2 ≤ 1 := by linarith
    calc c' * (3 * ((S : ℝ) - S0) / 2) = (3 * c' / 2) * ((S : ℝ) - S0) := by ring
      _ ≤ 1 * ((S : ℝ) - S0) := mul_le_mul_of_nonneg_right h32 hdiff_nn
      _ = (S : ℝ) - S0 := one_mul _
  have hS0 : c' * (3 * S0 / 2 - 6 * (T0 : ℝ) / 100) ≤ S0 - 12 * (T0 : ℝ) / 100 - 4 := by
    have hT0_div_nn : 0 ≤ (T0 : ℝ) / 200 := by positivity
    have hm : c' * ((3 * (p : ℝ) - 12) * ((T0 : ℝ) / 200)) ≤
        (2 * ((p : ℝ) - 12) - 1 / 10) * ((T0 : ℝ) / 200) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hineq hT0_div_nn
    have hlhs : c' * (3 * S0 / 2 - 6 * (T0 : ℝ) / 100) =
        c' * ((3 * (p : ℝ) - 12) * ((T0 : ℝ) / 200)) - c' * (63 / 2) := by
      dsimp only [S0]; ring
    have hrhs : S0 - 12 * (T0 : ℝ) / 100 - 4 =
        (2 * ((p : ℝ) - 12)) * ((T0 : ℝ) / 200) - 25 := by
      dsimp only [S0]; ring
    linarith
  have h2 : c' * (3 * (S : ℝ) / 2 - 6 * (T0 : ℝ) / 100) ≤ (S : ℝ) - 12 * (T0 : ℝ) / 100 - 4 := by
    have hsplit : c' * (3 * (S : ℝ) / 2 - 6 * (T0 : ℝ) / 100) =
        c' * (3 * S0 / 2 - 6 * (T0 : ℝ) / 100) + c' * (3 * ((S : ℝ) - S0) / 2) := by ring
    linarith
  linarith

/-- Lower bounds on `Z_val` for `k ∈ S_end_lo` when `T ≤ 88 * T0 / 100`. -/
lemma Z_val_end_lo_le88 {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hk : k ∈ S_rem T0 T A B k_split) (hk_lo : k < peelA0 T0 + 2) :
    (T ≤ 82 * T0 / 100 → (51 : ℝ) / 100 ≤ Z_val T0 T A B k_split k) ∧
    (T ≤ 88 * T0 / 100 → (44 : ℝ) / 100 ≤ Z_val T0 T A B k_split k) := by
  have hbase_raw := Z_val_ge_base hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
  set S := T - k
  set lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
  set hi := (S - 1) / 2
  set a := S - hi
  set b := S - lo
  have hhi_eq : (if k ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * k - 1) else (S - 1) / 2) =
      hi := by
    dsimp only [hi]
    split_ifs
    · exact Nat.min_eq_left (by dsimp only [S, peelA0] at hk_lo ⊢; omega)
    · rfl
  have hbase : 2 * ((b - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b : ℝ)) - 80 / (a : ℝ) ≤
      Z_val T0 T A B k_split k := by
    dsimp only at hbase_raw
    dsimp only [a, b, hi, lo, S]
    dsimp only [hi, S] at hhi_eq
    rw [hhi_eq] at hbase_raw
    exact hbase_raw
  clear hbase_raw hhi_eq
  have hk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hk).1).2
  have hk_lt : k < 6 * T0 / 100 + 2 := hk_lo
  have hS_bounds : 69 * T0 / 100 - 4 ≤ S ∧ S ≤ T := by dsimp only [S]; omega
  have ha_ge : S ≤ 2 * a ∧ 2 * a ≤ S + 2 := by dsimp only [a, hi]; omega
  have hb_ge : b = min (S - (peelA0 T0 + 2)) (peelB0 T0 - 2) := by
    dsimp only [b, lo, peelA0, peelB0]; omega
  have ha_pos : 1 ≤ a := by dsimp only [a, hi]; omega
  have hab : a ≤ b := by dsimp only [a, b, lo, hi, peelA0, peelB0]; omega
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hTR_lo : 75 * (T0 : ℝ) / 100 - 1 ≤ (T : ℝ) := by
    have : 75 * T0 ≤ T * 100 + 99 := by omega
    have hR : 75 * (T0 : ℝ) ≤ (T : ℝ) * 100 + 99 := by exact_mod_cast this
    linarith only [hR]
  have hkR_lo : 6 * (T0 : ℝ) / 100 - 3 ≤ (k : ℝ) := by
    have : 6 * T0 ≤ (k + 2) * 100 + 99 := by omega
    have hR : 6 * (T0 : ℝ) ≤ ((k : ℝ) + 2) * 100 + 99 := by exact_mod_cast this
    linarith only [hR]
  have hkR_hi : (k : ℝ) ≤ 6 * (T0 : ℝ) / 100 + 1 := by
    have : k * 100 ≤ 6 * T0 + 100 := by omega
    have hR : (k : ℝ) * 100 ≤ 6 * (T0 : ℝ) + 100 := by exact_mod_cast this
    linarith only [hR]
  have hSR_eq : (S : ℝ) = (T : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  have haR_lo : (S : ℝ) / 2 ≤ (a : ℝ) := by
    have hR : (S : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_ge.1
    linarith only [hR]
  have haR_hi : (a : ℝ) ≤ (S : ℝ) / 2 + 1 := by
    have hR : 2 * (a : ℝ) ≤ (S : ℝ) + 2 := by exact_mod_cast ha_ge.2
    linarith only [hR]
  have h80_a : (80 : ℝ) / (a : ℝ) ≤ 5 / 1000 := by
    have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    rw [div_le_iff₀ ha_posR]
    linarith only [hT0R, hTR_lo, hkR_hi, hSR_eq, haR_lo]
  have hb_minR : min ((S : ℝ) - 6 * (T0 : ℝ) / 100 - 2) (65 * (T0 : ℝ) / 100 - 3) ≤ (b : ℝ) := by
    have hA0R_le : (peelA0 T0 : ℝ) ≤ 6 * (T0 : ℝ) / 100 := by
      have : peelA0 T0 * 100 ≤ 6 * T0 := by dsimp only [peelA0]; omega
      have hR : (peelA0 T0 : ℝ) * 100 ≤ 6 * (T0 : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hB0R_ge : 65 * (T0 : ℝ) / 100 - 1 ≤ (peelB0 T0 : ℝ) := by
      have : 65 * T0 ≤ peelB0 T0 * 100 + 99 := by dsimp only [peelB0]; omega
      have hR : 65 * (T0 : ℝ) ≤ (peelB0 T0 : ℝ) * 100 + 99 := by exact_mod_cast this
      linarith only [hR]
    rw [hb_ge, Nat.cast_min]
    refine min_le_min ?_ ?_
    · have hsub : peelA0 T0 + 2 ≤ S := by
        have h1 : 69 * T0 / 100 - 4 ≤ S := hS_bounds.1
        dsimp only [peelA0]; omega
      rw [Nat.cast_sub hsub, Nat.cast_add]; simp only [Nat.cast_ofNat]; linarith only [hA0R_le]
    · have hsub : 2 ≤ peelB0 T0 := by dsimp only [peelB0]; omega
      rw [Nat.cast_sub hsub]; simp only [Nat.cast_ofNat]; linarith only [hB0R_ge]
  have hZ82 : T ≤ 82 * T0 / 100 → (51 : ℝ) / 100 ≤ Z_val T0 T A B k_split k := by
    intro hT82
    have hTR82 : (T : ℝ) ≤ 82 * (T0 : ℝ) / 100 := by
      have : T * 100 ≤ 82 * T0 := by omega
      have hR : (T : ℝ) * 100 ≤ 82 * (T0 : ℝ) := by exact_mod_cast this
      linarith only [hR]
    by_cases hT78 : T ≤ 78 * T0 / 100
    · have hTR78 : (T : ℝ) ≤ 78 * (T0 : ℝ) / 100 := by
        have : T * 100 ≤ 78 * T0 := by omega
        have hR : (T : ℝ) * 100 ≤ 78 * (T0 : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have hb_lo' : 629 * (T0 : ℝ) / 1000 ≤ (b : ℝ) :=
        le_trans (le_min (by linarith only [hT0R, hTR_lo, hkR_hi, hSR_eq])
          (by linarith only [hT0R])) hb_minR
      have ha_hi' : (a : ℝ) ≤ 361 * (T0 : ℝ) / 1000 := by
        linarith only [hT0R, hTR78, hkR_lo, hSR_eq, haR_hi]
      have h1 := harmonic_ratio_mono ha_pos hab ha_hi' hb_lo'
        (by positivity) (by linarith only [hT0R])
      have h1v : (54 : ℝ) / 100 ≤ 2 * (629 * (T0 : ℝ) / 1000 - 361 * (T0 : ℝ) / 1000) /
          (361 * (T0 : ℝ) / 1000 + 629 * (T0 : ℝ) / 1000) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hT0R]
      linarith only [hbase, h80_a, h1, h1v]
    · have hTR78' : 78 * (T0 : ℝ) / 100 - 1 ≤ (T : ℝ) := by
        have : 78 * T0 ≤ T * 100 + 99 := by omega
        have hR : 78 * (T0 : ℝ) ≤ (T : ℝ) * 100 + 99 := by exact_mod_cast this
        linarith only [hR]
      have hb_lo' : 649 * (T0 : ℝ) / 1000 ≤ (b : ℝ) :=
        le_trans (le_min (by linarith only [hT0R, hTR78', hkR_hi, hSR_eq])
          (by linarith only [hT0R])) hb_minR
      have ha_hi' : (a : ℝ) ≤ 381 * (T0 : ℝ) / 1000 := by
        linarith only [hT0R, hTR82, hkR_lo, hSR_eq, haR_hi]
      have h1 := harmonic_ratio_mono ha_pos hab ha_hi' hb_lo'
        (by positivity) (by linarith only [hT0R])
      have h1v : (52 : ℝ) / 100 ≤ 2 * (649 * (T0 : ℝ) / 1000 - 381 * (T0 : ℝ) / 1000) /
          (381 * (T0 : ℝ) / 1000 + 649 * (T0 : ℝ) / 1000) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hT0R]
      linarith only [hbase, h80_a, h1, h1v]
  refine ⟨hZ82, fun hT88 => ?_⟩
  by_cases hT82 : T ≤ 82 * T0 / 100
  · linarith only [hZ82 hT82]
  · have hTR82' : 82 * (T0 : ℝ) / 100 - 1 ≤ (T : ℝ) := by
      have : 82 * T0 ≤ T * 100 + 99 := by omega
      have hR : 82 * (T0 : ℝ) ≤ (T : ℝ) * 100 + 99 := by exact_mod_cast this
      linarith only [hR]
    have hTR88 : (T : ℝ) ≤ 88 * (T0 : ℝ) / 100 := by
      have : T * 100 ≤ 88 * T0 := by omega
      have hR : (T : ℝ) * 100 ≤ 88 * (T0 : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hb_lo' : 649 * (T0 : ℝ) / 1000 ≤ (b : ℝ) :=
      le_trans (le_min (by linarith only [hT0R, hTR82', hkR_hi, hSR_eq])
        (by linarith only [hT0R])) hb_minR
    have ha_hi' : (a : ℝ) ≤ 411 * (T0 : ℝ) / 1000 := by
      linarith only [hT0R, hTR88, hkR_lo, hSR_eq, haR_hi]
    have h1 := harmonic_ratio_mono ha_pos hab ha_hi' hb_lo'
      (by positivity) (by linarith only [hT0R])
    have h1v : (448 : ℝ) / 1000 ≤ 2 * (649 * (T0 : ℝ) / 1000 - 411 * (T0 : ℝ) / 1000) /
        (411 * (T0 : ℝ) / 1000 + 649 * (T0 : ℝ) / 1000) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hT0R]
    linarith only [hbase, h80_a, h1, h1v]

/-- Lower bounds on `Z_val` for `k ∈ S_end_lo` when `T > 88 * T0 / 100` (using `4/3` boost). -/
lemma Z_val_end_lo_gt88 {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT88 : 88 * T0 / 100 < T)
    (hk : k ∈ S_rem T0 T A B k_split) (hk_lo : k < peelA0 T0 + 2) :
    (T ≤ 96 * T0 / 100 → (41 : ℝ) / 100 ≤ Z_val T0 T A B k_split k) ∧
    ((348 : ℝ) / 1000 ≤ Z_val T0 T A B k_split k) := by
  set S := T - k
  set lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
  set hi := (S - 1) / 2
  set a := S - hi
  set b := S - lo
  set C_cut := T - (k_split - 2) - (peelA0 T0 + 2)
  set a2 := max a (C_cut + 1)
  have hk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hk).1).2
  have hk_lt : k < 6 * T0 / 100 + 2 := hk_lo
  have ha_ge : S ≤ 2 * a ∧ 2 * a ≤ S + 2 := by dsimp only [a, hi]; omega
  have hb_ge : b = peelB0 T0 - 2 := by
    dsimp only [b, lo, S, peelA0, peelB0]; omega
  have ha2b : a2 ≤ b := by dsimp only [a2, a, b, lo, hi, C_cut, S, peelA0, peelB0]; omega
  have hZ := Z_val_ge_boosted hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hT88 hk hk_lo ha2b
  have ha_pos : 1 ≤ a := by dsimp only [a, hi, S]; omega
  have ha2_pos : 1 ≤ a2 := le_trans ha_pos (le_max_left _ _)
  have hab : a ≤ b := le_trans (le_max_left _ _) ha2b
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hTR_hi : (T : ℝ) ≤ (T0 : ℝ) + 13 := by exact_mod_cast hT_hi
  have hkR_lo : 6 * (T0 : ℝ) / 100 - 3 ≤ (k : ℝ) := by
    have : 6 * T0 ≤ (k + 2) * 100 + 99 := by omega
    have hR : 6 * (T0 : ℝ) ≤ ((k : ℝ) + 2) * 100 + 99 := by exact_mod_cast this
    linarith
  have hkR_hi : (k : ℝ) ≤ 6 * (T0 : ℝ) / 100 + 1 := by
    have : k * 100 ≤ 6 * T0 + 100 := by omega
    have hR : (k : ℝ) * 100 ≤ 6 * (T0 : ℝ) + 100 := by exact_mod_cast this
    linarith
  have hSR_eq : (S : ℝ) = (T : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  have hksR_ge : 35 * (T0 : ℝ) / 100 - 3 ≤ (k_split : ℝ) := by
    have : 35 * T0 ≤ (k_split + 2) * 100 + 99 := by omega
    have hR : 35 * (T0 : ℝ) ≤ ((k_split : ℝ) + 2) * 100 + 99 := by exact_mod_cast this
    linarith
  have hA0R_ge : 6 * (T0 : ℝ) / 100 - 1 ≤ (peelA0 T0 : ℝ) := by
    have : 6 * T0 ≤ peelA0 T0 * 100 + 99 := by dsimp only [peelA0]; omega
    have hR : 6 * (T0 : ℝ) ≤ (peelA0 T0 : ℝ) * 100 + 99 := by exact_mod_cast this
    linarith
  have haR_lo : (S : ℝ) / 2 ≤ (a : ℝ) := by
    have : (S : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_ge.1
    linarith
  have haR_hi : (a : ℝ) ≤ (S : ℝ) / 2 + 1 := by
    have : 2 * (a : ℝ) ≤ (S : ℝ) + 2 := by exact_mod_cast ha_ge.2
    linarith
  have hCcutR_hi : (C_cut : ℝ) ≤ (T : ℝ) - 41 * (T0 : ℝ) / 100 + 4 := by
    have h1 : C_cut + (k_split - 2) + (peelA0 T0 + 2) = T := by
      dsimp only [C_cut, peelA0]; omega
    have h1R : (C_cut : ℝ) + ((k_split - 2 : ℕ) : ℝ) + ((peelA0 T0 : ℝ) + 2) = (T : ℝ) := by
      exact_mod_cast h1
    have hks2 : ((k_split - 2 : ℕ) : ℝ) = (k_split : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    linarith
  have ha2R_hi : (a2 : ℝ) ≤ max ((S : ℝ) / 2 + 1) ((T : ℝ) - 41 * (T0 : ℝ) / 100 + 5) := by
    dsimp only [a2]
    rw [Nat.cast_max, Nat.cast_add, Nat.cast_one]
    exact max_le_max haR_hi (by linarith)
  have hb_lo' : 6499 * (T0 : ℝ) / 10000 ≤ (b : ℝ) := by
    have hB0R_ge : 65 * (T0 : ℝ) / 100 - 1 ≤ (peelB0 T0 : ℝ) := by
      have : 65 * T0 ≤ peelB0 T0 * 100 + 99 := by dsimp only [peelB0]; omega
      have hR : 65 * (T0 : ℝ) ≤ (peelB0 T0 : ℝ) * 100 + 99 := by exact_mod_cast this
      linarith
    have hbR : (b : ℝ) = (peelB0 T0 : ℝ) - 2 := by
      rw [hb_ge, Nat.cast_sub (by dsimp only [peelB0]; omega)]; norm_num
    linarith
  have hZ96 : T ≤ 96 * T0 / 100 → (41 : ℝ) / 100 ≤ Z_val T0 T A B k_split k := by
    intro hT96
    have hTR88' : 88 * (T0 : ℝ) / 100 - 1 ≤ (T : ℝ) := by
      have : 88 * T0 ≤ T * 100 + 99 := by omega
      have hR : 88 * (T0 : ℝ) ≤ (T : ℝ) * 100 + 99 := by exact_mod_cast this
      linarith only [hR]
    have hTR96 : (T : ℝ) ≤ 96 * (T0 : ℝ) / 100 := by
      have : T * 100 ≤ 96 * T0 := by omega
      have hR : (T : ℝ) * 100 ≤ 96 * (T0 : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have ha_hi' : (a : ℝ) ≤ 4501 * (T0 : ℝ) / 10000 := by
      linarith only [hT0R, hTR96, hkR_lo, hSR_eq, haR_hi]
    have ha2_hi' : (a2 : ℝ) ≤ 5502 * (T0 : ℝ) / 10000 :=
      le_trans ha2R_hi (max_le (by linarith only [hT0R, hTR96, hkR_lo, hSR_eq])
        (by linarith only [hT0R, hTR96]))
    have h80_a' : (80 : ℝ) / (a : ℝ) ≤ 40 / 10000 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hT0R, hTR88', hkR_hi, hSR_eq, haR_lo]
    have h80_a2' : (80 : ℝ) / (a2 : ℝ) ≤ 40 / 10000 := by
      have ha_le : (a : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast le_max_left a (C_cut + 1)
      have hle : (80 : ℝ) / (a2 : ℝ) ≤ (80 : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) ha_le
      linarith only [hle, h80_a']
    have h1 := harmonic_ratio_mono ha_pos hab ha_hi' hb_lo'
      (by positivity) (by linarith only [hT0R])
    have h2 := harmonic_ratio_mono ha2_pos ha2b ha2_hi' hb_lo'
      (by positivity) (by linarith only [hT0R])
    have h1v : (3632 : ℝ) / 10000 ≤ 2 * (6499 * (T0 : ℝ) / 10000 - 4501 * (T0 : ℝ) / 10000) /
        (4501 * (T0 : ℝ) / 10000 + 6499 * (T0 : ℝ) / 10000) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hT0R]
    have h2v : (1661 : ℝ) / 10000 ≤ 2 * (6499 * (T0 : ℝ) / 10000 - 5502 * (T0 : ℝ) / 10000) /
        (5502 * (T0 : ℝ) / 10000 + 6499 * (T0 : ℝ) / 10000) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hT0R]
    linarith only [hZ, h80_a', h80_a2', h1, h2, h1v, h2v]
  refine ⟨hZ96, ?_⟩
  by_cases hT96 : T ≤ 96 * T0 / 100
  · linarith only [hZ96 hT96]
  · have hTR96' : 96 * (T0 : ℝ) / 100 - 1 ≤ (T : ℝ) := by
      have : 96 * T0 ≤ T * 100 + 99 := by omega
      have hR : 96 * (T0 : ℝ) ≤ (T : ℝ) * 100 + 99 := by exact_mod_cast this
      linarith only [hR]
    have ha_hi' : (a : ℝ) ≤ 4702 * (T0 : ℝ) / 10000 := by
      linarith only [hT0R, hTR_hi, hkR_lo, hSR_eq, haR_hi]
    have ha2_hi' : (a2 : ℝ) ≤ 5904 * (T0 : ℝ) / 10000 :=
      le_trans ha2R_hi (max_le (by linarith only [hT0R, hTR_hi, hkR_lo, hSR_eq])
        (by linarith only [hT0R, hTR_hi]))
    have h80_a' : (80 : ℝ) / (a : ℝ) ≤ 36 / 10000 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hT0R, hTR96', hkR_hi, hSR_eq, haR_lo]
    have h80_a2' : (80 : ℝ) / (a2 : ℝ) ≤ 30 / 10000 := by
      have hCcut_ge : (T : ℝ) - 41 * (T0 : ℝ) / 100 - 3 ≤ (C_cut : ℝ) := by
        have h1 : C_cut + (k_split - 2) + (peelA0 T0 + 2) = T := by
          dsimp only [C_cut, peelA0]; omega
        have h1R : (C_cut : ℝ) + ((k_split - 2 : ℕ) : ℝ) + ((peelA0 T0 : ℝ) + 2) = (T : ℝ) := by
          exact_mod_cast h1
        have hks2 : ((k_split - 2 : ℕ) : ℝ) = (k_split : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hksR_le : (k_split : ℝ) ≤ 35 * (T0 : ℝ) / 100 + 2 := by
          have : k_split * 100 ≤ 35 * T0 + 200 := by omega
          have hR : (k_split : ℝ) * 100 ≤ 35 * (T0 : ℝ) + 200 := by exact_mod_cast this
          linarith only [hR]
        have hA0R_le : (peelA0 T0 : ℝ) ≤ 6 * (T0 : ℝ) / 100 := by
          have : peelA0 T0 * 100 ≤ 6 * T0 := by dsimp only [peelA0]; omega
          have hR : (peelA0 T0 : ℝ) * 100 ≤ 6 * (T0 : ℝ) := by exact_mod_cast this
          linarith only [hR]
        linarith only [h1R, hks2, hksR_le, hA0R_le]
      have ha2_ge : (C_cut : ℝ) + 1 ≤ (a2 : ℝ) := by
        dsimp only [a2]; rw [Nat.cast_max, Nat.cast_add, Nat.cast_one]; exact le_max_right _ _
      rw [div_le_iff₀ (by positivity)]
      linarith only [hT0R, hTR96', hCcut_ge, ha2_ge]
    have h1 := harmonic_ratio_mono ha_pos hab ha_hi' hb_lo'
      (by positivity) (by linarith only [hT0R])
    have h2 := harmonic_ratio_mono ha2_pos ha2b ha2_hi' hb_lo'
      (by positivity) (by linarith only [hT0R])
    have h1v : (3208 : ℝ) / 10000 ≤ 2 * (6499 * (T0 : ℝ) / 10000 - 4702 * (T0 : ℝ) / 10000) /
        (4702 * (T0 : ℝ) / 10000 + 6499 * (T0 : ℝ) / 10000) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hT0R]
    have h2v : (959 : ℝ) / 10000 ≤ 2 * (6499 * (T0 : ℝ) / 10000 - 5904 * (T0 : ℝ) / 10000) /
        (5904 * (T0 : ℝ) / 10000 + 6499 * (T0 : ℝ) / 10000) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hT0R]
    linarith only [hZ, h80_a', h80_a2', h1, h2, h1v, h2v]

/-- Combined lower bounds on `Z_val` for `k ∈ S_end_lo`. -/
lemma Z_val_end_lo_bounds {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hk : k ∈ S_rem T0 T A B k_split) (hk_lo : k < peelA0 T0 + 2) :
    ((T ≤ 82 * T0 / 100 → (51 : ℝ) / 100 ≤ Z_val T0 T A B k_split k) ∧
     (T ≤ 88 * T0 / 100 → (44 : ℝ) / 100 ≤ Z_val T0 T A B k_split k) ∧
     (T ≤ 96 * T0 / 100 → (41 : ℝ) / 100 ≤ Z_val T0 T A B k_split k) ∧
     ((348 : ℝ) / 1000 ≤ Z_val T0 T A B k_split k)) := by
  have hle := Z_val_end_lo_le88 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk hk_lo
  refine ⟨hle.1, hle.2, fun hT96 => ?_, ?_⟩
  · by_cases hT88 : T ≤ 88 * T0 / 100
    · linarith [hle.2 hT88]
    · exact (Z_val_end_lo_gt88 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        (by omega) hk hk_lo).1 hT96
  · by_cases hT88 : T ≤ 88 * T0 / 100
    · linarith [hle.2 hT88]
    · exact (Z_val_end_lo_gt88 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        (by omega) hk hk_lo).2

/-- Universal upper bound `Z_val ≤ 1` for every `k ∈ S_rem` outside `S_end_lo`. -/
lemma Z_val_le_one {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hk : k ∈ S_rem T0 T A B k_split) (hnotlo : ¬ k < peelA0 T0 + 2) :
    Z_val T0 T A B k_split k ≤ 1 := by
  have hspec := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
  set S := T - k
  set lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
  set hi := if k ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * k - 1) else (S - 1) / 2
  set a := S - hi
  set b := S - lo
  set F := (Y_set T0 T A B k_split k).image (fun y₁ => S - y₁)
  rcases hspec with ⟨ha_pos, hab, _, hF_sub, _, hlt_spec⟩
  have hS_lo : 22 * T0 / 100 ≤ S := (Finset.mem_filter.mp hk).2
  have hhi_le : hi ≤ (S - 1) / 2 := by
    dsimp only [hi]
    split_ifs
    · exact Nat.min_le_left _ _
    · exact le_rfl
  have hba_le_a : b - a + 1 ≤ a := by
    have hlo_ge : peelA0 T0 + 2 ≤ lo := le_max_left _ _
    dsimp only [a, b, peelA0] at hlo_ge ⊢
    omega
  have hphi_eq : ∀ y₁ ∈ Y_set T0 T A B k_split k,
      phi T0 T k_split k y₁ = (1 : ℝ) / ((S - y₁ : ℕ) : ℝ) := by
    intro y₁ _
    unfold phi
    dsimp only
    have hfalse : ¬ (88 * T0 / 100 < T ∧ k < peelA0 T0 + 2 ∧
        T - (k_split - 2) - (peelA0 T0 + 2) < T - k - y₁) := fun h => hnotlo h.2.1
    rw [ite_eq_right hfalse]
  have hsum_eq : Z_val T0 T A B k_split k = ∑ z ∈ F, (1 : ℝ) / (z : ℝ) := by
    rw [Z_val, Finset.sum_congr rfl hphi_eq]
    refine Finset.sum_nbij (fun y₁ => S - y₁) ?_ ?_ ?_ ?_
    · intro y₁ hy₁; exact Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
    · intro y1 hy1 y2 hy2 heq
      have h1 := (hlt_spec y1 (Finset.mem_coe.mp hy1)).1
      have h2 := (hlt_spec y2 (Finset.mem_coe.mp hy2)).1
      dsimp only [S] at heq h1 h2; omega
    · intro z hz
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨y₁, hy₁, rfl⟩
      exact ⟨y₁, Finset.mem_coe.mpr hy₁, rfl⟩
    · intro _ _; rfl
  have ha_posR : (0 : ℝ) < (a : ℝ) := by positivity
  calc Z_val T0 T A B k_split k
      = ∑ z ∈ F, (1 : ℝ) / (z : ℝ) := hsum_eq
    _ ≤ ∑ _z ∈ F, (1 : ℝ) / (a : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hza : a ≤ z := (Finset.mem_Icc.mp (hF_sub hz)).1
        exact one_div_le_one_div_of_le ha_posR (by exact_mod_cast hza)
    _ = (F.card : ℝ) * ((1 : ℝ) / (a : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((b - a + 1 : ℕ) : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
        have hcard : F.card ≤ b - a + 1 := by
          have h1 : F.card ≤ (Finset.Icc a b).card := Finset.card_le_card hF_sub
          rw [Nat.card_Icc] at h1
          omega
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ ≤ (a : ℝ) * ((1 : ℝ) / (a : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hba_le_a) (by positivity)
    _ = 1 := mul_one_div_cancel ha_posR.ne'

/-! ### Section 5: Band Bounds, `R1_val`, Exact Cancellation, and Weight Bounds -/

lemma R_band1_upper_lower {T0 A k_split k : ℕ} {R : ℕ → ℝ}
    (hk : k ∈ Finset.Icc A (k_split - 1))
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000)) :
    (1 - (1055 : ℝ) / 1000 * (((k : ℝ) / T0) / (1 - (k : ℝ) / T0)) - 6 / 1000 ≤ (k : ℝ) * R k) ∧
    ((k : ℝ) * R k ≤ 1 - (945 : ℝ) / 1000 * (((k : ℝ) / T0) / (1 - (k : ℝ) / T0)) + 6 / 1000) := by
  have h := abs_le.mp (hR_band1 k hk)
  constructor <;> linarith

lemma R_band2_upper_lower {B k_split k : ℕ} {R : ℕ → ℝ}
    (hk : k ∈ Finset.Icc (k_split + 8) B)
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000) :
    ((9665 : ℝ) / 10000 ≤ (k : ℝ) * R k) ∧ ((k : ℝ) * R k ≤ (10085 : ℝ) / 10000) := by
  have h := abs_le.mp (hR_band2 k hk)
  constructor <;> linarith

/-- Monotonicity of `u / (1 - u)` on `(-∞, 1)`. -/
lemma div_one_sub_mono {u1 u2 : ℝ} (h12 : u1 ≤ u2) (hu2 : u2 < 1) :
    u1 / (1 - u1) ≤ u2 / (1 - u2) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma pair_w_nonneg_le {T0 : ℕ} {R : ℕ → ℝ} {k1 k2 : ℕ}
    (h1 : 0 ≤ R k1) (h2 : 0 ≤ R k2) :
    0 ≤ pair_w T0 R k1 k2 ∧ pair_w T0 R k1 k2 ≤ min (R k1) (R k2) := by
  have hm : 0 ≤ min (R k1) (R k2) := le_min h1 h2
  unfold pair_w
  split_ifs
  · exact ⟨hm, le_rfl⟩
  · constructor <;> linarith

lemma R1_val_nonneg_le {T0 T A B k_split k : ℕ} {R : ℕ → ℝ}
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hk : k ∈ S_bad T0 T A B k_split) :
    0 ≤ R1_val T0 T A B k_split R k ∧ R1_val T0 T A B k_split R k ≤ R k := by
  have hk_Icc : k ∈ Finset.Icc A B := (Finset.mem_inter.mp hk).2
  unfold R1_val
  split_ifs with h1 h2
  · have hTk : T - k ∈ Finset.Icc A B :=
      (Finset.mem_inter.mp (Finset.mem_filter.mp h1).2.2).2
    have hpw := pair_w_nonneg_le (T0 := T0) (R := R) (k1 := k) (k2 := T - k)
      (hR_nn k hk_Icc) (hR_nn (T - k) hTk)
    have hml := min_le_left (R k) (R (T - k))
    constructor <;> linarith
  · have h2f := Finset.mem_filter.mp h2
    have hTk : T - k ∈ Finset.Icc A B := (Finset.mem_inter.mp h2f.1).2
    have hpw := pair_w_nonneg_le (T0 := T0) (R := R) (k1 := T - k) (k2 := k)
      (hR_nn (T - k) hTk) (hR_nn k hk_Icc)
    have hmr := min_le_right (R (T - k)) (R k)
    constructor <;> linarith
  · exact ⟨hR_nn k hk_Icc, le_rfl⟩

lemma R1_val_ge_tenth {T0 T A B k_split k : ℕ} {R : ℕ → ℝ}
    (_hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hk : k ∈ S_rem T0 T A B k_split) (hgt : T / 3 + T0 / 100 < k) :
    (1 / 10 : ℝ) * R k ≤ R1_val T0 T A B k_split R k := by
  have hk_f := Finset.mem_filter.mp hk
  have hk_Icc : k ∈ Finset.Icc A B := (Finset.mem_inter.mp hk_f.1).2
  have hRk_nn : 0 ≤ R k := hR_nn k hk_Icc
  unfold R1_val
  split_ifs with h1 h2
  · have hnotlt : ¬ (k < 22 * T0 / 100) := by omega
    have hpw : pair_w T0 R k (T - k) = ((9 : ℝ) / 10) * min (R k) (R (T - k)) := by
      unfold pair_w; rw [ite_eq_right hnotlt]
    rw [hpw]
    linarith [min_le_left (R k) (R (T - k))]
  · have hnotlt : ¬ (T - k < 22 * T0 / 100) := by have := hk_f.2; omega
    have hpw : pair_w T0 R (T - k) k = ((9 : ℝ) / 10) * min (R (T - k)) (R k) := by
      unfold pair_w; rw [ite_eq_right hnotlt]
    rw [hpw]
    linarith [min_le_right (R (T - k)) (R k)]
  · linarith

lemma R_le_R_sub_of_lt_22 {T0 T A B k_split k : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (_hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_ub : ∀ j ∈ Finset.Icc A B, (j : ℝ) * R j ≤ 102 / 100)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hk : k ∈ S_bad T0 T A B k_split) (hlt : T - k < 22 * T0 / 100) :
    T - k ∈ S_pair_lo T0 T A B k_split ∧ R k ≤ R (T - k) := by
  have hk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hk).2
  have hTk_Icc : T - k ∈ Finset.Icc A B := Finset.mem_Icc.mpr (by omega)
  have hTk_bad : T - k ∈ S_bad T0 T A B k_split := S_bad_symm hT0 hT_lo hB_hi hk hTk_Icc
  have hTTk : T - (T - k) = k := by omega
  have hTk_pair : T - k ∈ S_pair_lo T0 T A B k_split := by
    refine Finset.mem_filter.mpr ⟨hTk_bad, ?_, ?_⟩
    · rw [hTTk]; omega
    · rwa [hTTk]
  have hTk_b1 : T - k ∈ Finset.Icc A (k_split - 1) := Finset.mem_Icc.mpr (by omega)
  have hb1 := (R_band1_upper_lower hTk_b1 hR_band1).1
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hTkR_lt : ((T - k : ℕ) : ℝ) / (T0 : ℝ) ≤ 22 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have : (T - k) * 100 ≤ 22 * T0 := by omega
    have hR : ((T - k : ℕ) : ℝ) * 100 ≤ 22 * (T0 : ℝ) := by exact_mod_cast this
    linarith
  have hTkR_pos : (0 : ℝ) < ((T - k : ℕ) : ℝ) := by
    have : 1 ≤ T - k := by omega
    positivity
  have hfrac : (((T - k : ℕ) : ℝ) / (T0 : ℝ)) / (1 - ((T - k : ℕ) : ℝ) / (T0 : ℝ)) ≤ 22 / 78 := by
    have hmono := div_one_sub_mono hTkR_lt (by norm_num)
    linarith
  have hRTk_ge : (65 : ℝ) / 100 ≤ ((T - k : ℕ) : ℝ) * R (T - k) := by linarith
  have hRk_le : (k : ℝ) * R k ≤ 102 / 100 := hR_ub k (Finset.mem_Icc.mpr hk_Icc)
  have hkR_ge : 52 * (T0 : ℝ) / 100 ≤ (k : ℝ) := by
    have : 52 * T0 ≤ k * 100 := by omega
    have hR : 52 * (T0 : ℝ) ≤ (k : ℝ) * 100 := by exact_mod_cast this
    linarith
  have hRk_le_RTk : R k ≤ R (T - k) := by
    have h1 : R k ≤ (102 / 100) / (52 * (T0 : ℝ) / 100) := by
      rcases le_or_gt (R k) 0 with hle | hpos
      · exact le_trans hle (by positivity)
      · rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right hkR_ge hpos.le
        linarith
    have h2 : (65 / 100) / (22 * (T0 : ℝ) / 100) ≤ R (T - k) := by
      rw [div_le_iff₀ (by positivity)]
      have hTkR_le : ((T - k : ℕ) : ℝ) ≤ 22 * (T0 : ℝ) / 100 := by
        have : (T - k) * 100 ≤ 22 * T0 := by omega
        have hR : ((T - k : ℕ) : ℝ) * 100 ≤ 22 * (T0 : ℝ) := by exact_mod_cast this
        linarith
      have hRTk_pos : 0 ≤ R (T - k) := by
        by_contra hlt'; push Not at hlt'; nlinarith
      have := mul_le_mul_of_nonneg_right hTkR_le hRTk_pos
      linarith
    have h3 : (102 / 100 : ℝ) / (52 * (T0 : ℝ) / 100) ≤ (65 / 100) / (22 * (T0 : ℝ) / 100) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  exact ⟨hTk_pair, hRk_le_RTk⟩

lemma R1_val_zero_of_lt_22 {T0 T A B k_split k : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_ub : ∀ j ∈ Finset.Icc A B, (j : ℝ) * R j ≤ 102 / 100)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hk : k ∈ S_bad T0 T A B k_split) (hlt : T - k < 22 * T0 / 100) :
    R1_val T0 T A B k_split R k = 0 := by
  have ⟨hTk_pair, hRk_le_RTk⟩ := R_le_R_sub_of_lt_22 hT0 hT_lo hT_hi hA_lo hA_hi hB_hi
    hks_lo hks_hi hR_ub hR_band1 hk hlt
  have hk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hk).2
  have hTTk : T - (T - k) = k := by omega
  have hk_not_pair : k ∉ S_pair_lo T0 T A B k_split := by
    intro hm; have := (Finset.mem_filter.mp hm).2.1; omega
  unfold R1_val pair_w
  rw [ite_eq_right hk_not_pair, ite_eq_left hTk_pair, ite_eq_left hlt, min_eq_right hRk_le_RTk, sub_self]

/-- Recovery of `(k, y₁)` from `sort3 k y₁ (T - k - y₁)` when `k ∈ S_rem` and `y₁ ∈ Y_set`. -/
lemma W_peel_on_sort3 {T0 T A B k_split k y₁ : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hk : k ∈ S_rem T0 T A B k_split) (hy₁ : y₁ ∈ Y_set T0 T A B k_split k) :
    W_peel T0 T A B k_split R (sort3 k y₁ (T - k - y₁)) =
      R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k := by
  have hspec := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
  have hy_lt : y₁ < T - k - y₁ := (hspec.2.2.2.2.2 y₁ hy₁).1
  have hy_f := Finset.mem_filter.mp hy₁
  have hk_bad : k ∈ S_bad T0 T A B k_split := (Finset.mem_filter.mp hk).1
  have hy1_nbad : y₁ ∉ S_bad T0 T A B k_split := (Finset.mem_sdiff.mp hy_f.2.1).2
  have hy2_nbad : T - k - y₁ ∉ S_bad T0 T A B k_split := (Finset.mem_sdiff.mp hy_f.2.2).2
  set y₂ := T - k - y₁
  have hne : k ≠ y₁ ∧ k ≠ y₂ ∧ y₁ ≠ y₂ :=
    ⟨fun h => hy1_nbad (by rwa [← h]), fun h => hy2_nbad (by rwa [← h]), hy_lt.ne⟩
  have hcase : ∀ (a b fin : ℕ), sort3 k y₁ y₂ = ([a, b], fin) →
      (if a ∈ S_bad T0 T A B k_split then a else if b ∈ S_bad T0 T A B k_split then b else fin) = k ∧
      (if a ∈ S_bad T0 T A B k_split then min b fin else if b ∈ S_bad T0 T A B k_split then min a fin else min a b) = y₁ := by
    intro a b fin h
    unfold sort3 at h
    split_ifs at h <;> simp only [Prod.mk.injEq, List.cons.injEq, and_true] at h <;>
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ <;>
      simp [hk_bad, hy1_nbad, hy2_nbad, min_eq_left hy_lt.le, min_eq_right hy_lt.le]
  rcases hsort_eq : sort3 k y₁ y₂ with ⟨mid, fin⟩
  have hlen : mid.length = 2 := by
    have := (sort3_spec hne.1 hne.2.1 hne.2.2).1
    rwa [hsort_eq] at this
  rcases mid with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · have ⟨hk_rec, hy_rec⟩ := hcase a b fin hsort_eq
    unfold W_peel
    dsimp only
    rw [hk_rec, hy_rec, ← hsort_eq]
    dsimp only [y₂]
    simp only [hk, hy₁, and_self, ↓reduceIte]
  · simp at hlen

/-- Injectivity of `(k, y₁) ↦ sort3 k y₁ (T - k - y₁)` on `S_rem.sigma Y_set`. -/
lemma sort3_inj_on_sigma {T0 T A B k_split : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    {p1 p2 : Σ _ : ℕ, ℕ}
    (hp1 : p1 ∈ (S_rem T0 T A B k_split).sigma (fun k => Y_set T0 T A B k_split k))
    (hp2 : p2 ∈ (S_rem T0 T A B k_split).sigma (fun k => Y_set T0 T A B k_split k))
    (heq : sort3 p1.1 p1.2 (T - p1.1 - p1.2) = sort3 p2.1 p2.2 (T - p2.1 - p2.2)) :
    p1 = p2 := by
  rcases p1 with ⟨k1, y1⟩
  rcases p2 with ⟨k2, y2⟩
  rw [Finset.mem_sigma] at hp1 hp2
  have h1 := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hp1.1
  have h2 := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hp2.1
  have hlt1 : y1 < T - k1 - y1 := (h1.2.2.2.2.2 y1 hp1.2).1
  have hlt2 : y2 < T - k2 - y2 := (h2.2.2.2.2.2 y2 hp2.2).1
  have hk1_bad : k1 ∈ S_bad T0 T A B k_split := (Finset.mem_filter.mp hp1.1).1
  have hk2_bad : k2 ∈ S_bad T0 T A B k_split := (Finset.mem_filter.mp hp2.1).1
  have hy1_nbad : y1 ∉ S_bad T0 T A B k_split := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp1.2).2.1).2
  have hz1_nbad : T - k1 - y1 ∉ S_bad T0 T A B k_split := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp1.2).2.2).2
  have hy2_nbad : y2 ∉ S_bad T0 T A B k_split := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp2.2).2.1).2
  have hz2_nbad : T - k2 - y2 ∉ S_bad T0 T A B k_split := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp2.2).2.2).2
  have hne1 : k1 ≠ y1 ∧ k1 ≠ T - k1 - y1 ∧ y1 ≠ T - k1 - y1 :=
    ⟨fun h => hy1_nbad (h ▸ hk1_bad), fun h => hz1_nbad (h ▸ hk1_bad), hlt1.ne⟩
  have hne2 : k2 ≠ y2 ∧ k2 ≠ T - k2 - y2 ∧ y2 ≠ T - k2 - y2 :=
    ⟨fun h => hy2_nbad (h ▸ hk2_bad), fun h => hz2_nbad (h ▸ hk2_bad), hlt2.ne⟩
  have hs1 := sort3_spec hne1.1 hne1.2.1 hne1.2.2
  have hs2 := sort3_spec hne2.1 hne2.2.1 hne2.2.2
  have hcnt : ∀ x,
      (if x = k1 then 1 else 0) + (if x = y1 then 1 else 0) + (if x = T - k1 - y1 then 1 else 0) =
      (if x = k2 then 1 else 0) + (if x = y2 then 1 else 0) + (if x = T - k2 - y2 then 1 else 0) := by
    intro x
    rw [← hs1.2.2.2.2 x, ← hs2.2.2.2.2 x, heq]
  have hk_eq : k1 = k2 := by
    have := hcnt k1
    by_contra hne
    have h1' : k1 ≠ y2 := fun h => hy2_nbad (h ▸ hk1_bad)
    have h2' : k1 ≠ T - k2 - y2 := fun h => hz2_nbad (h ▸ hk1_bad)
    simp only [↓reduceIte, hne, h1', h2'] at this
    omega
  subst hk_eq
  have hy_eq : y1 = y2 := by
    have h_at_y1 := hcnt y1
    have h_at_y2 := hcnt y2
    have : y1 = y2 ∨ y1 = T - k1 - y2 := by
      by_contra hnot; push Not at hnot
      simp only [hne1.1.symm, ↓reduceIte, hnot.1, hnot.2] at h_at_y1
      omega
    rcases this with rfl | hswap
    · rfl
    · have : y2 = y1 ∨ y2 = T - k1 - y1 := by
        by_contra hnot; push Not at hnot
        simp only [hne2.1.symm, ↓reduceIte, hnot.1, hnot.2] at h_at_y2
        omega
      omega
  subst hy_eq
  rfl

/-- Every `k ∈ S_bad` outside `S_end_lo` satisfies `T - k ≤ 66 * T0 / 100`. -/
lemma S_bad_not_end_lo_S_le {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hk : k ∈ S_bad T0 T A B k_split) (hnotlo : ¬ k < peelA0 T0 + 2) :
    T - k ≤ 66 * T0 / 100 := by
  simp only [S_bad, Finset.mem_inter, Finset.mem_union, Finset.mem_image] at hk
  rcases hk.1 with hraw | ⟨m, hm, hmk⟩
  · simp only [S_bad_raw, S_trans, S_end_lo, S_end_hi, S_mid_pt,
      Finset.mem_inter, Finset.mem_union, Finset.mem_Icc, Finset.mem_filter] at hraw
    rcases hraw.1 with ((htr | hlo) | hhi) | hmid
    · omega
    · exact absurd hlo.2 hnotlo
    · dsimp only [peelB0] at hhi; omega
    · split_ifs at hmid with hd
      · simp only [Finset.mem_singleton] at hmid; omega
      · simp at hmid
  · simp only [S_bad_raw, S_trans, S_end_lo, S_end_hi, S_mid_pt,
      Finset.mem_inter, Finset.mem_union, Finset.mem_Icc, Finset.mem_filter] at hm
    have hmB : m ≤ B := hm.2.2
    have hTk_eq : T - k = m := by omega
    rw [hTk_eq]
    rcases hm.1 with ((htr | hlo) | hhi) | hmid
    · omega
    · exfalso
      have hkB : k ≤ B := (Finset.mem_Icc.mp hk.2).2
      dsimp only [peelA0] at hlo
      omega
    · dsimp only [peelB0] at hhi; omega
    · split_ifs at hmid with hd
      · simp only [Finset.mem_singleton] at hmid; omega
      · simp at hmid

/-- Universal lower bound `34 / 100 ≤ Z_val` for every `k ∈ S_rem`. -/
lemma Z_val_ge_34 {T0 T A B k_split k : ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hk : k ∈ S_rem T0 T A B k_split) :
    (34 : ℝ) / 100 ≤ Z_val T0 T A B k_split k := by
  by_cases hklo : k < peelA0 T0 + 2
  · have := (Z_val_end_lo_bounds hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hk hklo).2.2.2
    linarith
  · by_cases hstd : T / 3 + T0 / 100 < k ∨ 3 * k + 1 ≤ T
    · have hS_lo : 22 * T0 / 100 - 20 ≤ T - k := by
        have := (Finset.mem_filter.mp hk).2; omega
      have hS_hi : T - k ≤ 66 * T0 / 100 :=
        S_bad_not_end_lo_S_le hT0 hT_lo hT_hi hB_lo hB_hi hks_lo hks_hi
          (Finset.mem_filter.mp hk).1 hklo
      exact Z_val_ge_of_S_band hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk hstd (p := 22)
        (by omega) hS_lo hS_hi (by norm_num) (by norm_num)
    · push Not at hstd
      have hkle : k ≤ T / 3 + T0 / 100 := hstd.1
      have h3k : T ≤ 3 * k := by omega
      have hbase := Z_val_ge_base hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
      set S := T - k
      set lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
      set hi := if k ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * k - 1) else (S - 1) / 2
      set a := S - hi
      set b := S - lo
      have hhi_eq : hi = T - 2 * k - 1 := by
        dsimp only [hi]
        rw [ite_eq_left hkle]
        exact Nat.min_eq_right (by dsimp only [S]; omega)
      have ha_eq : a = k + 1 := by dsimp only [a, S]; rw [hhi_eq]; omega
      have hlo_eq : lo = peelA0 T0 + 2 := by
        dsimp only [lo, S, peelA0, peelB0]; omega
      have hb_eq : b = T - k - (peelA0 T0 + 2) := by dsimp only [b, S]; rw [hlo_eq]
      have ha_pos : 1 ≤ a := by rw [ha_eq]; omega
      have hab : a ≤ b := by rw [ha_eq, hb_eq]; dsimp only [peelA0]; omega
      have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
      have hTR_lo : 75 * (T0 : ℝ) / 100 - 1 ≤ (T : ℝ) := by
        have : 75 * T0 ≤ T * 100 + 99 := by omega
        have hR : 75 * (T0 : ℝ) ≤ (T : ℝ) * 100 + 99 := by exact_mod_cast this
        linarith
      have hA0R_ge : 6 * (T0 : ℝ) / 100 - 1 ≤ (peelA0 T0 : ℝ) := by
        have : 6 * T0 ≤ peelA0 T0 * 100 + 99 := by dsimp only [peelA0]; omega
        have hR : 6 * (T0 : ℝ) ≤ (peelA0 T0 : ℝ) * 100 + 99 := by exact_mod_cast this
        linarith
      have hA0R_le : (peelA0 T0 : ℝ) ≤ 6 * (T0 : ℝ) / 100 := by
        have : peelA0 T0 * 100 ≤ 6 * T0 := by dsimp only [peelA0]; omega
        have hR : (peelA0 T0 : ℝ) * 100 ≤ 6 * (T0 : ℝ) := by exact_mod_cast this
        linarith
      have hkR_hi : (k : ℝ) ≤ (T : ℝ) / 3 + (T0 : ℝ) / 100 := by
        have : 300 * k ≤ 100 * T + 3 * T0 := by omega
        have hR : 300 * (k : ℝ) ≤ 100 * (T : ℝ) + 3 * (T0 : ℝ) := by exact_mod_cast this
        linarith
      have haR_ge : 25 * (T0 : ℝ) / 100 ≤ (a : ℝ) := by
        have : 25 * T0 ≤ a * 100 := by rw [ha_eq]; omega
        have hR : 25 * (T0 : ℝ) ≤ (a : ℝ) * 100 := by exact_mod_cast this
        linarith
      have h80 : (80 : ℝ) / (a : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hab_sum : (a : ℝ) + (b : ℝ) ≤ (T : ℝ) - 6 * (T0 : ℝ) / 100 := by
        have hsumN : a + b + peelA0 T0 + 1 = T := by
          rw [ha_eq, hb_eq]; dsimp only [peelA0]; omega
        have hsumR : (a : ℝ) + (b : ℝ) + (peelA0 T0 : ℝ) + 1 = (T : ℝ) := by exact_mod_cast hsumN
        linarith
      have hba1 : ((b - a + 1 : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]
      have hba_ge : (T : ℝ) / 3 - 8 * (T0 : ℝ) / 100 - 4 ≤ (b : ℝ) - (a : ℝ) + 1 := by
        have h1 : b + 2 * k + peelA0 T0 + 2 = T + k := by
          rw [hb_eq]; dsimp only [peelA0]; omega
        have h1R : (b : ℝ) + 2 * (k : ℝ) + (peelA0 T0 : ℝ) + 2 = (T : ℝ) + (k : ℝ) := by
          exact_mod_cast h1
        have haR : (a : ℝ) = (k : ℝ) + 1 := by exact_mod_cast ha_eq
        linarith
      refine le_trans (harmonic_ratio_ge ha_pos ?_) hbase
      rw [hba1]
      have hden_nn : 0 ≤ (a : ℝ) + (b : ℝ) := by positivity
      have h1 : ((34 : ℝ) / 100 + (80 : ℝ) / (a : ℝ)) * ((a : ℝ) + (b : ℝ)) ≤
          ((35 : ℝ) / 100) * ((T : ℝ) - 6 * (T0 : ℝ) / 100) := by
        calc ((34 : ℝ) / 100 + (80 : ℝ) / (a : ℝ)) * ((a : ℝ) + (b : ℝ))
            ≤ ((35 : ℝ) / 100) * ((a : ℝ) + (b : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) hden_nn
          _ ≤ ((35 : ℝ) / 100) * ((T : ℝ) - 6 * (T0 : ℝ) / 100) :=
              mul_le_mul_of_nonneg_left hab_sum (by norm_num)
      linarith

/-- Symmetric pair bound: when both `a` and `T - a` lie in `S_rem \ S_end_lo` with
`a ∈ S_pair_lo`, the combined peeling density `R1 a / Z a + R1 (T - a) / Z (T - a)` is at most
`max (R a / Z a) (R (T - a) / Z (T - a))`. -/
lemma pair_f_sum_le {T0 T A B k_split a : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (ha_pair : a ∈ S_pair_lo T0 T A B k_split)
    (ha_rem : a ∈ S_rem T0 T A B k_split) (hTa_rem : T - a ∈ S_rem T0 T A B k_split)
    (ha_nlo : ¬ a < peelA0 T0 + 2) (hTa_nlo : ¬ T - a < peelA0 T0 + 2) :
    R1_val T0 T A B k_split R a / Z_val T0 T A B k_split a +
      R1_val T0 T A B k_split R (T - a) / Z_val T0 T A B k_split (T - a) ≤
    max (R a / Z_val T0 T A B k_split a) (R (T - a) / Z_val T0 T A B k_split (T - a)) := by
  have haf := Finset.mem_filter.mp ha_pair
  have hlt : a < T - a := haf.2.1
  have ha_Icc := (Finset.mem_inter.mp haf.1).2
  have hTa_Icc := (Finset.mem_inter.mp haf.2.2).2
  have hTTa : T - (T - a) = a := by omega
  have hTa_not : T - a ∉ S_pair_lo T0 T A B k_split := by
    intro hm; have := (Finset.mem_filter.mp hm).2.1; omega
  have hRa_nn : 0 ≤ R a := hR_nn a ha_Icc
  have hRTa_nn : 0 ≤ R (T - a) := hR_nn (T - a) hTa_Icc
  have hZa_lo : (34 : ℝ) / 100 ≤ Z_val T0 T A B k_split a :=
    Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi ha_rem
  have hZTa_lo : (34 : ℝ) / 100 ≤ Z_val T0 T A B k_split (T - a) :=
    Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hTa_rem
  have hZa_hi : Z_val T0 T A B k_split a ≤ 1 :=
    Z_val_le_one hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi ha_rem ha_nlo
  have hZTa_hi : Z_val T0 T A B k_split (T - a) ≤ 1 :=
    Z_val_le_one hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hTa_rem hTa_nlo
  have hZa_pos : 0 < Z_val T0 T A B k_split a := by linarith
  have hZTa_pos : 0 < Z_val T0 T A B k_split (T - a) := by linarith
  have hR1a : R1_val T0 T A B k_split R a = R a - pair_w T0 R a (T - a) := by
    unfold R1_val; rw [ite_eq_left ha_pair]
  have hR1Ta : R1_val T0 T A B k_split R (T - a) = R (T - a) - pair_w T0 R a (T - a) := by
    unfold R1_val; rw [ite_eq_right hTa_not, hTTa, ite_eq_left ha_pair]
  rw [hR1a, hR1Ta]
  by_cases ha22 : a < 22 * T0 / 100
  · have hpw : pair_w T0 R a (T - a) = min (R a) (R (T - a)) := by unfold pair_w; rw [ite_eq_left ha22]
    rw [hpw]
    rcases le_total (R a) (R (T - a)) with hle | hle
    · rw [min_eq_left hle, sub_self, zero_div, zero_add]
      have h1 : (R (T - a) - R a) / Z_val T0 T A B k_split (T - a) ≤
          R (T - a) / Z_val T0 T A B k_split (T - a) :=
        div_le_div_of_nonneg_right (by linarith) hZTa_pos.le
      exact le_trans h1 (le_max_right _ _)
    · rw [min_eq_right hle, sub_self, zero_div, add_zero]
      have h1 : (R a - R (T - a)) / Z_val T0 T A B k_split a ≤
          R a / Z_val T0 T A B k_split a :=
        div_le_div_of_nonneg_right (by linarith) hZa_pos.le
      exact le_trans h1 (le_max_left _ _)
  · have hpw : pair_w T0 R a (T - a) = ((9 : ℝ) / 10) * min (R a) (R (T - a)) := by
      unfold pair_w; rw [ite_eq_right ha22]
    rw [hpw]
    rcases le_total (R a) (R (T - a)) with hle | hle
    · rw [min_eq_left hle]
      have h1 : (R a - ((9 : ℝ) / 10) * R a) / Z_val T0 T A B k_split a ≤
          (((1 : ℝ) / 10) * R a) / ((34 : ℝ) / 100) := by
        have heq : R a - ((9 : ℝ) / 10) * R a = ((1 : ℝ) / 10) * R a := by ring
        rw [heq]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hZa_lo
      have h2 : (((9 : ℝ) / 10) * R a) / 1 ≤
          (((9 : ℝ) / 10) * R a) / Z_val T0 T A B k_split (T - a) :=
        div_le_div_of_nonneg_left (by positivity) hZTa_pos hZTa_hi
      have hsplit : (R (T - a) - ((9 : ℝ) / 10) * R a) / Z_val T0 T A B k_split (T - a) =
          R (T - a) / Z_val T0 T A B k_split (T - a) -
            (((9 : ℝ) / 10) * R a) / Z_val T0 T A B k_split (T - a) := sub_div _ _ _
      have hnet : (((1 : ℝ) / 10) * R a) / ((34 : ℝ) / 100) ≤ (((9 : ℝ) / 10) * R a) / 1 := by
        linarith
      have hle_Ta : (R a - ((9 : ℝ) / 10) * R a) / Z_val T0 T A B k_split a +
          (R (T - a) - ((9 : ℝ) / 10) * R a) / Z_val T0 T A B k_split (T - a) ≤
          R (T - a) / Z_val T0 T A B k_split (T - a) := by
        rw [hsplit]; linarith
      exact le_trans hle_Ta (le_max_right _ _)
    · rw [min_eq_right hle]
      have h1 : (R (T - a) - ((9 : ℝ) / 10) * R (T - a)) / Z_val T0 T A B k_split (T - a) ≤
          (((1 : ℝ) / 10) * R (T - a)) / ((34 : ℝ) / 100) := by
        have heq : R (T - a) - ((9 : ℝ) / 10) * R (T - a) = ((1 : ℝ) / 10) * R (T - a) := by ring
        rw [heq]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hZTa_lo
      have h2 : (((9 : ℝ) / 10) * R (T - a)) / 1 ≤
          (((9 : ℝ) / 10) * R (T - a)) / Z_val T0 T A B k_split a :=
        div_le_div_of_nonneg_left (by positivity) hZa_pos hZa_hi
      have hsplit : (R a - ((9 : ℝ) / 10) * R (T - a)) / Z_val T0 T A B k_split a =
          R a / Z_val T0 T A B k_split a -
            (((9 : ℝ) / 10) * R (T - a)) / Z_val T0 T A B k_split a := sub_div _ _ _
      have hnet : (((1 : ℝ) / 10) * R (T - a)) / ((34 : ℝ) / 100) ≤
          (((9 : ℝ) / 10) * R (T - a)) / 1 := by
        linarith
      have hle_a : (R a - ((9 : ℝ) / 10) * R (T - a)) / Z_val T0 T A B k_split a +
          (R (T - a) - ((9 : ℝ) / 10) * R (T - a)) / Z_val T0 T A B k_split (T - a) ≤
          R a / Z_val T0 T A B k_split a := by
        rw [hsplit]; linarith
      exact le_trans hle_a (le_max_left _ _)

/-- Exact evaluation of the peeling contribution at any `x ∈ Finset.Icc A B`. -/
lemma peel_contrib_eq {T0 T A B k_split x : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_ub : ∀ j ∈ Finset.Icc A B, (j : ℝ) * R j ≤ 102 / 100)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hx : x ∈ Finset.Icc A B) :
    (∑ t ∈ Ω_peel T0 T A B k_split,
        ((t.1.count x + (if t.2 = x then 1 else 0) : ℕ) : ℝ) * W_peel T0 T A B k_split R t) =
      if x ∈ S_bad T0 T A B k_split then R x
      else ∑ k ∈ S_rem T0 T A B k_split,
        ∑ y₁ ∈ Y_set T0 T A B k_split k,
          (if x = y₁ ∨ x = T - k - y₁ then
            R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k
          else 0) := by
  have hdisj : Disjoint (Ω_2 T0 T A B k_split) (Ω_3 T0 T A B k_split) := by
    rw [Finset.disjoint_left]
    intro t ht2 ht3
    rcases Finset.mem_image.mp ht2 with ⟨k, _, rfl⟩
    rcases Finset.mem_image.mp ht3 with ⟨p, hp, hpeq⟩
    rw [Finset.mem_sigma] at hp
    have hsp := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hp.1
    have hlt := (hsp.2.2.2.2.2 p.2 hp.2).1
    have hk_b := (Finset.mem_filter.mp hp.1).1
    have hy1_nb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp.2).2.1).2
    have hy2_nb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp.2).2.2).2
    have hlen := (sort3_spec (fun h => hy1_nb (by rwa [← h]))
      (fun h => hy2_nb (by rwa [← h])) hlt.ne).1
    rw [hpeq] at hlen
    simp at hlen
  rw [Ω_peel, Finset.sum_union hdisj]
  have hsum2 : (∑ t ∈ Ω_2 T0 T A B k_split,
        ((t.1.count x + (if t.2 = x then 1 else 0) : ℕ) : ℝ) * W_peel T0 T A B k_split R t) =
      if x ∈ S_pair_lo T0 T A B k_split then pair_w T0 R x (T - x)
      else if T - x ∈ S_pair_lo T0 T A B k_split then pair_w T0 R (T - x) x
      else 0 := by
    rw [Ω_2, Finset.sum_image]
    · have hterm : ∀ k ∈ S_pair_lo T0 T A B k_split,
          ((([k].count x + (if T - k = x then 1 else 0) : ℕ) : ℝ) *
            W_peel T0 T A B k_split R ([k], T - k)) =
          (if k = x then pair_w T0 R k (T - k) else 0) +
          (if T - k = x then pair_w T0 R k (T - k) else 0) := by
        intro k hk
        have hlt : k < T - k := (Finset.mem_filter.mp hk).2.1
        have hw : W_peel T0 T A B k_split R ([k], T - k) = pair_w T0 R k (T - k) := by
          simp [W_peel, hk]
        rw [hw]
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        split_ifs with h1 h2
        · omega
        · simp
        · simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hA : (∑ k ∈ S_pair_lo T0 T A B k_split, if k = x then pair_w T0 R k (T - k) else 0) =
          if x ∈ S_pair_lo T0 T A B k_split then pair_w T0 R x (T - x) else 0 := by
        rw [Finset.sum_ite_eq']
      have hB : (∑ k ∈ S_pair_lo T0 T A B k_split, if T - k = x then pair_w T0 R k (T - k) else 0) =
          if T - x ∈ S_pair_lo T0 T A B k_split then pair_w T0 R (T - x) x else 0 := by
        have hxB : x ≤ B := (Finset.mem_Icc.mp hx).2
        have hTTx : T - (T - x) = x := by omega
        have hiff : ∀ k ∈ S_pair_lo T0 T A B k_split, (T - k = x) ↔ (k = T - x) := by
          intro k hk
          have hkB : k ≤ B := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hk).1).2).2
          omega
        rw [Finset.sum_congr rfl (fun k hk => by rw [if_congr (hiff k hk) rfl rfl])]
        rw [Finset.sum_ite_eq', hTTx]
      rw [hA, hB]
      by_cases hx1 : x ∈ S_pair_lo T0 T A B k_split
      · have hx2 : T - x ∉ S_pair_lo T0 T A B k_split := by
          intro hm
          have h1 := (Finset.mem_filter.mp hx1).2.1
          have h2 := (Finset.mem_filter.mp hm).2.1
          have hxB : x ≤ B := (Finset.mem_Icc.mp hx).2
          omega
        simp [hx1, hx2]
      · simp [hx1]
    · intro k1 _ k2 _ heq
      simp only [Prod.mk.injEq, List.cons.injEq, and_true] at heq
      exact heq.1
  have hsum3 : (∑ t ∈ Ω_3 T0 T A B k_split,
        ((t.1.count x + (if t.2 = x then 1 else 0) : ℕ) : ℝ) * W_peel T0 T A B k_split R t) =
      ∑ k ∈ S_rem T0 T A B k_split, ∑ y₁ ∈ Y_set T0 T A B k_split k,
        (((if x = k then 1 else 0) + (if x = y₁ then 1 else 0) + (if x = T - k - y₁ then 1 else 0) : ℕ) : ℝ) *
          (R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k) := by
    rw [Ω_3, Finset.sum_image (fun p1 hp1 p2 hp2 h =>
      sort3_inj_on_sigma hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hp1 hp2 h), Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun y₁ hy₁ => ?_
    have hsp := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
    have hlt := (hsp.2.2.2.2.2 y₁ hy₁).1
    have hk_b := (Finset.mem_filter.mp hk).1
    have hy1_nb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₁).2.1).2
    have hy2_nb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₁).2.2).2
    have hs := (sort3_spec (fun h => hy1_nb (by rwa [← h]))
      (fun h => hy2_nb (by rwa [← h])) hlt.ne).2.2.2.2 x
    rw [hs, W_peel_on_sort3 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk hy₁]
  rw [hsum2, hsum3]
  by_cases hxbad : x ∈ S_bad T0 T A B k_split
  · rw [ite_eq_left hxbad]
    -- On `S_bad`, `x ≠ y₁` and `x ≠ T - k - y₁` for all `y₁ ∈ Y_set k`!
    have h3_eq : (∑ k ∈ S_rem T0 T A B k_split, ∑ y₁ ∈ Y_set T0 T A B k_split k,
        (((if x = k then 1 else 0) + (if x = y₁ then 1 else 0) + (if x = T - k - y₁ then 1 else 0) : ℕ) : ℝ) *
          (R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k)) =
        R1_val T0 T A B k_split R x := by
      have hinner : ∀ k ∈ S_rem T0 T A B k_split,
          (∑ y₁ ∈ Y_set T0 T A B k_split k,
            (((if x = k then 1 else 0) + (if x = y₁ then 1 else 0) + (if x = T - k - y₁ then 1 else 0) : ℕ) : ℝ) *
              (R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k)) =
          if k = x then R1_val T0 T A B k_split R k else 0 := by
        intro k hk
        have hpt : ∀ y₁ ∈ Y_set T0 T A B k_split k,
            (((if x = k then 1 else 0) + (if x = y₁ then 1 else 0) + (if x = T - k - y₁ then 1 else 0) : ℕ) : ℝ) *
              (R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k) =
            if k = x then R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k else 0 := by
          intro y₁ hy₁
          have h1 : x ≠ y₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₁).2.1).2 (h ▸ hxbad)
          have h2 : x ≠ T - k - y₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₁).2.2).2 (h ▸ hxbad)
          simp only [h1, h2, ↓reduceIte, add_zero]
          by_cases hkx : k = x
          · subst hkx; simp
          · have hxk : x ≠ k := Ne.symm hkx
            simp [hkx, hxk]
        rw [Finset.sum_congr rfl hpt]
        by_cases hkx : k = x
        · simp only [hkx, ↓reduceIte]
          rw [← Finset.sum_div, ← Finset.mul_sum]
          have hZpos : 0 < Z_val T0 T A B k_split x := by
            have := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi (hkx ▸ hk)
            linarith
          change R1_val T0 T A B k_split R x * Z_val T0 T A B k_split x / Z_val T0 T A B k_split x = _
          exact mul_div_cancel_right₀ _ hZpos.ne'
        · simp [hkx]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      by_cases hxrem : x ∈ S_rem T0 T A B k_split
      · simp [hxrem]
      · simp only [hxrem, ↓reduceIte]
        have hlt22 : T - x < 22 * T0 / 100 := by
          simp only [S_rem, Finset.mem_filter, hxbad, true_and, not_le] at hxrem
          exact hxrem
        exact (R1_val_zero_of_lt_22 hT0 hT_lo hT_hi hA_lo hA_hi hB_hi hks_lo hks_hi
          hR_ub hR_band1 hxbad hlt22).symm
    rw [h3_eq]
    unfold R1_val
    split_ifs <;> ring
  · rw [ite_eq_right hxbad]
    have hx_not1 : x ∉ S_pair_lo T0 T A B k_split := fun hm => hxbad (Finset.mem_filter.mp hm).1
    have hx_not2 : T - x ∉ S_pair_lo T0 T A B k_split := by
      intro hm
      have hbad2 := (Finset.mem_filter.mp hm).2.2
      have hxB : x ≤ B := (Finset.mem_Icc.mp hx).2
      have hTTx : T - (T - x) = x := by omega
      rw [hTTx] at hbad2
      exact hxbad hbad2
    rw [ite_eq_right hx_not1, ite_eq_right hx_not2, zero_add]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun y₁ hy₁ => ?_
    have hsp := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
    have hlt := (hsp.2.2.2.2.2 y₁ hy₁).1
    have hxk : x ≠ k := fun h => hxbad (h ▸ (Finset.mem_filter.mp hk).1)
    simp only [hxk, ↓reduceIte, zero_add]
    by_cases h1 : x = y₁
    · have h2 : x ≠ T - k - y₁ := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]
      norm_num
    · by_cases h2 : x = T - k - y₁
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
        norm_num
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto)]
        norm_num


/-! ### Section 6: Tuple Validity, Weight Bounds, Shift Bounds on `U_good`, and Main Theorem -/

/-- Every tuple in `Ω_peel` has length `r ∈ {2, 3}`, strict-max ordering, finishing shell
`fin ≥ ⌊0.25 T0⌋`, exact sum `T`, and weight `0 ≤ W_peel t ≤ 600 * T0 ^ (-(t.1.length : ℤ))`. -/
lemma peel_tuples_valid_and_weights {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_ub : ∀ j ∈ Finset.Icc A B, (j : ℝ) * R j ≤ 102 / 100)
    {t : List ℕ × ℕ} (ht : t ∈ Ω_peel T0 T A B k_split) :
    (t.1.length = 1 ∨ t.1.length = 2) ∧
    (∀ s ∈ t.1, A ≤ s ∧ s < t.2) ∧
    (A ≤ t.2 ∧ t.2 ≤ B) ∧
    25 * T0 / 100 ≤ t.2 ∧
    t.1.sum + t.2 = T ∧
    0 ≤ W_peel T0 T A B k_split R t ∧
    W_peel T0 T A B k_split R t ≤ 600 * (T0 : ℝ) ^ (-(t.1.length : ℤ)) := by
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  rw [Ω_peel, Finset.mem_union] at ht
  rcases ht with ht2 | ht3
  · rcases Finset.mem_image.mp ht2 with ⟨k, hk, rfl⟩
    have hkf := Finset.mem_filter.mp hk
    have hk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hkf.1).2
    have hTk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hkf.2.2).2
    have hlt : k < T - k := hkf.2.1
    have hw : W_peel T0 T A B k_split R ([k], T - k) = pair_w T0 R k (T - k) := by
      simp [W_peel, hk]
    have hpw := pair_w_nonneg_le (T0 := T0) (R := R) (k1 := k) (k2 := T - k)
      (hR_nn k (Finset.mem_Icc.mpr hk_Icc)) (hR_nn (T - k) (Finset.mem_Icc.mpr hTk_Icc))
    refine ⟨Or.inl rfl, ?_, hTk_Icc, by omega, by simp; omega, ?_, ?_⟩
    · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; exact ⟨hk_Icc.1, hlt⟩
    · rw [hw]; exact hpw.1
    · rw [hw]
      have hmin : pair_w T0 R k (T - k) ≤ R (T - k) := le_trans hpw.2 (min_le_right _ _)
      have hub : ((T - k : ℕ) : ℝ) * R (T - k) ≤ 102 / 100 :=
        hR_ub (T - k) (Finset.mem_Icc.mpr hTk_Icc)
      have hTkR : 37 * (T0 : ℝ) / 100 ≤ ((T - k : ℕ) : ℝ) := by
        have : 37 * T0 ≤ (T - k) * 100 := by omega
        have hR : 37 * (T0 : ℝ) ≤ ((T - k : ℕ) : ℝ) * 100 := by exact_mod_cast this
        linarith
      have hRTk_nn : 0 ≤ R (T - k) := hR_nn (T - k) (Finset.mem_Icc.mpr hTk_Icc)
      have hle : R (T - k) ≤ 600 / (T0 : ℝ) := by
        rw [le_div_iff₀ hT0_pos]
        have hmul : (37 * (T0 : ℝ) / 100) * R (T - k) ≤ ((T - k : ℕ) : ℝ) * R (T - k) :=
          mul_le_mul_of_nonneg_right hTkR hRTk_nn
        linarith
      have hzpow : (600 : ℝ) * (T0 : ℝ) ^ (-((([k] : List ℕ).length : ℤ))) = 600 / (T0 : ℝ) := by
        simp [div_eq_mul_inv]
      linarith
  · rcases Finset.mem_image.mp ht3 with ⟨p, hp, rfl⟩
    rcases p with ⟨k, y₁⟩
    rw [Finset.mem_sigma] at hp
    rcases hp with ⟨hk, hy₁⟩
    dsimp only at hk hy₁
    set y₂ := T - k - y₁
    have hsp := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
    have hy_lt : y₁ < y₂ := (hsp.2.2.2.2.2 y₁ hy₁).1
    have hk_bad : k ∈ S_bad T0 T A B k_split := (Finset.mem_filter.mp hk).1
    have hk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hk_bad).2
    have hy_f := Finset.mem_filter.mp hy₁
    have hy1_U := Finset.mem_sdiff.mp hy_f.2.1
    have hy2_U := Finset.mem_sdiff.mp hy_f.2.2
    have hy1_Icc := Finset.mem_Icc.mp hy1_U.1
    have hy2_Icc := Finset.mem_Icc.mp hy2_U.1
    have hne : k ≠ y₁ ∧ k ≠ y₂ ∧ y₁ ≠ y₂ :=
      ⟨fun h => hy1_U.2 (by rwa [← h]), fun h => hy2_U.2 (by change y₂ ∈ _; rwa [← h]), hy_lt.ne⟩
    have hss := sort3_spec hne.1 hne.2.1 hne.2.2
    have hsum_T : k + y₁ + y₂ = T := by
      have hy_hi := (Finset.mem_Icc.mp hy_f.1).2
      dsimp only [y₂] at hy_lt ⊢
      omega
    have hmem_triple : ∀ z, z ∈ (sort3 k y₁ y₂).1 ∨ z = (sort3 k y₁ y₂).2 →
        z = k ∨ z = y₁ ∨ z = y₂ := by
      intro z hz
      have hcnt := hss.2.2.2.2 z
      have hpos : 0 < (sort3 k y₁ y₂).1.count z + (if (sort3 k y₁ y₂).2 = z then 1 else 0) := by
        rcases hz with h1 | h2
        · have : 0 < (sort3 k y₁ y₂).1.count z := List.count_pos_iff.mpr h1
          omega
        · rw [ite_eq_left h2.symm]; omega
      by_contra hnot
      push Not at hnot
      simp only [hnot.1, hnot.2.1, hnot.2.2, ↓reduceIte] at hcnt
      omega
    have hfin_Icc : A ≤ (sort3 k y₁ y₂).2 ∧ (sort3 k y₁ y₂).2 ≤ B := by
      rcases hmem_triple (sort3 k y₁ y₂).2 (Or.inr rfl) with h | h | h <;> rw [h]
      · exact hk_Icc
      · exact hy1_Icc
      · exact hy2_Icc
    have hfin_ge25 : 25 * T0 / 100 ≤ (sort3 k y₁ y₂).2 := by
      have hmax := hss.2.2.2.1
      omega
    have hw := W_peel_on_sort3 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi (R := R) hk hy₁
    have hR1 := R1_val_nonneg_le hR_nn hk_bad
    have hZ34 : (34 : ℝ) / 100 ≤ Z_val T0 T A B k_split k :=
      Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hk
    have hphi_nn : 0 ≤ phi T0 T k_split k y₁ := by
      unfold phi
      refine div_nonneg ?_ (by positivity)
      split_ifs <;> norm_num
    refine ⟨Or.inr hss.1, ?_, hfin_Icc, hfin_ge25, by rw [hss.2.2.1, hsum_T], ?_, ?_⟩
    · intro s hs
      refine ⟨?_, hss.2.1 s hs⟩
      rcases hmem_triple s (Or.inl hs) with h | h | h <;> rw [h]
      · exact hk_Icc.1
      · exact hy1_Icc.1
      · exact hy2_Icc.1
    · rw [hw]
      exact div_nonneg (mul_nonneg hR1.1 hphi_nn) (by linarith)
    · rw [hw, hss.1]
      change _ ≤ (600 : ℝ) * (T0 : ℝ) ^ (-(2 : ℤ))
      have hzpow : (600 : ℝ) * (T0 : ℝ) ^ (-(2 : ℤ)) = 600 / ((T0 : ℝ) ^ 2) := by
        rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
      rw [hzpow]
      have hRk_ub : R k ≤ 18 / (T0 : ℝ) := by
        have hkR : 599 * (T0 : ℝ) / 10000 ≤ (k : ℝ) := by
          have : 599 * T0 ≤ k * 10000 := by omega
          have hR : 599 * (T0 : ℝ) ≤ (k : ℝ) * 10000 := by exact_mod_cast this
          linarith
        have hRk_nn : 0 ≤ R k := hR_nn k (Finset.mem_Icc.mpr hk_Icc)
        have hub := hR_ub k (Finset.mem_Icc.mpr hk_Icc)
        rw [le_div_iff₀ hT0_pos]
        have hmul := mul_le_mul_of_nonneg_right hkR hRk_nn
        linarith
      have hphi_ub : phi T0 T k_split k y₁ ≤ 10 / (T0 : ℝ) := by
        have hS_ge : 22 * T0 / 100 ≤ T - k := (Finset.mem_filter.mp hk).2
        by_cases hklo : k < peelA0 T0 + 2
        · have hy2_ge : 34 * (T0 : ℝ) / 100 ≤ (y₂ : ℝ) := by
            have : 34 * T0 ≤ y₂ * 100 := by dsimp only [y₂, peelA0] at hklo ⊢; omega
            have hR : 34 * (T0 : ℝ) ≤ (y₂ : ℝ) * 100 := by exact_mod_cast this
            linarith
          have hy2_pos : (0 : ℝ) < (y₂ : ℝ) := by linarith
          have hnum : (if 88 * T0 / 100 < T ∧ k < peelA0 T0 + 2 ∧
              T - (k_split - 2) - (peelA0 T0 + 2) < y₂ then (4 : ℝ) / 3 else 1) ≤ 4 / 3 := by
            split_ifs <;> norm_num
          change (if 88 * T0 / 100 < T ∧ k < peelA0 T0 + 2 ∧
              T - (k_split - 2) - (peelA0 T0 + 2) < y₂ then (4 : ℝ) / 3 else 1) / (y₂ : ℝ) ≤
            10 / (T0 : ℝ)
          rw [div_le_div_iff₀ hy2_pos hT0_pos]
          have := mul_le_mul_of_nonneg_right hnum hT0_pos.le
          linarith
        · have hy2_ge : 11 * (T0 : ℝ) / 100 ≤ (y₂ : ℝ) := by
            have : 11 * T0 ≤ y₂ * 100 := by dsimp only [y₂]; omega
            have hR : 11 * (T0 : ℝ) ≤ (y₂ : ℝ) * 100 := by exact_mod_cast this
            linarith
          have hy2_pos : (0 : ℝ) < (y₂ : ℝ) := by linarith
          change (if 88 * T0 / 100 < T ∧ k < peelA0 T0 + 2 ∧
              T - (k_split - 2) - (peelA0 T0 + 2) < y₂ then (4 : ℝ) / 3 else 1) / (y₂ : ℝ) ≤
            10 / (T0 : ℝ)
          have hfalse : ¬ (88 * T0 / 100 < T ∧ k < peelA0 T0 + 2 ∧
              T - (k_split - 2) - (peelA0 T0 + 2) < y₂) := fun h => hklo h.2.1
          rw [ite_eq_right hfalse, div_le_div_iff₀ hy2_pos hT0_pos]
          linarith
      have hnum_le : R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ ≤
          (18 / (T0 : ℝ)) * (10 / (T0 : ℝ)) :=
        mul_le_mul (le_trans hR1.2 hRk_ub) hphi_ub hphi_nn (by positivity)
      have hdiv_le : R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ /
          Z_val T0 T A B k_split k ≤
          ((18 / (T0 : ℝ)) * (10 / (T0 : ℝ))) / ((34 : ℝ) / 100) := by
        refine div_le_div₀ (by positivity) hnum_le (by norm_num) hZ34
      have hsimp : ((18 / (T0 : ℝ)) * (10 / (T0 : ℝ))) / ((34 : ℝ) / 100) ≤
          600 / (T0 : ℝ) ^ 2 := by
        have hT0sq : (0 : ℝ) < (T0 : ℝ) ^ 2 := by positivity
        rw [div_le_div_iff₀ (by norm_num) hT0sq]
        have heq : (18 / (T0 : ℝ)) * (10 / (T0 : ℝ)) * (T0 : ℝ) ^ 2 = 180 := by
          field_simp; norm_num
        rw [heq]; norm_num
      linarith

/-- Arithmetic helper for the Reg 1 boost check: `4 * y₁ ≤ 3 * y₂` when `y₂ > C_cut`. -/
lemma peel_4y1_le_3y2 {T0 T A k_split k y₁ y₂ : ℕ}
    (hT0 : 50000 ≤ T0) (hT88 : 88 * T0 / 100 < T)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hk_ge : A ≤ k) (hC_lt : T - (k_split - 2) - (6 * T0 / 100 + 2) < y₂)
    (hy_sum : y₁ + y₂ = T - k) :
    4 * y₁ ≤ 3 * y₂ := by
  omega

/-- Pointwise single-hit bound on the inner sum over `Y_set k` at any `x ∈ U_good`. -/
lemma peel_inner_x_bound {T0 T A B k_split k x : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hk : k ∈ S_rem T0 T A B k_split) :
    let inner := ∑ y₁ ∈ Y_set T0 T A B k_split k,
      if x = y₁ ∨ x = T - k - y₁ then
        R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k
      else 0
    let C_cut := T - (k_split - 2) - (peelA0 T0 + 2)
    0 ≤ inner ∧
    ((T ≤ 88 * T0 / 100 ∨ x ≤ C_cut) →
      (x : ℝ) * inner ≤ R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k) ∧
    (88 * T0 / 100 < T ∧ C_cut < x →
      (x : ℝ) * inner ≤
        (if k < peelA0 T0 + 2 then (4 : ℝ) / 3 else if k < k_split - 2 then 1 else 0) *
          (R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k)) := by
  intro inner C_cut
  have hsp := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk
  have hk_bad : k ∈ S_bad T0 T A B k_split := (Finset.mem_filter.mp hk).1
  have hk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hk_bad).2
  have hR1 := R1_val_nonneg_le hR_nn hk_bad
  have hZ34 : (34 : ℝ) / 100 ≤ Z_val T0 T A B k_split k :=
    Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hk
  have hZpos : 0 < Z_val T0 T A B k_split k := by linarith
  have hterm_nn : ∀ y₁ ∈ Y_set T0 T A B k_split k,
      0 ≤ (if x = y₁ ∨ x = T - k - y₁ then
        R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k
      else 0) := by
    intro y₁ _
    split_ifs
    · refine div_nonneg (mul_nonneg hR1.1 ?_) hZpos.le
      unfold phi; refine div_nonneg ?_ (by positivity); split_ifs <;> norm_num
    · exact le_rfl
  have hinner_nn : 0 ≤ inner := Finset.sum_nonneg hterm_nn
  have hratio_nn : 0 ≤ R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k :=
    div_nonneg hR1.1 hZpos.le
  -- Unique hit lemma: at most one `y₁ ∈ Y_set k` satisfies `x = y₁ ∨ x = T - k - y₁`.
  have huniq : ∀ y1 ∈ Y_set T0 T A B k_split k, ∀ y2 ∈ Y_set T0 T A B k_split k,
      (x = y1 ∨ x = T - k - y1) → (x = y2 ∨ x = T - k - y2) → y1 = y2 := by
    intro y1 hy1 y2 hy2 h1 h2
    have hlt1 : y1 < T - k - y1 := (hsp.2.2.2.2.2 y1 hy1).1
    have hlt2 : y2 < T - k - y2 := (hsp.2.2.2.2.2 y2 hy2).1
    rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2 <;> omega
  refine ⟨hinner_nn, ?_, ?_⟩
  · intro hreg1
    by_cases hex : ∃ y₁ ∈ Y_set T0 T A B k_split k, x = y₁ ∨ x = T - k - y₁
    · rcases hex with ⟨y₁, hy₁, hhit⟩
      have hsum_eq : inner =
          R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k := by
        dsimp only [inner]
        rw [Finset.sum_eq_single_of_mem y₁ hy₁]
        · rw [ite_eq_left hhit]
        · intro y₂ hy₂ hne
          rw [ite_eq_right]
          intro hhit2
          exact hne (huniq y₂ hy₂ y₁ hy₁ hhit2 hhit)
      rw [hsum_eq]
      have hlt : y₁ < T - k - y₁ := (hsp.2.2.2.2.2 y₁ hy₁).1
      set y₂ := T - k - y₁
      have hy2_pos : (0 : ℝ) < (y₂ : ℝ) := by
        have : 1 ≤ y₂ := by omega
        positivity
      have hxphi : (x : ℝ) * phi T0 T k_split k y₁ ≤ 1 := by
        change (x : ℝ) * ((if 88 * T0 / 100 < T ∧ k < peelA0 T0 + 2 ∧ C_cut < y₂
          then (4 : ℝ) / 3 else 1) / (y₂ : ℝ)) ≤ 1
        split_ifs with hboost
        · have hx_le_C : x ≤ C_cut := hreg1.resolve_left (by omega)
          have hx_eq_y1 : x = y₁ := by
            rcases hhit with rfl | h2
            · rfl
            · omega
          rw [hx_eq_y1]
          have h4y1 : 4 * y₁ ≤ 3 * y₂ :=
            peel_4y1_le_3y2 hT0 hboost.1 hA_lo hks_hi hk_Icc.1 hboost.2.2
              (by dsimp only [y₂]; omega)
          have h4y1R : 4 * (y₁ : ℝ) ≤ 3 * (y₂ : ℝ) := by exact_mod_cast h4y1
          rw [mul_div_assoc', div_le_one hy2_pos]
          linarith only [h4y1R]
        · have hx_le_y2 : x ≤ y₂ := by rcases hhit with rfl | rfl <;> omega
          have hxR : (x : ℝ) ≤ (y₂ : ℝ) := by exact_mod_cast hx_le_y2
          rw [mul_div_assoc', mul_one, div_le_one hy2_pos]
          exact hxR
      calc (x : ℝ) * (R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k)
          = ((x : ℝ) * phi T0 T k_split k y₁) *
              (R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k) := by ring
        _ ≤ 1 * (R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k) :=
            mul_le_mul_of_nonneg_right hxphi hratio_nn
        _ = R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k := one_mul _
    · push Not at hex
      have hzero : inner = 0 :=
        Finset.sum_eq_zero fun y₁ hy₁ => ite_eq_right (not_or.mpr (hex y₁ hy₁))
      rw [hzero, mul_zero]
      exact hratio_nn
  · intro ⟨hT88, hx_gt⟩
    by_cases hex : ∃ y₁ ∈ Y_set T0 T A B k_split k, x = y₁ ∨ x = T - k - y₁
    · rcases hex with ⟨y₁, hy₁, hhit⟩
      have hsum_eq : inner =
          R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k := by
        dsimp only [inner]
        rw [Finset.sum_eq_single_of_mem y₁ hy₁]
        · rw [ite_eq_left hhit]
        · intro y₂ hy₂ hne
          rw [ite_eq_right]
          intro hhit2
          exact hne (huniq y₂ hy₂ y₁ hy₁ hhit2 hhit)
      rw [hsum_eq]
      have hlt : y₁ < T - k - y₁ := (hsp.2.2.2.2.2 y₁ hy₁).1
      set y₂ := T - k - y₁
      have hy1_ge : peelA0 T0 + 2 ≤ y₁ := by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₁).1).1
        exact le_trans (le_max_left _ _) h1
      have hx_le_y2 : x ≤ y₂ := by rcases hhit with rfl | rfl <;> omega
      have hk_lt_ks : k < k_split - 2 := by
        dsimp only [y₂, C_cut] at hx_gt hx_le_y2 ⊢
        omega
      have hy2_pos : (0 : ℝ) < (y₂ : ℝ) := by
        have : 1 ≤ y₂ := by omega
        positivity
      have hxR : (x : ℝ) ≤ (y₂ : ℝ) := by exact_mod_cast hx_le_y2
      have hxphi : (x : ℝ) * phi T0 T k_split k y₁ ≤
          (if k < peelA0 T0 + 2 then (4 : ℝ) / 3 else if k < k_split - 2 then 1 else 0) := by
        change (x : ℝ) * ((if 88 * T0 / 100 < T ∧ k < peelA0 T0 + 2 ∧ C_cut < y₂
          then (4 : ℝ) / 3 else 1) / (y₂ : ℝ)) ≤ _
        by_cases hklo : k < peelA0 T0 + 2
        · rw [ite_eq_left hklo, ite_eq_left ⟨hT88, hklo, by omega⟩, mul_div_assoc', div_le_iff₀ hy2_pos]
          linarith
        · rw [ite_eq_right hklo, ite_eq_left hk_lt_ks, ite_eq_right (fun h => hklo h.2.1),
            mul_div_assoc', mul_one, div_le_one hy2_pos]
          exact hxR
      calc (x : ℝ) * (R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k)
          = ((x : ℝ) * phi T0 T k_split k y₁) *
              (R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hxphi hratio_nn
    · push Not at hex
      have hzero : inner = 0 :=
        Finset.sum_eq_zero fun y₁ hy₁ => ite_eq_right (not_or.mpr (hex y₁ hy₁))
      rw [hzero, mul_zero]
      refine mul_nonneg ?_ hratio_nn
      split_ifs <;> norm_num

/-- Upper bound `R k ≤ 158 / (10 * T0)` for `k ∈ S_end_lo`. -/
lemma R_end_lo_le {T0 A B k_split k : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hk : k ∈ S_end_lo T0 A B) :
    R k ≤ 158 / (10 * (T0 : ℝ)) := by
  rw [S_end_lo, Finset.mem_filter, Finset.mem_Icc] at hk
  have hk_b1 : k ∈ Finset.Icc A (k_split - 1) :=
    Finset.mem_Icc.mpr ⟨hk.1.1, by dsimp only [peelA0] at hk; omega⟩
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  have hkR_ge : 5994 * (T0 : ℝ) / 100000 ≤ (k : ℝ) := by
    have : 5994 * T0 ≤ k * 100000 := by omega
    have hR : 5994 * (T0 : ℝ) ≤ (k : ℝ) * 100000 := by exact_mod_cast this
    linarith
  have hu_ge : (5994 : ℝ) / 100000 ≤ (k : ℝ) / (T0 : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hT0_pos]; linarith
  have hu_lt : (k : ℝ) / (T0 : ℝ) < 1 := by
    rw [div_lt_one hT0_pos]
    have : k < T0 := by dsimp only [peelA0] at hk; omega
    exact_mod_cast this
  have hfrac : (637 : ℝ) / 10000 ≤ ((k : ℝ) / (T0 : ℝ)) / (1 - (k : ℝ) / (T0 : ℝ)) := by
    have h1 := div_one_sub_mono hu_ge hu_lt
    have h2 : (637 : ℝ) / 10000 ≤ (5994 / 100000 : ℝ) / (1 - 5994 / 100000) := by norm_num
    linarith
  have hb1 := (R_band1_upper_lower hk_b1 hR_band1).2
  have hkRk : (k : ℝ) * R k ≤ 946 / 1000 := by linarith
  have hRk_nn : 0 ≤ R k := hR_nn k (Finset.mem_Icc.mpr hk.1)
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hkR_ge hRk_nn
  linarith

/-- Two-sided bounds `1486 / (1000 * T0) ≤ R m ≤ 156 / (100 * T0)` for `m ∈ S_end_hi`. -/
lemma R_end_hi_bounds {T0 A B k_split m : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hm : m ∈ S_end_hi T0 A B) :
    1486 / (1000 * (T0 : ℝ)) ≤ R m ∧ R m ≤ 156 / (100 * (T0 : ℝ)) := by
  rw [S_end_hi, Finset.mem_filter, Finset.mem_Icc] at hm
  have hm_b2 : m ∈ Finset.Icc (k_split + 8) B :=
    Finset.mem_Icc.mpr ⟨by dsimp only [peelB0] at hm; omega, hm.1.2⟩
  have hb2 := R_band2_upper_lower hm_b2 hR_band2
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hmR_lo : 6499 * (T0 : ℝ) / 10000 ≤ (m : ℝ) := by
    have : 6499 * T0 ≤ m * 10000 := by dsimp only [peelB0] at hm; omega
    have hR : 6499 * (T0 : ℝ) ≤ (m : ℝ) * 10000 := by exact_mod_cast this
    linarith
  have hmR_hi : (m : ℝ) ≤ 6501 * (T0 : ℝ) / 10000 := by
    have : m * 10000 ≤ 6501 * T0 := by omega
    have hR : (m : ℝ) * 10000 ≤ 6501 * (T0 : ℝ) := by exact_mod_cast this
    linarith
  have hRm_nn : 0 ≤ R m := hR_nn m (Finset.mem_Icc.mpr hm.1)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hmR_hi hRm_nn
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hmR_lo hRm_nn
    linarith

/-- Residual subtraction bounds for a paired shell `a ∈ S_pair_lo`:
full cancellation when `a < 22 * T0 / 100`, and `(9 / 10)` cancellation otherwise. -/
lemma R1_pair_sub_le {T0 T A B k_split a : ℕ} {R : ℕ → ℝ}
    (ha : a ∈ S_pair_lo T0 T A B k_split) :
    (a < 22 * T0 / 100 →
      R1_val T0 T A B k_split R a ≤ max (R a - R (T - a)) 0 ∧
      R1_val T0 T A B k_split R (T - a) ≤ max (R (T - a) - R a) 0) ∧
    (0 ≤ R a → 0 ≤ R (T - a) →
      R1_val T0 T A B k_split R a ≤ max (R a - ((9 : ℝ) / 10) * R (T - a)) (((1 : ℝ) / 10) * R a) ∧
      R1_val T0 T A B k_split R (T - a) ≤
        max (R (T - a) - ((9 : ℝ) / 10) * R a) (((1 : ℝ) / 10) * R (T - a))) := by
  have haf := Finset.mem_filter.mp ha
  have hlt : a < T - a := haf.2.1
  have hTTa : T - (T - a) = a := by omega
  have hTa_not : T - a ∉ S_pair_lo T0 T A B k_split := by
    intro hm; have := (Finset.mem_filter.mp hm).2.1; omega
  have hR1a : R1_val T0 T A B k_split R a = R a - pair_w T0 R a (T - a) := by
    unfold R1_val; rw [ite_eq_left ha]
  have hR1Ta : R1_val T0 T A B k_split R (T - a) = R (T - a) - pair_w T0 R a (T - a) := by
    unfold R1_val; rw [ite_eq_right hTa_not, hTTa, ite_eq_left ha]
  constructor
  · intro ha22
    have hpw : pair_w T0 R a (T - a) = min (R a) (R (T - a)) := by unfold pair_w; rw [ite_eq_left ha22]
    rw [hR1a, hR1Ta, hpw]
    constructor
    · rcases le_total (R a) (R (T - a)) with hle | hle
      · rw [min_eq_left hle, sub_self]; exact le_max_right _ _
      · rw [min_eq_right hle]; exact le_max_left _ _
    · rcases le_total (R a) (R (T - a)) with hle | hle
      · rw [min_eq_left hle]; exact le_max_left _ _
      · rw [min_eq_right hle, sub_self]; exact le_max_right _ _
  · intro hRa hRTa
    have hm_nn : 0 ≤ min (R a) (R (T - a)) := le_min hRa hRTa
    have hpw_ge : ((9 : ℝ) / 10) * min (R a) (R (T - a)) ≤ pair_w T0 R a (T - a) := by
      unfold pair_w; split_ifs <;> linarith
    rw [hR1a, hR1Ta]
    constructor
    · rcases le_total (R a) (R (T - a)) with hle | hle
      · rw [min_eq_left hle] at hpw_ge
        exact le_trans (by linarith) (le_max_right _ _)
      · rw [min_eq_right hle] at hpw_ge
        exact le_trans (by linarith) (le_max_left _ _)
    · rcases le_total (R a) (R (T - a)) with hle | hle
      · rw [min_eq_left hle] at hpw_ge
        exact le_trans (by linarith) (le_max_left _ _)
      · rw [min_eq_right hle] at hpw_ge
        exact le_trans (by linarith) (le_max_right _ _)

/-- Sum bound over `G_lo = S_end_lo ∩ S_rem` across the 4 `T`-bands. -/
lemma sum_G_lo_le {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000)) :
    let G_lo := S_end_lo T0 A B ∩ S_rem T0 T A B k_split
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    (T ≤ 82 * T0 / 100 → ∑ k ∈ G_lo, f k ≤ 124 / (T0 : ℝ)) ∧
    (T ≤ 88 * T0 / 100 → ∑ k ∈ G_lo, f k ≤ 144 / (T0 : ℝ)) ∧
    (T ≤ 96 * T0 / 100 → ∑ k ∈ G_lo, f k ≤ 1542 / (10 * (T0 : ℝ))) ∧
    (∑ k ∈ G_lo, f k ≤ 18165 / (100 * (T0 : ℝ))) := by
  intro G_lo f
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  have hcard : G_lo.card ≤ 4 := by
    have hsub : G_lo ⊆ Finset.Icc (peelA0 T0 - 2) (peelA0 T0 + 1) := by
      intro k hk
      have hk1 := (Finset.mem_inter.mp hk).1
      rw [S_end_lo, Finset.mem_filter, Finset.mem_Icc] at hk1
      rw [Finset.mem_Icc]; dsimp only [peelA0] at hk1 ⊢; omega
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)
  have hsum_of : ∀ (cZ bound : ℝ), 0 < cZ → 4 * (158 / (10 * (T0 : ℝ))) / cZ ≤ bound →
      (∀ k ∈ G_lo, cZ ≤ Z_val T0 T A B k_split k) → ∑ k ∈ G_lo, f k ≤ bound := by
    intro cZ bound hcZ hbd hZ
    have hpt : ∀ k ∈ G_lo, f k ≤ (158 / (10 * (T0 : ℝ))) / cZ := by
      intro k hk
      have ⟨hk_lo, hk_rem⟩ := Finset.mem_inter.mp hk
      have hR1 := R1_val_nonneg_le hR_nn (Finset.mem_filter.mp hk_rem).1
      have hRk := R_end_lo_le hT0 hA_lo hks_lo hR_nn hR_band1 hk_lo
      exact div_le_div₀ (by positivity) (le_trans hR1.2 hRk) hcZ (hZ k hk)
    calc ∑ k ∈ G_lo, f k
        ≤ ∑ _k ∈ G_lo, (158 / (10 * (T0 : ℝ))) / cZ := Finset.sum_le_sum hpt
      _ = (G_lo.card : ℝ) * ((158 / (10 * (T0 : ℝ))) / cZ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * ((158 / (10 * (T0 : ℝ))) / cZ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 4 * (158 / (10 * (T0 : ℝ))) / cZ := by ring
      _ ≤ bound := hbd
  refine ⟨fun hT82 => ?_, fun hT88 => ?_, fun hT96 => ?_, ?_⟩
  · refine hsum_of (51 / 100) (124 / (T0 : ℝ)) (by norm_num) ?_ (fun k hk => ?_)
    · rw [div_le_div_iff₀ (by norm_num) hT0_pos]
      have : 4 * (158 / (10 * (T0 : ℝ))) * (T0 : ℝ) = 632 / 10 := by field_simp; ring
      rw [this]; norm_num
    · have ⟨hk_lo, hk_rem⟩ := Finset.mem_inter.mp hk
      exact (Z_val_end_lo_bounds hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hk_rem (Finset.mem_filter.mp hk_lo).2).1 hT82
  · refine hsum_of (44 / 100) (144 / (T0 : ℝ)) (by norm_num) ?_ (fun k hk => ?_)
    · rw [div_le_div_iff₀ (by norm_num) hT0_pos]
      have : 4 * (158 / (10 * (T0 : ℝ))) * (T0 : ℝ) = 632 / 10 := by field_simp; ring
      rw [this]; norm_num
    · have ⟨hk_lo, hk_rem⟩ := Finset.mem_inter.mp hk
      exact (Z_val_end_lo_bounds hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hk_rem (Finset.mem_filter.mp hk_lo).2).2.1 hT88
  · refine hsum_of (41 / 100) (1542 / (10 * (T0 : ℝ))) (by norm_num) ?_ (fun k hk => ?_)
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : 4 * (158 / (10 * (T0 : ℝ))) * (10 * (T0 : ℝ)) = 632 := by field_simp; ring
      rw [this]; norm_num
    · have ⟨hk_lo, hk_rem⟩ := Finset.mem_inter.mp hk
      exact (Z_val_end_lo_bounds hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hk_rem (Finset.mem_filter.mp hk_lo).2).2.2.1 hT96
  · refine hsum_of (348 / 1000) (18165 / (100 * (T0 : ℝ))) (by norm_num) ?_ (fun k hk => ?_)
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : 4 * (158 / (10 * (T0 : ℝ))) * (100 * (T0 : ℝ)) = 6320 := by field_simp; ring
      rw [this]; norm_num
    · have ⟨hk_lo, hk_rem⟩ := Finset.mem_inter.mp hk
      exact (Z_val_end_lo_bounds hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hk_rem (Finset.mem_filter.mp hk_lo).2).2.2.2

/-- Sum bound over `G_mid = S_mid_pt ∩ S_rem` across the `T`-bands. -/
lemma sum_G_mid_le {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000) :
    let G_mid := S_mid_pt T ∩ S_rem T0 T A B k_split
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    (∑ k ∈ G_mid, f k ≤ 56 / (10 * (T0 : ℝ))) ∧
    (88 * T0 / 100 < T → ∑ k ∈ G_mid, f k ≤ 45 / (10 * (T0 : ℝ))) ∧
    (96 * T0 / 100 < T → ∑ k ∈ G_mid, f k ≤ 4 / (T0 : ℝ)) := by
  intro G_mid f
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  have hcard : G_mid.card ≤ 1 := by
    have : (S_mid_pt T).card ≤ 1 := by unfold S_mid_pt; split_ifs <;> simp
    exact (Finset.card_le_card Finset.inter_subset_left).trans this
  have hbound : ∀ (p : ℕ) (cZ num bound : ℝ),
      37 ≤ p → p * T0 / 100 ≤ T / 2 →
      0 < cZ → 0 ≤ num →
      (cZ + 321 / ((p : ℝ) * 1000)) * (3 * (p : ℝ) - 12) ≤ 2 * ((p : ℝ) - 12) - 1 / 10 →
      (10085 : ℝ) / 10000 ≤ num * ((p : ℝ) / 100 - 1 / 50000) →
      num / cZ ≤ bound →
      ∑ k ∈ G_mid, f k ≤ bound / (T0 : ℝ) := by
    intro p cZ num bound hp37 hp_le hcZ hnum_nn hineq hnum hbd
    have hbd_nn : 0 ≤ bound := le_trans (div_nonneg hnum_nn hcZ.le) hbd
    have hpt : ∀ k ∈ G_mid, f k ≤ bound / (T0 : ℝ) := by
      intro k hk
      have ⟨hk_mid, hk_rem⟩ := Finset.mem_inter.mp hk
      have hk_bad := (Finset.mem_filter.mp hk_rem).1
      have hk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hk_bad).2
      have hk_eq : k = T / 2 ∧ 2 ∣ T := by
        unfold S_mid_pt at hk_mid
        split_ifs at hk_mid with hd
        · exact ⟨Finset.mem_singleton.mp hk_mid, hd⟩
        · simp at hk_mid
      have hk_b2 : k ∈ Finset.Icc (k_split + 8) B :=
        Finset.mem_Icc.mpr ⟨by omega, hk_Icc.2⟩
      have hb2 := (R_band2_upper_lower hk_b2 hR_band2).2
      have hkR_ge : ((p : ℝ) / 100 - 1 / 50000) * (T0 : ℝ) ≤ (k : ℝ) := by
        have : p * T0 ≤ k * 100 + 99 := by omega
        have hR : (p : ℝ) * (T0 : ℝ) ≤ (k : ℝ) * 100 + 99 := by exact_mod_cast this
        linarith
      have hZ_ge : cZ ≤ Z_val T0 T A B k_split k := by
        refine Z_val_ge_of_S_band hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk_rem
          (Or.inl (by omega)) (p := p) (by omega) (by omega) (by omega) hcZ.le hineq
      have hR1 := R1_val_nonneg_le hR_nn hk_bad
      have hRk_nn : 0 ≤ R k := hR_nn k (Finset.mem_Icc.mpr hk_Icc)
      have hRk_le : R k ≤ num / (T0 : ℝ) := by
        rw [le_div_iff₀ hT0_pos]
        have hcoeff_pos : (0 : ℝ) < (p : ℝ) / 100 - 1 / 50000 := by
          have : (37 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp37
          linarith
        have h1 : ((p : ℝ) / 100 - 1 / 50000) * (R k * (T0 : ℝ)) ≤ (k : ℝ) * R k := by
          have := mul_le_mul_of_nonneg_right hkR_ge hRk_nn
          linarith
        have h2 : ((p : ℝ) / 100 - 1 / 50000) * (R k * (T0 : ℝ)) ≤
            ((p : ℝ) / 100 - 1 / 50000) * num := by linarith
        exact le_of_mul_le_mul_left h2 hcoeff_pos
      calc f k ≤ (num / (T0 : ℝ)) / cZ :=
            div_le_div₀ (by positivity) (le_trans hR1.2 hRk_le) hcZ hZ_ge
        _ = (num / cZ) / (T0 : ℝ) := by ring
        _ ≤ bound / (T0 : ℝ) := div_le_div_of_nonneg_right hbd hT0_pos.le
    calc ∑ k ∈ G_mid, f k
        ≤ ∑ _k ∈ G_mid, bound / (T0 : ℝ) := Finset.sum_le_sum hpt
      _ = (G_mid.card : ℝ) * (bound / (T0 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (bound / (T0 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = bound / (T0 : ℝ) := one_mul _
  refine ⟨?_, fun hT88 => ?_, fun hT96 => ?_⟩
  · have h := hbound 37 (49 / 100) (273 / 100) (56 / 10) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : (56 / 10 : ℝ) / (T0 : ℝ) = 56 / (10 * (T0 : ℝ)) := by ring
    linarith
  · have h := hbound 44 (52 / 100) (23 / 10) (45 / 10) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : (45 / 10 : ℝ) / (T0 : ℝ) = 45 / (10 * (T0 : ℝ)) := by ring
    linarith
  · exact hbound 48 (53 / 100) (211 / 100) 4 (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Helper for `sum_G_trans_le`: pointwise Band-1 bound on `m ∈ [k_split - 2, k_split - 1]` when
`T > 96 * T0 / 100`. -/
lemma sum_G_trans_gt96_S1_pt {T0 T A B k_split m : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_hi : T ≤ T0 + 13)
    (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hT96 : 96 * T0 / 100 < T)
    (hm1 : m ∈ Finset.Icc (k_split - 2) (k_split - 1))
    (hZ61 : m ∈ (S_trans k_split ∪ (S_trans k_split).image (fun x => T - x)) ∩ S_rem T0 T A B k_split →
      (567 : ℝ) / 1000 ≤ Z_val T0 T A B k_split m)
    (hZ_Tm_47 : T - m ∈ (S_trans k_split ∪ (S_trans k_split).image (fun x => T - x)) ∩ S_rem T0 T A B k_split →
      (47 : ℝ) / 100 ≤ Z_val T0 T A B k_split (T - m))
    (hRTm_le_fn : T - m ∈ (S_trans k_split ∪ (S_trans k_split).image (fun x => T - x)) ∩ S_rem T0 T A B k_split →
      R (T - m) ≤ (166 / 100 : ℝ) / (T0 : ℝ)) :
    let G_trans := (S_trans k_split ∪ (S_trans k_split).image (fun x => T - x)) ∩
      S_rem T0 T A B k_split
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    (if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0) ≤
      253 / (100 * (T0 : ℝ)) := by
  intro G_trans f
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  have hm1I := Finset.mem_Icc.mp hm1
  have hm : m ∈ S_trans k_split := Finset.mem_Icc.mpr ⟨hm1I.1, by omega⟩
  have hm_AB : m ∈ Finset.Icc A B := Finset.mem_Icc.mpr (by omega)
  have hm_b1 : m ∈ Finset.Icc A (k_split - 1) := Finset.mem_Icc.mpr ⟨by omega, hm1I.2⟩
  have hb1 := R_band1_upper_lower hm_b1 hR_band1
  have hRm_nn : 0 ≤ R m := hR_nn m hm_AB
  have hmR_lo : 3499 * (T0 : ℝ) / 10000 ≤ (m : ℝ) := by
    have : 3499 * T0 ≤ m * 10000 := by omega
    have hR : 3499 * (T0 : ℝ) ≤ (m : ℝ) * 10000 := by exact_mod_cast this
    linarith
  have hmR_hi : (m : ℝ) ≤ 3501 * (T0 : ℝ) / 10000 := by
    have : m * 10000 ≤ 3501 * T0 := by omega
    have hR : (m : ℝ) * 10000 ≤ 3501 * (T0 : ℝ) := by exact_mod_cast this
    linarith
  have hu_ge : (3499 : ℝ) / 10000 ≤ (m : ℝ) / (T0 : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hT0_pos]; linarith
  have hu_le : (m : ℝ) / (T0 : ℝ) ≤ 3501 / 10000 := by
    rw [div_le_div_iff₀ hT0_pos (by norm_num)]; linarith
  have hu_lt : (m : ℝ) / (T0 : ℝ) < 1 := by
    rw [div_lt_one hT0_pos]; exact_mod_cast (by omega : m < T0)
  have hfrac_lo : (538 : ℝ) / 1000 ≤ ((m : ℝ) / (T0 : ℝ)) / (1 - (m : ℝ) / (T0 : ℝ)) := by
    have h1 := div_one_sub_mono hu_ge hu_lt
    have h2 : (538 : ℝ) / 1000 ≤ (3499 / 10000 : ℝ) / (1 - 3499 / 10000) := by norm_num
    linarith
  have hfrac_hi : ((m : ℝ) / (T0 : ℝ)) / (1 - (m : ℝ) / (T0 : ℝ)) ≤ 5387 / 10000 := by
    have h1 := div_one_sub_mono hu_le (by norm_num)
    have h2 : (3501 / 10000 : ℝ) / (1 - 3501 / 10000) ≤ 5387 / 10000 := by norm_num
    linarith
  have hRm_le : R m ≤ 143 / (100 * (T0 : ℝ)) := by
    have hmRm : (m : ℝ) * R m ≤ 50 / 100 := by linarith [hb1.2]
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hmR_lo hRm_nn
    linarith
  have hRm_ge : 121 / (100 * (T0 : ℝ)) ≤ R m := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hmR_hi hRm_nn
    linarith [hb1.1]
  have hm_raw : m ∈ S_bad_raw T0 T A B k_split :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hm)), hm_AB⟩
  have hm_bad : m ∈ S_bad T0 T A B k_split :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hm_raw, hm_AB⟩
  have hmG : m ∈ G_trans :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hm,
      Finset.mem_filter.mpr ⟨hm_bad, by omega⟩⟩
  rw [ite_eq_left hmG]
  by_cases hTmG : T - m ∈ G_trans
  · rw [ite_eq_left hTmG]
    have hTm_rem := (Finset.mem_inter.mp hTmG).2
    have hTm_bad := (Finset.mem_filter.mp hTm_rem).1
    have hTm_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hTm_bad).2
    have hRTm_nn : 0 ≤ R (T - m) := hR_nn (T - m) (Finset.mem_Icc.mpr hTm_Icc)
    have hTm_b2 : T - m ∈ Finset.Icc (k_split + 8) B :=
      Finset.mem_Icc.mpr ⟨by omega, hTm_Icc.2⟩
    have hb2 := (R_band2_upper_lower hTm_b2 hR_band2).1
    have hTmR_hi : ((T - m : ℕ) : ℝ) ≤ 6501 * (T0 : ℝ) / 10000 := by
      have : (T - m) * 10000 ≤ 6501 * T0 := by omega
      have hR : ((T - m : ℕ) : ℝ) * 10000 ≤ 6501 * (T0 : ℝ) := by exact_mod_cast this
      linarith
    have hRTm_ge : 1486 / (1000 * (T0 : ℝ)) ≤ R (T - m) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hTmR_hi hRTm_nn
      linarith
    have hRTm_le := hRTm_le_fn hTmG
    have hm_pair : m ∈ S_pair_lo T0 T A B k_split :=
      Finset.mem_filter.mpr ⟨hm_bad, by omega, hTm_bad⟩
    have hsub := (R1_pair_sub_le (R := R) hm_pair).2 hRm_nn hRTm_nn
    have hR1m_le : R1_val T0 T A B k_split R m ≤ 143 / (1000 * (T0 : ℝ)) := by
      refine le_trans hsub.1 (max_le ?_ ?_)
      · have ha : 143 / (100 * (T0 : ℝ)) - ((9 : ℝ) / 10) * (1486 / (1000 * (T0 : ℝ))) =
            (926 / 10000) / (T0 : ℝ) := by ring
        have hb : 143 / (1000 * (T0 : ℝ)) = (143 / 1000) / (T0 : ℝ) := by ring
        have h1 : (926 / 10000 : ℝ) / (T0 : ℝ) ≤ (143 / 1000) / (T0 : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      · have ha : ((1 : ℝ) / 10) * (143 / (100 * (T0 : ℝ))) = 143 / (1000 * (T0 : ℝ)) := by ring
        linarith
    have hR1Tm_le : R1_val T0 T A B k_split R (T - m) ≤ 571 / (1000 * (T0 : ℝ)) := by
      refine le_trans hsub.2 (max_le ?_ ?_)
      · have ha : (166 / 100 : ℝ) / (T0 : ℝ) - ((9 : ℝ) / 10) * (121 / (100 * (T0 : ℝ))) =
            571 / (1000 * (T0 : ℝ)) := by ring
        linarith
      · have ha : ((1 : ℝ) / 10) * ((166 / 100 : ℝ) / (T0 : ℝ)) = (166 / 1000) / (T0 : ℝ) := by ring
        have hb : 571 / (1000 * (T0 : ℝ)) = (571 / 1000) / (T0 : ℝ) := by ring
        have h1 : (166 / 1000 : ℝ) / (T0 : ℝ) ≤ (571 / 1000) / (T0 : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
    have hfm : f m ≤ 26 / (100 * (T0 : ℝ)) := by
      have h1 : f m ≤ (143 / (1000 * (T0 : ℝ))) / ((567 : ℝ) / 1000) :=
        div_le_div₀ (by positivity) hR1m_le (by norm_num) (hZ61 hmG)
      have ha : (143 / (1000 * (T0 : ℝ))) / ((567 : ℝ) / 1000) = (143 / 567) / (T0 : ℝ) := by ring
      have hb : 26 / (100 * (T0 : ℝ)) = (26 / 100) / (T0 : ℝ) := by ring
      have h2 : (143 / 567 : ℝ) / (T0 : ℝ) ≤ (26 / 100) / (T0 : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
      linarith
    have hfTm : f (T - m) ≤ 122 / (100 * (T0 : ℝ)) := by
      have h1 : f (T - m) ≤ (571 / (1000 * (T0 : ℝ))) / ((47 : ℝ) / 100) :=
        div_le_div₀ (by positivity) hR1Tm_le (by norm_num) (hZ_Tm_47 hTmG)
      have ha : (571 / (1000 * (T0 : ℝ))) / ((47 : ℝ) / 100) = (571 / 470) / (T0 : ℝ) := by ring
      have hb : 122 / (100 * (T0 : ℝ)) = (122 / 100) / (T0 : ℝ) := by ring
      have h2 : (571 / 470 : ℝ) / (T0 : ℝ) ≤ (122 / 100) / (T0 : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
      linarith
    have hsum_bd : 26 / (100 * (T0 : ℝ)) + 122 / (100 * (T0 : ℝ)) ≤ 253 / (100 * (T0 : ℝ)) := by
      have ha : 26 / (100 * (T0 : ℝ)) + 122 / (100 * (T0 : ℝ)) = (148 / 100) / (T0 : ℝ) := by ring
      have hb : 253 / (100 * (T0 : ℝ)) = (253 / 100) / (T0 : ℝ) := by ring
      rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
    linarith
  · rw [ite_eq_right hTmG, add_zero]
    have hR1 := R1_val_nonneg_le hR_nn hm_bad
    have h1 : f m ≤ (143 / (100 * (T0 : ℝ))) / ((567 : ℝ) / 1000) :=
      div_le_div₀ (by positivity) (le_trans hR1.2 hRm_le) (by norm_num) (hZ61 hmG)
    have h2 : (143 / (100 * (T0 : ℝ))) / ((567 : ℝ) / 1000) ≤ 253 / (100 * (T0 : ℝ)) := by
      have ha : (143 / (100 * (T0 : ℝ))) / ((567 : ℝ) / 1000) = (1430 / 567) / (T0 : ℝ) := by ring
      have hb : 253 / (100 * (T0 : ℝ)) = (253 / 100) / (T0 : ℝ) := by ring
      rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
    linarith

/-- Sum bound over `G_trans = (S_trans ∪ S_trans.image (T - ·)) ∩ S_rem`. -/
lemma sum_G_trans_le {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_ub : ∀ j ∈ Finset.Icc A B, (j : ℝ) * R j ≤ 102 / 100)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000) :
    let G_trans := (S_trans k_split ∪ (S_trans k_split).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    (∑ k ∈ G_trans, f k ≤ 643 / (10 * (T0 : ℝ))) ∧
    (88 * T0 / 100 < T → ∑ k ∈ G_trans, f k ≤ 59 / (T0 : ℝ)) ∧
    (96 * T0 / 100 < T → ∑ k ∈ G_trans, f k ≤ 5145 / (100 * (T0 : ℝ))) := by
  intro G_trans f
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  -- Exact decomposition over `m ∈ S_trans k_split` (disjoint from its `T - ·` image).
  have hdecomp : ∑ k ∈ G_trans, f k =
      ∑ m ∈ S_trans k_split,
        ((if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0)) := by
    have hdisj : Disjoint (S_trans k_split ∩ S_rem T0 T A B k_split)
        (((S_trans k_split).image (fun m => T - m)) ∩ S_rem T0 T A B k_split) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := Finset.mem_Icc.mp (Finset.mem_inter.mp hk1).1
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hk2).1 with ⟨m, hm, rfl⟩
      have h2 := Finset.mem_Icc.mp hm
      omega
    have hGeq : G_trans = (S_trans k_split ∩ S_rem T0 T A B k_split) ∪
        (((S_trans k_split).image (fun m => T - m)) ∩ S_rem T0 T A B k_split) := by
      ext k; simp only [G_trans, Finset.mem_inter, Finset.mem_union]; tauto
    conv_lhs => rw [hGeq]
    rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    have hA : ∑ k ∈ S_trans k_split ∩ S_rem T0 T A B k_split, f k =
        ∑ m ∈ S_trans k_split, if m ∈ G_trans then f m else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [G_trans, Finset.mem_inter, Finset.mem_filter, Finset.mem_union]
      tauto
    have hB : ∑ k ∈ ((S_trans k_split).image (fun m => T - m)) ∩ S_rem T0 T A B k_split, f k =
        ∑ m ∈ S_trans k_split, if T - m ∈ G_trans then f (T - m) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun k => T - k) (fun m => T - m) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        have h1 := Finset.mem_inter.mp hk
        rcases Finset.mem_image.mp h1.1 with ⟨m, hm, rfl⟩
        have hmI := Finset.mem_Icc.mp hm
        have hTTm : T - (T - m) = m := by omega
        rw [Finset.mem_filter, hTTm]
        exact ⟨hm, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩), h1.2⟩⟩
      · intro m hm
        rw [Finset.mem_filter] at hm
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨m, hm.1, rfl⟩, (Finset.mem_inter.mp hm.2).2⟩
      · intro k hk
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hk).1 with ⟨m, hm, rfl⟩
        have hmI := Finset.mem_Icc.mp hm
        omega
      · intro m hm
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        omega
      · intro k hk
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hk).1 with ⟨m, hm, rfl⟩
        have hmI := Finset.mem_Icc.mp hm
        have hTTm : T - (T - m) = m := by omega
        rw [hTTm]
    rw [hA, hB]
  -- Pair bound: for every `m ∈ S_trans k_split`, `f m + f (T - m) ≤ max (R m / Z m) (R (T - m) / Z (T - m))`.
  have hpair_le : ∀ m ∈ S_trans k_split, ∀ (bd : ℝ), 0 ≤ bd →
      (m ∈ G_trans → R m / Z_val T0 T A B k_split m ≤ bd) →
      (T - m ∈ G_trans → R (T - m) / Z_val T0 T A B k_split (T - m) ≤ bd) →
      (if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0) ≤ bd := by
    intro m hm bd hbd_nn h1 h2
    have hmI := Finset.mem_Icc.mp hm
    by_cases hmG : m ∈ G_trans
    · have hm_rem := (Finset.mem_inter.mp hmG).2
      have hm_bad := (Finset.mem_filter.mp hm_rem).1
      have hZm_pos : 0 < Z_val T0 T A B k_split m := by
        have := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hm_rem
        linarith
      by_cases hTmG : T - m ∈ G_trans
      · rw [ite_eq_left hmG, ite_eq_left hTmG]
        have hTm_rem := (Finset.mem_inter.mp hTmG).2
        have hTm_bad := (Finset.mem_filter.mp hTm_rem).1
        have hm_pair : m ∈ S_pair_lo T0 T A B k_split :=
          Finset.mem_filter.mpr ⟨hm_bad, by omega, hTm_bad⟩
        have hsum := pair_f_sum_le hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
          hR_nn hm_pair hm_rem hTm_rem (by dsimp only [peelA0]; omega)
          (by dsimp only [peelA0]; omega)
        exact le_trans hsum (max_le (h1 hmG) (h2 hTmG))
      · rw [ite_eq_left hmG, ite_eq_right hTmG, add_zero]
        have hR1 := (R1_val_nonneg_le hR_nn hm_bad).2
        exact le_trans (div_le_div_of_nonneg_right hR1 hZm_pos.le) (h1 hmG)
    · by_cases hTmG : T - m ∈ G_trans
      · rw [ite_eq_right hmG, ite_eq_left hTmG, zero_add]
        have hTm_rem := (Finset.mem_inter.mp hTmG).2
        have hTm_bad := (Finset.mem_filter.mp hTm_rem).1
        have hZTm_pos : 0 < Z_val T0 T A B k_split (T - m) := by
          have := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hTm_rem
          linarith
        have hR1 := (R1_val_nonneg_le hR_nn hTm_bad).2
        exact le_trans (div_le_div_of_nonneg_right hR1 hZTm_pos.le) (h2 hTmG)
      · rw [ite_eq_right hmG, ite_eq_right hTmG, add_zero]; exact hbd_nn
  -- Reusable bounds on `R m` (`m ∈ S_trans`) and `Z_val (T - m)`.
  have hRm_gen : ∀ m ∈ S_trans k_split, R m ≤ 292 / (100 * (T0 : ℝ)) := by
    intro m hm
    have hmI := Finset.mem_Icc.mp hm
    have hm_AB : m ∈ Finset.Icc A B := Finset.mem_Icc.mpr (by omega)
    have hub := hR_ub m hm_AB
    have hnn := hR_nn m hm_AB
    have hmR : 3499 * (T0 : ℝ) / 10000 ≤ (m : ℝ) := by
      have : 3499 * T0 ≤ m * 10000 := by omega
      have hR : 3499 * (T0 : ℝ) ≤ (m : ℝ) * 10000 := by exact_mod_cast this
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hmR hnn
    linarith
  have hZ_Tm_47 : ∀ m ∈ S_trans k_split, T - m ∈ G_trans →
      (47 : ℝ) / 100 ≤ Z_val T0 T A B k_split (T - m) := by
    intro m hm hTmG
    have hmI := Finset.mem_Icc.mp hm
    have hrem := (Finset.mem_inter.mp hTmG).2
    have hTTm : T - (T - m) = m := by omega
    refine Z_val_ge_of_S_band hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hrem
      (Or.inl (by omega)) (p := 35)
      (by omega) (by rw [hTTm]; omega) (by rw [hTTm]; omega) (by norm_num) (by norm_num)
  have hRTm_band2 : ∀ m ∈ S_trans k_split, ∀ (p_lo : ℕ) (num : ℝ),
      T - m ∈ G_trans → 39 ≤ p_lo → p_lo * T0 / 100 - 20 ≤ T - m →
      0 ≤ num → (10085 : ℝ) / 10000 ≤ num * ((p_lo : ℝ) / 100 - 21 / 50000) →
      R (T - m) ≤ num / (T0 : ℝ) := by
    intro m hm p_lo num hTmG hp39 hTm_lo hnum_nn hnum
    have hmI := Finset.mem_Icc.mp hm
    have hTm_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hTmG).2).1).2
    have hTm_b2 : T - m ∈ Finset.Icc (k_split + 8) B := Finset.mem_Icc.mpr ⟨by omega, hTm_Icc.2⟩
    have hb2 := (R_band2_upper_lower hTm_b2 hR_band2).2
    have hnn := hR_nn (T - m) (Finset.mem_Icc.mpr hTm_Icc)
    have hTmR : ((p_lo : ℝ) / 100 - 21 / 50000) * (T0 : ℝ) ≤ ((T - m : ℕ) : ℝ) := by
      have : p_lo * T0 ≤ (T - m + 20) * 100 + 99 := by omega
      have hR : (p_lo : ℝ) * (T0 : ℝ) ≤ (((T - m : ℕ) : ℝ) + 20) * 100 + 99 := by exact_mod_cast this
      linarith
    rw [le_div_iff₀ hT0_pos]
    have hcoeff_pos : (0 : ℝ) < (p_lo : ℝ) / 100 - 21 / 50000 := by
      have : (39 : ℝ) ≤ (p_lo : ℝ) := by exact_mod_cast hp39
      linarith
    have h1 : ((p_lo : ℝ) / 100 - 21 / 50000) * (R (T - m) * (T0 : ℝ)) ≤
        ((T - m : ℕ) : ℝ) * R (T - m) := by
      have := mul_le_mul_of_nonneg_right hTmR hnn
      linarith
    have h2 : ((p_lo : ℝ) / 100 - 21 / 50000) * (R (T - m) * (T0 : ℝ)) ≤
        ((p_lo : ℝ) / 100 - 21 / 50000) * num := by linarith
    exact le_of_mul_le_mul_left h2 hcoeff_pos
  have hcard11 : (S_trans k_split).card ≤ 11 := by
    simp only [S_trans, Nat.card_Icc]; omega
  refine ⟨?_, fun hT88 => ?_, fun hT96 => ?_⟩
  · -- All `T ≥ 75%`: each pair `≤ 584 / (100 * T0)`, total `≤ 643 / (10 * T0)`.
    rw [hdecomp]
    have hpt : ∀ m ∈ S_trans k_split,
        (if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0) ≤
          584 / (100 * (T0 : ℝ)) := by
      intro m hm
      refine hpair_le m hm (584 / (100 * (T0 : ℝ))) (by positivity) (fun hmG => ?_) (fun hTmG => ?_)
      · have hmI := Finset.mem_Icc.mp hm
        have hrem := (Finset.mem_inter.mp hmG).2
        have hZ : (50 : ℝ) / 100 ≤ Z_val T0 T A B k_split m :=
          Z_val_ge_of_S_band hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hrem
            (Or.inl (by omega)) (p := 40)
            (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        have h1 : R m / Z_val T0 T A B k_split m ≤ (292 / (100 * (T0 : ℝ))) / ((50 : ℝ) / 100) :=
          div_le_div₀ (by positivity) (hRm_gen m hm) (by norm_num) hZ
        have h2 : (292 / (100 * (T0 : ℝ))) / ((50 : ℝ) / 100) = 584 / (100 * (T0 : ℝ)) := by ring
        linarith
      · have hmI := Finset.mem_Icc.mp hm
        have hRTm := hRTm_band2 m hm 40 (253 / 100) hTmG (by omega) (by omega)
          (by norm_num) (by norm_num)
        have hZ := hZ_Tm_47 m hm hTmG
        have h1 : R (T - m) / Z_val T0 T A B k_split (T - m) ≤
            ((253 / 100 : ℝ) / (T0 : ℝ)) / ((47 : ℝ) / 100) :=
          div_le_div₀ (by positivity) hRTm (by norm_num) hZ
        have h2 : ((253 / 100 : ℝ) / (T0 : ℝ)) / ((47 : ℝ) / 100) ≤ 584 / (100 * (T0 : ℝ)) := by
          have : ((253 / 100 : ℝ) / (T0 : ℝ)) / ((47 : ℝ) / 100) = (253 / 47) / (T0 : ℝ) := by ring
          have h3 : 584 / (100 * (T0 : ℝ)) = (584 / 100) / (T0 : ℝ) := by ring
          rw [this, h3]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
    calc ∑ m ∈ S_trans k_split,
          ((if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0))
        ≤ ∑ _m ∈ S_trans k_split, 584 / (100 * (T0 : ℝ)) := Finset.sum_le_sum hpt
      _ = ((S_trans k_split).card : ℝ) * (584 / (100 * (T0 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 11 * (584 / (100 * (T0 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard11) (by positivity)
      _ ≤ 643 / (10 * (T0 : ℝ)) := by
          have h1 : 11 * (584 / (100 * (T0 : ℝ))) = (6424 / 100) / (T0 : ℝ) := by ring
          have h2 : 643 / (10 * (T0 : ℝ)) = (643 / 10) / (T0 : ℝ) := by ring
          rw [h1, h2]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
  · -- `88% < T`: each pair `≤ 531 / (100 * T0)`, total `≤ 59 / T0`.
    rw [hdecomp]
    have hpt : ∀ m ∈ S_trans k_split,
        (if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0) ≤
          531 / (100 * (T0 : ℝ)) := by
      intro m hm
      refine hpair_le m hm (531 / (100 * (T0 : ℝ))) (by positivity) (fun hmG => ?_) (fun hTmG => ?_)
      · have hmI := Finset.mem_Icc.mp hm
        have hrem := (Finset.mem_inter.mp hmG).2
        have hZ : (55 : ℝ) / 100 ≤ Z_val T0 T A B k_split m :=
          Z_val_ge_of_S_band hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hrem
            (Or.inl (by omega)) (p := 53)
            (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        have h1 : R m / Z_val T0 T A B k_split m ≤ (292 / (100 * (T0 : ℝ))) / ((55 : ℝ) / 100) :=
          div_le_div₀ (by positivity) (hRm_gen m hm) (by norm_num) hZ
        have h2 : (292 / (100 * (T0 : ℝ))) / ((55 : ℝ) / 100) ≤ 531 / (100 * (T0 : ℝ)) := by
          have ha : (292 / (100 * (T0 : ℝ))) / ((55 : ℝ) / 100) = (292 / 55) / (T0 : ℝ) := by ring
          have hb : 531 / (100 * (T0 : ℝ)) = (531 / 100) / (T0 : ℝ) := by ring
          rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      · have hmI := Finset.mem_Icc.mp hm
        have hRTm := hRTm_band2 m hm 53 (191 / 100) hTmG (by omega) (by omega)
          (by norm_num) (by norm_num)
        have hZ := hZ_Tm_47 m hm hTmG
        have h1 : R (T - m) / Z_val T0 T A B k_split (T - m) ≤
            ((191 / 100 : ℝ) / (T0 : ℝ)) / ((47 : ℝ) / 100) :=
          div_le_div₀ (by positivity) hRTm (by norm_num) hZ
        have h2 : ((191 / 100 : ℝ) / (T0 : ℝ)) / ((47 : ℝ) / 100) ≤ 531 / (100 * (T0 : ℝ)) := by
          have ha : ((191 / 100 : ℝ) / (T0 : ℝ)) / ((47 : ℝ) / 100) = (191 / 47) / (T0 : ℝ) := by ring
          have hb : 531 / (100 * (T0 : ℝ)) = (531 / 100) / (T0 : ℝ) := by ring
          rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
    calc ∑ m ∈ S_trans k_split,
          ((if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0))
        ≤ ∑ _m ∈ S_trans k_split, 531 / (100 * (T0 : ℝ)) := Finset.sum_le_sum hpt
      _ = ((S_trans k_split).card : ℝ) * (531 / (100 * (T0 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 11 * (531 / (100 * (T0 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard11) (by positivity)
      _ ≤ 59 / (T0 : ℝ) := by
          have ha : 11 * (531 / (100 * (T0 : ℝ))) = (5841 / 100) / (T0 : ℝ) := by ring
          rw [ha]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
  · -- `96% < T`: split `S_trans` into `[k_split - 2, k_split - 1]` (2 pts, Band 1) and `[k_split, k_split + 8]` (9 pts).
    rw [hdecomp]
    set S1 := Finset.Icc (k_split - 2) (k_split - 1)
    set S2 := Finset.Icc k_split (k_split + 8)
    have hsplit : S_trans k_split = S1 ∪ S2 := by
      ext m; simp only [S_trans, S1, S2, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [S1, S2, Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj12]
    have hZ61 : ∀ m ∈ S_trans k_split, m ∈ G_trans →
        (567 : ℝ) / 1000 ≤ Z_val T0 T A B k_split m := by
      intro m hm hmG
      have hmI := Finset.mem_Icc.mp hm
      have hrem := (Finset.mem_inter.mp hmG).2
      exact Z_val_ge_of_S_band hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hrem
        (Or.inl (by omega)) (p := 61)
        (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    have hTm354 : ∀ m ∈ S_trans k_split, T - m ∈ G_trans →
        R (T - m) / Z_val T0 T A B k_split (T - m) ≤ 354 / (100 * (T0 : ℝ)) := by
      intro m hm hTmG
      have hmI := Finset.mem_Icc.mp hm
      have hRTm := hRTm_band2 m hm 61 (166 / 100) hTmG (by omega) (by omega)
        (by norm_num) (by norm_num)
      have hZ := hZ_Tm_47 m hm hTmG
      have h1 : R (T - m) / Z_val T0 T A B k_split (T - m) ≤
          ((166 / 100 : ℝ) / (T0 : ℝ)) / ((47 : ℝ) / 100) :=
        div_le_div₀ (by positivity) hRTm (by norm_num) hZ
      have h2 : ((166 / 100 : ℝ) / (T0 : ℝ)) / ((47 : ℝ) / 100) ≤ 354 / (100 * (T0 : ℝ)) := by
        have ha : ((166 / 100 : ℝ) / (T0 : ℝ)) / ((47 : ℝ) / 100) = (166 / 47) / (T0 : ℝ) := by ring
        have hb : 354 / (100 * (T0 : ℝ)) = (354 / 100) / (T0 : ℝ) := by ring
        rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
      linarith
    have hsum1 : ∑ m ∈ S1,
        ((if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0)) ≤
        2 * (253 / (100 * (T0 : ℝ))) := by
      have hcard1 : S1.card ≤ 2 := by simp only [S1, Nat.card_Icc]; omega
      have hpt1 : ∀ m ∈ S1,
          (if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0) ≤
            253 / (100 * (T0 : ℝ)) := by
        intro m hm1
        have hm : m ∈ S_trans k_split := by rw [hsplit]; exact Finset.mem_union_left _ hm1
        have hmI := Finset.mem_Icc.mp hm
        exact sum_G_trans_gt96_S1_pt hT0 hT_hi hA_hi hB_lo hB_hi hks_lo hks_hi hR_nn hR_band1 hR_band2
          hT96 hm1 (hZ61 m hm) (hZ_Tm_47 m hm)
          (fun hTmG => hRTm_band2 m hm 61 (166 / 100) hTmG (by omega) (by omega)
            (by norm_num) (by norm_num))
      calc ∑ m ∈ S1, _ ≤ ∑ _m ∈ S1, 253 / (100 * (T0 : ℝ)) := Finset.sum_le_sum hpt1
        _ = (S1.card : ℝ) * (253 / (100 * (T0 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (253 / (100 * (T0 : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (by positivity)
    have hsum2 : ∑ m ∈ S2,
        ((if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0)) ≤
        9 * (515 / (100 * (T0 : ℝ))) := by
      have hcard2 : S2.card ≤ 9 := by simp only [S2, Nat.card_Icc]; omega
      have hpt2 : ∀ m ∈ S2,
          (if m ∈ G_trans then f m else 0) + (if T - m ∈ G_trans then f (T - m) else 0) ≤
            515 / (100 * (T0 : ℝ)) := by
        intro m hm2
        have hm : m ∈ S_trans k_split := by rw [hsplit]; exact Finset.mem_union_right _ hm2
        refine hpair_le m hm (515 / (100 * (T0 : ℝ))) (by positivity) (fun hmG => ?_) (fun hTmG => ?_)
        · have h1 : R m / Z_val T0 T A B k_split m ≤ (292 / (100 * (T0 : ℝ))) / ((567 : ℝ) / 1000) :=
            div_le_div₀ (by positivity) (hRm_gen m hm) (by norm_num) (hZ61 m hm hmG)
          have h2 : (292 / (100 * (T0 : ℝ))) / ((567 : ℝ) / 1000) ≤ 515 / (100 * (T0 : ℝ)) := by
            have ha : (292 / (100 * (T0 : ℝ))) / ((567 : ℝ) / 1000) = (2920 / 567) / (T0 : ℝ) := by ring
            have hb : 515 / (100 * (T0 : ℝ)) = (515 / 100) / (T0 : ℝ) := by ring
            rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
          linarith
        · have h := hTm354 m hm hTmG
          have h2 : 354 / (100 * (T0 : ℝ)) ≤ 515 / (100 * (T0 : ℝ)) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
      calc ∑ m ∈ S2, _ ≤ ∑ _m ∈ S2, 515 / (100 * (T0 : ℝ)) := Finset.sum_le_sum hpt2
        _ = (S2.card : ℝ) * (515 / (100 * (T0 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 9 * (515 / (100 * (T0 : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (by positivity)
    have hcomb : 2 * (253 / (100 * (T0 : ℝ))) + 9 * (515 / (100 * (T0 : ℝ))) ≤
        5145 / (100 * (T0 : ℝ)) := by
      have ha : 2 * (253 / (100 * (T0 : ℝ))) + 9 * (515 / (100 * (T0 : ℝ))) =
          (5141 / 100) / (T0 : ℝ) := by ring
      have hb : 5145 / (100 * (T0 : ℝ)) = (5145 / 100) / (T0 : ℝ) := by ring
      rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
    linarith

/-- Helper: decomposition of `G_hi` over `m ∈ S_end_hi` and universal pair properties. -/
lemma G_hi_decomp_and_props {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2) :
    let G_trans := (S_trans k_split ∪ (S_trans k_split).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split
    let G_hi := ((S_end_hi T0 A B ∪ (S_end_hi T0 A B).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split) \ G_trans
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    (∑ k ∈ G_hi, f k = ∑ m ∈ S_end_hi T0 A B,
      ((if m ∈ G_hi then f m else 0) + (if T - m ∈ G_hi then f (T - m) else 0))) ∧
    (∑ k ∈ G_hi.filter (fun k => k < k_split - 2), f k = ∑ m ∈ S_end_hi T0 A B,
      if T - m ∈ G_hi ∧ T - m < k_split - 2 then f (T - m) else 0) ∧
    (∀ m ∈ S_end_hi T0 A B, T - m ∈ S_pair_lo T0 T A B k_split ∧
      (T - m ∈ S_rem T0 T A B k_split → (T ≤ 96 * T0 / 100 ∨ k_split + 8 < T - m) →
        (573 : ℝ) / 1000 ≤ Z_val T0 T A B k_split (T - m)) ∧
      (T - m ∈ S_rem T0 T A B k_split →
        (52 : ℝ) / 100 ≤ Z_val T0 T A B k_split (T - m))) := by
  intro G_trans G_hi f
  have hdisj : Disjoint (S_end_hi T0 A B ∩ G_hi)
      (((S_end_hi T0 A B).image (fun m => T - m)) ∩ G_hi) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := Finset.mem_filter.mp (Finset.mem_inter.mp hk1).1
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hk2).1 with ⟨m, hm, rfl⟩
    have h2 := Finset.mem_filter.mp hm
    dsimp only [peelB0] at h1 h2; omega
  have hGeq : G_hi = (S_end_hi T0 A B ∩ G_hi) ∪
      (((S_end_hi T0 A B).image (fun m => T - m)) ∩ G_hi) := by
    ext k
    simp only [G_hi, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hsum_full : ∑ k ∈ G_hi, f k = ∑ m ∈ S_end_hi T0 A B,
      ((if m ∈ G_hi then f m else 0) + (if T - m ∈ G_hi then f (T - m) else 0)) := by
    conv_lhs => rw [hGeq]
    rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    have hA : ∑ k ∈ S_end_hi T0 A B ∩ G_hi, f k =
        ∑ m ∈ S_end_hi T0 A B, if m ∈ G_hi then f m else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_inter, Finset.mem_filter]
    have hB : ∑ k ∈ ((S_end_hi T0 A B).image (fun m => T - m)) ∩ G_hi, f k =
        ∑ m ∈ S_end_hi T0 A B, if T - m ∈ G_hi then f (T - m) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun k => T - k) (fun m => T - m) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        have h1 := Finset.mem_inter.mp hk
        rcases Finset.mem_image.mp h1.1 with ⟨m, hm, rfl⟩
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        have hTTm : T - (T - m) = m := by omega
        rw [Finset.mem_filter, hTTm]
        exact ⟨hm, h1.2⟩
      · intro m hm
        rw [Finset.mem_filter] at hm
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨m, hm.1, rfl⟩, hm.2⟩
      · intro k hk
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hk).1 with ⟨m, hm, rfl⟩
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        omega
      · intro m hm
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
        omega
      · intro k hk
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hk).1 with ⟨m, hm, rfl⟩
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        have hTTm : T - (T - m) = m := by omega
        rw [hTTm]
    rw [hA, hB]
  refine ⟨hsum_full, ?_, ?_⟩
  · have hfilt_eq : G_hi.filter (fun k => k < k_split - 2) =
        (((S_end_hi T0 A B).image (fun m => T - m)) ∩ G_hi).filter (fun k => k < k_split - 2) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · intro ⟨hkG, hklt⟩
        have hnot_hi : k ∉ S_end_hi T0 A B := by
          intro hm
          have hmf := Finset.mem_filter.mp hm
          dsimp only [peelB0] at hmf; omega
        have hkU : k ∈ S_end_hi T0 A B ∪ (S_end_hi T0 A B).image (fun m => T - m) :=
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp hkG).1).1
        exact ⟨⟨(Finset.mem_union.mp hkU).resolve_left hnot_hi, hkG⟩, hklt⟩
      · intro ⟨⟨_, hkG⟩, hklt⟩; exact ⟨hkG, hklt⟩
    rw [hfilt_eq, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun k => T - k) (fun m => T - m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_inter] at hk
      rcases Finset.mem_image.mp hk.1.1 with ⟨m, hm, rfl⟩
      have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hTTm : T - (T - m) = m := by omega
      rw [Finset.mem_filter, hTTm]
      exact ⟨hm, hk.1.2, hk.2⟩
    · intro m hm
      rw [Finset.mem_filter] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨m, hm.1, rfl⟩, hm.2.1⟩, hm.2.2⟩
    · intro k hk
      rcases Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hk).1).1 with ⟨m, hm, rfl⟩
      have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      omega
    · intro m hm
      have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
      omega
    · intro k hk
      rcases Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hk).1).1 with ⟨m, hm, rfl⟩
      have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hTTm : T - (T - m) = m := by omega
      rw [hTTm]
  · intro m hm
    have hmf := Finset.mem_filter.mp hm
    have hmI := Finset.mem_Icc.mp hmf.1
    have hm_raw : m ∈ S_bad_raw T0 T A B k_split := by
      refine Finset.mem_inter.mpr ⟨?_, hmf.1⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
    have hm_bad : m ∈ S_bad T0 T A B k_split :=
      Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hm_raw, hmf.1⟩
    have hTm_Icc : T - m ∈ Finset.Icc A B := Finset.mem_Icc.mpr (by dsimp only [peelB0] at hmf; omega)
    have hTm_bad : T - m ∈ S_bad T0 T A B k_split :=
      S_bad_symm hT0 hT_lo hB_hi hm_bad hTm_Icc
    have hTTm : T - (T - m) = m := by omega
    refine ⟨Finset.mem_filter.mpr ⟨hTm_bad, by dsimp only [peelB0] at hmf; omega, by rwa [hTTm]⟩,
      ?_, ?_⟩
    · intro hTm_rem hcond
      have hstd : T / 3 + T0 / 100 < T - m ∨ 3 * (T - m) + 1 ≤ T := by
        rcases hcond with h96 | hgt
        · right; dsimp only [peelB0] at hmf; omega
        · left; omega
      refine Z_val_ge_of_S_band hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hTm_rem hstd (p := 65)
        (by omega) (by rw [hTTm]; dsimp only [peelB0] at hmf; omega)
        (by rw [hTTm]; omega) (by norm_num) (by norm_num)
    · intro hTm_rem
      by_cases hstd : T / 3 + T0 / 100 < T - m ∨ 3 * (T - m) + 1 ≤ T
      · have h573 := Z_val_ge_of_S_band hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hTm_rem hstd
          (p := 65) (c := 573 / 1000) (by omega) (by rw [hTTm]; dsimp only [peelB0] at hmf; omega)
          (by rw [hTTm]; omega) (by norm_num) (by norm_num)
        linarith
      · push Not at hstd
        have hkle : T - m ≤ T / 3 + T0 / 100 := hstd.1
        have h3k : T ≤ 3 * (T - m) := by omega
        have hbase := Z_val_ge_base hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hTm_rem
        set S := T - (T - m)
        set lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
        set hi := if T - m ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * (T - m) - 1)
          else (S - 1) / 2
        set a := S - hi
        set b := S - lo
        have hhi_eq : hi = T - 2 * (T - m) - 1 := by
          dsimp only [hi]; rw [ite_eq_left hkle]
          exact Nat.min_eq_right (by dsimp only [S]; omega)
        have ha_eq : a = (T - m) + 1 := by dsimp only [a, S]; rw [hhi_eq]; omega
        have hlo_eq : lo = peelA0 T0 + 2 := by
          dsimp only [lo, S, peelA0, peelB0]; omega
        have hb_eq : b = m - (peelA0 T0 + 2) := by dsimp only [b]; rw [hlo_eq, hTTm]
        have ha_pos : 1 ≤ a := by rw [ha_eq]; omega
        have hab : a ≤ b := by rw [ha_eq, hb_eq]; dsimp only [peelA0, peelB0] at hmf ⊢; omega
        have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
        have ha_hi' : (a : ℝ) ≤ 3436 * (T0 : ℝ) / 10000 := by
          have : a * 10000 ≤ 3436 * T0 := by rw [ha_eq]; omega
          have hR : (a : ℝ) * 10000 ≤ 3436 * (T0 : ℝ) := by exact_mod_cast this
          linarith only [hR]
        have hb_lo' : 5897 * (T0 : ℝ) / 10000 ≤ (b : ℝ) := by
          have : 5897 * T0 ≤ b * 10000 := by
            rw [hb_eq]; dsimp only [peelA0, peelB0] at hmf ⊢; omega
          have hR : 5897 * (T0 : ℝ) ≤ (b : ℝ) * 10000 := by exact_mod_cast this
          linarith only [hR]
        have h80 : (80 : ℝ) / (a : ℝ) ≤ 6 / 1000 := by
          have ha_ge : 30 * (T0 : ℝ) / 100 ≤ (a : ℝ) := by
            have : 30 * T0 ≤ a * 100 := by rw [ha_eq]; dsimp only [peelB0] at hmf; omega
            have hR : 30 * (T0 : ℝ) ≤ (a : ℝ) * 100 := by exact_mod_cast this
            linarith only [hR]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hT0R, ha_ge]
        have h1 := harmonic_ratio_mono ha_pos hab ha_hi' hb_lo'
          (by positivity) (by linarith only [hT0R])
        have h1v : (526 : ℝ) / 1000 ≤ 2 * (5897 * (T0 : ℝ) / 10000 - 3436 * (T0 : ℝ) / 10000) /
            (3436 * (T0 : ℝ) / 10000 + 5897 * (T0 : ℝ) / 10000) := by
          rw [le_div_iff₀ (by positivity)]; linarith only [hT0R]
        linarith only [hbase, h80, h1, h1v]

/-- Helper for `sum_G_hi_le88`: sum bound over `G_hi` when `82% T0 < T ≤ 88% T0`. -/
lemma sum_G_hi_82_88 {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_ub : ∀ j ∈ Finset.Icc A B, (j : ℝ) * R j ≤ 102 / 100)
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hT82 : 82 * T0 / 100 < T) (hT88 : T ≤ 88 * T0 / 100) :
    let G_trans := (S_trans k_split ∪ (S_trans k_split).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split
    let G_hi := ((S_end_hi T0 A B ∪ (S_end_hi T0 A B).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split) \ G_trans
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    ∑ k ∈ G_hi, f k ≤ 32 / (T0 : ℝ) := by
  intro G_trans G_hi f
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  have hdecomp := G_hi_decomp_and_props (R := R) hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
  have hcard4 : (S_end_hi T0 A B).card ≤ 4 := by
    have hsub : S_end_hi T0 A B ⊆ Finset.Icc (peelB0 T0 - 1) (peelB0 T0 + 2) := by
      intro m hm; rw [S_end_hi, Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_Icc]; dsimp only [peelB0] at hm ⊢; omega
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)
  rw [hdecomp.1]
  have hpt : ∀ m ∈ S_end_hi T0 A B,
      (if m ∈ G_hi then f m else 0) + (if T - m ∈ G_hi then f (T - m) else 0) ≤
        8 / (T0 : ℝ) := by
    intro m hm
    have hmf := Finset.mem_filter.mp hm
    have hmI := Finset.mem_Icc.mp hmf.1
    have hTTm : T - (T - m) = m := by omega
    have hm_Icc : m ∈ Finset.Icc A B := hmf.1
    have hTm_Icc : T - m ∈ Finset.Icc A B :=
      Finset.mem_Icc.mpr (by dsimp only [peelB0] at hmf; omega)
    have hRm_bd := R_end_hi_bounds hT0 hB_hi hks_hi hR_nn hR_band2 hm
    by_cases h22 : T - m < 22 * T0 / 100
    · have hm_not_rem : m ∉ S_rem T0 T A B k_split := by
        intro hrem; have := (Finset.mem_filter.mp hrem).2; omega
      have hm_not_G : m ∉ G_hi := fun h => hm_not_rem (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2
      rw [ite_eq_right hm_not_G, zero_add]
      split_ifs with hTmG
      · have hTm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hTmG).1).2
        have hub := hR_ub (T - m) hTm_Icc
        have hnn := hR_nn (T - m) hTm_Icc
        have hTmR_ge : 1699 * (T0 : ℝ) / 10000 ≤ ((T - m : ℕ) : ℝ) := by
          have : 1699 * T0 ≤ (T - m) * 10000 := by omega
          have hR : 1699 * (T0 : ℝ) ≤ ((T - m : ℕ) : ℝ) * 10000 := by exact_mod_cast this
          linarith
        have hRTm_le : R (T - m) ≤ 601 / (100 * (T0 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hTmR_ge hnn
          linarith
        have hsub := ((R1_pair_sub_le (R := R) (hdecomp.2.2 m hm).1).1 h22).1
        rw [hTTm] at hsub
        have hR1_le : R1_val T0 T A B k_split R (T - m) ≤ 453 / (100 * (T0 : ℝ)) := by
          refine le_trans hsub (max_le ?_ (by positivity))
          have ha : 601 / (100 * (T0 : ℝ)) - 1486 / (1000 * (T0 : ℝ)) =
              (4524 / 1000) / (T0 : ℝ) := by ring
          have hb : 453 / (100 * (T0 : ℝ)) = (453 / 100) / (T0 : ℝ) := by ring
          have h1 : (4524 / 1000 : ℝ) / (T0 : ℝ) ≤ (453 / 100) / (T0 : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
          linarith [hRm_bd.1]
        have hZ := (hdecomp.2.2 m hm).2.1 hTm_rem (Or.inl (by omega))
        have h1 : f (T - m) ≤ (453 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) :=
          div_le_div₀ (by positivity) hR1_le (by norm_num) hZ
        have h2 : (453 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) ≤ 8 / (T0 : ℝ) := by
          have ha : (453 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) = (4530 / 573) / (T0 : ℝ) := by ring
          rw [ha]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      · positivity
    · have hRTm_le : R (T - m) ≤ 464 / (100 * (T0 : ℝ)) := by
        have hub := hR_ub (T - m) hTm_Icc
        have hnn := hR_nn (T - m) hTm_Icc
        have hTmR_ge : 2199 * (T0 : ℝ) / 10000 ≤ ((T - m : ℕ) : ℝ) := by
          have : 2199 * T0 ≤ (T - m) * 10000 := by omega
          have hR : 2199 * (T0 : ℝ) ≤ ((T - m : ℕ) : ℝ) * 10000 := by exact_mod_cast this
          linarith
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hTmR_ge hnn
        linarith
      have hfm_alone : m ∈ G_hi → f m ≤ 460 / (100 * (T0 : ℝ)) := by
        intro hmG
        have hm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hmG).1).2
        have hR1 := R1_val_nonneg_le hR_nn (Finset.mem_filter.mp hm_rem).1
        have hZ := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hm_rem
        have h1 : f m ≤ (156 / (100 * (T0 : ℝ))) / ((34 : ℝ) / 100) :=
          div_le_div₀ (by positivity) (le_trans hR1.2 hRm_bd.2) (by norm_num) hZ
        have h2 : (156 / (100 * (T0 : ℝ))) / ((34 : ℝ) / 100) ≤ 460 / (100 * (T0 : ℝ)) := by
          have ha : (156 / (100 * (T0 : ℝ))) / ((34 : ℝ) / 100) = (156 / 34) / (T0 : ℝ) := by ring
          have hb : 460 / (100 * (T0 : ℝ)) = (460 / 100) / (T0 : ℝ) := by ring
          rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      have hfTm_alone : T - m ∈ G_hi → f (T - m) ≤ 580 / (100 * (T0 : ℝ)) := by
        intro hTmG
        have hTm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hTmG).1).2
        have hsub := ((R1_pair_sub_le (R := R) (hdecomp.2.2 m hm).1).2
          (hR_nn (T - m) hTm_Icc) (by rw [hTTm]; exact hR_nn m hm_Icc)).1
        rw [hTTm] at hsub
        have hR1_le : R1_val T0 T A B k_split R (T - m) ≤ 331 / (100 * (T0 : ℝ)) := by
          refine le_trans hsub (max_le ?_ ?_)
          · have ha : 464 / (100 * (T0 : ℝ)) - ((9 : ℝ) / 10) * (1486 / (1000 * (T0 : ℝ))) =
                (33026 / 10000) / (T0 : ℝ) := by ring
            have hb : 331 / (100 * (T0 : ℝ)) = (331 / 100) / (T0 : ℝ) := by ring
            have h1 : (33026 / 10000 : ℝ) / (T0 : ℝ) ≤ (331 / 100) / (T0 : ℝ) :=
              div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
            linarith [hRm_bd.1]
          · have ha : ((1 : ℝ) / 10) * (464 / (100 * (T0 : ℝ))) = (464 / 1000) / (T0 : ℝ) := by ring
            have hb : 331 / (100 * (T0 : ℝ)) = (331 / 100) / (T0 : ℝ) := by ring
            have h1 : (464 / 1000 : ℝ) / (T0 : ℝ) ≤ (331 / 100) / (T0 : ℝ) :=
              div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
            linarith
        have hZ := (hdecomp.2.2 m hm).2.1 hTm_rem (Or.inl (by omega))
        have h1 : f (T - m) ≤ (331 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) :=
          div_le_div₀ (by positivity) hR1_le (by norm_num) hZ
        have h2 : (331 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) ≤ 580 / (100 * (T0 : ℝ)) := by
          have ha : (331 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) = (3310 / 573) / (T0 : ℝ) := by ring
          have hb : 580 / (100 * (T0 : ℝ)) = (580 / 100) / (T0 : ℝ) := by ring
          rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      by_cases hmG : m ∈ G_hi
      · by_cases hTmG : T - m ∈ G_hi
        · rw [ite_eq_left hmG, ite_eq_left hTmG]
          have hm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hmG).1).2
          have hTm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hTmG).1).2
          rcases le_total (R (T - m)) (R m) with hle | hle
          · have hp := pair_f_sum_le (R := R) hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi
              hks_lo hks_hi hR_nn (hdecomp.2.2 m hm).1 hTm_rem (by rwa [hTTm])
              (by dsimp only [peelA0]; omega) (by rw [hTTm]; dsimp only [peelA0, peelB0] at hmf ⊢; omega)
            rw [hTTm] at hp
            have hZm := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hm_rem
            have hZTm := (hdecomp.2.2 m hm).2.1 hTm_rem (Or.inl (by omega))
            have h1 : R m / Z_val T0 T A B k_split m ≤ 8 / (T0 : ℝ) := by
              have ha : R m / Z_val T0 T A B k_split m ≤ (156 / (100 * (T0 : ℝ))) / ((34 : ℝ) / 100) :=
                div_le_div₀ (by positivity) hRm_bd.2 (by norm_num) hZm
              have hb : (156 / (100 * (T0 : ℝ))) / ((34 : ℝ) / 100) = (156 / 34) / (T0 : ℝ) := by ring
              have hc : (156 / 34 : ℝ) / (T0 : ℝ) ≤ 8 / (T0 : ℝ) :=
                div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
              linarith
            have h2 : R (T - m) / Z_val T0 T A B k_split (T - m) ≤ 8 / (T0 : ℝ) := by
              have ha : R (T - m) / Z_val T0 T A B k_split (T - m) ≤
                  (156 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) :=
                div_le_div₀ (by positivity) (le_trans hle hRm_bd.2) (by norm_num) hZTm
              have hb : (156 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) = (1560 / 573) / (T0 : ℝ) := by ring
              have hc : (1560 / 573 : ℝ) / (T0 : ℝ) ≤ 8 / (T0 : ℝ) :=
                div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
              linarith
            have hmax : max (R (T - m) / Z_val T0 T A B k_split (T - m))
                (R m / Z_val T0 T A B k_split m) ≤ 8 / (T0 : ℝ) := max_le h2 h1
            linarith
          · have hsub := ((R1_pair_sub_le (R := R) (hdecomp.2.2 m hm).1).2
              (hR_nn (T - m) hTm_Icc) (by rw [hTTm]; exact hR_nn m hm_Icc)).2
            rw [hTTm] at hsub
            have hR1m : R1_val T0 T A B k_split R m ≤ 156 / (1000 * (T0 : ℝ)) := by
              refine le_trans hsub (max_le ?_ ?_)
              · have : R m - ((9 : ℝ) / 10) * R (T - m) ≤ ((1 : ℝ) / 10) * R m := by linarith
                have ha : ((1 : ℝ) / 10) * (156 / (100 * (T0 : ℝ))) = 156 / (1000 * (T0 : ℝ)) := by ring
                linarith [hRm_bd.2]
              · have ha : ((1 : ℝ) / 10) * (156 / (100 * (T0 : ℝ))) = 156 / (1000 * (T0 : ℝ)) := by ring
                linarith [hRm_bd.2]
            have hZm := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hm_rem
            have hfm : f m ≤ 50 / (100 * (T0 : ℝ)) := by
              have h1 : f m ≤ (156 / (1000 * (T0 : ℝ))) / ((34 : ℝ) / 100) :=
                div_le_div₀ (by positivity) hR1m (by norm_num) hZm
              have h2 : (156 / (1000 * (T0 : ℝ))) / ((34 : ℝ) / 100) = (156 / 340) / (T0 : ℝ) := by ring
              have h3 : (156 / 340 : ℝ) / (T0 : ℝ) ≤ (50 / 100) / (T0 : ℝ) :=
                div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
              have h4 : 50 / (100 * (T0 : ℝ)) = (50 / 100) / (T0 : ℝ) := by ring
              linarith
            have hfTm := hfTm_alone hTmG
            have hsum : 50 / (100 * (T0 : ℝ)) + 580 / (100 * (T0 : ℝ)) ≤ 8 / (T0 : ℝ) := by
              have ha : 50 / (100 * (T0 : ℝ)) + 580 / (100 * (T0 : ℝ)) = (630 / 100) / (T0 : ℝ) := by ring
              rw [ha]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
            linarith
        · rw [ite_eq_left hmG, ite_eq_right hTmG, add_zero]
          have h1 := hfm_alone hmG
          have h2 : 460 / (100 * (T0 : ℝ)) ≤ 8 / (T0 : ℝ) := by
            have ha : 460 / (100 * (T0 : ℝ)) = (460 / 100) / (T0 : ℝ) := by ring
            rw [ha]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
          linarith
      · by_cases hTmG : T - m ∈ G_hi
        · rw [ite_eq_right hmG, ite_eq_left hTmG, zero_add]
          have h1 := hfTm_alone hTmG
          have h2 : 580 / (100 * (T0 : ℝ)) ≤ 8 / (T0 : ℝ) := by
            have ha : 580 / (100 * (T0 : ℝ)) = (580 / 100) / (T0 : ℝ) := by ring
            rw [ha]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
          linarith
        · rw [ite_eq_right hmG, ite_eq_right hTmG, add_zero]; positivity
  calc ∑ m ∈ S_end_hi T0 A B, _
      ≤ ∑ _m ∈ S_end_hi T0 A B, 8 / (T0 : ℝ) := Finset.sum_le_sum hpt
    _ = ((S_end_hi T0 A B).card : ℝ) * (8 / (T0 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (8 / (T0 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard4) (by positivity)
    _ = 32 / (T0 : ℝ) := by ring

/-- Sum bound over `G_hi` when `T ≤ 88 * T0 / 100`. -/
lemma sum_G_hi_le88 {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_ub : ∀ j ∈ Finset.Icc A B, (j : ℝ) * R j ≤ 102 / 100)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000) :
    let G_trans := (S_trans k_split ∪ (S_trans k_split).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split
    let G_hi := ((S_end_hi T0 A B ∪ (S_end_hi T0 A B).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split) \ G_trans
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    (T ≤ 82 * T0 / 100 → ∑ k ∈ G_hi, f k ≤ 53 / (T0 : ℝ)) ∧
    (82 * T0 / 100 < T → T ≤ 88 * T0 / 100 → ∑ k ∈ G_hi, f k ≤ 32 / (T0 : ℝ)) := by
  intro G_trans G_hi f
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  have hdecomp := G_hi_decomp_and_props (R := R) hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
  have hcard4 : (S_end_hi T0 A B).card ≤ 4 := by
    have hsub : S_end_hi T0 A B ⊆ Finset.Icc (peelB0 T0 - 1) (peelB0 T0 + 2) := by
      intro m hm; rw [S_end_hi, Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_Icc]; dsimp only [peelB0] at hm ⊢; omega
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)
  constructor
  · intro hT82
    rw [hdecomp.1]
    have hpt : ∀ m ∈ S_end_hi T0 A B,
        (if m ∈ G_hi then f m else 0) + (if T - m ∈ G_hi then f (T - m) else 0) ≤
          1325 / (100 * (T0 : ℝ)) := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Icc.mp hmf.1
      have hTTm : T - (T - m) = m := by omega
      have hm_not_rem : m ∉ S_rem T0 T A B k_split := by
        intro hrem; have := (Finset.mem_filter.mp hrem).2; dsimp only [peelB0] at hmf; omega
      have hm_not_G : m ∉ G_hi := fun h => hm_not_rem (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2
      rw [ite_eq_right hm_not_G, zero_add]
      split_ifs with hTmG
      · have hTm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hTmG).1).2
        have hTm_b1 : T - m ∈ Finset.Icc A (k_split - 1) :=
          Finset.mem_Icc.mpr ⟨by omega, by dsimp only [peelB0] at hmf; omega⟩
        have hb1 := (R_band1_upper_lower hTm_b1 hR_band1).2
        have hTmR_ge : 999 * (T0 : ℝ) / 10000 ≤ ((T - m : ℕ) : ℝ) := by
          have : 999 * T0 ≤ (T - m) * 10000 := by omega
          have hR : 999 * (T0 : ℝ) ≤ ((T - m : ℕ) : ℝ) * 10000 := by exact_mod_cast this
          linarith
        have hu_ge : (999 : ℝ) / 10000 ≤ ((T - m : ℕ) : ℝ) / (T0 : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hT0_pos]; linarith
        have hu_lt : ((T - m : ℕ) : ℝ) / (T0 : ℝ) < 1 := by
          rw [div_lt_one hT0_pos]; exact_mod_cast (by dsimp only [peelB0] at hmf; omega : T - m < T0)
        have hfrac : (11 : ℝ) / 100 ≤
            (((T - m : ℕ) : ℝ) / (T0 : ℝ)) / (1 - ((T - m : ℕ) : ℝ) / (T0 : ℝ)) := by
          have h1 := div_one_sub_mono hu_ge hu_lt
          have h2 : (11 : ℝ) / 100 ≤ (999 / 10000 : ℝ) / (1 - 999 / 10000) := by norm_num
          linarith
        have hRTm_nn : 0 ≤ R (T - m) := hR_nn (T - m) (Finset.mem_Icc.mpr (by dsimp only [peelB0] at hmf; omega))
        have hRTm_le : R (T - m) ≤ 904 / (100 * (T0 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hTmR_ge hRTm_nn
          linarith
        have hRm_ge := (R_end_hi_bounds hT0 hB_hi hks_hi hR_nn hR_band2 hm).1
        have hsub := ((R1_pair_sub_le (R := R) (hdecomp.2.2 m hm).1).1 (by dsimp only [peelB0] at hmf; omega)).1
        rw [hTTm] at hsub
        have hR1_le : R1_val T0 T A B k_split R (T - m) ≤ 756 / (100 * (T0 : ℝ)) := by
          refine le_trans hsub (max_le ?_ (by positivity))
          have h1 : 904 / (100 * (T0 : ℝ)) - 1486 / (1000 * (T0 : ℝ)) ≤ 756 / (100 * (T0 : ℝ)) := by
            have ha : 904 / (100 * (T0 : ℝ)) - 1486 / (1000 * (T0 : ℝ)) =
                (7554 / 1000) / (T0 : ℝ) := by ring
            have hb : 756 / (100 * (T0 : ℝ)) = (756 / 100) / (T0 : ℝ) := by ring
            rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
          linarith
        have hZ := (hdecomp.2.2 m hm).2.1 hTm_rem (Or.inl (by omega))
        have h1 : f (T - m) ≤ (756 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) :=
          div_le_div₀ (by positivity) hR1_le (by norm_num) hZ
        have h2 : (756 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) ≤ 1325 / (100 * (T0 : ℝ)) := by
          have ha : (756 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) = (7560 / 573) / (T0 : ℝ) := by ring
          have hb : 1325 / (100 * (T0 : ℝ)) = (1325 / 100) / (T0 : ℝ) := by ring
          rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      · positivity
    calc ∑ m ∈ S_end_hi T0 A B, _
        ≤ ∑ _m ∈ S_end_hi T0 A B, 1325 / (100 * (T0 : ℝ)) := Finset.sum_le_sum hpt
      _ = ((S_end_hi T0 A B).card : ℝ) * (1325 / (100 * (T0 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (1325 / (100 * (T0 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard4) (by positivity)
      _ = 53 / (T0 : ℝ) := by ring
  · intro hT82 hT88
    exact sum_G_hi_82_88 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hR_nn hR_ub hR_band2 hT82 hT88

/-- Sum bounds over `G_hi` (full and `< k_split - 2` filtered) when `88% T0 < T ≤ 96% T0`. -/
lemma sum_G_hi_band2 {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hT88 : 88 * T0 / 100 < T) (hT96 : T ≤ 96 * T0 / 100) :
    let G_trans := (S_trans k_split ∪ (S_trans k_split).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split
    let G_hi := ((S_end_hi T0 A B ∪ (S_end_hi T0 A B).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split) \ G_trans
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    ∑ k ∈ G_hi, f k ≤ 19 / (T0 : ℝ) ∧
    ∑ k ∈ G_hi.filter (fun k => k < k_split - 2), f k ≤ 128 / (10 * (T0 : ℝ)) := by
  intro G_trans G_hi f
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  have hdecomp := G_hi_decomp_and_props (R := R) hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
  have hcard4 : (S_end_hi T0 A B).card ≤ 4 := by
    have hsub : S_end_hi T0 A B ⊆ Finset.Icc (peelB0 T0 - 1) (peelB0 T0 + 2) := by
      intro m hm; rw [S_end_hi, Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_Icc]; dsimp only [peelB0] at hm ⊢; omega
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)
  have hTm_bd : ∀ m ∈ S_end_hi T0 A B, T - m ∈ G_hi → f (T - m) ≤ 32 / (10 * (T0 : ℝ)) := by
    intro m hm hTmG
    have hmf := Finset.mem_filter.mp hm
    have hmI := Finset.mem_Icc.mp hmf.1
    have hTTm : T - (T - m) = m := by omega
    have hTm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hTmG).1).2
    have hTm_Icc : T - m ∈ Finset.Icc A B :=
      Finset.mem_Icc.mpr (by dsimp only [peelB0] at hmf; omega)
    have hTm_b1 : T - m ∈ Finset.Icc A (k_split - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by dsimp only [peelB0] at hmf; omega⟩
    have hb1 := (R_band1_upper_lower hTm_b1 hR_band1).2
    have hTmR_ge : 2299 * (T0 : ℝ) / 10000 ≤ ((T - m : ℕ) : ℝ) := by
      have : 2299 * T0 ≤ (T - m) * 10000 := by omega
      have hR : 2299 * (T0 : ℝ) ≤ ((T - m : ℕ) : ℝ) * 10000 := by exact_mod_cast this
      linarith
    have hu_ge : (2299 : ℝ) / 10000 ≤ ((T - m : ℕ) : ℝ) / (T0 : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hT0_pos]; linarith
    have hu_lt : ((T - m : ℕ) : ℝ) / (T0 : ℝ) < 1 := by
      rw [div_lt_one hT0_pos]; exact_mod_cast (by dsimp only [peelB0] at hmf; omega : T - m < T0)
    have hfrac : (298 : ℝ) / 1000 ≤
        (((T - m : ℕ) : ℝ) / (T0 : ℝ)) / (1 - ((T - m : ℕ) : ℝ) / (T0 : ℝ)) := by
      have h1 := div_one_sub_mono hu_ge hu_lt
      have h2 : (298 : ℝ) / 1000 ≤ (2299 / 10000 : ℝ) / (1 - 2299 / 10000) := by norm_num
      linarith
    have hRTm_nn : 0 ≤ R (T - m) := hR_nn (T - m) hTm_Icc
    have hRTm_le : R (T - m) ≤ 316 / (100 * (T0 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hTmR_ge hRTm_nn
      linarith
    have hRm_ge := (R_end_hi_bounds hT0 hB_hi hks_hi hR_nn hR_band2 hm).1
    have hsub := ((R1_pair_sub_le (R := R) (hdecomp.2.2 m hm).1).2
      hRTm_nn (by rw [hTTm]; exact hR_nn m hmf.1)).1
    rw [hTTm] at hsub
    have hR1_le : R1_val T0 T A B k_split R (T - m) ≤ 1823 / (1000 * (T0 : ℝ)) := by
      refine le_trans hsub (max_le ?_ ?_)
      · have ha : 316 / (100 * (T0 : ℝ)) - ((9 : ℝ) / 10) * (1486 / (1000 * (T0 : ℝ))) =
            (18226 / 10000) / (T0 : ℝ) := by ring
        have hb : 1823 / (1000 * (T0 : ℝ)) = (1823 / 1000) / (T0 : ℝ) := by ring
        have h1 : (18226 / 10000 : ℝ) / (T0 : ℝ) ≤ (1823 / 1000) / (T0 : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      · have ha : ((1 : ℝ) / 10) * (316 / (100 * (T0 : ℝ))) = (316 / 1000) / (T0 : ℝ) := by ring
        have hb : 1823 / (1000 * (T0 : ℝ)) = (1823 / 1000) / (T0 : ℝ) := by ring
        have h1 : (316 / 1000 : ℝ) / (T0 : ℝ) ≤ (1823 / 1000) / (T0 : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
    have hZ := (hdecomp.2.2 m hm).2.1 hTm_rem (Or.inl hT96)
    have h1 : f (T - m) ≤ (1823 / (1000 * (T0 : ℝ))) / ((573 : ℝ) / 1000) :=
      div_le_div₀ (by positivity) hR1_le (by norm_num) hZ
    have h2 : (1823 / (1000 * (T0 : ℝ))) / ((573 : ℝ) / 1000) ≤ 32 / (10 * (T0 : ℝ)) := by
      have ha : (1823 / (1000 * (T0 : ℝ))) / ((573 : ℝ) / 1000) = (1823 / 573) / (T0 : ℝ) := by ring
      have hb : 32 / (10 * (T0 : ℝ)) = (32 / 10) / (T0 : ℝ) := by ring
      rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
    linarith
  constructor
  · rw [hdecomp.1]
    have hpt : ∀ m ∈ S_end_hi T0 A B,
        (if m ∈ G_hi then f m else 0) + (if T - m ∈ G_hi then f (T - m) else 0) ≤
          475 / (100 * (T0 : ℝ)) := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Icc.mp hmf.1
      have hTTm : T - (T - m) = m := by omega
      have hTm_Icc : T - m ∈ Finset.Icc A B :=
        Finset.mem_Icc.mpr (by dsimp only [peelB0] at hmf; omega)
      have hRm_le := (R_end_hi_bounds hT0 hB_hi hks_hi hR_nn hR_band2 hm).2
      have hfm_alone : m ∈ G_hi → f m ≤ 475 / (100 * (T0 : ℝ)) := by
        intro hmG
        have hm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hmG).1).2
        have hR1 := R1_val_nonneg_le hR_nn (Finset.mem_filter.mp hm_rem).1
        have hZ := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hm_rem
        have h1 : f m ≤ (156 / (100 * (T0 : ℝ))) / ((34 : ℝ) / 100) :=
          div_le_div₀ (by positivity) (le_trans hR1.2 hRm_le) (by norm_num) hZ
        have h2 : (156 / (100 * (T0 : ℝ))) / ((34 : ℝ) / 100) ≤ 475 / (100 * (T0 : ℝ)) := by
          have ha : (156 / (100 * (T0 : ℝ))) / ((34 : ℝ) / 100) = (156 / 34) / (T0 : ℝ) := by ring
          have hb : 475 / (100 * (T0 : ℝ)) = (475 / 100) / (T0 : ℝ) := by ring
          rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      by_cases hmG : m ∈ G_hi
      · by_cases hTmG : T - m ∈ G_hi
        · rw [ite_eq_left hmG, ite_eq_left hTmG]
          have hm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hmG).1).2
          have hTm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hTmG).1).2
          rcases le_total (R (T - m)) (R m) with hle | hle
          · have hp := pair_f_sum_le (R := R) hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi
              hks_lo hks_hi hR_nn (hdecomp.2.2 m hm).1 hTm_rem (by rwa [hTTm])
              (by dsimp only [peelA0, peelB0] at hmf ⊢; omega)
              (by rw [hTTm]; dsimp only [peelA0, peelB0] at hmf ⊢; omega)
            rw [hTTm] at hp
            have hZm := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hm_rem
            have hZTm := (hdecomp.2.2 m hm).2.1 hTm_rem (Or.inl hT96)
            have h1 : R m / Z_val T0 T A B k_split m ≤ 475 / (100 * (T0 : ℝ)) := by
              have ha : R m / Z_val T0 T A B k_split m ≤ (156 / (100 * (T0 : ℝ))) / ((34 : ℝ) / 100) :=
                div_le_div₀ (by positivity) hRm_le (by norm_num) hZm
              have hb : (156 / (100 * (T0 : ℝ))) / ((34 : ℝ) / 100) = (156 / 34) / (T0 : ℝ) := by ring
              have hc : 475 / (100 * (T0 : ℝ)) = (475 / 100) / (T0 : ℝ) := by ring
              have hd : (156 / 34 : ℝ) / (T0 : ℝ) ≤ (475 / 100) / (T0 : ℝ) :=
                div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
              linarith
            have h2 : R (T - m) / Z_val T0 T A B k_split (T - m) ≤ 475 / (100 * (T0 : ℝ)) := by
              have ha : R (T - m) / Z_val T0 T A B k_split (T - m) ≤
                  (156 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) :=
                div_le_div₀ (by positivity) (le_trans hle hRm_le) (by norm_num) hZTm
              have hb : (156 / (100 * (T0 : ℝ))) / ((573 : ℝ) / 1000) = (1560 / 573) / (T0 : ℝ) := by ring
              have hc : 475 / (100 * (T0 : ℝ)) = (475 / 100) / (T0 : ℝ) := by ring
              have hd : (1560 / 573 : ℝ) / (T0 : ℝ) ≤ (475 / 100) / (T0 : ℝ) :=
                div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
              linarith
            have hmax : max (R (T - m) / Z_val T0 T A B k_split (T - m))
                (R m / Z_val T0 T A B k_split m) ≤ 475 / (100 * (T0 : ℝ)) := max_le h2 h1
            linarith
          · have hsub := ((R1_pair_sub_le (R := R) (hdecomp.2.2 m hm).1).2
              (hR_nn (T - m) hTm_Icc) (by rw [hTTm]; exact hR_nn m hmf.1)).2
            rw [hTTm] at hsub
            have hR1m : R1_val T0 T A B k_split R m ≤ 156 / (1000 * (T0 : ℝ)) := by
              refine le_trans hsub (max_le ?_ ?_)
              · have : R m - ((9 : ℝ) / 10) * R (T - m) ≤ ((1 : ℝ) / 10) * R m := by linarith
                have ha : ((1 : ℝ) / 10) * (156 / (100 * (T0 : ℝ))) = 156 / (1000 * (T0 : ℝ)) := by ring
                linarith
              · have ha : ((1 : ℝ) / 10) * (156 / (100 * (T0 : ℝ))) = 156 / (1000 * (T0 : ℝ)) := by ring
                linarith
            have hZm := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hm_rem
            have hfm : f m ≤ 50 / (100 * (T0 : ℝ)) := by
              have h1 : f m ≤ (156 / (1000 * (T0 : ℝ))) / ((34 : ℝ) / 100) :=
                div_le_div₀ (by positivity) hR1m (by norm_num) hZm
              have h2 : (156 / (1000 * (T0 : ℝ))) / ((34 : ℝ) / 100) = (156 / 340) / (T0 : ℝ) := by ring
              have h3 : (156 / 340 : ℝ) / (T0 : ℝ) ≤ (50 / 100) / (T0 : ℝ) :=
                div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
              have h4 : 50 / (100 * (T0 : ℝ)) = (50 / 100) / (T0 : ℝ) := by ring
              linarith
            have hfTm := hTm_bd m hm hTmG
            have hsum : 50 / (100 * (T0 : ℝ)) + 32 / (10 * (T0 : ℝ)) ≤ 475 / (100 * (T0 : ℝ)) := by
              have ha : 50 / (100 * (T0 : ℝ)) + 32 / (10 * (T0 : ℝ)) = (370 / 100) / (T0 : ℝ) := by ring
              have hb : 475 / (100 * (T0 : ℝ)) = (475 / 100) / (T0 : ℝ) := by ring
              rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
            linarith
        · rw [ite_eq_left hmG, ite_eq_right hTmG, add_zero]; exact hfm_alone hmG
      · by_cases hTmG : T - m ∈ G_hi
        · rw [ite_eq_right hmG, ite_eq_left hTmG, zero_add]
          have h1 := hTm_bd m hm hTmG
          have h2 : 32 / (10 * (T0 : ℝ)) ≤ 475 / (100 * (T0 : ℝ)) := by
            have ha : 32 / (10 * (T0 : ℝ)) = (320 / 100) / (T0 : ℝ) := by ring
            have hb : 475 / (100 * (T0 : ℝ)) = (475 / 100) / (T0 : ℝ) := by ring
            rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
          linarith
        · rw [ite_eq_right hmG, ite_eq_right hTmG, add_zero]; positivity
    calc ∑ m ∈ S_end_hi T0 A B, _
        ≤ ∑ _m ∈ S_end_hi T0 A B, 475 / (100 * (T0 : ℝ)) := Finset.sum_le_sum hpt
      _ = ((S_end_hi T0 A B).card : ℝ) * (475 / (100 * (T0 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (475 / (100 * (T0 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard4) (by positivity)
      _ = 19 / (T0 : ℝ) := by ring
  · rw [hdecomp.2.1]
    have hpt : ∀ m ∈ S_end_hi T0 A B,
        (if T - m ∈ G_hi ∧ T - m < k_split - 2 then f (T - m) else 0) ≤ 32 / (10 * (T0 : ℝ)) := by
      intro m hm
      split_ifs with h
      · exact hTm_bd m hm h.1
      · positivity
    calc ∑ m ∈ S_end_hi T0 A B, _
        ≤ ∑ _m ∈ S_end_hi T0 A B, 32 / (10 * (T0 : ℝ)) := Finset.sum_le_sum hpt
      _ = ((S_end_hi T0 A B).card : ℝ) * (32 / (10 * (T0 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (32 / (10 * (T0 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard4) (by positivity)
      _ = 128 / (10 * (T0 : ℝ)) := by ring

/-- Helper for `sum_G_hi_band3`: pointwise Band-2 bound when `T > 96% T0` and `k_split + 8 < T - m`. -/
lemma sum_G_hi_band3_pt_band2 {T0 T A B k_split m : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hm : m ∈ S_end_hi T0 A B) (hgt_ks : k_split + 8 < T - m) :
    let G_trans := (S_trans k_split ∪ (S_trans k_split).image (fun x => T - x)) ∩
      S_rem T0 T A B k_split
    let G_hi := ((S_end_hi T0 A B ∪ (S_end_hi T0 A B).image (fun x => T - x)) ∩
      S_rem T0 T A B k_split) \ G_trans
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    (if m ∈ G_hi then f m else 0) + (if T - m ∈ G_hi then f (T - m) else 0) ≤
      304 / (100 * (T0 : ℝ)) := by
  intro G_trans G_hi f
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  have hdecomp := G_hi_decomp_and_props (R := R) hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
  have hmf := Finset.mem_filter.mp hm
  have hmI := Finset.mem_Icc.mp hmf.1
  have hTTm : T - (T - m) = m := by omega
  have hTm_Icc : T - m ∈ Finset.Icc A B :=
    Finset.mem_Icc.mpr (by dsimp only [peelB0] at hmf; omega)
  have hTm_b2 : T - m ∈ Finset.Icc (k_split + 8) B :=
    Finset.mem_Icc.mpr ⟨by omega, by dsimp only [peelB0] at hmf; omega⟩
  have hb2 := R_band2_upper_lower hTm_b2 hR_band2
  have hRTm_nn : 0 ≤ R (T - m) := hR_nn (T - m) hTm_Icc
  have hTmR_lo : 3499 * (T0 : ℝ) / 10000 ≤ ((T - m : ℕ) : ℝ) := by
    have : 3499 * T0 ≤ (T - m) * 10000 := by omega
    have hR : 3499 * (T0 : ℝ) ≤ ((T - m : ℕ) : ℝ) * 10000 := by exact_mod_cast this
    linarith
  have hTmR_hi : ((T - m : ℕ) : ℝ) ≤ 3504 * (T0 : ℝ) / 10000 := by
    have : (T - m) * 10000 ≤ 3504 * T0 := by dsimp only [peelB0] at hmf; omega
    have hR : ((T - m : ℕ) : ℝ) * 10000 ≤ 3504 * (T0 : ℝ) := by exact_mod_cast this
    linarith
  have hRTm_ge : 275 / (100 * (T0 : ℝ)) ≤ R (T - m) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hTmR_hi hRTm_nn
    linarith
  have hRTm_le : R (T - m) ≤ 2883 / (1000 * (T0 : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hTmR_lo hRTm_nn
    linarith
  have hRm_bd := R_end_hi_bounds hT0 hB_hi hks_hi hR_nn hR_band2 hm
  have hfm_le : (if m ∈ G_hi then f m else 0) ≤ 34 / (100 * (T0 : ℝ)) := by
    split_ifs with hmG
    · have hm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hmG).1).2
      have hsub := ((R1_pair_sub_le (R := R) (hdecomp.2.2 m hm).1).2
        hRTm_nn (by rw [hTTm]; exact hR_nn m hmf.1)).2
      rw [hTTm] at hsub
      have hR1m : R1_val T0 T A B k_split R m ≤ 156 / (1000 * (T0 : ℝ)) := by
        refine le_trans hsub (max_le ?_ ?_)
        · have ha : 156 / (100 * (T0 : ℝ)) - ((9 : ℝ) / 10) * (275 / (100 * (T0 : ℝ))) =
              (-915 / 1000) / (T0 : ℝ) := by ring
          have hb : 156 / (1000 * (T0 : ℝ)) = (156 / 1000) / (T0 : ℝ) := by ring
          have h1 : (-915 / 1000 : ℝ) / (T0 : ℝ) ≤ (156 / 1000) / (T0 : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
          linarith [hRm_bd.2]
        · have ha : ((1 : ℝ) / 10) * (156 / (100 * (T0 : ℝ))) = 156 / (1000 * (T0 : ℝ)) := by ring
          linarith [hRm_bd.2]
      have hZm : (47 : ℝ) / 100 ≤ Z_val T0 T A B k_split m :=
        Z_val_ge_of_S_band hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hm_rem
          (Or.inl (by dsimp only [peelB0] at hmf; omega)) (p := 35)
          (by omega) (by omega) (by dsimp only [peelB0] at hmf; omega)
          (by norm_num) (by norm_num)
      have h1 : f m ≤ (156 / (1000 * (T0 : ℝ))) / ((47 : ℝ) / 100) :=
        div_le_div₀ (by positivity) hR1m (by norm_num) hZm
      have h2 : (156 / (1000 * (T0 : ℝ))) / ((47 : ℝ) / 100) ≤ 34 / (100 * (T0 : ℝ)) := by
        have ha : (156 / (1000 * (T0 : ℝ))) / ((47 : ℝ) / 100) = (156 / 470) / (T0 : ℝ) := by ring
        have hb : 34 / (100 * (T0 : ℝ)) = (34 / 100) / (T0 : ℝ) := by ring
        rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
      linarith
    · positivity
  have hfTm_le : (if T - m ∈ G_hi then f (T - m) else 0) ≤ 270 / (100 * (T0 : ℝ)) := by
    split_ifs with hTmG
    · have hTm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hTmG).1).2
      have hsub := ((R1_pair_sub_le (R := R) (hdecomp.2.2 m hm).1).2
        hRTm_nn (by rw [hTTm]; exact hR_nn m hmf.1)).1
      rw [hTTm] at hsub
      have hR1_le : R1_val T0 T A B k_split R (T - m) ≤ 1546 / (1000 * (T0 : ℝ)) := by
        refine le_trans hsub (max_le ?_ ?_)
        · have ha : 2883 / (1000 * (T0 : ℝ)) - ((9 : ℝ) / 10) * (1486 / (1000 * (T0 : ℝ))) =
              (15456 / 10000) / (T0 : ℝ) := by ring
          have hb : 1546 / (1000 * (T0 : ℝ)) = (1546 / 1000) / (T0 : ℝ) := by ring
          have h1 : (15456 / 10000 : ℝ) / (T0 : ℝ) ≤ (1546 / 1000) / (T0 : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
          linarith [hRm_bd.1]
        · have ha : ((1 : ℝ) / 10) * (2883 / (1000 * (T0 : ℝ))) =
              (2883 / 10000) / (T0 : ℝ) := by ring
          have hb : 1546 / (1000 * (T0 : ℝ)) = (1546 / 1000) / (T0 : ℝ) := by ring
          have h1 : (2883 / 10000 : ℝ) / (T0 : ℝ) ≤ (1546 / 1000) / (T0 : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
          linarith
      have hZ := (hdecomp.2.2 m hm).2.1 hTm_rem (Or.inr hgt_ks)
      have h1 : f (T - m) ≤ (1546 / (1000 * (T0 : ℝ))) / ((573 : ℝ) / 1000) :=
        div_le_div₀ (by positivity) hR1_le (by norm_num) hZ
      have h2 : (1546 / (1000 * (T0 : ℝ))) / ((573 : ℝ) / 1000) ≤
          270 / (100 * (T0 : ℝ)) := by
        have ha : (1546 / (1000 * (T0 : ℝ))) / ((573 : ℝ) / 1000) =
            (1546 / 573) / (T0 : ℝ) := by ring
        have hb : 270 / (100 * (T0 : ℝ)) = (270 / 100) / (T0 : ℝ) := by ring
        rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
      linarith
    · positivity
  have hsum : 34 / (100 * (T0 : ℝ)) + 270 / (100 * (T0 : ℝ)) = 304 / (100 * (T0 : ℝ)) := by
    ring
  linarith

/-- Sum bounds over `G_hi` (full and `< k_split - 2` filtered) when `T > 96% T0`. -/
lemma sum_G_hi_band3 {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hT96 : 96 * T0 / 100 < T) :
    let G_trans := (S_trans k_split ∪ (S_trans k_split).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split
    let G_hi := ((S_end_hi T0 A B ∪ (S_end_hi T0 A B).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split) \ G_trans
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    ∑ k ∈ G_hi, f k ≤ 1216 / (100 * (T0 : ℝ)) ∧
    ∑ k ∈ G_hi.filter (fun k => k < k_split - 2), f k ≤ 42 / (10 * (T0 : ℝ)) := by
  intro G_trans G_hi f
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  have hdecomp := G_hi_decomp_and_props (R := R) hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
  have hcard4 : (S_end_hi T0 A B).card ≤ 4 := by
    have hsub : S_end_hi T0 A B ⊆ Finset.Icc (peelB0 T0 - 1) (peelB0 T0 + 2) := by
      intro m hm; rw [S_end_hi, Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_Icc]; dsimp only [peelB0] at hm ⊢; omega
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)
  have hTm_lt_bd : ∀ m ∈ S_end_hi T0 A B, T - m ∈ G_hi → T - m < k_split - 2 →
      f (T - m) ≤ 105 / (100 * (T0 : ℝ)) := by
    intro m hm hTmG hlt_ks
    have hmf := Finset.mem_filter.mp hm
    have hmI := Finset.mem_Icc.mp hmf.1
    have hTTm : T - (T - m) = m := by omega
    have hTm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hTmG).1).2
    have hTm_Icc : T - m ∈ Finset.Icc A B :=
      Finset.mem_Icc.mpr (by dsimp only [peelB0] at hmf; omega)
    have hTm_b1 : T - m ∈ Finset.Icc A (k_split - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb1 := (R_band1_upper_lower hTm_b1 hR_band1).2
    have hTmR_ge : 3099 * (T0 : ℝ) / 10000 ≤ ((T - m : ℕ) : ℝ) := by
      have : 3099 * T0 ≤ (T - m) * 10000 := by omega
      have hR : 3099 * (T0 : ℝ) ≤ ((T - m : ℕ) : ℝ) * 10000 := by exact_mod_cast this
      linarith
    have hu_ge : (3099 : ℝ) / 10000 ≤ ((T - m : ℕ) : ℝ) / (T0 : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hT0_pos]; linarith
    have hu_lt : ((T - m : ℕ) : ℝ) / (T0 : ℝ) < 1 := by
      rw [div_lt_one hT0_pos]; exact_mod_cast (by omega : T - m < T0)
    have hfrac : (449 : ℝ) / 1000 ≤
        (((T - m : ℕ) : ℝ) / (T0 : ℝ)) / (1 - ((T - m : ℕ) : ℝ) / (T0 : ℝ)) := by
      have h1 := div_one_sub_mono hu_ge hu_lt
      have h2 : (449 : ℝ) / 1000 ≤ (3099 / 10000 : ℝ) / (1 - 3099 / 10000) := by norm_num
      linarith
    have hRTm_nn : 0 ≤ R (T - m) := hR_nn (T - m) hTm_Icc
    have hRTm_le : R (T - m) ≤ 1879 / (1000 * (T0 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hTmR_ge hRTm_nn
      linarith
    have hRm_ge := (R_end_hi_bounds hT0 hB_hi hks_hi hR_nn hR_band2 hm).1
    have hsub := ((R1_pair_sub_le (R := R) (hdecomp.2.2 m hm).1).2
      hRTm_nn (by rw [hTTm]; exact hR_nn m hmf.1)).1
    rw [hTTm] at hsub
    have hR1_le : R1_val T0 T A B k_split R (T - m) ≤ 542 / (1000 * (T0 : ℝ)) := by
      refine le_trans hsub (max_le ?_ ?_)
      · have ha : 1879 / (1000 * (T0 : ℝ)) - ((9 : ℝ) / 10) * (1486 / (1000 * (T0 : ℝ))) =
            (5416 / 10000) / (T0 : ℝ) := by ring
        have hb : 542 / (1000 * (T0 : ℝ)) = (542 / 1000) / (T0 : ℝ) := by ring
        have h1 : (5416 / 10000 : ℝ) / (T0 : ℝ) ≤ (542 / 1000) / (T0 : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      · have ha : ((1 : ℝ) / 10) * (1879 / (1000 * (T0 : ℝ))) = (1879 / 10000) / (T0 : ℝ) := by ring
        have hb : 542 / (1000 * (T0 : ℝ)) = (542 / 1000) / (T0 : ℝ) := by ring
        have h1 : (1879 / 10000 : ℝ) / (T0 : ℝ) ≤ (542 / 1000) / (T0 : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
    have hZ := (hdecomp.2.2 m hm).2.2 hTm_rem
    have h1 : f (T - m) ≤ (542 / (1000 * (T0 : ℝ))) / ((52 : ℝ) / 100) :=
      div_le_div₀ (by positivity) hR1_le (by norm_num) hZ
    have h2 : (542 / (1000 * (T0 : ℝ))) / ((52 : ℝ) / 100) ≤ 105 / (100 * (T0 : ℝ)) := by
      have ha : (542 / (1000 * (T0 : ℝ))) / ((52 : ℝ) / 100) = (542 / 520) / (T0 : ℝ) := by ring
      have hb : 105 / (100 * (T0 : ℝ)) = (105 / 100) / (T0 : ℝ) := by ring
      rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
    linarith
  constructor
  · rw [hdecomp.1]
    have hpt : ∀ m ∈ S_end_hi T0 A B,
        (if m ∈ G_hi then f m else 0) + (if T - m ∈ G_hi then f (T - m) else 0) ≤
          304 / (100 * (T0 : ℝ)) := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Icc.mp hmf.1
      have hTTm : T - (T - m) = m := by omega
      have hTm_Icc : T - m ∈ Finset.Icc A B :=
        Finset.mem_Icc.mpr (by dsimp only [peelB0] at hmf; omega)
      by_cases htrans : T - m ∈ S_trans k_split
      · have hm_not : m ∉ G_hi := by
          intro hmG
          have hm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hmG).1).2
          apply (Finset.mem_sdiff.mp hmG).2
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨T - m, htrans, hTTm⟩), hm_rem⟩
        have hTm_not : T - m ∉ G_hi := by
          intro hTmG
          have hTm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hTmG).1).2
          apply (Finset.mem_sdiff.mp hTmG).2
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ htrans, hTm_rem⟩
        rw [ite_eq_right hm_not, ite_eq_right hTm_not, add_zero]; positivity
      · simp only [S_trans, Finset.mem_Icc, not_and_or, not_le] at htrans
        rcases htrans with hlt_ks | hgt_ks
        · -- Band 1 on `T - m`: bound `f m ≤ 140/(100 T0)` and `f (T - m) ≤ 105/(100 T0)` directly.
          have hfm_le : (if m ∈ G_hi then f m else 0) ≤ 140 / (100 * (T0 : ℝ)) := by
            split_ifs with hmG
            · have hm_rem := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hmG).1).2
              have hTm_b1 : T - m ∈ Finset.Icc A (k_split - 1) :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hb1 := (R_band1_upper_lower hTm_b1 hR_band1).1
              have hTmR_le : ((T - m : ℕ) : ℝ) ≤ 3501 * (T0 : ℝ) / 10000 := by
                have : (T - m) * 10000 ≤ 3501 * T0 := by omega
                have hR : ((T - m : ℕ) : ℝ) * 10000 ≤ 3501 * (T0 : ℝ) := by exact_mod_cast this
                linarith
              have hu_le : ((T - m : ℕ) : ℝ) / (T0 : ℝ) ≤ 3501 / 10000 := by
                rw [div_le_div_iff₀ hT0_pos (by norm_num)]; linarith
              have hfrac : (((T - m : ℕ) : ℝ) / (T0 : ℝ)) /
                  (1 - ((T - m : ℕ) : ℝ) / (T0 : ℝ)) ≤ 5387 / 10000 := by
                have h1 := div_one_sub_mono hu_le (by norm_num)
                have h2 : (3501 / 10000 : ℝ) / (1 - 3501 / 10000) ≤ 5387 / 10000 := by norm_num
                linarith
              have hRTm_nn : 0 ≤ R (T - m) := hR_nn (T - m) hTm_Icc
              have hRTm_ge : 121 / (100 * (T0 : ℝ)) ≤ R (T - m) := by
                rw [div_le_iff₀ (by positivity)]
                have hmul := mul_le_mul_of_nonneg_right hTmR_le hRTm_nn
                linarith
              have hRm_le := (R_end_hi_bounds hT0 hB_hi hks_hi hR_nn hR_band2 hm).2
              have hsub := ((R1_pair_sub_le (R := R) (hdecomp.2.2 m hm).1).2
                hRTm_nn (by rw [hTTm]; exact hR_nn m hmf.1)).2
              rw [hTTm] at hsub
              have hR1_le : R1_val T0 T A B k_split R m ≤ 471 / (1000 * (T0 : ℝ)) := by
                refine le_trans hsub (max_le ?_ ?_)
                · have ha : 156 / (100 * (T0 : ℝ)) - ((9 : ℝ) / 10) * (121 / (100 * (T0 : ℝ))) =
                      (471 / 1000) / (T0 : ℝ) := by ring
                  have hb : 471 / (1000 * (T0 : ℝ)) = (471 / 1000) / (T0 : ℝ) := by ring
                  linarith
                · have ha : ((1 : ℝ) / 10) * (156 / (100 * (T0 : ℝ))) = (156 / 1000) / (T0 : ℝ) := by ring
                  have hb : 471 / (1000 * (T0 : ℝ)) = (471 / 1000) / (T0 : ℝ) := by ring
                  have h1 : (156 / 1000 : ℝ) / (T0 : ℝ) ≤ (471 / 1000) / (T0 : ℝ) :=
                    div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
                  linarith
              have hZ := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hm_rem
              have h1 : f m ≤ (471 / (1000 * (T0 : ℝ))) / ((34 : ℝ) / 100) :=
                div_le_div₀ (by positivity) hR1_le (by norm_num) hZ
              have h2 : (471 / (1000 * (T0 : ℝ))) / ((34 : ℝ) / 100) ≤ 140 / (100 * (T0 : ℝ)) := by
                have ha : (471 / (1000 * (T0 : ℝ))) / ((34 : ℝ) / 100) = (471 / 340) / (T0 : ℝ) := by ring
                have hb : 140 / (100 * (T0 : ℝ)) = (140 / 100) / (T0 : ℝ) := by ring
                rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
              linarith
            · positivity
          have hfTm_le : (if T - m ∈ G_hi then f (T - m) else 0) ≤ 105 / (100 * (T0 : ℝ)) := by
            split_ifs with hTmG
            · exact hTm_lt_bd m hm hTmG hlt_ks
            · positivity
          have hsum : 140 / (100 * (T0 : ℝ)) + 105 / (100 * (T0 : ℝ)) ≤ 304 / (100 * (T0 : ℝ)) := by
            have ha : 140 / (100 * (T0 : ℝ)) + 105 / (100 * (T0 : ℝ)) = (245 / 100) / (T0 : ℝ) := by ring
            have hb : 304 / (100 * (T0 : ℝ)) = (304 / 100) / (T0 : ℝ) := by ring
            rw [ha, hb]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
          linarith
        · exact sum_G_hi_band3_pt_band2 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
            hR_nn hR_band2 hm hgt_ks
    calc ∑ m ∈ S_end_hi T0 A B, _
        ≤ ∑ _m ∈ S_end_hi T0 A B, 304 / (100 * (T0 : ℝ)) := Finset.sum_le_sum hpt
      _ = ((S_end_hi T0 A B).card : ℝ) * (304 / (100 * (T0 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (304 / (100 * (T0 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard4) (by positivity)
      _ = 1216 / (100 * (T0 : ℝ)) := by ring
  · rw [hdecomp.2.1]
    have hpt : ∀ m ∈ S_end_hi T0 A B,
        (if T - m ∈ G_hi ∧ T - m < k_split - 2 then f (T - m) else 0) ≤
          105 / (100 * (T0 : ℝ)) := by
      intro m hm
      split_ifs with h
      · exact hTm_lt_bd m hm h.1 h.2
      · positivity
    calc ∑ m ∈ S_end_hi T0 A B, _
        ≤ ∑ _m ∈ S_end_hi T0 A B, 105 / (100 * (T0 : ℝ)) := Finset.sum_le_sum hpt
      _ = ((S_end_hi T0 A B).card : ℝ) * (105 / (100 * (T0 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (105 / (100 * (T0 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard4) (by positivity)
      _ = 42 / (10 * (T0 : ℝ)) := by ring

/-- Sum bounds over `G_hi` (full and `< k_split - 2` filtered) when `T > 88 * T0 / 100`. -/
lemma sum_G_hi_gt88 {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hT88 : 88 * T0 / 100 < T) :
    let G_trans := (S_trans k_split ∪ (S_trans k_split).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split
    let G_hi := ((S_end_hi T0 A B ∪ (S_end_hi T0 A B).image (fun m => T - m)) ∩
      S_rem T0 T A B k_split) \ G_trans
    let f := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
    (T ≤ 96 * T0 / 100 →
      ∑ k ∈ G_hi, f k ≤ 19 / (T0 : ℝ) ∧
      ∑ k ∈ G_hi.filter (fun k => k < k_split - 2), f k ≤ 128 / (10 * (T0 : ℝ))) ∧
    (96 * T0 / 100 < T →
      ∑ k ∈ G_hi, f k ≤ 1216 / (100 * (T0 : ℝ)) ∧
      ∑ k ∈ G_hi.filter (fun k => k < k_split - 2), f k ≤ 42 / (10 * (T0 : ℝ))) :=
  ⟨fun hT96 => sum_G_hi_band2 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hR_nn hR_band1 hR_band2 hT88 hT96,
    fun hT96 => sum_G_hi_band3 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hR_nn hR_band1 hR_band2 hT96⟩


/-- Total peeling shift on every good shell `x ∈ U_good`: `0 ≤ contrib` and
`x * contrib ≤ 250 / T0`. -/
lemma peel_shift_on_U_good {T0 T A B k_split x : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ j ∈ Finset.Icc A B, 0 ≤ R j)
    (hR_ub : ∀ j ∈ Finset.Icc A B, (j : ℝ) * R j ≤ 102 / 100)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hx : x ∈ U_good T0 T A B k_split) :
    let contrib := ∑ t ∈ Ω_peel T0 T A B k_split,
      ((t.1.count x + (if t.2 = x then 1 else 0) : ℕ) : ℝ) * W_peel T0 T A B k_split R t
    0 ≤ contrib ∧ (x : ℝ) * contrib ≤ 250 / (T0 : ℝ) := by
  intro contrib
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by positivity
  have hx_sdiff := Finset.mem_sdiff.mp hx
  have hceq := peel_contrib_eq hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
    hR_ub hR_band1 hx_sdiff.1
  rw [ite_eq_right hx_sdiff.2] at hceq
  set inner : ℕ → ℝ := fun k => ∑ y₁ ∈ Y_set T0 T A B k_split k,
    if x = y₁ ∨ x = T - k - y₁ then
      R1_val T0 T A B k_split R k * phi T0 T k_split k y₁ / Z_val T0 T A B k_split k
    else 0
  have hcontrib_eq : contrib = ∑ k ∈ S_rem T0 T A B k_split, inner k := hceq
  have hinner_nn : ∀ k ∈ S_rem T0 T A B k_split, 0 ≤ inner k := fun k hk =>
    (peel_inner_x_bound hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hR_nn hk).1
  refine ⟨by rw [hcontrib_eq]; exact Finset.sum_nonneg hinner_nn, ?_⟩
  set f : ℕ → ℝ := fun k => R1_val T0 T A B k_split R k / Z_val T0 T A B k_split k
  set G_lo := S_end_lo T0 A B ∩ S_rem T0 T A B k_split
  set G_mid := S_mid_pt T ∩ S_rem T0 T A B k_split
  set G_trans := (S_trans k_split ∪ (S_trans k_split).image (fun m => T - m)) ∩
    S_rem T0 T A B k_split
  set G_hi := ((S_end_hi T0 A B ∪ (S_end_hi T0 A B).image (fun m => T - m)) ∩
    S_rem T0 T A B k_split) \ G_trans
  have hf_nn : ∀ k ∈ S_rem T0 T A B k_split, 0 ≤ f k := by
    intro k hk
    have hR1 := (R1_val_nonneg_le hR_nn (Finset.mem_filter.mp hk).1).1
    have hZ := Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hk
    exact div_nonneg hR1 (by linarith)
  have hsub_rem : G_lo ∪ G_mid ∪ G_trans ∪ G_hi ⊆ S_rem T0 T A B k_split := by
    intro k hk
    simp only [G_lo, G_mid, G_trans, G_hi, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff] at hk
    rcases hk with ((h | h) | h) | h
    · exact h.2
    · exact h.2
    · exact h.2
    · exact h.1.2
  have hcover : S_rem T0 T A B k_split ⊆ G_lo ∪ G_mid ∪ G_trans ∪ G_hi := by
    intro k hk
    have hk_bad : k ∈ S_bad T0 T A B k_split := (Finset.mem_filter.mp hk).1
    have hk_bad' := Finset.mem_inter.mp hk_bad
    have hkI := Finset.mem_Icc.mp hk_bad'.2
    rcases Finset.mem_union.mp hk_bad'.1 with hraw | himg
    · have hu := (Finset.mem_inter.mp hraw).1
      simp only [Finset.mem_union] at hu
      rcases hu with ((htr | hlo) | hhi) | hmid
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ htr, hk⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hlo, hk⟩)))
      · by_cases hgt : k ∈ G_trans
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hgt)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hhi, hk⟩, hgt⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hmid, hk⟩)))
    · rcases Finset.mem_image.mp himg with ⟨m, hm_raw, rfl⟩
      have hu := (Finset.mem_inter.mp hm_raw).1
      simp only [Finset.mem_union] at hu
      rcases hu with ((htr | hlo) | hhi) | hmid
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, htr, rfl⟩), hk⟩))
      · exfalso
        have hmf := Finset.mem_filter.mp hlo
        dsimp only [peelA0] at hmf
        omega
      · by_cases hgt : T - m ∈ G_trans
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hgt)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hhi, rfl⟩), hk⟩,
              hgt⟩)
      · have hTm_mid : T - m ∈ S_mid_pt T := by
          unfold S_mid_pt at hmid ⊢
          split_ifs at hmid ⊢ with hd
          · have hm_eq : m = T / 2 := Finset.mem_singleton.mp hmid
            rw [Finset.mem_singleton]; omega
          · simp at hmid
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hTm_mid, hk⟩)))
  have hsum_union_le : ∀ {s t : Finset ℕ} {g : ℕ → ℝ}, (∀ a ∈ s ∪ t, 0 ≤ g a) →
      ∑ a ∈ s ∪ t, g a ≤ ∑ a ∈ s, g a + ∑ a ∈ t, g a := by
    intro s t g hg
    have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
    have hinter_nn : 0 ≤ ∑ a ∈ s ∩ t, g a :=
      Finset.sum_nonneg fun a ha => hg a (Finset.mem_union_left _ (Finset.mem_inter.mp ha).1)
    linarith
  have hsum_cover : ∀ {g : ℕ → ℝ}, (∀ k ∈ S_rem T0 T A B k_split, 0 ≤ g k) →
      ∑ k ∈ S_rem T0 T A B k_split, g k ≤
        ∑ k ∈ G_lo, g k + ∑ k ∈ G_mid, g k + ∑ k ∈ G_trans, g k + ∑ k ∈ G_hi, g k := by
    intro g hg
    have hgnn : ∀ k ∈ G_lo ∪ G_mid ∪ G_trans ∪ G_hi, 0 ≤ g k := fun k hk => hg k (hsub_rem hk)
    have h1 : ∑ k ∈ S_rem T0 T A B k_split, g k ≤ ∑ k ∈ G_lo ∪ G_mid ∪ G_trans ∪ G_hi, g k :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun k hk _ => hgnn k hk)
    have h2 := hsum_union_le (s := G_lo ∪ G_mid ∪ G_trans) (t := G_hi) hgnn
    have h3 := hsum_union_le (s := G_lo ∪ G_mid) (t := G_trans)
      (fun k hk => hgnn k (Finset.mem_union_left _ hk))
    have h4 := hsum_union_le (s := G_lo) (t := G_mid)
      (fun k hk => hgnn k (Finset.mem_union_left _ (Finset.mem_union_left _ hk)))
    linarith
  have hlo := sum_G_lo_le hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hR_nn hR_band1
  have hmid := sum_G_mid_le hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_hi hR_nn hR_band2
  have htrans := sum_G_trans_le hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
    hR_nn hR_ub hR_band1 hR_band2
  set C_cut := T - (k_split - 2) - (peelA0 T0 + 2)
  rw [hcontrib_eq, Finset.mul_sum]
  by_cases hreg1 : T ≤ 88 * T0 / 100 ∨ x ≤ C_cut
  · have hpt : ∀ k ∈ S_rem T0 T A B k_split, (x : ℝ) * inner k ≤ f k := fun k hk =>
      (peel_inner_x_bound hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hR_nn hk).2.1 hreg1
    have htot : ∑ k ∈ S_rem T0 T A B k_split, (x : ℝ) * inner k ≤
        ∑ k ∈ G_lo, f k + ∑ k ∈ G_mid, f k + ∑ k ∈ G_trans, f k + ∑ k ∈ G_hi, f k :=
      (Finset.sum_le_sum hpt).trans (hsum_cover hf_nn)
    by_cases hT88 : T ≤ 88 * T0 / 100
    · have hhi := sum_G_hi_le88 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hR_nn hR_ub hR_band1 hR_band2
      by_cases hT82 : T ≤ 82 * T0 / 100
      · have b1 := hlo.1 hT82
        have b2 := hmid.1
        have b3 := htrans.1
        have b4 := hhi.1 hT82
        have hsum : 124 / (T0 : ℝ) + 56 / (10 * (T0 : ℝ)) + 643 / (10 * (T0 : ℝ)) +
            53 / (T0 : ℝ) ≤ 250 / (T0 : ℝ) := by
          have heq : 124 / (T0 : ℝ) + 56 / (10 * (T0 : ℝ)) + 643 / (10 * (T0 : ℝ)) +
              53 / (T0 : ℝ) = (2469 / 10) / (T0 : ℝ) := by ring
          rw [heq]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      · have hT82' : 82 * T0 / 100 < T := by omega
        have b1 := hlo.2.1 hT88
        have b2 := hmid.1
        have b3 := htrans.1
        have b4 := hhi.2 hT82' hT88
        have hsum : 144 / (T0 : ℝ) + 56 / (10 * (T0 : ℝ)) + 643 / (10 * (T0 : ℝ)) +
            32 / (T0 : ℝ) ≤ 250 / (T0 : ℝ) := by
          have heq : 144 / (T0 : ℝ) + 56 / (10 * (T0 : ℝ)) + 643 / (10 * (T0 : ℝ)) +
              32 / (T0 : ℝ) = (2459 / 10) / (T0 : ℝ) := by ring
          rw [heq]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
    · have hT88' : 88 * T0 / 100 < T := by omega
      have hhi := sum_G_hi_gt88 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hR_nn hR_band1 hR_band2 hT88'
      by_cases hT96 : T ≤ 96 * T0 / 100
      · have b1 := hlo.2.2.1 hT96
        have b2 := hmid.2.1 hT88'
        have b3 := htrans.2.1 hT88'
        have b4 := (hhi.1 hT96).1
        have hsum : 1542 / (10 * (T0 : ℝ)) + 45 / (10 * (T0 : ℝ)) + 59 / (T0 : ℝ) +
            19 / (T0 : ℝ) ≤ 250 / (T0 : ℝ) := by
          have heq : 1542 / (10 * (T0 : ℝ)) + 45 / (10 * (T0 : ℝ)) + 59 / (T0 : ℝ) +
              19 / (T0 : ℝ) = (2367 / 10) / (T0 : ℝ) := by ring
          rw [heq]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
      · have hT96' : 96 * T0 / 100 < T := by omega
        have b1 := hlo.2.2.2
        have b2 := hmid.2.2 hT96'
        have b3 := htrans.2.2 hT96'
        have b4 := (hhi.2 hT96').1
        have hsum : 18165 / (100 * (T0 : ℝ)) + 4 / (T0 : ℝ) + 5145 / (100 * (T0 : ℝ)) +
            1216 / (100 * (T0 : ℝ)) ≤ 250 / (T0 : ℝ) := by
          have heq : 18165 / (100 * (T0 : ℝ)) + 4 / (T0 : ℝ) + 5145 / (100 * (T0 : ℝ)) +
              1216 / (100 * (T0 : ℝ)) = (24926 / 100) / (T0 : ℝ) := by ring
          rw [heq]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
        linarith
  · push Not at hreg1
    have hT88' : 88 * T0 / 100 < T := hreg1.1
    have hx_gt : C_cut < x := hreg1.2
    set c : ℕ → ℝ := fun k =>
      if k < peelA0 T0 + 2 then (4 : ℝ) / 3 else if k < k_split - 2 then 1 else 0
    have hc_nn : ∀ k, 0 ≤ c k := fun k => by dsimp only [c]; split_ifs <;> norm_num
    have hpt : ∀ k ∈ S_rem T0 T A B k_split, (x : ℝ) * inner k ≤ c k * f k := fun k hk =>
      (peel_inner_x_bound hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hR_nn hk).2.2
        ⟨hT88', hx_gt⟩
    have hcf_nn : ∀ k ∈ S_rem T0 T A B k_split, 0 ≤ c k * f k := fun k hk =>
      mul_nonneg (hc_nn k) (hf_nn k hk)
    have htot : ∑ k ∈ S_rem T0 T A B k_split, (x : ℝ) * inner k ≤
        ∑ k ∈ G_lo, c k * f k + ∑ k ∈ G_mid, c k * f k +
        ∑ k ∈ G_trans, c k * f k + ∑ k ∈ G_hi, c k * f k :=
      (Finset.sum_le_sum hpt).trans (hsum_cover hcf_nn)
    have hsum_lo : ∑ k ∈ G_lo, c k * f k = ((4 : ℝ) / 3) * ∑ k ∈ G_lo, f k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < peelA0 T0 + 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2
      simp only [c, hklt, ↓reduceIte]
    have hsum_mid : ∑ k ∈ G_mid, c k * f k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm := (Finset.mem_inter.mp hk).1
      unfold S_mid_pt at hkm
      split_ifs at hkm with hd
      · have hkeq : k = T / 2 := Finset.mem_singleton.mp hkm
        have h1 : ¬ (k < peelA0 T0 + 2) := by dsimp only [peelA0]; omega
        have h2 : ¬ (k < k_split - 2) := by omega
        simp only [c, h1, h2, ↓reduceIte, zero_mul]
      · simp at hkm
    have hsum_trans : ∑ k ∈ G_trans, c k * f k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkge : k_split - 2 ≤ k := by
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hk).1 with htr | himg
        · exact (Finset.mem_Icc.mp htr).1
        · rcases Finset.mem_image.mp himg with ⟨m, hm, rfl⟩
          have hmI := Finset.mem_Icc.mp hm
          omega
      have h1 : ¬ (k < peelA0 T0 + 2) := by dsimp only [peelA0]; omega
      have h2 : ¬ (k < k_split - 2) := by omega
      simp only [c, h1, h2, ↓reduceIte, zero_mul]
    have hsum_hi : ∑ k ∈ G_hi, c k * f k =
        ∑ k ∈ G_hi.filter (fun k => k < k_split - 2), f k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h1 : ¬ (k < peelA0 T0 + 2) := by
        rcases Finset.mem_union.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hk).1).1 with hhi | himg
        · have hkf := Finset.mem_filter.mp hhi
          dsimp only [peelA0, peelB0] at hkf ⊢; omega
        · rcases Finset.mem_image.mp himg with ⟨m, hm, rfl⟩
          have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
          dsimp only [peelA0]; omega
      simp only [c, h1, ↓reduceIte]
      split_ifs <;> ring
    rw [hsum_lo, hsum_mid, hsum_trans, hsum_hi] at htot
    have hhi := sum_G_hi_gt88 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hR_nn hR_band1 hR_band2 hT88'
    by_cases hT96 : T ≤ 96 * T0 / 100
    · have b1 := hlo.2.2.1 hT96
      have b4 := (hhi.1 hT96).2
      have hsum : ((4 : ℝ) / 3) * (1542 / (10 * (T0 : ℝ))) + 128 / (10 * (T0 : ℝ)) ≤
          250 / (T0 : ℝ) := by
        have heq : ((4 : ℝ) / 3) * (1542 / (10 * (T0 : ℝ))) + 128 / (10 * (T0 : ℝ)) =
            (2184 / 10) / (T0 : ℝ) := by ring
        rw [heq]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
      linarith
    · have hT96' : 96 * T0 / 100 < T := by omega
      have b1 := hlo.2.2.2
      have b4 := (hhi.2 hT96').2
      have hsum : ((4 : ℝ) / 3) * (18165 / (100 * (T0 : ℝ))) + 42 / (10 * (T0 : ℝ)) ≤
          250 / (T0 : ℝ) := by
        have heq : ((4 : ℝ) / 3) * (18165 / (100 * (T0 : ℝ))) + 42 / (10 * (T0 : ℝ)) =
            (24640 / 100) / (T0 : ℝ) := by ring
        rw [heq]; exact div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
      linarith

/-- Any peeling tuple whose finishing shell lies in `U_good` satisfies `25 * T0 / 100 + 5 ≤ t.2`. -/
lemma peel_fin_U_good_ge {T0 T A B k_split : ℕ} {t : List ℕ × ℕ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (ht : t ∈ Ω_peel T0 T A B k_split) (hfin : t.2 ∈ U_good T0 T A B k_split) :
    25 * T0 / 100 + 5 ≤ t.2 := by
  have hfin_not_bad : t.2 ∉ S_bad T0 T A B k_split := (Finset.mem_sdiff.mp hfin).2
  rcases Finset.mem_union.mp ht with ht2 | ht3
  · rcases Finset.mem_image.mp ht2 with ⟨k, hk, rfl⟩
    exact absurd (Finset.mem_filter.mp hk).2.2 hfin_not_bad
  · rcases Finset.mem_image.mp ht3 with ⟨⟨k, y₁⟩, hp, rfl⟩
    have ⟨hk_rem, hy₁⟩ := Finset.mem_sigma.mp hp
    have hk_bad : k ∈ S_bad T0 T A B k_split := (Finset.mem_filter.mp hk_rem).1
    have hspec := (Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk_rem).2.2.2.2.2 y₁ hy₁
    have hy₁f := (Finset.mem_filter.mp hy₁).2
    have hy1_lt : y₁ < T - k - y₁ := hspec.1
    have hy1_good : y₁ ∈ U_good T0 T A B k_split := hy₁f.1
    have hy2_good : T - k - y₁ ∈ U_good T0 T A B k_split := hy₁f.2
    have hky1 : k ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy1_good).2 (h ▸ hk_bad)
    have hky2 : k ≠ T - k - y₁ := fun h => (Finset.mem_sdiff.mp hy2_good).2 (h ▸ hk_bad)
    have hs := sort3_spec hky1 hky2 (ne_of_lt hy1_lt)
    have hmax_eq : (sort3 k y₁ (T - k - y₁)).2 = max k (T - k - y₁) := by
      rw [hs.2.2.2.1]; omega
    have hk_lt_y2 : k < T - k - y₁ := by
      by_contra hle; push Not at hle
      have hfin_k : (sort3 k y₁ (T - k - y₁)).2 = k := by rw [hmax_eq, max_eq_left hle]
      rw [hfin_k] at hfin_not_bad
      exact hfin_not_bad hk_bad
    have hfin_y2 : (sort3 k y₁ (T - k - y₁)).2 = T - k - y₁ := by
      rw [hmax_eq, max_eq_right hk_lt_y2.le]
    rw [hfin_y2]
    have hsum_y : y₁ + (T - k - y₁) = T - k := by
      have hkI := Finset.mem_Icc.mp (Finset.mem_inter.mp hk_bad).2
      omega
    by_cases hk_small : k ≤ 25 * T0 / 100 - 20
    · omega
    · by_cases hk_big : 25 * T0 / 100 + 5 ≤ k
      · omega
      · -- `k ∈ S_bad` in `(25% T0 - 20, 25% T0 + 5)` can only come from `T - m` with `m ∈ S_end_hi`.
        have hk_bad' := Finset.mem_inter.mp hk_bad
        rcases Finset.mem_union.mp hk_bad'.1 with hraw | himg
        · have hu := (Finset.mem_inter.mp hraw).1
          simp only [Finset.mem_union] at hu
          rcases hu with ((htr | hlo) | hhi) | hmid
          · have := Finset.mem_Icc.mp htr; omega
          · have := (Finset.mem_filter.mp hlo).2; dsimp only [peelA0] at this; omega
          · have := (Finset.mem_filter.mp hhi).2; dsimp only [peelB0] at this; omega
          · unfold S_mid_pt at hmid; split_ifs at hmid
            · have := Finset.mem_singleton.mp hmid; omega
            · simp at hmid
        · rcases Finset.mem_image.mp himg with ⟨m, hm_raw, hmk⟩
          have hmI := Finset.mem_Icc.mp (Finset.mem_inter.mp hm_raw).2
          have hu := (Finset.mem_inter.mp hm_raw).1
          simp only [Finset.mem_union] at hu
          rcases hu with ((htr | hlo) | hhi) | hmid
          · have := Finset.mem_Icc.mp htr; omega
          · have := (Finset.mem_filter.mp hlo).2; dsimp only [peelA0] at this; omega
          · have hm_hi := (Finset.mem_filter.mp hhi).2
            dsimp only [peelB0] at hm_hi
            omega
          · unfold S_mid_pt at hmid; split_ifs at hmid
            · have := Finset.mem_singleton.mp hmid; omega
            · simp at hmid

/-- Helper: `S - max p (S - q) = min (S - p) q` whenever `q ≤ S`. -/
lemma nat_sub_max_eq_min {S p q : ℕ} (hq : q ≤ S) :
    S - max p (S - q) = min (S - p) q := by
  rcases le_total p (S - q) with h | h
  · rw [max_eq_right h, Nat.sub_sub_self hq, min_eq_right (by omega)]
  · rw [max_eq_left h, min_eq_left (by omega)]

/-- Pure `ℕ` interval bounds used by `fin_harmonic_ge_14_1000`. -/
lemma nat_fin_bounds_core {T0 T B j : ℕ}
    (hT0 : 50000 ≤ T0) (hT_hi : T ≤ T0 + 13) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hj_le_B : j ≤ B) (hS_lo : 22 * T0 / 100 ≤ T - j) (hj_gt : T / 3 + T0 / 100 < j) :
    let S := T - j
    let a := S - (S - 1) / 2
    let b := S - max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
    let b_fin := min b (j - 1)
    1 ≤ a ∧ a ≤ b_fin ∧ 148 * T0 ≤ (b_fin - a) * 10000 + 9999 ∧
      1099 * T0 ≤ a * 10000 ∧ (a + b_fin) * 100 ≤ 85 * T0 := by
  intro S a b b_fin
  have hS_ge : 22 * T0 / 100 ≤ S := hS_lo
  have hS_le : S ≤ 70 * T0 / 100 := by
    have : S = T - j := rfl
    clear a b b_fin hS_lo hS_ge
    omega
  have ha_ge_half : S / 2 ≤ a := by
    have : a = S - (S - 1) / 2 := rfl
    clear b b_fin hT0 hT_hi hB_hi hj_le_B hS_lo hj_gt hS_ge hS_le
    omega
  have ha_le_half : a ≤ S / 2 + 1 := by
    have : a = S - (S - 1) / 2 := rfl
    clear b b_fin hT0 hT_hi hB_hi hj_le_B hS_lo hj_gt hS_ge hS_le ha_ge_half
    omega
  have ha_pos : 1 ≤ a := by
    clear b b_fin hT_hi hB_hi hj_le_B hS_lo hj_gt hS_le ha_le_half
    omega
  have ha_10000 : 1099 * T0 ≤ a * 10000 := by
    clear b b_fin hT_hi hB_hi hj_le_B hS_lo hj_gt hS_le ha_le_half ha_pos
    omega
  have hb_eq : b = min (S - (peelA0 T0 + 2)) (peelB0 T0 - 2) := by
    rcases le_or_gt (peelB0 T0 - 2) S with hle | hgt
    · exact nat_sub_max_eq_min hle
    · have h1 : S - (peelB0 T0 - 2) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hgt)
      have h2 : S - (peelA0 T0 + 2) ≤ peelB0 T0 - 2 := by
        have : S < peelB0 T0 - 2 := hgt
        clear a b b_fin hT0 hT_hi hB_hi hj_le_B hS_lo hj_gt hS_ge hS_le ha_ge_half ha_le_half
          ha_pos ha_10000 h1 hgt
        omega
      dsimp only [b]
      rw [h1, max_eq_left (Nat.zero_le _), min_eq_left h2]
  have h1a : 148 * T0 ≤ (S - (peelA0 T0 + 2) - a) * 10000 + 9999 ∧ a ≤ S - (peelA0 T0 + 2) := by
    dsimp only [peelA0]
    clear b b_fin hb_eq hT_hi hB_hi hj_le_B hS_lo hj_gt hS_le ha_ge_half ha_pos ha_10000
    omega
  have h1b : 148 * T0 ≤ (peelB0 T0 - 2 - a) * 10000 + 9999 ∧ a ≤ peelB0 T0 - 2 := by
    dsimp only [peelB0]
    clear b b_fin hb_eq hT_hi hB_hi hj_le_B hS_lo hj_gt hS_ge ha_ge_half ha_pos ha_10000 h1a
    omega
  have h2 : 148 * T0 ≤ (j - 1 - a) * 10000 + 9999 ∧ a ≤ j - 1 := by
    have hSj : S + j = T := by
      have : S = T - j := rfl
      clear a b b_fin hb_eq hT_hi hB_hi hj_le_B hS_lo hj_gt hS_le ha_ge_half ha_le_half
        ha_pos ha_10000 h1a h1b
      omega
    clear b b_fin hb_eq hT_hi hB_hi hj_le_B hS_lo hS_ge hS_le ha_ge_half ha_pos ha_10000 h1a h1b
    omega
  have hb_both : 148 * T0 ≤ (b - a) * 10000 + 9999 ∧ a ≤ b := by
    rw [hb_eq]
    rcases min_cases (S - (peelA0 T0 + 2)) (peelB0 T0 - 2) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact h1a
    · rw [heq]; exact h1b
  have hbfin_both : 148 * T0 ≤ (b_fin - a) * 10000 + 9999 ∧ a ≤ b_fin := by
    dsimp only [b_fin]
    rcases min_cases b (j - 1) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact hb_both
    · rw [heq]; exact h2
  have hsum : (a + b_fin) * 100 ≤ 85 * T0 := by
    have hle_j : b_fin ≤ j - 1 := Nat.min_le_right _ _
    have hSj : S + j = T := by
      have : S = T - j := rfl
      clear a b b_fin hb_eq hT_hi hB_hi hj_le_B hS_lo hj_gt hS_le ha_ge_half ha_le_half
        ha_pos ha_10000 h1a h1b h2 hb_both hbfin_both hle_j
      omega
    have hsum_j : (a + (j - 1)) * 100 ≤ 85 * T0 := by
      clear b_fin b hb_eq hS_lo hj_gt hS_ge hS_le ha_ge_half ha_pos ha_10000 h1a h1b h2
        hb_both hbfin_both hle_j
      omega
    exact le_trans (Nat.mul_le_mul_right 100 (Nat.add_le_add_left hle_j a)) hsum_j
  exact ⟨ha_pos, hbfin_both.2, hbfin_both.1, ha_10000, hsum⟩

/-- Helper for `peel_fin_marginal_on_S_bad`: uniform `14 / 1000` lower bound on the finishing-shell
harmonic sum `∑ z ∈ F_fin, 1 / z` whenever `j ∈ S_rem` and `T / 3 + T0 / 100 < j`. -/
lemma fin_harmonic_ge_14_1000 {T0 T B j : ℕ} {F F_fin : Finset ℕ}
    (hT0 : 50000 ≤ T0) (hT_hi : T ≤ T0 + 13) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hj_le_B : j ≤ B) (hS_lo : 22 * T0 / 100 ≤ T - j) (hj_gt : T / 3 + T0 / 100 < j)
    (hF_card : (Finset.Icc ((T - j) - ((T - j) - 1) / 2)
      ((T - j) - max (peelA0 T0 + 2) ((T - j) - (peelB0 T0 - 2))) \ F).card ≤ 80)
    (hF_fin_sub : F_fin ⊆ Finset.Icc ((T - j) - ((T - j) - 1) / 2)
      (min ((T - j) - max (peelA0 T0 + 2) ((T - j) - (peelB0 T0 - 2))) (j - 1)))
    (hF_fin_diff : Finset.Icc ((T - j) - ((T - j) - 1) / 2)
        (min ((T - j) - max (peelA0 T0 + 2) ((T - j) - (peelB0 T0 - 2))) (j - 1)) \ F_fin ⊆
      Finset.Icc ((T - j) - ((T - j) - 1) / 2)
        ((T - j) - max (peelA0 T0 + 2) ((T - j) - (peelB0 T0 - 2))) \ F) :
    (14 : ℝ) / 1000 ≤ ∑ z ∈ F_fin, (1 : ℝ) / (z : ℝ) := by
  set S := T - j
  set a := S - (S - 1) / 2
  set b := S - max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
  set b_fin := min b (j - 1)
  obtain ⟨ha_pos, ha_le_bfin, hdiff_nat, ha_10000, hsum_nat⟩ :=
    nat_fin_bounds_core hT0 hT_hi hB_hi hj_le_B hS_lo hj_gt
  have hF_fin_card : (Finset.Icc a b_fin \ F_fin).card ≤ 80 :=
    (Finset.card_le_card hF_fin_diff).trans hF_card
  have hZ_fin_base := sum_inv_subset_Icc_ge ha_pos ha_le_bfin hF_fin_sub hF_fin_card
  have hT0R : (50000 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have h80 : (80 : ℝ) / (a : ℝ) ≤ 15 / 1000 := by
    have ha_ge : 1099 * (T0 : ℝ) / 10000 ≤ (a : ℝ) := by
      have hR : 1099 * (T0 : ℝ) ≤ (a : ℝ) * 10000 := by exact_mod_cast ha_10000
      linarith only [hR]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hT0R, ha_ge]
  have hhr : (14 : ℝ) / 1000 ≤
      2 * ((b_fin - a + 1 : ℕ) : ℝ) / ((a : ℝ) + (b_fin : ℝ)) - (80 : ℝ) / (a : ℝ) := by
    refine harmonic_ratio_ge ha_pos ?_
    have hba1 : ((b_fin - a + 1 : ℕ) : ℝ) = (b_fin : ℝ) - (a : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub ha_le_bfin, Nat.cast_one]
    rw [hba1]
    have hdiffR : 148 * (T0 : ℝ) / 10000 - 1 ≤ (b_fin : ℝ) - (a : ℝ) := by
      have h1R : 148 * (T0 : ℝ) ≤ ((b_fin - a : ℕ) : ℝ) * 10000 + 9999 := by
        exact_mod_cast hdiff_nat
      rw [Nat.cast_sub ha_le_bfin] at h1R
      linarith only [h1R]
    have hsum_tight : (a : ℝ) + (b_fin : ℝ) ≤ 85 * (T0 : ℝ) / 100 := by
      have hR : ((a : ℝ) + (b_fin : ℝ)) * 100 ≤ 85 * (T0 : ℝ) := by exact_mod_cast hsum_nat
      linarith only [hR]
    have hsum_nn : 0 ≤ (a : ℝ) + (b_fin : ℝ) := by positivity
    have hmul1 : ((14 : ℝ) / 1000 + (80 : ℝ) / (a : ℝ)) * ((a : ℝ) + (b_fin : ℝ)) ≤
        ((29 : ℝ) / 1000) * ((a : ℝ) + (b_fin : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [h80]) hsum_nn
    have hmul2 : ((29 : ℝ) / 1000) * ((a : ℝ) + (b_fin : ℝ)) ≤
        ((29 : ℝ) / 1000) * (85 * (T0 : ℝ) / 100) :=
      mul_le_mul_of_nonneg_left hsum_tight (by norm_num)
    linarith only [hdiffR, hmul1, hmul2, hT0R]
  have hcast80 : ((80 : ℕ) : ℝ) = (80 : ℝ) := by norm_num
  rw [hcast80] at hZ_fin_base
  linarith only [hZ_fin_base, hhr]

/-- Finishing-marginal lower bound on every bad shell `j ∈ S_bad` that appears as `t.2` for some
tuple `t ∈ Ω_peel`. -/
lemma peel_fin_marginal_on_S_bad {T0 T A B k_split j : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ k ∈ Finset.Icc A B, 0 ≤ R k)
    (hR_ub : ∀ k ∈ Finset.Icc A B, (k : ℝ) * R k ≤ 102 / 100)
    (hR_band1 : ∀ k ∈ Finset.Icc A (k_split - 1),
      |(k : ℝ) * R k - (1 - ((k : ℝ) / T0) / (1 - (k : ℝ) / T0))| ≤
        (55 / 1000) * (((k : ℝ) / T0) / (1 - (k : ℝ) / T0)) + (6 / 1000))
    (hj : j ∈ S_bad T0 T A B k_split)
    (hex : ∃ t ∈ Ω_peel T0 T A B k_split, t.2 = j) :
    (1 / 1000 : ℝ) * R j ≤
      ∑ t ∈ (Ω_peel T0 T A B k_split).filter (fun t => t.2 = j),
        W_peel T0 T A B k_split R t := by
  have hj_Icc : j ∈ Finset.Icc A B := (Finset.mem_inter.mp hj).2
  have hjI := Finset.mem_Icc.mp hj_Icc
  have hRj_nn : 0 ≤ R j := hR_nn j hj_Icc
  have hW_nn : ∀ t ∈ (Ω_peel T0 T A B k_split).filter (fun t => t.2 = j),
      0 ≤ W_peel T0 T A B k_split R t := fun t ht =>
    (peel_tuples_valid_and_weights hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hR_nn hR_ub (Finset.mem_filter.mp ht).1).2.2.2.2.2.1
  -- Step 1: `j` appearing as `t.2` forces `T / 3 + T0 / 100 < j` because `Y_set` clips `y₁ ≤ T - 2k - 1`.
  have hj_gt : T / 3 + T0 / 100 < j := by
    by_contra hjle; push Not at hjle
    rcases hex with ⟨t, ht, htj⟩
    rcases Finset.mem_union.mp ht with ht2 | ht3
    · rcases Finset.mem_image.mp ht2 with ⟨k, hk, rfl⟩
      have hkf := Finset.mem_filter.mp hk
      dsimp only at htj
      omega
    · rcases Finset.mem_image.mp ht3 with ⟨⟨k, y₁⟩, hp, rfl⟩
      have ⟨hk_rem, hy₁⟩ := Finset.mem_sigma.mp hp
      have hk_bad : k ∈ S_bad T0 T A B k_split := (Finset.mem_filter.mp hk_rem).1
      have hspec := (Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hk_rem).2.2.2.2.2 y₁ hy₁
      have hy₁f := (Finset.mem_filter.mp hy₁).2
      have hy1_lt : y₁ < T - k - y₁ := hspec.1
      have hky1 : k ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy₁f.1).2 (h ▸ hk_bad)
      have hky2 : k ≠ T - k - y₁ := fun h => (Finset.mem_sdiff.mp hy₁f.2).2 (h ▸ hk_bad)
      have hs := sort3_spec hky1 hky2 (ne_of_lt hy1_lt)
      have hmax_eq : (sort3 k y₁ (T - k - y₁)).2 = max k (T - k - y₁) := by
        rw [hs.2.2.2.1]; omega
      rw [hmax_eq] at htj
      have hkj : k = j ∧ T - k - y₁ < k := by
        by_cases hle : T - k - y₁ ≤ k
        · rw [max_eq_left hle] at htj
          exact ⟨htj, lt_of_le_of_ne hle hky2.symm⟩
        · push Not at hle
          rw [max_eq_right hle.le] at htj
          exact absurd (htj ▸ hj) (Finset.mem_sdiff.mp hy₁f.2).2
      have hkle : k ≤ T / 3 + T0 / 100 := hkj.1 ▸ hjle
      have hy1_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hy₁).1
      have hy1_hi : y₁ ≤ T - 2 * k - 1 := by
        have h2 := hy1_Icc.2
        rw [ite_eq_left hkle] at h2
        exact le_trans h2 (Nat.min_le_right _ _)
      have hTk_ge : 2 * k + 1 ≤ T := by omega
      omega
  -- Step 2: Case split on `T - j < 22 * T0 / 100` (handled by `Ω_2`) vs `j ∈ S_rem` (handled by `Ω_3`).
  by_cases hlt22 : T - j < 22 * T0 / 100
  · have ⟨hTj_pair, hRj_le⟩ := R_le_R_sub_of_lt_22 hT0 hT_lo hT_hi hA_lo hA_hi hB_hi
      hks_lo hks_hi hR_ub hR_band1 hj hlt22
    have hTTj : T - (T - j) = j := by omega
    have ht_mem : ([T - j], j) ∈ (Ω_peel T0 T A B k_split).filter (fun t => t.2 = j) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_, rfl⟩
      exact Finset.mem_image.mpr ⟨T - j, hTj_pair, by rw [hTTj]⟩
    have hW_eq : W_peel T0 T A B k_split R ([T - j], j) = R j := by
      unfold W_peel pair_w
      dsimp only
      rw [ite_eq_left ⟨hTj_pair, hTTj.symm⟩, ite_eq_left hlt22, min_eq_right hRj_le]
    have hsingle := Finset.single_le_sum hW_nn ht_mem
    rw [hW_eq] at hsingle
    linarith
  · have hj_rem : j ∈ S_rem T0 T A B k_split := Finset.mem_filter.mpr ⟨hj, by omega⟩
    have hj_notlo : ¬ j < peelA0 T0 + 2 := by dsimp only [peelA0]; omega
    have hR1_ge : (1 / 10 : ℝ) * R j ≤ R1_val T0 T A B k_split R j :=
      R1_val_ge_tenth hT0 hT_lo hR_nn hj_rem hj_gt
    have hZ_lo : (34 : ℝ) / 100 ≤ Z_val T0 T A B k_split j :=
      Z_val_ge_34 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hj_rem
    have hZ_hi : Z_val T0 T A B k_split j ≤ 1 :=
      Z_val_le_one hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hj_rem hj_notlo
    have hZ_pos : 0 < Z_val T0 T A B k_split j := by linarith
    have hspec := Y_set_image_sub_spec hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hj_rem
    set S := T - j
    set lo := max (peelA0 T0 + 2) (S - (peelB0 T0 - 2))
    set hi := if j ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * j - 1) else (S - 1) / 2
    set a := S - hi
    set b := S - lo
    set F := (Y_set T0 T A B k_split j).image (fun y₁ => S - y₁)
    rcases hspec with ⟨ha_pos, _hab, _hb_le, hF_sub, hF_card, hlt_spec⟩
    have hhi_eq : hi = (S - 1) / 2 := by dsimp only [hi]; rw [ite_eq_right (by omega)]
    set Y_fin := (Y_set T0 T A B k_split j).filter (fun y₁ => S - y₁ < j)
    set F_fin := Y_fin.image (fun y₁ => S - y₁)
    set b_fin := min b (j - 1)
    have hphi_eq : ∀ y₁ ∈ Y_fin, phi T0 T k_split j y₁ = (1 : ℝ) / ((S - y₁ : ℕ) : ℝ) := by
      intro y₁ _
      unfold phi
      dsimp only
      have hfalse : ¬ (88 * T0 / 100 < T ∧ j < peelA0 T0 + 2 ∧
          T - (k_split - 2) - (peelA0 T0 + 2) < T - j - y₁) := fun h => hj_notlo h.2.1
      rw [ite_eq_right hfalse]
    -- Map `Y_fin` injectively into `(Ω_peel).filter (·.2 = j)` via `sort3 j y₁ (S - y₁)`.
    set img := Y_fin.image (fun y₁ => sort3 j y₁ (S - y₁))
    have himg_sub : img ⊆ (Ω_peel T0 T A B k_split).filter (fun t => t.2 = j) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨y₁, hy₁_fin, rfl⟩
      have hy₁f := Finset.mem_filter.mp hy₁_fin
      have hy₁ := hy₁f.1
      have hlt_j : S - y₁ < j := hy₁f.2
      have hsp := hlt_spec y₁ hy₁
      have hy1_lt : y₁ < S - y₁ := hsp.1
      have hs := sort3_spec (ne_of_gt (lt_trans hy1_lt hlt_j)) (ne_of_gt hlt_j) (ne_of_lt hy1_lt)
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨j, y₁⟩, Finset.mem_sigma.mpr ⟨hj_rem, hy₁⟩, rfl⟩
      · rw [hs.2.2.2.1]; omega
    have hsum_le : ∑ t ∈ img, W_peel T0 T A B k_split R t ≤
        ∑ t ∈ (Ω_peel T0 T A B k_split).filter (fun t => t.2 = j),
          W_peel T0 T A B k_split R t :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun t ht _ => hW_nn t ht)
    have hsum_img : ∑ t ∈ img, W_peel T0 T A B k_split R t =
        (R1_val T0 T A B k_split R j / Z_val T0 T A B k_split j) *
          ∑ z ∈ F_fin, (1 : ℝ) / (z : ℝ) := by
      rw [Finset.mul_sum]
      have h1 : ∑ t ∈ img, W_peel T0 T A B k_split R t =
          ∑ y₁ ∈ Y_fin, W_peel T0 T A B k_split R (sort3 j y₁ (S - y₁)) := by
        refine Finset.sum_image ?_
        intro y1 hy1 y2 hy2 heq
        have hy1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy1)).1
        have hy2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy2)).1
        have hpair := sort3_inj_on_sigma hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi
          (p1 := ⟨j, y1⟩) (p2 := ⟨j, y2⟩)
          (Finset.mem_sigma.mpr ⟨hj_rem, hy1'⟩) (Finset.mem_sigma.mpr ⟨hj_rem, hy2'⟩) heq
        exact (Sigma.mk.inj_iff.mp hpair).2 |> eq_of_heq
      rw [h1]
      have h2 : ∑ y₁ ∈ Y_fin, W_peel T0 T A B k_split R (sort3 j y₁ (S - y₁)) =
          ∑ y₁ ∈ Y_fin, (R1_val T0 T A B k_split R j / Z_val T0 T A B k_split j) *
            ((1 : ℝ) / ((S - y₁ : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun y₁ hy₁ => ?_
        have hy₁' := (Finset.mem_filter.mp hy₁).1
        rw [W_peel_on_sort3 hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hj_rem hy₁', hphi_eq y₁ hy₁]
        ring
      rw [h2]
      refine Finset.sum_nbij (fun y₁ => S - y₁) ?_ ?_ ?_ ?_
      · intro y₁ hy₁; exact Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
      · intro y1 hy1 y2 hy2 heq
        have h1' := (hlt_spec y1 (Finset.mem_filter.mp (Finset.mem_coe.mp hy1)).1).1
        have h2' := (hlt_spec y2 (Finset.mem_filter.mp (Finset.mem_coe.mp hy2)).1).1
        dsimp only [S] at heq h1' h2'; omega
      · intro z hz
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨y₁, hy₁, rfl⟩
        exact ⟨y₁, Finset.mem_coe.mpr hy₁, rfl⟩
      · intro _ _; rfl
    -- Lower bound `∑ z ∈ F_fin, 1 / z ≥ 14 / 1000` uniformly via `fin_harmonic_ge_14_1000`.
    have hF_fin_sub : F_fin ⊆ Finset.Icc a b_fin := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y₁, hy₁_fin, rfl⟩
      have hy₁f := Finset.mem_filter.mp hy₁_fin
      have hzF : S - y₁ ∈ F := Finset.mem_image.mpr ⟨y₁, hy₁f.1, rfl⟩
      have hzI := Finset.mem_Icc.mp (hF_sub hzF)
      refine Finset.mem_Icc.mpr ⟨hzI.1, le_min hzI.2 (by have := hy₁f.2; omega)⟩
    have hF_fin_diff : Finset.Icc a b_fin \ F_fin ⊆ Finset.Icc a b \ F := by
      intro z hz
      have hzs := Finset.mem_sdiff.mp hz
      have hzI := Finset.mem_Icc.mp hzs.1
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hzI.1, le_trans hzI.2 (Nat.min_le_left _ _)⟩, ?_⟩
      intro hzF
      rcases Finset.mem_image.mp hzF with ⟨y₁, hy₁, hzy⟩
      apply hzs.2
      refine Finset.mem_image.mpr ⟨y₁, Finset.mem_filter.mpr ⟨hy₁, ?_⟩, hzy⟩
      have hle_j : z ≤ j - 1 := le_trans hzI.2 (Nat.min_le_right _ _)
      omega
    have hhi_if : (if j ≤ T / 3 + T0 / 100 then min ((S - 1) / 2) (T - 2 * j - 1) else (S - 1) / 2) =
        (S - 1) / 2 := ite_eq_right (by omega)
    rw [hhi_if] at hF_card
    have ha_eq' : a = S - (S - 1) / 2 := by dsimp only [a]; rw [hhi_eq]
    rw [ha_eq'] at hF_fin_sub hF_fin_diff
    have hZ_fin_ge : (14 : ℝ) / 1000 ≤ ∑ z ∈ F_fin, (1 : ℝ) / (z : ℝ) :=
      fin_harmonic_ge_14_1000 hT0 hT_hi hB_hi hjI.2 (Finset.mem_filter.mp hj_rem).2 hj_gt
        hF_card hF_fin_sub hF_fin_diff
    have hratio_ge : (1 / 10 : ℝ) * R j ≤
        R1_val T0 T A B k_split R j / Z_val T0 T A B k_split j := by
      calc (1 / 10 : ℝ) * R j = ((1 / 10 : ℝ) * R j) / 1 := (div_one _).symm
        _ ≤ R1_val T0 T A B k_split R j / Z_val T0 T A B k_split j :=
            div_le_div₀ (by linarith) hR1_ge hZ_pos hZ_hi
    have hprod_ge : ((1 / 10 : ℝ) * R j) * ((14 : ℝ) / 1000) ≤
        (R1_val T0 T A B k_split R j / Z_val T0 T A B k_split j) *
          ∑ z ∈ F_fin, (1 : ℝ) / (z : ℝ) :=
      mul_le_mul hratio_ge hZ_fin_ge (by norm_num) (div_nonneg (by linarith) hZ_pos.le)
    rw [hsum_img] at hsum_le
    linarith only [hRj_nn, hprod_ge, hsum_le]

/-- **Main Stage 4.2 Peeling Theorem** (Module 1 of `Erdos390Stage4Shells`):
For any smooth shell profile `R` on `[A, B]` satisfying the Band 1 (`[A, k_split - 1]`) and
Band 2/3 (`[k_split + 8, B]`, tolerance `21 / 1000`) bounds, the explicit finite tuple collection
`Ω_peel` and weights `W_peel`:
1. Partition `Finset.Icc A B` into `S_bad` (`|S_bad| ≤ 40`) and the strictly `T`-symmetric good
   set `U_good = Finset.Icc A B \ S_bad` (free of endpoints, midpoint `T / 2`, and transition zone).
2. Contain only valid strict-max tuples of length `r ∈ {2, 3}` with finishing shell
   `fin ≥ ⌊0.25 T0⌋`, exact sum `T`, and weight `0 ≤ W_peel t ≤ 600 * T0 ^ (-(t.1.length : ℤ))`.
3. Exactly cancel `R` on `S_bad` (`R' k = 0`) while shifting every good shell `k ∈ U_good` by at
   most `0 ≤ R k - R' k` and `k * (R k - R' k) ≤ 250 / T0`.
4. Guarantee `(1 / 1000) * R j` finishing marginal on every bad shell `j ∈ S_bad` that appears as
   a finishing shell `t.2 = j` of some tuple in `Ω_peel`, and `25 * T0 / 100 + 5 ≤ t.2` whenever
   `t.2 ∈ U_good`. -/
theorem peel_bad_shells {T0 T A B k_split : ℕ} {R : ℕ → ℝ}
    (hT0 : 50000 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T) (hT_hi : T ≤ T0 + 13)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_nn : ∀ k ∈ Finset.Icc A B, 0 ≤ R k)
    (hR_ub : ∀ k ∈ Finset.Icc A B, (k : ℝ) * R k ≤ 102 / 100)
    (hR_band1 : ∀ k ∈ Finset.Icc A (k_split - 1),
      |(k : ℝ) * R k - (1 - ((k : ℝ) / T0) / (1 - (k : ℝ) / T0))| ≤
        (55 / 1000) * (((k : ℝ) / T0) / (1 - (k : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ k ∈ Finset.Icc (k_split + 8) B,
      |(k : ℝ) * R k - (9875 / 10000)| ≤ 21 / 1000) :
    let Ω := Ω_peel T0 T A B k_split
    let W := W_peel T0 T A B k_split R
    let R' := fun k => R k - ∑ t ∈ Ω,
      ((t.1.count k + (if t.2 = k then 1 else 0) : ℕ) : ℝ) * W t
    (S_bad T0 T A B k_split).card ≤ 40 ∧
    (∀ k ∈ U_good T0 T A B k_split, T - k ∈ Finset.Icc A B →
      T - k ∈ U_good T0 T A B k_split) ∧
    (∀ k ∈ U_good T0 T A B k_split,
      peelA0 T0 + 2 ≤ k ∧ k ≤ peelB0 T0 - 2 ∧ 2 * k ≠ T ∧
        (k < k_split - 2 ∨ k_split + 8 < k)) ∧
    (∀ t ∈ Ω,
      (t.1.length = 1 ∨ t.1.length = 2) ∧
      (∀ s ∈ t.1, A ≤ s ∧ s < t.2) ∧
      (A ≤ t.2 ∧ t.2 ≤ B) ∧
      25 * T0 / 100 ≤ t.2 ∧
      t.1.sum + t.2 = T ∧
      0 ≤ W t ∧
      W t ≤ 600 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) ∧
    (∀ k ∈ S_bad T0 T A B k_split, R' k = 0) ∧
    (∀ k ∈ U_good T0 T A B k_split,
      0 ≤ R k - R' k ∧ (k : ℝ) * (R k - R' k) ≤ 250 / (T0 : ℝ)) ∧
    (∀ j ∈ S_bad T0 T A B k_split, (∃ t ∈ Ω, t.2 = j) →
      (1 / 1000 : ℝ) * R j ≤ ∑ t ∈ Ω.filter (fun t => t.2 = j), W t) ∧
    (∀ t ∈ Ω, t.2 ∈ U_good T0 T A B k_split → 25 * T0 / 100 + 5 ≤ t.2) := by
  refine ⟨S_bad_card_le hA_lo hB_hi,
    fun k hk hTk => U_good_symm hT0 hT_lo hB_hi hk hTk,
    fun k hk => (U_good_props hk).2.2,
    fun t ht => peel_tuples_valid_and_weights hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi
      hks_lo hks_hi hR_nn hR_ub ht,
    fun k hk => ?_,
    fun k hk => ?_,
    fun j hj hex => peel_fin_marginal_on_S_bad hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi
      hks_lo hks_hi hR_nn hR_ub hR_band1 hj hex,
    fun t ht hfin => peel_fin_U_good_ge hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi
      hks_lo hks_hi ht hfin⟩
  · have hk_Icc : k ∈ Finset.Icc A B := (Finset.mem_inter.mp hk).2
    have hceq := peel_contrib_eq hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hR_ub hR_band1 hk_Icc
    rw [ite_eq_left hk] at hceq
    dsimp only
    rw [hceq, sub_self]
  · have hsh := peel_shift_on_U_good hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hR_nn hR_ub hR_band1 hR_band2 hk
    dsimp only
    have hsub : R k - (R k - ∑ t ∈ Ω_peel T0 T A B k_split,
        ((t.1.count k + (if t.2 = k then 1 else 0) : ℕ) : ℝ) * W_peel T0 T A B k_split R t) =
      ∑ t ∈ Ω_peel T0 T A B k_split,
        ((t.1.count k + (if t.2 = k then 1 else 0) : ℕ) : ℝ) * W_peel T0 T A B k_split R t := by
      ring
    rw [hsub]
    exact hsh

end Erdos390Stage4ShellsPeel
