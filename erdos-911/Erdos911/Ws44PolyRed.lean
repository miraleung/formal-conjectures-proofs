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
public import Erdos911.Defs
public import Erdos911.Ws44GraphBase
public import Erdos911.Ws44ProbBase

/-!
# WS44 Section 3: Polynomial Maximum-Degree Reduction

Formalization of Section 3 (Propositions 3.1, 3.2, Corollary 3.3, Propositions 3.4, 3.5, and
Proposition 3.6) of Howe, Huffman, Kohlmeyer, and Kruer,
*Size Ramsey Numbers at High Average Degree*, for Erdős Problem 911 (`WS44`).
-/

set_option linter.unusedSectionVars false

@[expose] public section

open SimpleGraph Erdos911

namespace Erdos911Ws44

/- ## 1. Elementary Analytic, Graph, and Probabilistic Helpers -/

lemma log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) h1

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h1
    _ = 1 := Real.log_exp 1

lemma log_le_div_add_log {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    Real.log u ≤ u / c + Real.log c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hc)
  rw [Real.log_div hu.ne' hc.ne'] at h
  linarith

lemma geom_half_sum_le (k : ℕ) :
    ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ j ∈ Finset.range (k + 1), ((1 : ℝ) / 2) ^ j =
        2 - 2 * ((1 : ℝ) / 2) ^ (k + 1) := by
      clear ih
      induction k with
      | zero => norm_num
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        ring
    rw [hsum]
    have hnn : 0 ≤ ((1 : ℝ) / 2) ^ (k + 1) := by positivity
    linarith

lemma weighted_geom_half_sum_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℝ) * ((1 : ℝ) / 2) ^ j ≤ 2 := by
  cases k with
  | zero => simp
  | succ m =>
    have hclosed : ∀ n : ℕ,
        ∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((1 : ℝ) / 2) ^ j =
          2 - ((n : ℝ) + 2) * ((1 : ℝ) / 2) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    rw [hclosed m]
    have hnn : 0 ≤ ((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m := by positivity
    linarith

lemma sum_pow_two_le_two_mul (D : ℕ) :
    ∑ j ∈ (Finset.range (D + 1)).filter (fun j => 2 ^ j ≤ D), 2 ^ j ≤ 2 * D := by
  by_cases hD : D = 0
  · subst hD
    have hfilt : (Finset.range 1).filter (fun j => 2 ^ j ≤ 0) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro _
      have := Nat.one_le_two_pow (n := j)
      omega
    rw [hfilt]
    simp
  · have hDpos : 0 < D := Nat.pos_of_ne_zero hD
    let k := Nat.log 2 D
    have hsub : (Finset.range (D + 1)).filter (fun j => 2 ^ j ≤ D) ⊆ Finset.range (k + 1) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      have hle : j ≤ Nat.log 2 D := Nat.le_log_of_pow_le (by norm_num) hj.2
      omega
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
    calc ∑ j ∈ (Finset.range (D + 1)).filter (fun j => 2 ^ j ≤ D), 2 ^ j
        ≤ ∑ j ∈ Finset.range (k + 1), 2 ^ j := Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ (k + 1) - 1 := hgeom (k + 1)
      _ ≤ 2 * 2 ^ k := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
      _ ≤ 2 * D := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hD)

lemma dyadic_recip_sum_le {d : ℕ} (hd : 1 ≤ d) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, d < 2 * 2 ^ j) :
    ∑ j ∈ J, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ 4 / (d : ℝ) := by
  by_cases hne : J.Nonempty
  · let j₀ := J.min' hne
    have hj₀ : j₀ ∈ J := Finset.min'_mem J hne
    have hlt : d < 2 * 2 ^ j₀ := hJ j₀ hj₀
    let jmax := J.max' hne
    have hsub : J ⊆ (Finset.range (jmax - j₀ + 1)).image (fun t => j₀ + t) := by
      intro j hj
      rw [Finset.mem_image]
      refine ⟨j - j₀, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : j ≤ jmax := Finset.le_max' J j hj
        have hge : j₀ ≤ j := Finset.min'_le J j hj
        omega
      · have hge : j₀ ≤ j := Finset.min'_le J j hj
        omega
    have hsum_le : ∑ j ∈ J, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤
        ∑ t ∈ Finset.range (jmax - j₀ + 1), (1 : ℝ) / ((2 ^ (j₀ + t) : ℕ) : ℝ) := by
      calc ∑ j ∈ J, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ)
          ≤ ∑ j ∈ (Finset.range (jmax - j₀ + 1)).image (fun t => j₀ + t),
              (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ t ∈ Finset.range (jmax - j₀ + 1), (1 : ℝ) / ((2 ^ (j₀ + t) : ℕ) : ℝ) := by
            rw [Finset.sum_image]
            intro a _ b _ h
            dsimp only at h
            omega
    have hfac : ∑ t ∈ Finset.range (jmax - j₀ + 1), (1 : ℝ) / ((2 ^ (j₀ + t) : ℕ) : ℝ) =
        ((1 : ℝ) / ((2 ^ j₀ : ℕ) : ℝ)) *
          ∑ t ∈ Finset.range (jmax - j₀ + 1), ((1 : ℝ) / 2) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
      ring
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2pos : (0 : ℝ) < ((2 ^ j₀ : ℕ) : ℝ) := by positivity
    have h2gt : (d : ℝ) / 2 < ((2 ^ j₀ : ℕ) : ℝ) := by
      have : (d : ℝ) < 2 * ((2 ^ j₀ : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    have hrecip : (1 : ℝ) / ((2 ^ j₀ : ℕ) : ℝ) ≤ 2 / (d : ℝ) := by
      rw [div_le_div_iff₀ h2pos hdpos]
      linarith
    calc ∑ j ∈ J, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ)
        ≤ ((1 : ℝ) / ((2 ^ j₀ : ℕ) : ℝ)) *
            ∑ t ∈ Finset.range (jmax - j₀ + 1), ((1 : ℝ) / 2) ^ t := by
          rw [← hfac]; exact hsum_le
      _ ≤ ((1 : ℝ) / ((2 ^ j₀ : ℕ) : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (geom_half_sum_le _) (by positivity)
      _ ≤ (2 / (d : ℝ)) * 2 := mul_le_mul_of_nonneg_right hrecip (by norm_num)
      _ = 4 / (d : ℝ) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

lemma card_pow_two_interval_le {A : ℝ} (_hA : 0 < A) {C : ℕ} (hC : 1 ≤ C) (U : Finset ℕ)
    (hU : ∀ j ∈ U, A < ((2 ^ j : ℕ) : ℝ) ∧ ((2 ^ j : ℕ) : ℝ) ≤ (C : ℝ) * A) :
    U.card ≤ C := by
  by_cases hne : U.Nonempty
  · let j₀ := U.min' hne
    have hj₀ : j₀ ∈ U := Finset.min'_mem U hne
    have hgt : A < ((2 ^ j₀ : ℕ) : ℝ) := (hU j₀ hj₀).1
    have hsub : U ⊆ (Finset.range C).image (fun t => j₀ + t) := by
      intro j hj
      have hge : j₀ ≤ j := Finset.min'_le U j hj
      have hle : ((2 ^ j : ℕ) : ℝ) ≤ (C : ℝ) * A := (hU j hj).2
      have hdiff : j - j₀ < C := by
        by_contra hnot
        push Not at hnot
        have hpow_ge : C ≤ 2 ^ (j - j₀) := by
          calc C ≤ j - j₀ := hnot
            _ ≤ 2 ^ (j - j₀) := le_of_lt (Nat.lt_two_pow_self)
        have h1 : (C : ℝ) * A < ((2 ^ (j - j₀) : ℕ) : ℝ) * ((2 ^ j₀ : ℕ) : ℝ) := by
          have hC' : (C : ℝ) ≤ ((2 ^ (j - j₀) : ℕ) : ℝ) := by exact_mod_cast hpow_ge
          have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
          have hmul1 : (C : ℝ) * A < (C : ℝ) * ((2 ^ j₀ : ℕ) : ℝ) :=
            mul_lt_mul_of_pos_left hgt hCpos
          have hmul2 : (C : ℝ) * ((2 ^ j₀ : ℕ) : ℝ) ≤
              ((2 ^ (j - j₀) : ℕ) : ℝ) * ((2 ^ j₀ : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hC' (by positivity)
          linarith
        have h2 : ((2 ^ (j - j₀) : ℕ) : ℝ) * ((2 ^ j₀ : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) := by
          rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hge]
        linarith
      rw [Finset.mem_image]
      exact ⟨j - j₀, Finset.mem_range.mpr hdiff, by omega⟩
    calc U.card ≤ ((Finset.range C).image (fun t => j₀ + t)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range C).card := Finset.card_image_le
      _ = C := Finset.card_range C
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le C

/-- Greedy coloring of a graph on `Fin N` with maximum degree `< K` using `K` colors. -/
theorem exists_proper_coloring_of_deg_lt {N K : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (hK : ∀ v : Fin N, H.degree v < K) :
    ∃ c : Fin N → Fin K, ∀ u v : Fin N, H.Adj u v → c u ≠ c v := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨Fin.elim0, fun u => u.elim0⟩
  · have hKpos : 0 < K := lt_of_le_of_lt (Nat.zero_le _) (hK ⟨0, Nat.pos_of_ne_zero hN⟩)
    suffices h : ∀ m : ℕ, ∀ hm : m ≤ N,
        ∃ c : Fin m → Fin K, ∀ (u v : Fin m),
          H.Adj ⟨u.1, lt_of_lt_of_le u.2 hm⟩ ⟨v.1, lt_of_lt_of_le v.2 hm⟩ → c u ≠ c v by
      rcases h N le_rfl with ⟨c, hc⟩
      exact ⟨c, fun u v huv => hc u v huv⟩
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun u => u.elim0⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨c, hc⟩
      let v₀ : Fin N := ⟨m, hm⟩
      let used : Finset (Fin K) :=
        (Finset.univ.filter (fun u : Fin m => H.Adj ⟨u.1, by omega⟩ v₀)).image c
      have hused_lt : used.card < K := by
        have h1 : used.card ≤
            (Finset.univ.filter (fun u : Fin m => H.Adj ⟨u.1, by omega⟩ v₀)).card :=
          Finset.card_image_le
        have h2 : (Finset.univ.filter (fun u : Fin m => H.Adj ⟨u.1, by omega⟩ v₀)).card ≤
            H.degree v₀ := by
          rw [SimpleGraph.degree]
          refine Finset.card_le_card_of_injOn (fun u : Fin m => (⟨u.1, by omega⟩ : Fin N)) ?_ ?_
          · intro u hu
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.mem_neighborFinset] at hu ⊢
            exact hu.symm
          · intro u₁ _ u₂ _ heq
            exact Fin.ext (Fin.mk.inj heq)
        exact lt_of_le_of_lt (h1.trans h2) (hK v₀)
      have hex : ∃ k : Fin K, k ∉ used := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin K)) ⊆ used := fun k _ => hall k
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      rcases hex with ⟨k₀, hk₀⟩
      let c' : Fin (m + 1) → Fin K := fun u =>
        if h : u.1 < m then c ⟨u.1, h⟩ else k₀
      refine ⟨c', fun u v huv => ?_⟩
      by_cases hu : u.1 < m <;> by_cases hv : v.1 < m
      · simp only [c', dite_eq_left hu, dite_eq_left hv]
        exact hc ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv
      · simp only [c', dite_eq_left hu, dite_eq_right hv]
        have hveq : (⟨v.1, lt_of_lt_of_le v.2 hm⟩ : Fin N) = v₀ :=
          Fin.ext (by dsimp [v₀]; omega)
        rw [hveq] at huv
        intro heq
        apply hk₀
        rw [← heq]
        exact Finset.mem_image.mpr
          ⟨⟨u.1, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
      · simp only [c', dite_eq_right hu, dite_eq_left hv]
        have hueq : (⟨u.1, lt_of_lt_of_le u.2 hm⟩ : Fin N) = v₀ :=
          Fin.ext (by dsimp [v₀]; omega)
        rw [hueq] at huv
        intro heq
        apply hk₀
        rw [heq]
        exact Finset.mem_image.mpr
          ⟨⟨v.1, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩, rfl⟩
      · exfalso
        have huv_eq : (⟨u.1, lt_of_lt_of_le u.2 hm⟩ : Fin N) = ⟨v.1, lt_of_lt_of_le v.2 hm⟩ :=
          Fin.ext (by dsimp; omega)
        rw [huv_eq] at huv
        exact H.loopless.irrefl _ huv

/-- Closed ball of vertices reachable from `v` by a walk of length `≤ k` in `H`. -/
def walkBall {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (v : Fin N) :
    ℕ → Finset (Fin N)
  | 0 => {v}
  | k + 1 => walkBall H v k ∪ (walkBall H v k).biUnion (fun u => H.neighborFinset u)

lemma walkBall_subset_succ {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (v : Fin N) (k : ℕ) : walkBall H v k ⊆ walkBall H v (k + 1) :=
  Finset.subset_union_left

lemma walkBall_mono {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (v : Fin N) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : walkBall H v k₁ ⊆ walkBall H v k₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (walkBall_subset_succ H v _)

lemma walkBall_step {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (v : Fin N) {u w : Fin N} (k : ℕ) (hu : u ∈ walkBall H v k) (huw : H.Adj u w) :
    w ∈ walkBall H v (k + 1) :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨u, hu, (SimpleGraph.mem_neighborFinset H u w).mpr huw⟩)

lemma mem_walkBall_of_walk {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {v w : Fin N} (p : H.Walk v w) :
    ∀ k, p.length ≤ k → w ∈ walkBall H v k := by
  have hgen : ∀ {x y : Fin N} (q : H.Walk x y) (m : ℕ),
      x ∈ walkBall H v m → y ∈ walkBall H v (m + q.length) := by
    intro x y q
    induction q with
    | nil => intro m hm; simpa using hm
    | @cons a b c hab q' ih =>
      intro m hm
      have hb : b ∈ walkBall H v (m + 1) := walkBall_step H v m hm hab
      have hc := ih (m + 1) hb
      have heq : m + 1 + q'.length = m + (q'.length + 1) := by omega
      simpa [SimpleGraph.Walk.length_cons, heq] using hc
  intro k hk
  have hmem : w ∈ walkBall H v (0 + p.length) := hgen p 0 (Finset.mem_singleton_self v)
  exact walkBall_mono H v (by omega) hmem

lemma card_walkBall_le {N D : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hD : ∀ w : Fin N, H.degree w ≤ D) (v : Fin N) (k : ℕ) :
    (walkBall H v k).card ≤ (D + 1) ^ k := by
  induction k with
  | zero => simp [walkBall]
  | succ k ih =>
    have h1 : (walkBall H v (k + 1)).card ≤
        (walkBall H v k).card +
          ((walkBall H v k).biUnion (fun u => H.neighborFinset u)).card :=
      Finset.card_union_le _ _
    have h2 : ((walkBall H v k).biUnion (fun u => H.neighborFinset u)).card ≤
        (walkBall H v k).card * D := by
      calc _ ≤ ∑ u ∈ walkBall H v k, (H.neighborFinset u).card := Finset.card_biUnion_le
        _ = ∑ u ∈ walkBall H v k, H.degree u := rfl
        _ ≤ ∑ _u ∈ walkBall H v k, D := Finset.sum_le_sum fun u _ => hD u
        _ = (walkBall H v k).card * D := by simp
    calc (walkBall H v (k + 1)).card
        ≤ (walkBall H v k).card * (D + 1) := by nlinarith
      _ ≤ (D + 1) ^ k * (D + 1) := Nat.mul_le_mul_right _ ih
      _ = (D + 1) ^ (k + 1) := (pow_succ (D + 1) k).symm

/-- Coloring with `(D + 1)^a + 1` colors that is injective on every `H`-connected subset of
cardinality at most `a`, when `Δ(H) ≤ D`. -/
theorem exists_coloring_injective_on_connected {N D a : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (hD : ∀ w : Fin N, H.degree w ≤ D) :
    ∃ c : Fin N → Fin ((D + 1) ^ a + 1),
      ∀ W : Finset (Fin N), W.card ≤ a → (inducedFin H W).Connected →
        Set.InjOn c (W : Set (Fin N)) := by
  classical
  let Ha : SimpleGraph (Fin N) :=
    { Adj := fun u v => u ≠ v ∧ ∃ p : H.Walk u v, p.length ≤ a
      symm := ⟨fun _ _ ⟨hne, p, hp⟩ => ⟨hne.symm, p.reverse, by simpa using hp⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hdeg_lt : ∀ v : Fin N, Ha.degree v < (D + 1) ^ a + 1 := by
    intro v
    have hsub : Ha.neighborFinset v ⊆ walkBall H v a := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases hw with ⟨_, p, hp⟩
      exact mem_walkBall_of_walk H p a hp
    have hle : Ha.degree v ≤ (walkBall H v a).card := Finset.card_le_card hsub
    have hpow := card_walkBall_le H hD v a
    omega
  rcases exists_proper_coloring_of_deg_lt Ha hdeg_lt with ⟨c, hc⟩
  refine ⟨c, fun W hW hconn u hu v hv hcuv => ?_⟩
  by_contra hne
  have hu' : u ∈ Set.range (W.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hu
  have hv' : v ∈ Set.range (W.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hv
  rcases hu' with ⟨iu, rfl⟩
  rcases hv' with ⟨iv, rfl⟩
  rcases hconn iu iv with ⟨p⟩
  let q := p.toPath
  have hqlen : q.1.length ≤ W.card := by
    have hnd : q.1.support.Nodup := q.2.support_nodup
    have hlen : q.1.support.length ≤ Fintype.card (Fin W.card) := hnd.length_le_card
    have hsup : q.1.support.length = q.1.length + 1 := SimpleGraph.Walk.length_support q.1
    rw [Fintype.card_fin] at hlen
    omega
  let pH : H.Walk (W.orderEmbOfFin rfl iu) (W.orderEmbOfFin rfl iv) :=
    q.1.map ⟨W.orderEmbOfFin rfl, fun h => h⟩
  have hpHlen : pH.length ≤ a := by
    rw [SimpleGraph.Walk.length_map]
    omega
  exact hc _ _ ⟨hne, pH, hpHlen⟩ hcuv

/-- For a bipartite graph `G` with parts `A, B`, `e(G) = ∑ x ∈ A, G.degree x`. -/
lemma bipartite_edgeSet_ncard_eq_sum_left {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    G.edgeSet.ncard = ∑ x ∈ A, G.degree x := by
  have h1 := two_mul_edgeSet_ncard_eq_sum_degree G
  have hzero : ∀ v ∉ A ∪ B, G.degree v = 0 := by
    intro v hv
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rcases hbip v w hw with ⟨hA, _⟩ | ⟨hB, _⟩
    · exact hv (Finset.mem_union_left _ hA)
    · exact hv (Finset.mem_union_right _ hB)
  have hsum_all : ∑ v : Fin n, G.degree v = (∑ x ∈ A, G.degree x) + (∑ y ∈ B, G.degree y) := by
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hzero v hv
  have hABeq : ∑ x ∈ A, G.degree x = ∑ y ∈ B, G.degree y := by
    have hL : ∀ x ∈ A, G.degree x = ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
      intro x hx
      rw [SimpleGraph.degree, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      constructor
      · intro hxy
        rcases hbip x y hxy with ⟨_, hyB⟩ | ⟨hxB, _⟩
        · exact ⟨hyB, hxy⟩
        · exact absurd hxB (Finset.disjoint_left.mp hdisj hx)
      · exact fun h => h.2
    have hR : ∀ y ∈ B, G.degree y = ∑ x ∈ A, if G.Adj x y then 1 else 0 := by
      intro y hy
      rw [SimpleGraph.degree, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      constructor
      · intro hyx
        rcases hbip y x hyx with ⟨hyA, _⟩ | ⟨_, hxA⟩
        · exact absurd hyA (Finset.disjoint_right.mp hdisj hy)
        · exact ⟨hxA, hyx.symm⟩
      · exact fun h => h.2.symm
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
  omega

lemma bipartite_edgeSet_ncard_eq_sum_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    G.edgeSet.ncard = ∑ y ∈ B, G.degree y :=
  bipartite_edgeSet_ncard_eq_sum_left G hdisj.symm (fun u v h => (hbip u v h).symm)

/-- Orienting edges from larger to smaller degree and taking a random bipartition yields a
bipartite subgraph `G₁ ≤ G` with at least `e(G) / 4` edges where left endpoints have original
degree at least their right neighbors. -/
theorem exists_oriented_bipartite_ge_quarter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∃ (L R : Finset (Fin n)) (G₁ : SimpleGraph (Fin n)),
      Disjoint L R ∧ G₁ ≤ G ∧
      (∀ u v, G₁.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)) ∧
      (∀ u ∈ L, ∀ v ∈ R, G₁.Adj u v → G.degree v ≤ G.degree u) ∧
      G.edgeSet.ncard ≤ 4 * G₁.edgeSet.ncard := by
  classical
  let dir : Fin n → Fin n → Prop := fun u v =>
    G.Adj u v ∧ (G.degree v < G.degree u ∨ (G.degree u = G.degree v ∧ u < v))
  let P := bernoulliDist (ι := Fin n) (fun _ => (1 : ℝ) / 2)
    (fun _ => by norm_num) (fun _ => by norm_num)
  let cnt : (Fin n → Bool) → ℝ := fun ω =>
    ∑ u : Fin n, ∑ v : Fin n, if dir u v ∧ ω u = true ∧ ω v = false then (1 : ℝ) else 0
  have hexp : expect P cnt = (G.edgeSet.ncard : ℝ) / 4 := by
    dsimp only [cnt]
    rw [expect_sum]
    have hinner : ∀ u : Fin n,
        expect P (fun ω => ∑ v : Fin n,
          if dir u v ∧ ω u = true ∧ ω v = false then (1 : ℝ) else 0) =
        ∑ v : Fin n, if dir u v then (1 : ℝ) / 4 else 0 := by
      intro u
      rw [expect_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hdir : dir u v
      · have hne : u ≠ v := G.ne_of_adj hdir.1
        have hrew : (fun ω : Fin n → Bool =>
            if dir u v ∧ ω u = true ∧ ω v = false then (1 : ℝ) else 0) =
            fun ω => (if ω u = true then (1 : ℝ) else 0) *
              (if ω v = false then (1 : ℝ) else 0) := by
          funext ω
          by_cases hu : ω u = true <;> by_cases hv : ω v = false <;> simp [hdir, hu, hv]
        rw [hrew, expect_mul_of_disjoint_support P (S := {u}) (T := {v})]
        · rw [expect_indicator_eq_prob, expect_indicator_eq_prob, prob_bernoulli_single]
          have hfalse : prob P (fun ω => ω v = false) = 1 / 2 := by
            have h1 : prob P (fun ω => ω v = false) = prob P (fun ω => ¬(ω v = true)) :=
              prob_congr P fun ω => by cases ω v <;> simp
            rw [h1, prob_compl, prob_bernoulli_single]
            norm_num
          rw [hfalse, ite_eq_left hdir]
          norm_num
        · intro ω₁ ω₂ h; simp [h u (Finset.mem_singleton_self u)]
        · intro ω₁ ω₂ h; simp [h v (Finset.mem_singleton_self v)]
        · simpa using hne
      · simp only [hdir, false_and, ↓reduceIte, Erdos911.expect_const]
    simp_rw [hinner]
    have hsum_dir : (∑ u : Fin n, ∑ v : Fin n, if dir u v then (1 : ℝ) else 0) =
        (G.edgeSet.ncard : ℝ) := by
      have hnat : 2 * (∑ u : Fin n, ∑ v : Fin n, if dir u v then (1 : ℕ) else 0) =
          ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (1 : ℕ) else 0 := by
        have hswap : (∑ u : Fin n, ∑ v : Fin n, if dir u v then (1 : ℕ) else 0) =
            ∑ u : Fin n, ∑ v : Fin n, if dir v u then (1 : ℕ) else 0 := by
          rw [Finset.sum_comm]
        have hadd : (∑ u : Fin n, ∑ v : Fin n, if dir u v then (1 : ℕ) else 0) +
            (∑ u : Fin n, ∑ v : Fin n, if dir v u then (1 : ℕ) else 0) =
            ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (1 : ℕ) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hadj : G.Adj u v
          · have hne : u ≠ v := G.ne_of_adj hadj
            have hlt_or : G.degree v < G.degree u ∨ G.degree u < G.degree v ∨
                (G.degree u = G.degree v ∧ (u < v ∨ v < u)) := by
              rcases lt_trichotomy (G.degree v) (G.degree u) with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr ⟨h.symm, lt_or_gt_of_ne hne⟩)
              · exact Or.inr (Or.inl h)
            rcases hlt_or with h | h | ⟨heq, h | h⟩
            · have h1 : dir u v := ⟨hadj, Or.inl h⟩
              have h2 : ¬dir v u := fun hd => by rcases hd.2 with h' | ⟨h', _⟩ <;> omega
              simp [hadj, h1, h2]
            · have h1 : ¬dir u v := fun hd => by rcases hd.2 with h' | ⟨h', _⟩ <;> omega
              have h2 : dir v u := ⟨hadj.symm, Or.inl h⟩
              simp [hadj, h1, h2]
            · have h1 : dir u v := ⟨hadj, Or.inr ⟨heq, h⟩⟩
              have h2 : ¬dir v u := fun hd => by
                rcases hd.2 with h' | ⟨_, h'⟩
                · omega
                · exact lt_asymm h h'
              simp [hadj, h1, h2]
            · have h1 : ¬dir u v := fun hd => by
                rcases hd.2 with h' | ⟨_, h'⟩
                · omega
                · exact lt_asymm h h'
              have h2 : dir v u := ⟨hadj.symm, Or.inr ⟨heq.symm, h⟩⟩
              simp [hadj, h1, h2]
          · have h1 : ¬dir u v := fun hd => hadj hd.1
            have h2 : ¬dir v u := fun hd => hadj hd.1.symm
            simp [hadj, h1, h2]
        omega
      have hdegsum : (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (1 : ℕ) else 0) =
          2 * G.edgeSet.ncard := by
        rw [two_mul_edgeSet_ncard_eq_sum_degree]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [SimpleGraph.degree, Finset.sum_boole, Nat.cast_id]
        congr 1
        ext v
        simp [SimpleGraph.mem_neighborFinset]
      have heq_nat : (∑ u : Fin n, ∑ v : Fin n, if dir u v then (1 : ℕ) else 0) =
          G.edgeSet.ncard := by omega
      have hcast : ((∑ u : Fin n, ∑ v : Fin n, if dir u v then (1 : ℕ) else 0 : ℕ) : ℝ) =
          (G.edgeSet.ncard : ℝ) := by exact_mod_cast heq_nat
      simpa [Nat.cast_sum] using hcast
    calc ∑ u : Fin n, ∑ v : Fin n, (if dir u v then (1 : ℝ) / 4 else 0)
        = (∑ u : Fin n, ∑ v : Fin n, if dir u v then (1 : ℝ) else 0) / 4 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      _ = (G.edgeSet.ncard : ℝ) / 4 := by rw [hsum_dir]
  rcases exists_ge_expect P cnt with ⟨ω, hω⟩
  rw [hexp] at hω
  let L : Finset (Fin n) := Finset.univ.filter (fun u => ω u = true)
  let R : Finset (Fin n) := Finset.univ.filter (fun u => ω u = false)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro u huL huR
    have h1 := (Finset.mem_filter.mp huL).2
    have h2 := (Finset.mem_filter.mp huR).2
    rw [h1] at h2
    exact Bool.noConfusion h2
  let G₁ : SimpleGraph (Fin n) :=
    { Adj := fun u v => (u ∈ L ∧ v ∈ R ∧ dir u v) ∨ (v ∈ L ∧ u ∈ R ∧ dir v u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨_, _, hd⟩ | ⟨_, _, hd⟩ <;> exact G.loopless.irrefl u hd.1⟩ }
  refine ⟨L, R, G₁, hdisj, ?_, ?_, ?_, ?_⟩
  · intro u v h
    rcases h with ⟨_, _, hd⟩ | ⟨_, _, hd⟩
    · exact hd.1
    · exact hd.1.symm
  · intro u v h
    rcases h with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · intro u hu v hv hadj
    rcases hadj with ⟨_, _, hd⟩ | ⟨hvL, _, _⟩
    · rcases hd.2 with hlt | ⟨heq, _⟩ <;> omega
    · exact absurd hvL (Finset.disjoint_right.mp hdisj hv)
  · have hG₁card : (G₁.edgeSet.ncard : ℝ) = cnt ω := by
      rw [bipartite_edgeSet_ncard_eq_sum_left G₁ hdisj
        (fun u v h => by rcases h with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩ <;> tauto)]
      dsimp only [cnt]
      have hnat : ∑ u ∈ L, G₁.degree u =
          ∑ u : Fin n, ∑ v : Fin n, if dir u v ∧ ω u = true ∧ ω v = false then 1 else 0 := by
        have hLdeg : ∀ u ∈ L, G₁.degree u =
            ∑ v : Fin n, if dir u v ∧ ω u = true ∧ ω v = false then 1 else 0 := by
          intro u hu
          have huT : ω u = true := (Finset.mem_filter.mp hu).2
          rw [SimpleGraph.degree, Finset.sum_boole, Nat.cast_id]
          congr 1
          ext v
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, hvR, hd⟩ | ⟨_, huR, _⟩)
            · exact ⟨hd, huT, (Finset.mem_filter.mp hvR).2⟩
            · exact absurd huR (Finset.disjoint_left.mp hdisj hu)
          · rintro ⟨hd, _, hvF⟩
            exact Or.inl ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvF⟩, hd⟩
        rw [Finset.sum_congr rfl hLdeg]
        refine Finset.sum_subset (Finset.subset_univ L) fun u _ huL => ?_
        have huF : ω u ≠ true := fun h => huL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Finset.sum_eq_zero fun v _ => by simp [huF]
      have hcast : ((∑ u ∈ L, G₁.degree u : ℕ) : ℝ) =
          ((∑ u : Fin n, ∑ v : Fin n,
            if dir u v ∧ ω u = true ∧ ω v = false then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_sum] using hcast
    have hr : (G.edgeSet.ncard : ℝ) ≤ 4 * (G₁.edgeSet.ncard : ℝ) := by linarith
    exact_mod_cast hr

/-- Binomial upper tail via union bound over `k`-subsets of `I` for pairwise-independent events. -/
theorem prob_card_ge_le_choose_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProdDist ι α) (I : Finset κ) (E : κ → (∀ i, α i) → Prop) [∀ j, DecidablePred (E j)]
    (S : κ → Finset ι) (hdep : ∀ j ∈ I, DependsOn (S j) (E j))
    (hdisj : (I : Set κ).PairwiseDisjoint S)
    {p : ℝ} (_hp0 : 0 ≤ p) (hp : ∀ j ∈ I, prob P (E j) ≤ p) (k : ℕ) :
    prob P (fun ω => k ≤ (I.filter (fun j => E j ω)).card) ≤
      ((I.card.choose k : ℕ) : ℝ) * p ^ k := by
  classical
  have hmono : prob P (fun ω => k ≤ (I.filter (fun j => E j ω)).card) ≤
      prob P (fun ω => ∃ U ∈ I.powersetCard k, ∀ j ∈ U, E j ω) := by
    refine prob_mono P fun ω hω => ?_
    rcases Finset.exists_subset_card_eq hω with ⟨U, hUsub, hUcard⟩
    refine ⟨U, Finset.mem_powersetCard.mpr ⟨hUsub.trans (Finset.filter_subset _ I), hUcard⟩, ?_⟩
    intro j hj
    exact (Finset.mem_filter.mp (hUsub hj)).2
  have hunion := prob_finset_exists_le P (I.powersetCard k) (fun U ω => ∀ j ∈ U, E j ω)
  have hterm : ∀ U ∈ I.powersetCard k, prob P (fun ω => ∀ j ∈ U, E j ω) ≤ p ^ k := by
    intro U hU
    rcases Finset.mem_powersetCard.mp hU with ⟨hUI, hUcard⟩
    rw [← expect_indicator_eq_prob]
    have hprod : (fun ω => if ∀ j ∈ U, E j ω then (1 : ℝ) else 0) =
        fun ω => ∏ j ∈ U, if E j ω then (1 : ℝ) else 0 := by
      funext ω
      by_cases h : ∀ j ∈ U, E j ω
      · rw [ite_eq_left h, Finset.prod_eq_one fun j hj => by simp [h j hj]]
      · rw [ite_eq_right h]
        push Not at h
        rcases h with ⟨j, hjU, hnot⟩
        symm
        exact Finset.prod_eq_zero hjU (by simp [hnot])
    rw [hprod, expect_prod_of_pairwise_disjoint P U S
      (fun j ω => if E j ω then (1 : ℝ) else 0)
      (fun j hj ω₁ ω₂ h => by simp [hdep j (hUI hj) ω₁ ω₂ h])
      (hdisj.subset (Finset.coe_subset.mpr hUI))]
    calc ∏ j ∈ U, expect P (fun ω => if E j ω then (1 : ℝ) else 0)
        = ∏ j ∈ U, prob P (E j) :=
          Finset.prod_congr rfl fun j _ => expect_indicator_eq_prob P (E j)
      _ ≤ ∏ _j ∈ U, p :=
          Finset.prod_le_prod₀ (fun j _ => prob_nonneg P _) (fun j hj => hp j (hUI hj))
      _ = p ^ k := by rw [Finset.prod_const, hUcard]
  calc prob P (fun ω => k ≤ (I.filter (fun j => E j ω)).card)
      ≤ prob P (fun ω => ∃ U ∈ I.powersetCard k, ∀ j ∈ U, E j ω) := hmono
    _ ≤ ∑ U ∈ I.powersetCard k, prob P (fun ω => ∀ j ∈ U, E j ω) := hunion
    _ ≤ ∑ _U ∈ I.powersetCard k, p ^ k := Finset.sum_le_sum hterm
    _ = ((I.card.choose k : ℕ) : ℝ) * p ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Probability that a single coordinate `i₀` in `uniformDist` lands in a subset `A` is
`|A| / |α i₀|`. -/
lemma prob_uniform_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (i₀ : ι) [DecidableEq (α i₀)] (A : Finset (α i₀)) :
    prob (uniformDist α) (fun ω => ω i₀ ∈ A) =
      (A.card : ℝ) / (Fintype.card (α i₀) : ℝ) := by
  classical
  let P := uniformDist α
  rw [← expect_indicator_eq_prob]
  unfold expect
  rw [← Equiv.sum_comp (splitEquiv ({i₀} : Finset ι)), Fintype.sum_prod_type]
  have hpart : ∀ ω₁ : ∀ j : {j // j ∈ ({i₀} : Finset ι)}, α j,
      ∑ ω₂ : ∀ j : {j // j ∉ ({i₀} : Finset ι)}, α j,
        prodWeight P (mergeAssign {i₀} ω₁ ω₂) *
          (if mergeAssign {i₀} ω₁ ω₂ i₀ ∈ A then (1 : ℝ) else 0) =
      (if ω₁ ⟨i₀, Finset.mem_singleton_self i₀⟩ ∈ A then
        1 / (Fintype.card (α i₀) : ℝ) else 0) := by
    intro ω₁
    simp_rw [prodWeight_merge]
    have heval : ∀ ω₂ : ∀ j : {j // j ∉ ({i₀} : Finset ι)}, α j,
        mergeAssign {i₀} ω₁ ω₂ i₀ = ω₁ ⟨i₀, Finset.mem_singleton_self i₀⟩ := by
      intro ω₂; simp [mergeAssign]
    simp_rw [heval]
    have hprod1 : (∏ j : {j // j ∈ ({i₀} : Finset ι)}, P.pmf j.1 (ω₁ j)) =
        1 / (Fintype.card (α i₀) : ℝ) := by
      refine (Finset.prod_eq_single
        (⟨i₀, Finset.mem_singleton_self i₀⟩ : {j // j ∈ ({i₀} : Finset ι)}) ?_ ?_).trans rfl
      · intro b _ hb
        exfalso; apply hb; ext; exact Finset.mem_singleton.mp b.2
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hprod1]
    have hfact : ∀ ω₂ : ∀ j : {j // j ∉ ({i₀} : Finset ι)}, α j,
        1 / (Fintype.card (α i₀) : ℝ) *
        (∏ j : {j // j ∉ ({i₀} : Finset ι)}, P.pmf j.1 (ω₂ j)) *
        (if ω₁ ⟨i₀, Finset.mem_singleton_self i₀⟩ ∈ A then (1 : ℝ) else 0) =
        (if ω₁ ⟨i₀, Finset.mem_singleton_self i₀⟩ ∈ A then
          1 / (Fintype.card (α i₀) : ℝ) else 0) *
        (∏ j : {j // j ∉ ({i₀} : Finset ι)}, P.pmf j.1 (ω₂ j)) :=
      fun _ => by split_ifs <;> ring
    simp_rw [hfact, ← Finset.mul_sum]
    rw [sum_prod_part_one P (fun j => j ∉ ({i₀} : Finset ι)), mul_one]
  dsimp only [splitEquiv, Equiv.coe_fn_mk]
  dsimp only [P] at hpart
  simp_rw [hpart]
  let e : (∀ j : {j // j ∈ ({i₀} : Finset ι)}, α j) ≃ α i₀ :=
    { toFun := fun f => f ⟨i₀, Finset.mem_singleton_self i₀⟩
      invFun := fun a j => cast (by rw [Finset.mem_singleton.mp j.2]) a
      left_inv := fun f => by
        funext j
        have hj : j = ⟨i₀, Finset.mem_singleton_self i₀⟩ := by
          ext; exact Finset.mem_singleton.mp j.2
        subst hj; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  have hsum : ∑ a : α i₀, (if a ∈ A then (1 : ℝ) / (Fintype.card (α i₀) : ℝ) else 0) =
      (A.card : ℝ) / (Fintype.card (α i₀) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ : Finset (α i₀)).filter (fun a => a ∈ A) = A := by
      ext a; simp
    rw [hfilt]; ring
  simpa [e] using hsum

/-- Number of `t`-subsets of `S` containing `x ∈ S` times `|S|` equals `t * |S|.choose t`. -/
lemma card_powersetCard_mem_mul {β : Type*} [DecidableEq β] (S : Finset β)
    {x : β} (hx : x ∈ S) (t : ℕ) :
    ((S.powersetCard t).filter (fun T => x ∈ T)).card * S.card = t * S.card.choose t := by
  cases t with
  | zero =>
    simp only [Finset.powersetCard_zero, Finset.filter_singleton, Finset.notMem_empty,
      ↓reduceIte, Finset.card_empty, zero_mul]
  | succ t =>
    have hbij : ((S.powersetCard (t + 1)).filter (fun T => x ∈ T)).card =
        ((S.erase x).powersetCard t).card := by
      refine Finset.card_bij (fun T _ => T.erase x) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTp, hxT⟩
        rcases Finset.mem_powersetCard.mp hTp with ⟨hTS, hTcard⟩
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x hTS, ?_⟩
        rw [Finset.card_erase_of_mem hxT, hTcard]; omega
      · intro T₁ hT₁ T₂ hT₂ heq
        have hx₁ := (Finset.mem_filter.mp hT₁).2
        have hx₂ := (Finset.mem_filter.mp hT₂).2
        rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, heq]
      · intro U hU
        rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
        have hxU : x ∉ U := fun h => (Finset.mem_erase.mp (hUsub h)).1 rfl
        refine ⟨insert x U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hx (hUsub.trans (Finset.erase_subset x S)),
           by rw [Finset.card_insert_of_notMem hxU, hUcard]⟩, Finset.mem_insert_self x U⟩, ?_⟩
        exact Finset.erase_insert hxU
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
    have hchoose := Nat.add_one_mul_choose_eq (S.card - 1) t
    have hsub : S.card - 1 + 1 = S.card := by omega
    rw [hsub] at hchoose
    linarith

/-- Elementary upper bound `n.choose k ≤ n ^ k`. -/
lemma nat_choose_le_pow : ∀ n k : ℕ, n.choose k ≤ n ^ k
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ]
    calc n.choose k + n.choose (k + 1)
        ≤ n ^ k + n ^ (k + 1) :=
          Nat.add_le_add (nat_choose_le_pow n k) (nat_choose_le_pow n (k + 1))
      _ = (n + 1) * n ^ k := by ring
      _ ≤ (n + 1) * (n + 1) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) k)
      _ = (n + 1) ^ (k + 1) := by ring

/- ## 2. Proposition 3.4: A Dictionary for Large-Right Incidence Blocks -/

/-- Parameter inequalities for Proposition 3.4 when `q ≥ 2 ^ 32`. -/
private lemma prop34_param_bounds {q : ℕ} (hq : 2 ^ 32 ≤ q) :
    let a := q ^ 20
    let Γ := q ^ 50
    let D := 8 * Γ
    let M := (a + 1) ^ q
    let Rdeg := 16 * M * Γ * D
    let K := (Rdeg + 1) ^ a + 1
    let ℓ := 2 ^ (q / 16 + 1)
    let s := q / 2
    let J := q ^ 43
    let N₀ := D * (a * (4 * Rdeg) ^ a) * (16 * M * Γ) * (J + 1) * ℓ ^ J
    let η := (q : ℝ) / (8192 * (a : ℝ) ^ 2 * (Γ : ℝ))
    (((K + 1 : ℕ) : ℝ) ^ a) * (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J ≤ 1 / 8 ∧
    16 * Real.exp 1 * (a : ℝ) ^ 2 * (Γ : ℝ) * (J : ℝ) / (ℓ : ℝ) ≤
      Real.exp (-(q : ℝ) / 64) ∧
    (N₀ : ℝ) * Real.exp (-(D : ℝ) / 128) ≤ η ∧
    η ≤ 1 / 2 := by
  intro a Γ D M Rdeg K ℓ s J N₀ η
  have hq_ge : 2 ^ 32 ≤ q := hq
  have hq_pos : 0 < q := by omega
  have hq_r : (2 ^ 32 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by positivity
  have ha_ge : 1 ≤ a := Nat.one_le_pow _ _ hq_pos
  have ha1_le : a + 1 ≤ q ^ 21 := by
    have h1 : 1 ≤ q ^ 20 := Nat.one_le_pow _ _ hq_pos
    have h2 : 2 ≤ q := by omega
    calc q ^ 20 + 1 ≤ 2 * q ^ 20 := by omega
      _ ≤ q * q ^ 20 := Nat.mul_le_mul_right _ h2
      _ = q ^ 21 := by ring
  have hM_le : M ≤ q ^ (21 * q) := by
    calc (a + 1) ^ q ≤ (q ^ 21) ^ q := Nat.pow_le_pow_left ha1_le q
      _ = q ^ (21 * q) := (pow_mul q 21 q).symm
  have hRdeg_le : Rdeg ≤ q ^ (22 * q) := by
    have h128 : 128 ≤ q := by omega
    have h101 : 101 ≤ q := by omega
    calc Rdeg = 128 * q ^ 100 * M := by dsimp [Rdeg, D, Γ]; ring
      _ ≤ q * q ^ 100 * q ^ (21 * q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h128) hM_le
      _ = q ^ (21 * q + 101) := by ring
      _ ≤ q ^ (22 * q) := Nat.pow_le_pow_right hq_pos (by omega)
  have hRdeg1_le : Rdeg + 1 ≤ q ^ (23 * q) := by
    have h1 : 1 ≤ q ^ (22 * q) := Nat.one_le_pow _ _ hq_pos
    have h2 : 2 ≤ q := by omega
    calc Rdeg + 1 ≤ 2 * q ^ (22 * q) := by omega
      _ ≤ q * q ^ (22 * q) := Nat.mul_le_mul_right _ h2
      _ = q ^ (22 * q + 1) := by ring
      _ ≤ q ^ (23 * q) := Nat.pow_le_pow_right hq_pos (by omega)
  have hK1_le : K + 1 ≤ q ^ (24 * q * a) := by
    have hpow : (Rdeg + 1) ^ a ≤ q ^ (23 * q * a) := by
      calc (Rdeg + 1) ^ a ≤ (q ^ (23 * q)) ^ a := Nat.pow_le_pow_left hRdeg1_le a
        _ = q ^ (23 * q * a) := (pow_mul q (23 * q) a).symm
    have h1 : 1 ≤ q ^ (23 * q * a) := Nat.one_le_pow _ _ hq_pos
    have h3 : 3 ≤ q := by omega
    calc K + 1 = (Rdeg + 1) ^ a + 2 := by dsimp [K]
      _ ≤ 3 * q ^ (23 * q * a) := by omega
      _ ≤ q * q ^ (23 * q * a) := Nat.mul_le_mul_right _ h3
      _ = q ^ (23 * q * a + 1) := by ring
      _ ≤ q ^ (24 * q * a) := Nat.pow_le_pow_right hq_pos (by nlinarith)
  have hK1a_le : (K + 1) ^ a ≤ q ^ (24 * q ^ 41) := by
    calc (K + 1) ^ a ≤ (q ^ (24 * q * a)) ^ a := Nat.pow_le_pow_left hK1_le a
      _ = q ^ (24 * q * a * a) := (pow_mul q _ a).symm
      _ = q ^ (24 * q ^ 41) := by congr 1; dsimp [a]; ring
  have hlog_q_le : Real.log (q : ℝ) ≤ (q : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hq_pos_r]
  have hK1a_exp : ((K + 1 : ℕ) : ℝ) ^ a ≤ Real.exp (24 * (q : ℝ) ^ 42) := by
    have h1 : ((K + 1 : ℕ) : ℝ) ^ a ≤ (q : ℝ) ^ (24 * q ^ 41) := by
      exact_mod_cast hK1a_le
    have h2 : (q : ℝ) ^ (24 * q ^ 41) =
        Real.exp (((24 * q ^ 41 : ℕ) : ℝ) * Real.log (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos_r, mul_comm]
    rw [h2] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hcast : ((24 * q ^ 41 : ℕ) : ℝ) = 24 * (q : ℝ) ^ 41 := by push_cast; ring
    rw [hcast]
    nlinarith [pow_nonneg hq_pos_r.le 41]
  -- Bound 1: ((K+1)^a) * (8 * ℓ^2 * (1/2)^s)^J ≤ 1/8
  have hmid : 8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s ≤ Real.exp (-(q : ℝ) / 8) := by
    have hpow_eq : 8 * (ℓ : ℝ) ^ 2 = (2 : ℝ) ^ (2 * (q / 16) + 5) := by
      dsimp [ℓ]; push_cast; ring
    have hexp_ge : 2 * (q / 16) + 5 + (q / 4 + 1) ≤ s := by
      dsimp [s]; omega
    have hdiv : 8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s ≤ ((1 : ℝ) / 2) ^ (q / 4 + 1) := by
      rw [hpow_eq, one_div_pow, one_div_pow, one_div, one_div]
      have hsplit : (2 : ℝ) ^ s = (2 : ℝ) ^ (2 * (q / 16) + 5) *
          (2 : ℝ) ^ (s - (2 * (q / 16) + 5)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega : q / 4 + 1 ≤ s - (2 * (q / 16) + 5)))
    have hhalf : ((1 : ℝ) / 2) ^ (q / 4 + 1) ≤ Real.exp (-(q : ℝ) / 8) := by
      have hrew : ((1 : ℝ) / 2) ^ (q / 4 + 1) =
          Real.exp (-(((q / 4 + 1 : ℕ) : ℝ) * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div_pow, one_div]
      rw [hrew]
      apply Real.exp_le_exp.mpr
      have hq4 : (q : ℝ) / 4 ≤ ((q / 4 + 1 : ℕ) : ℝ) := by
        have : q < 4 * (q / 4 + 1) := by omega
        have h' : (q : ℝ) < 4 * ((q / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith only [h']
      nlinarith only [hq4, log_two_gt_half]
    exact hdiv.trans hhalf
  have hB1 : (((K + 1 : ℕ) : ℝ) ^ a) * (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J ≤ 1 / 8 := by
    have hmidJ : (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J ≤
        Real.exp (-((q : ℝ) ^ 44) / 8) := by
      calc (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J
          ≤ (Real.exp (-(q : ℝ) / 8)) ^ J := pow_le_pow_left₀ (by positivity) hmid J
        _ = Real.exp ((J : ℝ) * (-(q : ℝ) / 8)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((q : ℝ) ^ 44) / 8) := by congr 1; dsimp [J]; push_cast; ring
    have hprod : (((K + 1 : ℕ) : ℝ) ^ a) * (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J ≤
        Real.exp (24 * (q : ℝ) ^ 42 - (q : ℝ) ^ 44 / 8) := by
      calc _ ≤ Real.exp (24 * (q : ℝ) ^ 42) * Real.exp (-((q : ℝ) ^ 44) / 8) :=
            mul_le_mul hK1a_exp hmidJ (by positivity) (Real.exp_pos _).le
        _ = Real.exp (24 * (q : ℝ) ^ 42 - (q : ℝ) ^ 44 / 8) := by
            rw [← Real.exp_add]; ring_nf
    have hneg3 : 24 * (q : ℝ) ^ 42 - (q : ℝ) ^ 44 / 8 ≤ -3 := by
      have hq2 : (256 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_r]
      have hq42 : (1 : ℝ) ≤ (q : ℝ) ^ 42 := one_le_pow₀ (by linarith only [hq_r])
      have hpow44 : (q : ℝ) ^ 44 = (q : ℝ) ^ 42 * (q : ℝ) ^ 2 := by ring
      nlinarith only [hq2, hq42, hpow44]
    have hexp3 : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3 ⊢
      linarith only [h3]
    exact (hprod.trans (Real.exp_le_exp.mpr hneg3)).trans hexp3
  -- Bound 2: 16 * e * a^2 * Γ * J / ℓ ≤ exp(-q/64)
  have hB2 : 16 * Real.exp 1 * (a : ℝ) ^ 2 * (Γ : ℝ) * (J : ℝ) / (ℓ : ℝ) ≤
      Real.exp (-(q : ℝ) / 64) := by
    have h16e : 16 * Real.exp 1 ≤ 64 := by linarith only [Real.exp_one_lt_d9]
    have hnum_le : 16 * Real.exp 1 * (a : ℝ) ^ 2 * (Γ : ℝ) * (J : ℝ) ≤ (q : ℝ) ^ 134 := by
      have h1 : 16 * Real.exp 1 * (a : ℝ) ^ 2 * (Γ : ℝ) * (J : ℝ) ≤
          64 * (q : ℝ) ^ 133 := by
        have haGJ : (a : ℝ) ^ 2 * (Γ : ℝ) * (J : ℝ) = (q : ℝ) ^ 133 := by
          dsimp [a, Γ, J]; push_cast; ring
        calc 16 * Real.exp 1 * (a : ℝ) ^ 2 * (Γ : ℝ) * (J : ℝ)
            = (16 * Real.exp 1) * ((a : ℝ) ^ 2 * (Γ : ℝ) * (J : ℝ)) := by ring
          _ = (16 * Real.exp 1) * (q : ℝ) ^ 133 := by rw [haGJ]
          _ ≤ 64 * (q : ℝ) ^ 133 :=
              mul_le_mul_of_nonneg_right h16e (pow_nonneg hq_pos_r.le 133)
      have h64 : (64 : ℝ) ≤ (q : ℝ) := by linarith only [hq_r]
      calc _ ≤ 64 * (q : ℝ) ^ 133 := h1
        _ ≤ (q : ℝ) * (q : ℝ) ^ 133 :=
            mul_le_mul_of_nonneg_right h64 (pow_nonneg hq_pos_r.le 133)
        _ = (q : ℝ) ^ 134 := by ring
    have hℓ_ge : Real.exp ((q : ℝ) / 32) ≤ (ℓ : ℝ) := by
      have h1 : (ℓ : ℝ) = Real.exp (((q / 16 + 1 : ℕ) : ℝ) * Real.log 2) := by
        dsimp [ℓ]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (by norm_num), mul_comm]
      rw [h1]
      apply Real.exp_le_exp.mpr
      have hq16 : (q : ℝ) / 16 ≤ ((q / 16 + 1 : ℕ) : ℝ) := by
        have : q < 16 * (q / 16 + 1) := by omega
        have h' : (q : ℝ) < 16 * ((q / 16 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith only [h']
      nlinarith only [hq16, log_two_gt_half]
    have hlogq : 134 * Real.log (q : ℝ) ≤ (q : ℝ) / 64 := by
      have hl := log_le_div_add_log hq_pos_r (c := (2 : ℝ) ^ 16) (by positivity)
      rw [Real.log_pow] at hl
      have hl2 : Real.log (q : ℝ) ≤ (q : ℝ) / 65536 + 15 := by
        have hlt1 := log_two_lt_one
        norm_num at hl
        linarith only [hl, hlt1]
      linarith only [hl2, hq_r]
    have hnum_exp : (q : ℝ) ^ 134 ≤ Real.exp ((q : ℝ) / 64) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos_r, mul_comm]
      apply Real.exp_le_exp.mpr
      simpa using hlogq
    calc 16 * Real.exp 1 * (a : ℝ) ^ 2 * (Γ : ℝ) * (J : ℝ) / (ℓ : ℝ)
        ≤ Real.exp ((q : ℝ) / 64) / Real.exp ((q : ℝ) / 32) :=
          div_le_div₀ (Real.exp_pos _).le (hnum_le.trans hnum_exp) (Real.exp_pos _) hℓ_ge
      _ = Real.exp (-(q : ℝ) / 64) := by rw [← Real.exp_sub]; congr 1; ring
  -- Bound 3: N₀ * exp(-D/128) ≤ η
  have hB3 : (N₀ : ℝ) * Real.exp (-(D : ℝ) / 128) ≤ η := by
    have h4R : 4 * Rdeg ≤ q ^ (23 * q) := by
      have h4 : 4 ≤ q := by omega
      calc 4 * Rdeg ≤ q * q ^ (22 * q) := Nat.mul_le_mul h4 hRdeg_le
        _ = q ^ (22 * q + 1) := by ring
        _ ≤ q ^ (23 * q) := Nat.pow_le_pow_right hq_pos (by omega)
    have h4Ra : (4 * Rdeg) ^ a ≤ q ^ (23 * q ^ 21) := by
      calc (4 * Rdeg) ^ a ≤ (q ^ (23 * q)) ^ a := Nat.pow_le_pow_left h4R a
        _ = q ^ (23 * q * a) := (pow_mul q _ a).symm
        _ = q ^ (23 * q ^ 21) := by congr 1; dsimp [a]; ring
    have hD_le : D ≤ q ^ 51 := by
      have h8 : 8 ≤ q := by omega
      calc D = 8 * q ^ 50 := rfl
        _ ≤ q * q ^ 50 := Nat.mul_le_mul_right _ h8
        _ = q ^ 51 := by ring
    have h16MΓ : 16 * M * Γ ≤ q ^ (22 * q) := by
      have h16 : 16 ≤ q := by omega
      calc 16 * M * Γ ≤ q * q ^ (21 * q) * q ^ 50 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h16 hM_le)
        _ = q ^ (21 * q + 51) := by ring
        _ ≤ q ^ (22 * q) := Nat.pow_le_pow_right hq_pos (by omega)
    have hJ1 : J + 1 ≤ q ^ 44 := by
      have h1 : 1 ≤ q ^ 43 := Nat.one_le_pow _ _ hq_pos
      have h2 : 2 ≤ q := by omega
      calc J + 1 ≤ 2 * q ^ 43 := by omega
        _ ≤ q * q ^ 43 := Nat.mul_le_mul_right _ h2
        _ = q ^ 44 := by ring
    have hpref : D * (a * (4 * Rdeg) ^ a) * (16 * M * Γ) * (J + 1) ≤ q ^ (25 * q ^ 21) := by
      have hq21 : q ^ 51 * (q ^ 20 * q ^ (23 * q ^ 21)) * q ^ (22 * q) * q ^ 44 =
          q ^ (23 * q ^ 21 + 22 * q + 115) := by ring
      have hexp_le : 23 * q ^ 21 + 22 * q + 115 ≤ 25 * q ^ 21 := by
        have hq20 : q ^ 20 ≥ 2 ^ 32 := le_trans hq_ge (Nat.le_self_pow (by norm_num) q)
        have hq21' : q ^ 21 = q * q ^ 20 := by ring
        nlinarith only [hq20, hq21', hq_ge]
      calc D * (a * (4 * Rdeg) ^ a) * (16 * M * Γ) * (J + 1)
          ≤ q ^ 51 * (q ^ 20 * q ^ (23 * q ^ 21)) * q ^ (22 * q) * q ^ 44 := by
            gcongr
        _ = q ^ (23 * q ^ 21 + 22 * q + 115) := hq21
        _ ≤ q ^ (25 * q ^ 21) := Nat.pow_le_pow_right hq_pos hexp_le
    have h8192 : 8192 * a ^ 2 * Γ ≤ q ^ 91 := by
      have h8 : 8192 ≤ q := by omega
      calc 8192 * a ^ 2 * Γ = 8192 * q ^ 90 := by dsimp [a, Γ]; ring
        _ ≤ q * q ^ 90 := Nat.mul_le_mul_right _ h8
        _ = q ^ 91 := by ring
    have hℓJ_le : ℓ ^ J ≤ 2 ^ (q ^ 44) := by
      have h1 : (q / 16 + 1) * J ≤ q ^ 44 := by
        have hq16 : q / 16 + 1 ≤ q := by omega
        calc (q / 16 + 1) * J ≤ q * q ^ 43 := Nat.mul_le_mul_right _ hq16
          _ = q ^ 44 := by ring
      calc ℓ ^ J = 2 ^ ((q / 16 + 1) * J) := by dsimp [ℓ]; rw [← pow_mul]
        _ ≤ 2 ^ (q ^ 44) := Nat.pow_le_pow_right (by norm_num) h1
    have hN₀_prod : (N₀ : ℝ) * (8192 * (a : ℝ) ^ 2 * (Γ : ℝ)) ≤
        (q : ℝ) ^ (25 * q ^ 21 + 91) * (2 : ℝ) ^ (q ^ 44) := by
      have hnat : N₀ * (8192 * a ^ 2 * Γ) ≤ q ^ (25 * q ^ 21 + 91) * 2 ^ (q ^ 44) := by
        calc N₀ * (8192 * a ^ 2 * Γ)
            = (D * (a * (4 * Rdeg) ^ a) * (16 * M * Γ) * (J + 1)) * (8192 * a ^ 2 * Γ) *
                ℓ ^ J := by dsimp [N₀]; ring
          _ ≤ q ^ (25 * q ^ 21) * q ^ 91 * 2 ^ (q ^ 44) := by gcongr
          _ = q ^ (25 * q ^ 21 + 91) * 2 ^ (q ^ 44) := by ring
      exact_mod_cast hnat
    have hq_exp : (q : ℝ) ^ (25 * q ^ 21 + 91) ≤ Real.exp ((q : ℝ) ^ 44) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos_r, mul_comm]
      apply Real.exp_le_exp.mpr
      have hcast : ((25 * q ^ 21 + 91 : ℕ) : ℝ) = 25 * (q : ℝ) ^ 21 + 91 := by push_cast; ring
      rw [hcast]
      have h1 : (25 * (q : ℝ) ^ 21 + 91) * Real.log (q : ℝ) ≤
          (25 * (q : ℝ) ^ 21 + 91) * (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_q_le (by positivity)
      have h2 : (25 * (q : ℝ) ^ 21 + 91) * (q : ℝ) ≤ (q : ℝ) ^ 44 := by
        have hq22 : (q : ℝ) ^ 22 ≥ (2 ^ 32 : ℝ) :=
          le_trans hq_r (le_self_pow₀ (by linarith only [hq_r]) (by norm_num))
        have hq21 : (q : ℝ) ^ 21 ≥ 1 := one_le_pow₀ (by linarith only [hq_r])
        have hpow : (q : ℝ) ^ 44 = (q : ℝ) ^ 22 * (q : ℝ) ^ 22 := by ring
        have hpow2 : (q : ℝ) ^ 22 = (q : ℝ) ^ 21 * (q : ℝ) := by ring
        nlinarith only [hq22, hq21, hpow, hpow2, hq_r]
      linarith only [h1, h2]
    have h2_exp : (2 : ℝ) ^ (q ^ 44) ≤ Real.exp ((q : ℝ) ^ 44) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      apply Real.exp_le_exp.mpr
      push_cast
      have hnn : (0 : ℝ) ≤ (q : ℝ) ^ 44 := pow_nonneg hq_pos_r.le 44
      nlinarith only [log_two_lt_one, hnn]
    have hD_ge : 2 * (q : ℝ) ^ 44 ≤ (D : ℝ) / 128 := by
      have hDeq : (D : ℝ) / 128 = (q : ℝ) ^ 50 / 16 := by dsimp [D, Γ]; push_cast; ring
      rw [hDeq]
      have hq6 : (32 : ℝ) ≤ (q : ℝ) ^ 6 := by
        have h26 : (2 : ℝ) ^ 6 ≤ (q : ℝ) ^ 6 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [hq_r]) 6
        linarith only [h26]
      have hpow : (q : ℝ) ^ 50 = (q : ℝ) ^ 44 * (q : ℝ) ^ 6 := by ring
      have hnn : (0 : ℝ) ≤ (q : ℝ) ^ 44 := pow_nonneg hq_pos_r.le 44
      nlinarith only [hq6, hpow, hnn]
    have hmain : (N₀ : ℝ) * (8192 * (a : ℝ) ^ 2 * (Γ : ℝ)) * Real.exp (-(D : ℝ) / 128) ≤ 1 := by
      have hN₀_exp : (N₀ : ℝ) * (8192 * (a : ℝ) ^ 2 * (Γ : ℝ)) ≤
          Real.exp ((q : ℝ) ^ 44) * Real.exp ((q : ℝ) ^ 44) :=
        hN₀_prod.trans (mul_le_mul hq_exp h2_exp (by positivity) (Real.exp_pos _).le)
      calc (N₀ : ℝ) * (8192 * (a : ℝ) ^ 2 * (Γ : ℝ)) * Real.exp (-(D : ℝ) / 128)
          ≤ (Real.exp ((q : ℝ) ^ 44) * Real.exp ((q : ℝ) ^ 44)) *
              Real.exp (-(D : ℝ) / 128) :=
            mul_le_mul_of_nonneg_right hN₀_exp (Real.exp_pos _).le
        _ = Real.exp (2 * (q : ℝ) ^ 44 - (D : ℝ) / 128) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (sub_nonpos.mpr hD_ge)
        _ = 1 := Real.exp_zero
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith only [hq_r]
    have hden_pos : 0 < 8192 * (a : ℝ) ^ 2 * (Γ : ℝ) := by dsimp only [a, Γ]; positivity
    dsimp only [η]
    rw [le_div_iff₀ hden_pos]
    calc (N₀ : ℝ) * Real.exp (-(D : ℝ) / 128) * (8192 * (a : ℝ) ^ 2 * (Γ : ℝ))
        = (N₀ : ℝ) * (8192 * (a : ℝ) ^ 2 * (Γ : ℝ)) * Real.exp (-(D : ℝ) / 128) := by ring
      _ ≤ 1 := hmain
      _ ≤ (q : ℝ) := hq1
  -- Bound 4: η ≤ 1/2
  have hB4 : η ≤ 1 / 2 := by
    dsimp only [η, a, Γ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ 89 := one_le_pow₀ (by linarith only [hq_r])
    have hpow : ((q : ℝ) ^ 20) ^ 2 * (q : ℝ) ^ 50 = (q : ℝ) * (q : ℝ) ^ 89 := by ring
    push_cast
    nlinarith only [h1, hpow, hq_pos_r]
  exact ⟨hB1, hB2, hB3, hB4⟩

/-- Dictionary existence step for Proposition 3.4: there exists a binary dictionary
`dict : Fin K → Fin ℓ → Bool` for which good blocks carry at least `7 / 8` of the total right
order. -/
private lemma prop34_exists_good_dictionary {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    {ι_blk : Type*} [DecidableEq ι_blk] (I : Finset ι_blk)
    (A B : ι_blk → Finset (Fin n))
    (D a K ℓ s J : ℕ) (hK : 0 < K) (hℓ : 0 < ℓ) (_hJ : 1 ≤ J)
    (hA_le : ∀ i ∈ I, (A i).card ≤ a)
    (hparam : (((K + 1 : ℕ) : ℝ) ^ a) * (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J ≤ 1 / 8) :
    let Aplus : ι_blk → Finset (Fin n) := fun i => (A i).filter (fun x => D < F.degree x)
    let Trow : ι_blk → Fin n → Finset (Fin n) := fun i y => (Aplus i).filter (F.Adj y)
    let Bstar : ι_blk → Finset (Fin n) := fun i => (B i).filter (fun y => s ≤ (Trow i y).card)
    ∃ dict : Fin K → Fin ℓ → Bool,
      let IsBadCoord : ∀ (i : ι_blk), ({x : Fin n // x ∈ A i} → Option (Fin K)) →
          Fin ℓ → Prop := fun i τ c =>
        let B' := (Bstar i).filter (fun y => ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → (τ x).isSome)
        B'.card < 4 * ℓ * (B'.filter (fun y => ∃ b : Bool,
          ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → ∀ k, τ x = some k → dict k c = b)).card
      let IsGood : ι_blk → Prop := fun i =>
        ∀ τ : {x : Fin n // x ∈ A i} → Option (Fin K),
          (∀ x₁ x₂ k, τ x₁ = some k → τ x₂ = some k → x₁ = x₂) →
          (Finset.univ.filter (IsBadCoord i τ)).card < J
      7 * (∑ i ∈ I, (B i).card) ≤ 8 * (∑ i ∈ I.filter IsGood, (B i).card) := by
  classical
  intro Aplus Trow Bstar
  let P := bernoulliDist (ι := Fin K × Fin ℓ) (fun _ => (1 : ℝ) / 2)
    (fun _ => by norm_num) (fun _ => by norm_num)
  let badCoord (i : ι_blk) (τ : {x : Fin n // x ∈ A i} → Option (Fin K))
      (c : Fin ℓ) (ω : Fin K × Fin ℓ → Bool) : Prop :=
    let B' := (Bstar i).filter (fun y => ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → (τ x).isSome)
    B'.card < 4 * ℓ * (B'.filter (fun y => ∃ b : Bool,
      ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → ∀ k, τ x = some k → ω (k, c) = b)).card
  let badTest (i : ι_blk) (τ : {x : Fin n // x ∈ A i} → Option (Fin K))
      (ω : Fin K × Fin ℓ → Bool) : Prop :=
    J ≤ (Finset.univ.filter (fun c : Fin ℓ => badCoord i τ c ω)).card
  let badBlock (i : ι_blk) (ω : Fin K × Fin ℓ → Bool) : Prop :=
    ∃ τ : {x : Fin n // x ∈ A i} → Option (Fin K),
      (∀ x₁ x₂ k, τ x₁ = some k → τ x₂ = some k → x₁ = x₂) ∧ badTest i τ ω
  -- Bound probability of badCoord for a fixed injective test τ and coordinate c
  have hbad_coord : ∀ i ∈ I, ∀ (τ : {x : Fin n // x ∈ A i} → Option (Fin K)),
      (∀ x₁ x₂ k, τ x₁ = some k → τ x₂ = some k → x₁ = x₂) →
      ∀ c : Fin ℓ, prob P (badCoord i τ c) ≤ 8 * (ℓ : ℝ) * ((1 : ℝ) / 2) ^ s := by
    intro i _ τ hτ_inj c
    let B' := (Bstar i).filter (fun y => ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → (τ x).isSome)
    by_cases hB' : B'.card = 0
    · have hzero : ∀ ω, ¬badCoord i τ c ω := by
        intro ω h
        dsimp only [badCoord] at h
        have hle : (B'.filter (fun y => ∃ b : Bool,
            ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
              ∀ k, τ x = some k → ω (k, c) = b)).card ≤ B'.card :=
          Finset.card_filter_le _ _
        change B'.card < 4 * ℓ * _ at h
        have hcard0 : (B'.filter (fun y => ∃ b : Bool,
            ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
              ∀ k, τ x = some k → ω (k, c) = b)).card = 0 := by omega
        rw [hB', hcard0] at h
        omega
      have hp0 : prob P (badCoord i τ c) = 0 := by
        unfold prob
        exact Finset.sum_eq_zero fun ω _ => by simp [hzero ω]
      rw [hp0]; positivity
    · have hB'pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB')
      let cnt : (Fin K × Fin ℓ → Bool) → ℝ := fun ω =>
        ((B'.filter (fun y => ∃ b : Bool,
          ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → ∀ k, τ x = some k → ω (k, c) = b)).card : ℝ)
      have hmono :
          prob P (badCoord i τ c) ≤ prob P (fun ω => (B'.card : ℝ) / (4 * (ℓ : ℝ)) ≤ cnt ω) := by
        refine prob_mono P fun ω hω => ?_
        dsimp only [badCoord] at hω
        have hω' : B'.card < (4 * ℓ) * (B'.filter (fun y => ∃ b : Bool,
            ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → ∀ k, τ x = some k → ω (k, c) = b)).card := hω
        have hr : (B'.card : ℝ) < ((4 * ℓ : ℕ) : ℝ) *
            ((B'.filter (fun y => ∃ b : Bool,
              ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
                ∀ k, τ x = some k → ω (k, c) = b)).card : ℝ) := by
          exact_mod_cast hω'
        push_cast at hr
        change (B'.card : ℝ) < 4 * (ℓ : ℝ) * cnt ω at hr
        have h4ℓ : (0 : ℝ) < 4 * (ℓ : ℝ) := by positivity
        rw [div_le_iff₀ h4ℓ]
        linarith
      have hexp_cnt : expect P cnt ≤ (B'.card : ℝ) * (2 * ((1 : ℝ) / 2) ^ s) := by
        have hrew : cnt = fun ω => ∑ y ∈ B',
            if (∃ b : Bool, ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
              ∀ k, τ x = some k → ω (k, c) = b) then (1 : ℝ) else 0 := by
          funext ω
          dsimp only [cnt]
          rw [Finset.sum_boole]
        rw [hrew, expect_sum]
        calc ∑ y ∈ B', expect P (fun ω => if (∃ b : Bool,
                ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
                  ∀ k, τ x = some k → ω (k, c) = b) then (1 : ℝ) else 0)
            ≤ ∑ _y ∈ B', (2 * ((1 : ℝ) / 2) ^ s) := by
              refine Finset.sum_le_sum fun y hy => ?_
              rw [expect_indicator_eq_prob]
              have hy_star : y ∈ Bstar i := (Finset.mem_filter.mp hy).1
              have hy_def : ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → (τ x).isSome :=
                (Finset.mem_filter.mp hy).2
              have hy_card : s ≤ (Trow i y).card := (Finset.mem_filter.mp hy_star).2
              let Ty_sub : Finset {x : Fin n // x ∈ A i} :=
                Finset.univ.filter (fun x => x.1 ∈ Trow i y)
              have hTy_card : Ty_sub.card = (Trow i y).card := by
                refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
                · intro x hx; exact (Finset.mem_filter.mp hx).2
                · intro x₁ _ x₂ _ h; exact Subtype.ext h
                · intro u hu
                  have huA : u ∈ A i := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
                  exact ⟨⟨u, huA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
              let Lcoords : Finset (Fin K × Fin ℓ) :=
                Ty_sub.biUnion (fun x => match τ x with | none => ∅ | some k => {(k, c)})
              have hLcard : s ≤ Lcoords.card := by
                have hle : Ty_sub.card ≤ Lcoords.card := by
                  refine Finset.card_le_card_of_injOn (fun x =>
                      (match τ x with
                       | some k => (k, c)
                       | none => (⟨0, hK⟩, c))) ?_ ?_
                  · intro x hx
                    have hdef := hy_def x (Finset.mem_filter.mp hx).2
                    rcases Option.isSome_iff_exists.mp hdef with ⟨k, hk⟩
                    simp only [Finset.mem_coe, Lcoords, Finset.mem_biUnion]
                    refine ⟨x, hx, ?_⟩
                    simp [hk]
                  · intro x₁ hx₁ x₂ hx₂ heq
                    have hdef₁ := hy_def x₁ (Finset.mem_filter.mp hx₁).2
                    have hdef₂ := hy_def x₂ (Finset.mem_filter.mp hx₂).2
                    rcases Option.isSome_iff_exists.mp hdef₁ with ⟨k₁, hk₁⟩
                    rcases Option.isSome_iff_exists.mp hdef₂ with ⟨k₂, hk₂⟩
                    dsimp only at heq
                    rw [hk₁, hk₂] at heq
                    have hk_eq : k₁ = k₂ := (Prod.mk.inj heq).1
                    subst hk_eq
                    exact hτ_inj x₁ x₂ k₁ hk₁ hk₂
                omega
              have hsub_ev : ∀ ω : Fin K × Fin ℓ → Bool,
                  (∃ b : Bool, ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
                    ∀ k, τ x = some k → ω (k, c) = b) →
                  (∀ p ∈ Lcoords, ω p = true) ∨ (∀ p ∈ Lcoords, ω p = false) := by
                intro ω ⟨b, hb⟩
                cases b
                · right
                  intro p hp
                  rcases Finset.mem_biUnion.mp hp with ⟨x, hx, hpx⟩
                  have hxT := (Finset.mem_filter.mp hx).2
                  rcases Option.isSome_iff_exists.mp (hy_def x hxT) with ⟨k, hk⟩
                  rw [hk] at hpx
                  rw [Finset.mem_singleton.mp hpx]
                  exact hb x hxT k hk
                · left
                  intro p hp
                  rcases Finset.mem_biUnion.mp hp with ⟨x, hx, hpx⟩
                  have hxT := (Finset.mem_filter.mp hx).2
                  rcases Option.isSome_iff_exists.mp (hy_def x hxT) with ⟨k, hk⟩
                  rw [hk] at hpx
                  rw [Finset.mem_singleton.mp hpx]
                  exact hb x hxT k hk
              calc prob P (fun ω => ∃ b : Bool, ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
                      ∀ k, τ x = some k → ω (k, c) = b)
                  ≤ prob P (fun ω => (∀ p ∈ Lcoords, ω p = true) ∨
                      (∀ p ∈ Lcoords, ω p = false)) := prob_mono P hsub_ev
                _ ≤ prob P (fun ω => ∀ p ∈ Lcoords, ω p = true) +
                      prob P (fun ω => ∀ p ∈ Lcoords, ω p = false) := prob_or_le P _ _
                _ = ((1 : ℝ) / 2) ^ Lcoords.card + ((1 : ℝ) / 2) ^ Lcoords.card := by
                    rw [prob_bernoulli_all_true, prob_bernoulli_all_false]
                    simp only [Finset.prod_const]
                    norm_num
                _ = 2 * ((1 : ℝ) / 2) ^ Lcoords.card := by ring
                _ ≤ 2 * ((1 : ℝ) / 2) ^ s :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hLcard) (by norm_num)
          _ = (B'.card : ℝ) * (2 * ((1 : ℝ) / 2) ^ s) := by simp [nsmul_eq_mul]
      have hmark := markov_ineq P (f := cnt) (fun _ => Nat.cast_nonneg _)
        (t := (B'.card : ℝ) / (4 * (ℓ : ℝ))) (by positivity)
      calc prob P (badCoord i τ c)
          ≤ prob P (fun ω => (B'.card : ℝ) / (4 * (ℓ : ℝ)) ≤ cnt ω) := hmono
        _ ≤ expect P cnt / ((B'.card : ℝ) / (4 * (ℓ : ℝ))) := hmark
        _ ≤ ((B'.card : ℝ) * (2 * ((1 : ℝ) / 2) ^ s)) /
              ((B'.card : ℝ) / (4 * (ℓ : ℝ))) :=
            div_le_div_of_nonneg_right hexp_cnt (by positivity)
        _ = 8 * (ℓ : ℝ) * ((1 : ℝ) / 2) ^ s := by
            have hℓne : (ℓ : ℝ) ≠ 0 := by positivity
            field_simp [hB'pos.ne', hℓne]
            ring
  -- Bound probability of badTest via prob_card_ge_le_choose_pow
  have hbad_test : ∀ i ∈ I, ∀ (τ : {x : Fin n // x ∈ A i} → Option (Fin K)),
      (∀ x₁ x₂ k, τ x₁ = some k → τ x₂ = some k → x₁ = x₂) →
      prob P (badTest i τ) ≤ (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J := by
    intro i hi τ hτ_inj
    have hbind := prob_card_ge_le_choose_pow P (Finset.univ : Finset (Fin ℓ))
      (fun c ω => badCoord i τ c ω)
      (fun c => (Finset.univ : Finset (Fin K)).image (fun k => (k, c)))
      (fun c _ ω₁ ω₂ h => by
        dsimp only [badCoord]
        have hfilt :
            Finset.filter (fun y => ∃ b : Bool, ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
              ∀ k, τ x = some k → ω₁ (k, c) = b)
              ((Bstar i).filter (fun y => ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → (τ x).isSome)) =
            Finset.filter (fun y => ∃ b : Bool, ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
              ∀ k, τ x = some k → ω₂ (k, c) = b)
              ((Bstar i).filter (fun y =>
                ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → (τ x).isSome)) := by
          refine Finset.filter_congr fun y _ => ?_
          refine exists_congr fun b => forall_congr' fun x => forall_congr' fun _ =>
            forall_congr' fun k => forall_congr' fun _ => ?_
          rw [h (k, c) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)]
        rw [hfilt])
      (fun c₁ _ c₂ _ hne => by
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm)
      (by positivity)
      (fun c _ => hbad_coord i hi τ hτ_inj c) J
    have hch : (ℓ.choose J : ℝ) ≤ (ℓ : ℝ) ^ J := by
      exact_mod_cast nat_choose_le_pow ℓ J
    calc prob P (badTest i τ)
        ≤ (((Finset.univ : Finset (Fin ℓ)).card.choose J : ℕ) : ℝ) *
            (8 * (ℓ : ℝ) * ((1 : ℝ) / 2) ^ s) ^ J := hbind
      _ = ((ℓ.choose J : ℕ) : ℝ) * (8 * (ℓ : ℝ) * ((1 : ℝ) / 2) ^ s) ^ J := by
          simp
      _ ≤ (ℓ : ℝ) ^ J * (8 * (ℓ : ℝ) * ((1 : ℝ) / 2) ^ s) ^ J :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J := by
          rw [← mul_pow]; congr 1; ring
  -- Bound probability of badBlock via union bound over all injective tests τ
  have hbad_block : ∀ i ∈ I, prob P (badBlock i) ≤ 1 / 8 := by
    intro i hi
    let InjTests : Finset ({x : Fin n // x ∈ A i} → Option (Fin K)) :=
      Finset.univ.filter (fun τ => ∀ x₁ x₂ k, τ x₁ = some k → τ x₂ = some k → x₁ = x₂)
    have hcard_T : InjTests.card ≤ (K + 1) ^ a := by
      calc InjTests.card ≤ Fintype.card ({x : Fin n // x ∈ A i} → Option (Fin K)) :=
            Finset.card_le_univ _
        _ = (K + 1) ^ (A i).card := by
            simp [Fintype.card_option, Fintype.card_fin]
        _ ≤ (K + 1) ^ a := Nat.pow_le_pow_right (by omega) (hA_le i hi)
    have hcongr : prob P (badBlock i) =
        prob P (fun ω => ∃ τ ∈ InjTests, badTest i τ ω) := by
      refine prob_congr P fun ω => ?_
      simp only [badBlock, InjTests, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcongr]
    calc prob P (fun ω => ∃ τ ∈ InjTests, badTest i τ ω)
        ≤ ∑ τ ∈ InjTests, prob P (badTest i τ) := prob_finset_exists_le P InjTests _
      _ ≤ ∑ _τ ∈ InjTests, (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J :=
          Finset.sum_le_sum fun τ hτ => hbad_test i hi τ (Finset.mem_filter.mp hτ).2
      _ = (InjTests.card : ℝ) * (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J := by
          simp [nsmul_eq_mul]
      _ ≤ (((K + 1 : ℕ) : ℝ) ^ a) * (8 * (ℓ : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ s) ^ J := by
          gcongr
          exact_mod_cast hcard_T
      _ ≤ 1 / 8 := hparam
  -- Weighted expectation over i ∈ I
  let Wbad : (Fin K × Fin ℓ → Bool) → ℝ := fun ω =>
    ∑ i ∈ I, if badBlock i ω then ((B i).card : ℝ) else 0
  have hexp_W : expect P Wbad ≤ (1 / 8 : ℝ) * ∑ i ∈ I, ((B i).card : ℝ) := by
    dsimp only [Wbad]
    rw [expect_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hrew : (fun ω => if badBlock i ω then ((B i).card : ℝ) else 0) =
        fun ω => ((B i).card : ℝ) * (if badBlock i ω then (1 : ℝ) else 0) := by
      funext ω; split_ifs <;> ring
    rw [hrew, expect_const_mul, expect_indicator_eq_prob]
    have := mul_le_mul_of_nonneg_left (hbad_block i hi) (Nat.cast_nonneg (B i).card)
    linarith
  rcases exists_le_expect P Wbad with ⟨ω, hω⟩
  refine ⟨fun k c => ω (k, c), ?_⟩
  have hle_r : Wbad ω ≤ (1 / 8 : ℝ) * ∑ i ∈ I, ((B i).card : ℝ) := hω.trans hexp_W
  have hsum_split : (∑ i ∈ I, ((B i).card : ℝ)) =
      (∑ i ∈ I.filter (fun i => ¬badBlock i ω), ((B i).card : ℝ)) + Wbad ω := by
    dsimp only [Wbad]
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_filter_add_sum_filter_not I
      (fun i => ¬badBlock i ω) (fun i => ((B i).card : ℝ))
      |> fun h => by
        have hnot : I.filter (fun i => ¬¬badBlock i ω) = I.filter (fun i => badBlock i ω) := by
          ext i; simp
        rw [hnot] at h
        exact h
  have hgood_eq : I.filter (fun i => ¬badBlock i ω) =
      I.filter (fun i =>
        ∀ τ : {x : Fin n // x ∈ A i} → Option (Fin K),
          (∀ x₁ x₂ k, τ x₁ = some k → τ x₂ = some k → x₁ = x₂) →
          (Finset.univ.filter (fun c : Fin ℓ =>
            let B' := (Bstar i).filter (fun y =>
              ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → (τ x).isSome)
            B'.card < 4 * ℓ * (B'.filter (fun y => ∃ b : Bool,
              ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
                ∀ k, τ x = some k → ω (k, c) = b)).card)).card < J) := by
    ext i
    simp only [Finset.mem_filter, badBlock, badTest, badCoord]
    constructor
    · rintro ⟨hi, hnb⟩
      refine ⟨hi, fun τ hτ => ?_⟩
      by_contra hge
      push Not at hge
      exact hnb ⟨τ, hτ, hge⟩
    · rintro ⟨hi, hall⟩
      refine ⟨hi, ?_⟩
      rintro ⟨τ, hτ, hge⟩
      have := hall τ hτ
      omega
  rw [hgood_eq] at hsum_split
  have h78 : (7 : ℝ) * (∑ i ∈ I, ((B i).card : ℝ)) ≤
      8 * (∑ i ∈ I.filter (fun i =>
        ∀ τ : {x : Fin n // x ∈ A i} → Option (Fin K),
          (∀ x₁ x₂ k, τ x₁ = some k → τ x₂ = some k → x₁ = x₂) →
          (Finset.univ.filter (fun c : Fin ℓ =>
            let B' := (Bstar i).filter (fun y =>
              ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → (τ x).isSome)
            B'.card < 4 * ℓ * (B'.filter (fun y => ∃ b : Bool,
              ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
                ∀ k, τ x = some k → ω (k, c) = b)).card)).card < J), ((B i).card : ℝ)) := by
    linarith
  have h78_cast : ((7 * ∑ i ∈ I, (B i).card : ℕ) : ℝ) ≤
      ((8 * ∑ i ∈ I.filter (fun i =>
        ∀ τ : {x : Fin n // x ∈ A i} → Option (Fin K),
          (∀ x₁ x₂ k, τ x₁ = some k → τ x₂ = some k → x₁ = x₂) →
          (Finset.univ.filter (fun c : Fin ℓ =>
            let B' := (Bstar i).filter (fun y =>
              ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y → (τ x).isSome)
            B'.card < 4 * ℓ * (B'.filter (fun y => ∃ b : Bool,
              ∀ x : {x // x ∈ A i}, x.1 ∈ Trow i y →
                ∀ k, τ x = some k → ω (k, c) = b)).card)).card < J), (B i).card : ℕ) : ℝ) := by
    push_cast
    exact h78
  exact_mod_cast h78_cast

/-- Coordinate-assignment LLL step for Proposition 3.4: there exists `coord : Fin N → Fin ℓ`
avoiding all heavy collisions of `R_W` into small coordinate sets `S` at admissible dyadic
scales `B = 2 ^ j`. -/
private lemma prop34_exists_coord_assignment {N : ℕ} (H Q : SimpleGraph (Fin N))
    [DecidableRel H.Adj] [DecidableRel Q.Adj]
    {q : ℕ} (hq : 2 ^ 32 ≤ q)
    (hQdeg : ∀ w : Fin N, Q.degree w ≤ 16 * (q ^ 20 + 1) ^ q * q ^ 50 * (8 * q ^ 50)) :
    let a := q ^ 20
    let Γ := q ^ 50
    let D := 8 * Γ
    let M := (a + 1) ^ q
    let ℓ := 2 ^ (q / 16 + 1)
    let J := q ^ 43
    let Y := Finset.univ.filter (fun v : Fin N => H.degree v ≤ D)
    let X := Finset.univ.filter (fun v : Fin N => D < H.degree v)
    ∃ coord : Fin N → Fin ℓ,
      ∀ (W : Finset (Fin N)) (j : ℕ) (S : Finset (Fin ℓ)),
        W.Nonempty → W.card ≤ a → W ⊆ X → (inducedFin Q W).Connected →
        8 * a * D ≤ q * 2 ^ j →
        (∀ x ∈ W, 2 ^ j ≤ 8 * M * H.degree x ∧ H.degree x < 2 * Γ * 2 ^ j) →
        S.card ≤ J →
        ((Y.filter (fun y => (∃ x ∈ W, H.Adj x y) ∧ coord y ∈ S)).card) <
          (2 ^ j + 8 * a - 1) / (8 * a) := by
  classical
  intro a Γ D M ℓ J Y X
  let Rdeg := 16 * M * Γ * D
  let N₀ := D * (a * (4 * Rdeg) ^ a) * (16 * M * Γ) * (J + 1) * ℓ ^ J
  let η : ℝ := (q : ℝ) / (8192 * (a : ℝ) ^ 2 * (Γ : ℝ))
  have hparams := prop34_param_bounds hq
  have htail_base : 16 * Real.exp 1 * (a : ℝ) ^ 2 * (Γ : ℝ) * (J : ℝ) / (ℓ : ℝ) ≤
      Real.exp (-(q : ℝ) / 64) := hparams.2.1
  have hN₀η : (N₀ : ℝ) * Real.exp (-(D : ℝ) / 128) ≤ η := hparams.2.2.1
  have hη_half : η ≤ 1 / 2 := hparams.2.2.2
  have hq_pos : 0 < q := by omega
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (by positivity)
  have hΓ_pos : 0 < Γ := Nat.pos_of_ne_zero (by positivity)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (by positivity)
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero (by positivity)
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ_pos⟩⟩
  let jbound : ℕ := Nat.log 2 (8 * M * N) + 2
  have hj_lt : ∀ (W : Finset (Fin N)) (j : ℕ), W.Nonempty →
      (∀ x ∈ W, 2 ^ j ≤ 8 * M * H.degree x) → j < jbound := by
    intro W j ⟨x₀, hx₀⟩ hW
    have hdegN : H.degree x₀ ≤ N := by
      calc H.degree x₀ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
        _ = N := by simp
    have hle : 2 ^ j ≤ 8 * M * N := (hW x₀ hx₀).trans (Nat.mul_le_mul_left _ hdegN)
    have hlt2 : 8 * M * N < 2 ^ (Nat.log 2 (8 * M * N) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hpow_lt : 2 ^ j < 2 ^ (Nat.log 2 (8 * M * N) + 1) := lt_of_le_of_lt hle hlt2
    have hj1 : j < Nat.log 2 (8 * M * N) + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
    omega
  -- Event index type κ
  let EvPred (p : Finset (Fin N) × Fin jbound × Finset (Fin ℓ)) : Prop :=
    p.1.Nonempty ∧ p.1.card ≤ a ∧ p.1 ⊆ X ∧ (inducedFin Q p.1).Connected ∧
    8 * a * D ≤ q * 2 ^ p.2.1.1 ∧
    (∀ x ∈ p.1, 2 ^ p.2.1.1 ≤ 8 * M * H.degree x ∧ H.degree x < 2 * Γ * 2 ^ p.2.1.1) ∧
    p.2.2.card ≤ J
  let κ := { p : Finset (Fin N) × Fin jbound × Finset (Fin ℓ) // EvPred p }
  let P := uniformDist (ι := { y : Fin N // y ∈ Y }) (fun _ => Fin ℓ)
  let supp : κ → Finset { y : Fin N // y ∈ Y } := fun e =>
    Finset.univ.filter (fun y => ∃ x ∈ e.1.1, H.Adj x y.1)
  let thresh : κ → ℕ := fun e => (2 ^ e.1.2.1.1 + 8 * a - 1) / (8 * a)
  let evA : κ → (∀ _ : { y : Fin N // y ∈ Y }, Fin ℓ) → Prop := fun e ω =>
    thresh e ≤ ((supp e).filter (fun y => ω y ∈ e.1.2.2)).card
  let wt : κ → ℝ := fun e => Real.exp (-(q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) / (1024 * (a : ℝ)))
  have hdep : ∀ e : κ, DependsOn (supp e) (evA e) := by
    intro e ω₁ ω₂ h
    dsimp only [evA]
    have hfilt : (supp e).filter (fun y => ω₁ y ∈ e.1.2.2) =
        (supp e).filter (fun y => ω₂ y ∈ e.1.2.2) :=
      Finset.filter_congr fun y hy => by rw [h y hy]
    rw [hfilt]
  have hsupp_card : ∀ e : κ, (supp e).card ≤ 2 * a * Γ * 2 ^ e.1.2.1.1 := by
    intro e
    have hsub : (supp e).image Subtype.val ⊆ e.1.1.biUnion (fun x => H.neighborFinset x) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
      rcases (Finset.mem_filter.mp hy').2 with ⟨x, hxW, hxy⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxW, (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩
    calc (supp e).card = ((supp e).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (e.1.1.biUnion (fun x => H.neighborFinset x)).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ e.1.1, (H.neighborFinset x).card := Finset.card_biUnion_le
      _ = ∑ x ∈ e.1.1, H.degree x := rfl
      _ ≤ ∑ _x ∈ e.1.1, (2 * Γ * 2 ^ e.1.2.1.1) :=
          Finset.sum_le_sum fun x hx => le_of_lt (e.2.2.2.2.2.2.1 x hx).2
      _ = e.1.1.card * (2 * Γ * 2 ^ e.1.2.1.1) := by simp
      _ ≤ a * (2 * Γ * 2 ^ e.1.2.1.1) := Nat.mul_le_mul_right _ e.2.2.1
      _ = 2 * a * Γ * 2 ^ e.1.2.1.1 := by ring
  -- Probability bound: prob P (evA e) ≤ (wt e)^2
  have hprob_le : ∀ e : κ, prob P (evA e) ≤ (wt e) ^ 2 := by
    intro e
    set B : ℕ := 2 ^ e.1.2.1.1
    set k : ℕ := thresh e
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    have hk_pos : 1 ≤ k := by
      dsimp only [k, thresh]
      have : 8 * a ≤ B + 8 * a - 1 := by omega
      exact Nat.div_pos this (by positivity)
    have hk_ge : (B : ℝ) / (8 * (a : ℝ)) ≤ (k : ℝ) := by
      dsimp only [k, thresh]
      have hdiv := Nat.div_add_mod (B + 8 * a - 1) (8 * a)
      have hmod := Nat.mod_lt (B + 8 * a - 1) (by positivity : 0 < 8 * a)
      have hnat : B ≤ 8 * a * ((B + 8 * a - 1) / (8 * a)) := by omega
      have hr : (B : ℝ) ≤ 8 * (a : ℝ) * (((B + 8 * a - 1) / (8 * a) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hbind := prob_card_ge_le_choose_pow P (supp e)
      (fun y ω => ω y ∈ e.1.2.2) (fun y => {y})
      (fun y _ ω₁ ω₂ h => by simp [h y (Finset.mem_singleton_self y)])
      (fun y₁ _ y₂ _ hne => by simpa using hne)
      (p := (J : ℝ) / (ℓ : ℝ)) (by positivity)
      (fun y _ => by
        dsimp only [P]
        have hpu := prob_uniform_single (α := fun _ : {v : Fin N // v ∈ Y} => Fin ℓ) y e.1.2.2
        rw [hpu, Fintype.card_fin]
        exact div_le_div_of_nonneg_right (by exact_mod_cast e.2.2.2.2.2.2.2) (by positivity))
      k
    have hch := choose_le_exp_pow (supp e).card k hk_pos
    have hbase : Real.exp 1 * ((supp e).card : ℝ) / (k : ℝ) * ((J : ℝ) / (ℓ : ℝ)) ≤
        Real.exp (-(q : ℝ) / 64) := by
      have hsc : ((supp e).card : ℝ) ≤ 2 * (a : ℝ) * (Γ : ℝ) * (B : ℝ) := by
        exact_mod_cast hsupp_card e
      have h1 : ((supp e).card : ℝ) / (k : ℝ) ≤ 16 * (a : ℝ) ^ 2 * (Γ : ℝ) := by
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        rw [div_le_iff₀ hk_pos_r]
        have hB8a : (B : ℝ) ≤ 8 * (a : ℝ) * (k : ℝ) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (a : ℝ))).mp hk_ge
          linarith
        calc ((supp e).card : ℝ) ≤ 2 * (a : ℝ) * (Γ : ℝ) * (B : ℝ) := hsc
          _ ≤ 2 * (a : ℝ) * (Γ : ℝ) * (8 * (a : ℝ) * (k : ℝ)) := by gcongr
          _ = 16 * (a : ℝ) ^ 2 * (Γ : ℝ) * (k : ℝ) := by ring
      calc Real.exp 1 * ((supp e).card : ℝ) / (k : ℝ) * ((J : ℝ) / (ℓ : ℝ))
          = Real.exp 1 * (((supp e).card : ℝ) / (k : ℝ)) * ((J : ℝ) / (ℓ : ℝ)) := by ring
        _ ≤ Real.exp 1 * (16 * (a : ℝ) ^ 2 * (Γ : ℝ)) * ((J : ℝ) / (ℓ : ℝ)) := by gcongr
        _ = 16 * Real.exp 1 * (a : ℝ) ^ 2 * (Γ : ℝ) * (J : ℝ) / (ℓ : ℝ) := by ring
        _ ≤ Real.exp (-(q : ℝ) / 64) := htail_base
    calc prob P (evA e)
        ≤ (((supp e).card.choose k : ℕ) : ℝ) * ((J : ℝ) / (ℓ : ℝ)) ^ k := hbind
      _ ≤ (Real.exp 1 * ((supp e).card : ℝ) / (k : ℝ)) ^ k * ((J : ℝ) / (ℓ : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = (Real.exp 1 * ((supp e).card : ℝ) / (k : ℝ) * ((J : ℝ) / (ℓ : ℝ))) ^ k :=
          (mul_pow _ _ k).symm
      _ ≤ (Real.exp (-(q : ℝ) / 64)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = Real.exp ((k : ℝ) * (-(q : ℝ) / 64)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(q : ℝ) * (B : ℝ) / (512 * (a : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_right hk_ge (by positivity : (0 : ℝ) ≤ (q : ℝ) / 64)
          have hrew : (B : ℝ) / (8 * (a : ℝ)) * ((q : ℝ) / 64) =
              (q : ℝ) * (B : ℝ) / (512 * (a : ℝ)) := by ring
          have hneg1 : (k : ℝ) * (-(q : ℝ) / 64) = -((k : ℝ) * ((q : ℝ) / 64)) := by ring
          have hneg2 : -(q : ℝ) * (B : ℝ) / (512 * (a : ℝ)) =
              -((q : ℝ) * (B : ℝ) / (512 * (a : ℝ))) := by ring
          linarith only [hmul, hrew, hneg1, hneg2]
      _ = (wt e) ^ 2 := by
          dsimp only [wt]
          rw [← Real.exp_nat_mul]
          congr 1; ring
  -- Per-variable count bound: |{ e : κ | y ∈ supp e }| ≤ N₀
  have hvar_count : ∀ y : { v : Fin N // v ∈ Y },
      (Finset.univ.filter (fun e : κ => y ∈ supp e)).card ≤ N₀ := by
    intro y
    have hyD : H.degree y.1 ≤ D := (Finset.mem_filter.mp y.2).2
    let CandW : Finset (Finset (Fin N)) :=
      (H.neighborFinset y.1).biUnion (fun x₀ =>
        (Finset.Icc 1 a).biUnion (fun u =>
          Finset.univ.filter (fun W : Finset (Fin N) =>
            W.card = u ∧ x₀ ∈ W ∧ (inducedFin Q W).Connected)))
    have hCandW_card : CandW.card ≤ D * (a * (4 * Rdeg) ^ a) := by
      calc CandW.card
          ≤ ∑ x₀ ∈ H.neighborFinset y.1,
              ((Finset.Icc 1 a).biUnion (fun u =>
                Finset.univ.filter (fun W : Finset (Fin N) =>
                  W.card = u ∧ x₀ ∈ W ∧ (inducedFin Q W).Connected))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x₀ ∈ H.neighborFinset y.1, (a * (4 * Rdeg) ^ a) := by
            refine Finset.sum_le_sum fun x₀ _ => ?_
            calc _ ≤ ∑ u ∈ Finset.Icc 1 a,
                    (Finset.univ.filter (fun W : Finset (Fin N) =>
                      W.card = u ∧ x₀ ∈ W ∧ (inducedFin Q W).Connected)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _u ∈ Finset.Icc 1 a, (4 * Rdeg) ^ a := by
                  refine Finset.sum_le_sum fun u hu => ?_
                  rcases Finset.mem_Icc.mp hu with ⟨hu1, hua⟩
                  have hconn := card_connected_finsets_containing_le Q Rdeg hQdeg x₀ u hu1
                  have h4R_pos : 1 ≤ 4 * Rdeg := by
                    have : 0 < Rdeg := by dsimp [Rdeg, D, Γ]; positivity
                    omega
                  exact hconn.trans (Nat.pow_le_pow_right h4R_pos (by omega))
              _ = a * (4 * Rdeg) ^ a := by simp
        _ = H.degree y.1 * (a * (4 * Rdeg) ^ a) := by
            rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ D * (a * (4 * Rdeg) ^ a) := Nat.mul_le_mul_right _ hyD
    let CandS : Finset (Finset (Fin ℓ)) :=
      (Finset.range (J + 1)).biUnion (fun r => (Finset.univ : Finset (Fin ℓ)).powersetCard r)
    have hCandS_card : CandS.card ≤ (J + 1) * ℓ ^ J := by
      calc CandS.card
          ≤ ∑ r ∈ Finset.range (J + 1),
              ((Finset.univ : Finset (Fin ℓ)).powersetCard r).card := Finset.card_biUnion_le
        _ = ∑ r ∈ Finset.range (J + 1), ℓ.choose r := by
            refine Finset.sum_congr rfl fun r _ => by simp
        _ ≤ ∑ _r ∈ Finset.range (J + 1), ℓ ^ J := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrJ : r ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            exact (nat_choose_le_pow ℓ r).trans (Nat.pow_le_pow_right hℓ_pos hrJ)
        _ = (J + 1) * ℓ ^ J := by simp
    let CandJ (W : Finset (Fin N)) : Finset (Fin jbound) :=
      Finset.univ.filter (fun j : Fin jbound =>
        ∀ x ∈ W, 2 ^ j.1 ≤ 8 * M * H.degree x ∧ H.degree x < 2 * Γ * 2 ^ j.1)
    have hCandJ_card : ∀ W : Finset (Fin N), W.Nonempty → W ⊆ X →
        (CandJ W).card ≤ 16 * M * Γ := by
      intro W ⟨x₀, hx₀⟩ hWX
      have hx₀_pos : 0 < H.degree x₀ := by
        have hgt : D < H.degree x₀ := (Finset.mem_filter.mp (hWX hx₀)).2
        omega
      let U : Finset ℕ := (CandJ W).image Fin.val
      have hUcard : U.card = (CandJ W).card :=
        Finset.card_image_of_injective _ Fin.val_injective
      rw [← hUcard]
      have h16_pos : 1 ≤ 16 * M * Γ := Nat.pos_of_ne_zero (by positivity)
      refine card_pow_two_interval_le (A := (H.degree x₀ : ℝ) / (2 * (Γ : ℝ)))
        (by positivity) h16_pos U fun j hj => ?_
      rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
      have hcond := (Finset.mem_filter.mp hj').2 x₀ hx₀
      constructor
      · rw [div_lt_iff₀ (by positivity)]
        have hr : (H.degree x₀ : ℝ) < 2 * (Γ : ℝ) * ((2 ^ j'.1 : ℕ) : ℝ) := by
          exact_mod_cast hcond.2
        linarith
      · have hr : ((2 ^ j'.1 : ℕ) : ℝ) ≤ 8 * (M : ℝ) * (H.degree x₀ : ℝ) := by
          exact_mod_cast hcond.1
        have heq : ((16 * M * Γ : ℕ) : ℝ) * ((H.degree x₀ : ℝ) / (2 * (Γ : ℝ))) =
            8 * (M : ℝ) * (H.degree x₀ : ℝ) := by
          push_cast; field_simp; ring
        linarith
    let CandWX : Finset (Finset (Fin N)) := CandW.filter (fun W => W ⊆ X)
    have hCandWX_card : CandWX.card ≤ D * (a * (4 * Rdeg) ^ a) :=
      (Finset.card_filter_le _ _).trans hCandW_card
    let BigSet := (CandWX.sigma (fun W => CandJ W)) ×ˢ CandS
    have hBig_le : BigSet.card ≤ N₀ := by
      dsimp only [BigSet]
      rw [Finset.card_product, Finset.card_sigma]
      have hsig : ∑ W ∈ CandWX, (CandJ W).card ≤ CandWX.card * (16 * M * Γ) := by
        calc ∑ W ∈ CandWX, (CandJ W).card
            ≤ ∑ _W ∈ CandWX, (16 * M * Γ) := by
              refine Finset.sum_le_sum fun W hW => ?_
              rcases Finset.mem_filter.mp hW with ⟨hWC, hWX⟩
              rcases Finset.mem_biUnion.mp hWC with ⟨x₀, _, hx₀⟩
              rcases Finset.mem_biUnion.mp hx₀ with ⟨u, _, hu⟩
              have hx₀W : x₀ ∈ W := (Finset.mem_filter.mp hu).2.2.1
              exact hCandJ_card W ⟨x₀, hx₀W⟩ hWX
          _ = CandWX.card * (16 * M * Γ) := by simp
      calc (∑ W ∈ CandWX, (CandJ W).card) * CandS.card
          ≤ (CandWX.card * (16 * M * Γ)) * CandS.card := Nat.mul_le_mul_right _ hsig
        _ ≤ (D * (a * (4 * Rdeg) ^ a) * (16 * M * Γ)) * ((J + 1) * ℓ ^ J) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hCandWX_card) hCandS_card
        _ = N₀ := by dsimp [N₀]; ring
    have hinj : (Finset.univ.filter (fun e : κ => y ∈ supp e)).card ≤ BigSet.card := by
      refine Finset.card_le_card_of_injOn (fun e : κ => (⟨e.1.1, e.1.2.1⟩, e.1.2.2)) ?_ ?_
      · intro e he
        have hy_supp : y ∈ supp e := (Finset.mem_filter.mp he).2
        rcases (Finset.mem_filter.mp hy_supp).2 with ⟨x₀, hx₀W, hx₀y⟩
        have hW_mem : e.1.1 ∈ CandWX := by
          refine Finset.mem_filter.mpr ⟨?_, e.2.2.2.1⟩
          refine Finset.mem_biUnion.mpr
            ⟨x₀, (SimpleGraph.mem_neighborFinset _ _ _).mpr hx₀y.symm, ?_⟩
          refine Finset.mem_biUnion.mpr ⟨e.1.1.card,
            Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr e.2.1, e.2.2.1⟩, ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hx₀W, e.2.2.2.2.1⟩
        have hj_mem : e.1.2.1 ∈ CandJ e.1.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2.2.2.2.2.1⟩
        have hS_mem : e.1.2.2 ∈ CandS := by
          refine Finset.mem_biUnion.mpr ⟨e.1.2.2.card,
            Finset.mem_range.mpr (Nat.lt_succ_of_le e.2.2.2.2.2.2.2), ?_⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨hW_mem, hj_mem⟩, hS_mem⟩
      · intro e₁ _ e₂ _ heq
        rcases Prod.mk.inj heq with ⟨hsig, hS⟩
        have hW : e₁.1.1 = e₂.1.1 := congrArg Sigma.fst hsig
        have hj : e₁.1.2.1 = e₂.1.2.1 := by
          have := Sigma.mk.inj_iff.mp hsig
          exact eq_of_heq this.2
        apply Subtype.ext
        exact Prod.ext hW (Prod.ext hj hS)
    exact hinj.trans hBig_le
  -- Per-event weight upper bound: wt e ≤ exp(-D / 128)
  have hwt_le : ∀ e : κ, wt e ≤ Real.exp (-(D : ℝ) / 128) := by
    intro e
    dsimp only [wt]
    apply Real.exp_le_exp.mpr
    have h1 : 8 * (a : ℝ) * (D : ℝ) ≤ (q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) := by
      exact_mod_cast e.2.2.2.2.2.1
    have h2 : (D : ℝ) / 128 ≤ (q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) / (1024 * (a : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [h1]
    have hneg1 : -(D : ℝ) / 128 = -((D : ℝ) / 128) := by ring
    have hneg2 : -(q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) / (1024 * (a : ℝ)) =
        -((q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) / (1024 * (a : ℝ))) := by ring
    linarith only [h2, hneg1, hneg2]
  have hwt_pos : ∀ e : κ, 0 < wt e := fun e => Real.exp_pos _
  have hwt_lt1 : ∀ e : κ, wt e < 1 := by
    intro e
    have hle := (hwt_le e).trans (by
      have hN₀_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) := by
        have : 0 < N₀ := by dsimp [N₀, D, Γ, Rdeg]; positivity
        exact_mod_cast this
      calc Real.exp (-(D : ℝ) / 128) ≤ (N₀ : ℝ) * Real.exp (-(D : ℝ) / 128) :=
            le_mul_of_one_le_left (Real.exp_pos _).le hN₀_ge1
        _ ≤ η := hN₀η
        _ ≤ 1 / 2 := hη_half)
    linarith only [hle]
  -- Per-variable weight sum ≤ η
  have hvar_wt : ∀ y : { v : Fin N // v ∈ Y },
      ∑ e ∈ Finset.univ.filter (fun e : κ => y ∈ supp e), wt e ≤ η := by
    intro y
    calc ∑ e ∈ Finset.univ.filter (fun e : κ => y ∈ supp e), wt e
        ≤ ∑ _e ∈ Finset.univ.filter (fun e : κ => y ∈ supp e), Real.exp (-(D : ℝ) / 128) :=
          Finset.sum_le_sum fun e _ => hwt_le e
      _ = ((Finset.univ.filter (fun e : κ => y ∈ supp e)).card : ℝ) *
            Real.exp (-(D : ℝ) / 128) := by simp [nsmul_eq_mul]
      _ ≤ (N₀ : ℝ) * Real.exp (-(D : ℝ) / 128) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hvar_count y) (Real.exp_pos _).le
      _ ≤ η := hN₀η
  -- Verify asymmetric LLL hypothesis
  have hlll : ∀ e : κ, prob P (evA e) ≤
      wt e * ∏ f ∈ Finset.univ.filter (fun f : κ => f ≠ e ∧ ¬Disjoint (supp e) (supp f)),
        (1 - wt f) := by
    intro e
    have hfac := cond_lll_exp_factor supp wt (fun f => (hwt_pos f).le) (supp e) hη_half
      (fun y _ => hvar_wt y)
    have hinv_le : ∏ f ∈ Finset.univ.filter (fun f : κ => ¬Disjoint (supp e) (supp f)),
        (1 - wt f)⁻¹ ≤ (wt e)⁻¹ := by
      have hexp_le : Real.exp (2 * η * ((supp e).card : ℝ)) ≤ (wt e)⁻¹ := by
        dsimp only [wt]
        rw [← Real.exp_neg]
        apply Real.exp_le_exp.mpr
        have hsc : ((supp e).card : ℝ) ≤ 2 * (a : ℝ) * (Γ : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) := by
          exact_mod_cast hsupp_card e
        have hcalc : 2 * η * (2 * (a : ℝ) * (Γ : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ)) =
            (q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) / (2048 * (a : ℝ)) := by
          dsimp only [η]
          field_simp
          ring
        have h1 : 2 * η * ((supp e).card : ℝ) ≤
            (q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) / (2048 * (a : ℝ)) := by
          calc 2 * η * ((supp e).card : ℝ)
              ≤ 2 * η * (2 * (a : ℝ) * (Γ : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hsc (by positivity)
            _ = (q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) / (2048 * (a : ℝ)) := hcalc
        have hpos_rhs : 0 ≤ (q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) / (2048 * (a : ℝ)) := by
          positivity
        have htwice : -(-(q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) / (1024 * (a : ℝ))) =
            2 * ((q : ℝ) * ((2 ^ e.1.2.1.1 : ℕ) : ℝ) / (2048 * (a : ℝ))) := by ring
        linarith only [h1, hpos_rhs, htwice]
      exact hfac.trans hexp_le
    have hprod_pos : 0 < ∏ f ∈ Finset.univ.filter (fun f : κ => ¬Disjoint (supp e) (supp f)),
        (1 - wt f) := Finset.prod_pos fun f _ => by linarith [hwt_lt1 f]
    have hwt_le_prod : wt e ≤
        ∏ f ∈ Finset.univ.filter (fun f : κ => ¬Disjoint (supp e) (supp f)), (1 - wt f) := by
      rw [Finset.prod_inv_distrib] at hinv_le
      exact (inv_le_inv₀ hprod_pos (hwt_pos e)).mp hinv_le
    have hsub_prod :
        ∏ f ∈ Finset.univ.filter (fun f : κ => ¬Disjoint (supp e) (supp f)), (1 - wt f) ≤
        ∏ f ∈ Finset.univ.filter (fun f : κ => f ≠ e ∧ ¬Disjoint (supp e) (supp f)),
          (1 - wt f) := by
      have hsub : Finset.univ.filter (fun f : κ => f ≠ e ∧ ¬Disjoint (supp e) (supp f)) ⊆
          Finset.univ.filter (fun f : κ => ¬Disjoint (supp e) (supp f)) := by
        intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨Finset.mem_univ f, hf.2.2⟩
      rw [← Finset.prod_sdiff hsub]
      have h1 : ∏ f ∈ (Finset.univ.filter (fun f : κ => ¬Disjoint (supp e) (supp f))) \
          (Finset.univ.filter (fun f : κ => f ≠ e ∧ ¬Disjoint (supp e) (supp f))),
          (1 - wt f) ≤ 1 :=
        Finset.prod_le_one₀ (fun f _ => by linarith [hwt_lt1 f]) (fun f _ => by linarith [hwt_pos f])
      have h2 : 0 ≤ ∏ f ∈ Finset.univ.filter (fun f : κ => f ≠ e ∧ ¬Disjoint (supp e) (supp f)),
          (1 - wt f) := Finset.prod_nonneg fun f _ => by linarith [hwt_lt1 f]
      nlinarith
    calc prob P (evA e) ≤ (wt e) ^ 2 := hprob_le e
      _ = wt e * wt e := sq (wt e)
      _ ≤ wt e * ∏ f ∈ Finset.univ.filter (fun f : κ => f ≠ e ∧ ¬Disjoint (supp e) (supp f)),
            (1 - wt f) :=
          mul_le_mul_of_nonneg_left (hwt_le_prod.trans hsub_prod) (hwt_pos e).le
  rcases exists_of_prob_pos P (cond_asymmetric_lll P evA supp hdep wt hwt_pos hwt_lt1 hlll).1 with
    ⟨ω, hω⟩
  refine ⟨fun v => if hv : v ∈ Y then ω ⟨v, hv⟩ else ⟨0, hℓ_pos⟩, ?_⟩
  intro W j S hWne hWcard hWX hWconn h8aD hWdeg hScard
  have hjlt : j < jbound := hj_lt W j hWne (fun x hx => (hWdeg x hx).1)
  let e : κ := ⟨(W, ⟨j, hjlt⟩, S), hWne, hWcard, hWX, hWconn, h8aD, hWdeg, hScard⟩
  have hnot := hω e
  dsimp only [evA, thresh, e] at hnot
  push Not at hnot
  have hcard_eq : (Y.filter (fun y => (∃ x ∈ W, H.Adj x y) ∧
      (if hv : y ∈ Y then ω ⟨y, hv⟩ else ⟨0, hℓ_pos⟩) ∈ S)).card =
      ((supp e).filter (fun y => ω y ∈ S)).card := by
    refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyY, hEx, hS⟩
      rw [dite_eq_left hyY] at hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEx⟩, hS⟩
    · intro y₁ _ y₂ _ h
      exact congrArg Subtype.val h
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hωy⟩
      have hEx := (Finset.mem_filter.mp hyS).2
      refine ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hEx, ?_⟩, Subtype.eta y y.2⟩
      rw [dite_eq_left y.2]
      exact hωy
  rw [hcard_eq]
  exact hnot

/-- Excluding a cheap monochromatic copy of a good block in Proposition 3.4. -/
private lemma prop34_good_block_charge_gt {n N : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {q : ℕ} (hq : 2 ^ 32 ≤ q)
    (Ai Bi : Finset (Fin n)) (_hdisj_AB : Disjoint Ai Bi)
    (hAi_le : Ai.card ≤ q ^ 20) (hBi_ge : 128 * q ^ 69 ≤ Bi.card)
    (hdeg_B : ∀ y ∈ Bi, (Ai.filter (F.Adj y)).card = q)
    (_hF_Bi : ∀ y ∈ Bi, ∀ u : Fin n, F.Adj y u → u ∈ Ai)
    (K : ℕ) (c : Fin N → Fin K)
    (dict : Fin K → Fin (2 ^ (q / 16 + 1)) → Bool)
    (coord : Fin N → Fin (2 ^ (q / 16 + 1)))
    (Q : SimpleGraph (Fin N)) [DecidableRel Q.Adj]
    (hQ_def : ∀ u v : Fin N, u ≠ v →
      8 * q ^ 50 < H.degree u → 8 * q ^ 50 < H.degree v →
      max (H.degree u) (H.degree v) ≤
        16 * (q ^ 20 + 1) ^ q * q ^ 50 *
          ((Finset.univ.filter (fun w : Fin N => H.degree w ≤ 8 * q ^ 50)).filter
            (fun y => H.Adj u y ∧ H.Adj v y)).card →
      Q.Adj u v)
    (hc_inj : ∀ W : Finset (Fin N), W.card ≤ q ^ 20 → (inducedFin Q W).Connected →
      Set.InjOn c (W : Set (Fin N)))
    (hcoord : ∀ (W : Finset (Fin N)) (j : ℕ) (S : Finset (Fin (2 ^ (q / 16 + 1)))),
      W.Nonempty → W.card ≤ q ^ 20 →
      W ⊆ Finset.univ.filter (fun v : Fin N => 8 * q ^ 50 < H.degree v) →
      (inducedFin Q W).Connected →
      8 * q ^ 20 * (8 * q ^ 50) ≤ q * 2 ^ j →
      (∀ x ∈ W, 2 ^ j ≤ 8 * (q ^ 20 + 1) ^ q * H.degree x ∧ H.degree x < 2 * q ^ 50 * 2 ^ j) →
      S.card ≤ q ^ 43 →
      ((Finset.univ.filter (fun v : Fin N => H.degree v ≤ 8 * q ^ 50)).filter
        (fun y => (∃ x ∈ W, H.Adj x y) ∧ coord y ∈ S)).card <
        (2 ^ j + 8 * q ^ 20 - 1) / (8 * q ^ 20))
    (hgood : ∀ τ : {x : Fin n // x ∈ Ai} → Option (Fin K),
      (∀ x₁ x₂ k, τ x₁ = some k → τ x₂ = some k → x₁ = x₂) →
      (Finset.univ.filter (fun col : Fin (2 ^ (q / 16 + 1)) =>
        let Aplus := Ai.filter (fun x => 8 * q ^ 50 < F.degree x)
        let Trow := fun y => Aplus.filter (F.Adj y)
        let Bstar := Bi.filter (fun y => q / 2 ≤ (Trow y).card)
        let B' := Bstar.filter (fun y => ∀ x : {x // x ∈ Ai}, x.1 ∈ Trow y → (τ x).isSome)
        B'.card < 4 * 2 ^ (q / 16 + 1) * (B'.filter (fun y => ∃ b : Bool,
          ∀ x : {x // x ∈ Ai}, x.1 ∈ Trow y →
            ∀ k, τ x = some k → dict k col = b)).card)).card < q ^ 43)
    (φ : F.Copy H) (b₀ : Bool)
    (hmono : ∀ u v : Fin n, F.Adj u v →
      8 * q ^ 50 < H.degree (φ u) → H.degree (φ v) ≤ 8 * q ^ 50 →
      dict (c (φ u)) (coord (φ v)) = b₀) :
    q ^ 50 * Bi.card < ∑ v ∈ Ai ∪ Bi, H.degree (φ v) := by
  classical
  set a := q ^ 20
  set Γ := q ^ 50
  set D := 8 * Γ
  set M := (a + 1) ^ q
  let ℓ := 2 ^ (q / 16 + 1)
  set s := q / 2
  set J := q ^ 43
  set b := Bi.card
  set Y := Finset.univ.filter (fun v : Fin N => H.degree v ≤ D)
  set X := Finset.univ.filter (fun v : Fin N => D < H.degree v)
  by_contra hcharge_le
  push Not at hcharge_le
  have hq_pos : 0 < q := by omega
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (by positivity)
  have hΓ_pos : 0 < Γ := Nat.pos_of_ne_zero (by positivity)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (by positivity)
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero (by positivity)
  let Aplus : Finset (Fin n) := Ai.filter (fun x => D < F.degree x)
  let Alow : Finset (Fin n) := Ai.filter (fun x => F.degree x ≤ D)
  let Trow : Fin n → Finset (Fin n) := fun y => Aplus.filter (F.Adj y)
  let Bstar : Finset (Fin n) := Bi.filter (fun y => s ≤ (Trow y).card)
  -- Step 1: |Bstar| ≥ 7b/8
  have hBstar : 7 * b ≤ 8 * Bstar.card := by
    let Bdrop := Bi.filter (fun y => (Trow y).card < s)
    have hsplit : Bstar.card + Bdrop.card = b := by
      dsimp only [Bstar, Bdrop, b]
      have : ∀ y, (Trow y).card < s ↔ ¬(s ≤ (Trow y).card) := fun y => not_le.symm
      simp_rw [this]
      exact Finset.card_filter_add_card_filter_not _
    have hdrop_deg : ∀ y ∈ Bdrop, q / 2 + 1 ≤ (Alow.filter (F.Adj y)).card := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, hlt⟩
      have htot := hdeg_B y hyB
      have hpart : (Aplus.filter (F.Adj y)).card + (Alow.filter (F.Adj y)).card =
          (Ai.filter (F.Adj y)).card := by
        have h1 :
            Aplus.filter (F.Adj y) = (Ai.filter (F.Adj y)).filter (fun x => D < F.degree x) := by
          ext x; simp only [Aplus, Finset.mem_filter]; tauto
        have h2 :
            Alow.filter (F.Adj y) = (Ai.filter (F.Adj y)).filter (fun x => ¬(D < F.degree x)) := by
          ext x; simp only [Alow, Finset.mem_filter, not_lt]; tauto
        rw [h1, h2, Finset.card_filter_add_card_filter_not]
      dsimp only [Trow, s] at hlt
      omega
    have hsum_low : ∑ y ∈ Bdrop, (Alow.filter (F.Adj y)).card ≤ a * D := by
      calc ∑ y ∈ Bdrop, (Alow.filter (F.Adj y)).card
          = ∑ y ∈ Bdrop, ∑ x ∈ Alow, if F.Adj y x then 1 else 0 := by
            refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_boole, Nat.cast_id]
        _ = ∑ x ∈ Alow, ∑ y ∈ Bdrop, if F.Adj y x then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ x ∈ Alow, F.degree x := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [Finset.sum_boole, Nat.cast_id, SimpleGraph.degree]
            exact Finset.card_le_card fun y hy =>
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hy).2.symm
        _ ≤ ∑ _x ∈ Alow, D := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
        _ = Alow.card * D := by simp
        _ ≤ a * D := Nat.mul_le_mul_right D ((Finset.card_filter_le _ _).trans hAi_le)
    have h16aD : 16 * a * D ≤ q * b := by
      have h1 : 16 * a * D = 128 * q ^ 70 := by dsimp [a, D, Γ]; ring
      have h2 : 128 * q ^ 70 = q * (128 * q ^ 69) := by ring
      rw [h1, h2]
      exact Nat.mul_le_mul_left q hBi_ge
    have hBdrop_mul : Bdrop.card * (q / 2 + 1) ≤ a * D := by
      calc Bdrop.card * (q / 2 + 1) = ∑ _y ∈ Bdrop, (q / 2 + 1) := by simp
        _ ≤ ∑ y ∈ Bdrop, (Alow.filter (F.Adj y)).card := Finset.sum_le_sum hdrop_deg
        _ ≤ a * D := hsum_low
    have hq2 : q ≤ 2 * (q / 2 + 1) := by omega
    have hBdrop_q : Bdrop.card * q ≤ 2 * a * D := by
      calc Bdrop.card * q ≤ Bdrop.card * (2 * (q / 2 + 1)) := Nat.mul_le_mul_left _ hq2
        _ = 2 * (Bdrop.card * (q / 2 + 1)) := by ring
        _ ≤ 2 * (a * D) := Nat.mul_le_mul_left 2 hBdrop_mul
        _ = 2 * a * D := by ring
    have h8drop : 8 * Bdrop.card * q ≤ b * q := by nlinarith
    have h8drop' : 8 * Bdrop.card ≤ b := Nat.le_of_mul_le_mul_right h8drop hq_pos
    omega
  -- Step 2: Count high right images: |Bhigh| ≤ b/8
  let Bhigh : Finset (Fin n) := Bi.filter (fun y => φ y ∈ X)
  have hBhigh : 8 * Bhigh.card ≤ b := by
    have h1 : Bhigh.card * D ≤ ∑ v ∈ Ai ∪ Bi, H.degree (φ v) := by
      calc Bhigh.card * D = ∑ _y ∈ Bhigh, D := by simp
        _ ≤ ∑ y ∈ Bhigh, H.degree (φ y) := Finset.sum_le_sum fun y hy =>
            le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
        _ ≤ ∑ v ∈ Ai ∪ Bi, H.degree (φ v) :=
            Finset.sum_le_sum_of_subset
              ((Finset.filter_subset _ Bi).trans Finset.subset_union_right)
    have h2 : Bhigh.card * (8 * Γ) ≤ Γ * b := h1.trans hcharge_le
    have h3 : 8 * Bhigh.card * Γ ≤ b * Γ := by linarith
    exact Nat.le_of_mul_le_mul_right h3 hΓ_pos
  -- Step 3: Patterns P = Trow y for y ∈ Bstar; |Pat| ≤ M
  let Pat : Finset (Finset (Fin n)) := Bstar.image Trow
  have hPat_le : Pat.card ≤ M := by
    let Code := Fin q → Option {x : Fin n // x ∈ Ai}
    let dec : Code → Finset (Fin n) := fun f =>
      (Finset.univ : Finset (Fin q)).biUnion (fun i =>
        match f i with | none => ∅ | some x => {x.1})
    have hsub : Pat ⊆ (Finset.univ : Finset Code).image dec := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨y, hy, rfl⟩
      have hyB : y ∈ Bi := (Finset.mem_filter.mp hy).1
      have hPsub : Trow y ⊆ Ai :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hPcard : (Trow y).card ≤ q := by
        calc (Trow y).card ≤ (Ai.filter (F.Adj y)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          _ = q := hdeg_B y hyB
      let f : Code := fun i =>
        if h : i.1 < (Trow y).card then
          some ⟨(Trow y).orderEmbOfFin rfl ⟨i.1, h⟩,
            hPsub (Finset.orderEmbOfFin_mem (Trow y) rfl ⟨i.1, h⟩)⟩
        else none
      refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
      ext u
      simp only [dec, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [f] at hi
        split_ifs at hi with h
        · rw [Finset.mem_singleton.mp hi]
          exact Finset.orderEmbOfFin_mem (Trow y) rfl ⟨i.1, h⟩
        · exact absurd hi (Finset.notMem_empty u)
      · intro hu
        have hmem : u ∈ Set.range ((Trow y).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hu
        rcases hmem with ⟨k, rfl⟩
        refine ⟨⟨k.1, lt_of_lt_of_le k.2 hPcard⟩, ?_⟩
        simp [f, k.2]
    calc Pat.card ≤ ((Finset.univ : Finset Code).image dec).card := Finset.card_le_card hsub
      _ ≤ Fintype.card Code := Finset.card_image_le.trans (by simp)
      _ = (Ai.card + 1) ^ q := by
          simp [Code, Fintype.card_option, Fintype.card_fin]
      _ ≤ (a + 1) ^ q := Nat.pow_le_pow_left (by omega) q
  let Row : Finset (Fin n) → Finset (Fin n) := fun P => Bstar.filter (fun y => Trow y = P)
  let LowRow : Finset (Fin n) → Finset (Fin n) := fun P => (Row P).filter (fun y => φ y ∈ Y)
  let IsSurv : Finset (Fin n) → Prop := fun P =>
    b ≤ 8 * M * (Row P).card ∧ (Row P).card ≤ 2 * (LowRow P).card
  let SurvPat : Finset (Finset (Fin n)) := Pat.filter IsSurv
  let Bsurv : Finset (Fin n) := Bstar.filter (fun y => φ y ∈ Y ∧ IsSurv (Trow y))
  -- Step 3b: |Bsurv| ≥ 3b/8 (in fact ≥ b/2)
  have hBsurv : 3 * b ≤ 8 * Bsurv.card := by
    let Bbad1 := Bstar.filter (fun y => φ y ∈ X)
    let Bbad2 := Bstar.filter (fun y => 8 * M * (Row (Trow y)).card < b)
    let Bbad3 := Bstar.filter (fun y => φ y ∈ Y ∧ 2 * (LowRow (Trow y)).card < (Row (Trow y)).card)
    have hcov : Bstar ⊆ Bsurv ∪ Bbad1 ∪ Bbad2 ∪ Bbad3 := by
      intro y hy
      by_cases hY : φ y ∈ Y
      · by_cases hS1 : b ≤ 8 * M * (Row (Trow y)).card
        · by_cases hS2 : (Row (Trow y)).card ≤ 2 * (LowRow (Trow y)).card
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hy, hY, hS1, hS2⟩)))
          · push Not at hS2
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hY, hS2⟩)
        · push Not at hS1
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hS1⟩))
      · have hX : φ y ∈ X := by
          simp only [Y, X, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hY ⊢
          exact hY
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hy, hX⟩)))
    have h1 : Bbad1.card ≤ Bhigh.card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ Bi))
    have h2 : 8 * Bbad2.card ≤ b := by
      let InfPat := Pat.filter (fun P => 8 * M * (Row P).card < b)
      have hsub2 : Bbad2 ⊆ InfPat.biUnion Row := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hlt⟩
        exact Finset.mem_biUnion.mpr ⟨Trow y,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hyS, hlt⟩,
          Finset.mem_filter.mpr ⟨hyS, rfl⟩⟩
      have hmul : 8 * M * Bbad2.card ≤ M * b := by
        calc 8 * M * Bbad2.card
            ≤ 8 * M * (InfPat.biUnion Row).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub2)
          _ ≤ 8 * M * ∑ P ∈ InfPat, (Row P).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
          _ = ∑ P ∈ InfPat, 8 * M * (Row P).card := by rw [Finset.mul_sum]
          _ ≤ ∑ _P ∈ InfPat, b := Finset.sum_le_sum fun P hP => le_of_lt (Finset.mem_filter.mp hP).2
          _ = InfPat.card * b := by simp
          _ ≤ M * b := Nat.mul_le_mul_right b ((Finset.card_filter_le _ _).trans hPat_le)
      have : 8 * Bbad2.card * M ≤ b * M := by linarith
      exact Nat.le_of_mul_le_mul_right this hM_pos
    have h3 : Bbad3.card ≤ Bhigh.card := by
      let HiPat := Pat.filter (fun P => 2 * (LowRow P).card < (Row P).card)
      have hsub3 : Bbad3 ⊆ HiPat.biUnion LowRow := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hyY, hlt⟩
        exact Finset.mem_biUnion.mpr ⟨Trow y,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hyS, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyS, rfl⟩, hyY⟩⟩
      have hdisj_hi : (HiPat : Set (Finset (Fin n))).PairwiseDisjoint
          (fun P => (Row P).filter (fun y => φ y ∈ X)) := by
        intro P₁ _ P₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        have heq₁ : Trow y = P₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).2
        have heq₂ : Trow y = P₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).2
        exact hne (heq₁.symm.trans heq₂)
      have hbi_sub : HiPat.biUnion (fun P => (Row P).filter (fun y => φ y ∈ X)) ⊆ Bhigh := by
        intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨P, _, hyP⟩
        rcases Finset.mem_filter.mp hyP with ⟨hyR, hyX⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hyR).1).1, hyX⟩
      calc Bbad3.card ≤ (HiPat.biUnion LowRow).card := Finset.card_le_card hsub3
        _ ≤ ∑ P ∈ HiPat, (LowRow P).card := Finset.card_biUnion_le
        _ ≤ ∑ P ∈ HiPat, ((Row P).filter (fun y => φ y ∈ X)).card := by
            refine Finset.sum_le_sum fun P hP => ?_
            have hlt := (Finset.mem_filter.mp hP).2
            have hpart : (LowRow P).card + ((Row P).filter (fun y => φ y ∈ X)).card =
                (Row P).card := by
              have hnotY : (Row P).filter (fun y => φ y ∈ X) =
                  (Row P).filter (fun y => ¬(φ y ∈ Y)) := by
                ext y; simp only [Finset.mem_filter, X, Y, Finset.mem_univ, true_and, not_le]
              rw [hnotY]
              exact Finset.card_filter_add_card_filter_not _
            omega
        _ = (HiPat.biUnion (fun P => (Row P).filter (fun y => φ y ∈ X))).card :=
            (Finset.card_biUnion hdisj_hi).symm
        _ ≤ Bhigh.card := Finset.card_le_card hbi_sub
    have hcard_cov : Bstar.card ≤ Bsurv.card + Bbad1.card + Bbad2.card + Bbad3.card := by
      calc Bstar.card ≤ (Bsurv ∪ Bbad1 ∪ Bbad2 ∪ Bbad3).card := Finset.card_le_card hcov
        _ ≤ (Bsurv ∪ Bbad1 ∪ Bbad2).card + Bbad3.card := Finset.card_union_le _ _
        _ ≤ (Bsurv ∪ Bbad1).card + Bbad2.card + Bbad3.card := by
            have := Finset.card_union_le (Bsurv ∪ Bbad1) Bbad2; omega
        _ ≤ Bsurv.card + Bbad1.card + Bbad2.card + Bbad3.card := by
            have := Finset.card_union_le Bsurv Bbad1; omega
    omega
  -- Step 4: Clique graph Gpat on Aplus; edges of Gpat map to edges of Q
  let Gpat : SimpleGraph {x : Fin n // x ∈ Aplus} :=
    { Adj := fun u v => u ≠ v ∧ ∃ P ∈ SurvPat, u.1 ∈ P ∧ v.1 ∈ P
      symm := ⟨fun _ _ ⟨hne, P, hP, hu, hv⟩ => ⟨hne.symm, P, hP, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hdeg_phi : ∀ x ∈ Aplus, D < H.degree (φ x) := by
    intro x hx
    have hFx : D < F.degree x := (Finset.mem_filter.mp hx).2
    have hle : F.degree x ≤ H.degree (φ x) := by
      rw [SimpleGraph.degree, SimpleGraph.degree]
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
        exact φ.toHom.map_rel hu
      · intro u₁ _ u₂ _ h; exact φ.injective h
    omega
  have hdeg_phi_le : ∀ x ∈ Ai, H.degree (φ x) ≤ Γ * b := by
    intro x hx
    calc H.degree (φ x) ≤ ∑ v ∈ Ai ∪ Bi, H.degree (φ v) :=
          Finset.single_le_sum (f := fun v => H.degree (φ v)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_union_left Bi hx)
      _ ≤ Γ * b := hcharge_le
  have hGpat_Q : ∀ u v : {x : Fin n // x ∈ Aplus}, Gpat.Adj u v → Q.Adj (φ u.1) (φ v.1) := by
    intro u v ⟨hne, P, hP, huP, hvP⟩
    have hP_surv : IsSurv P := (Finset.mem_filter.mp hP).2
    have hne_phi : φ u.1 ≠ φ v.1 := fun h => hne (Subtype.ext (φ.injective h))
    have hdu : D < H.degree (φ u.1) := hdeg_phi u.1 u.2
    have hdv : D < H.degree (φ v.1) := hdeg_phi v.1 v.2
    have hcodeg :
        (LowRow P).card ≤ (Y.filter (fun y => H.Adj (φ u.1) y ∧ H.Adj (φ v.1) y)).card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyR, hyY⟩
        have hTy : Trow y = P := (Finset.mem_filter.mp hyR).2
        have huT : u.1 ∈ Trow y := hTy.symm ▸ huP
        have hvT : v.1 ∈ Trow y := hTy.symm ▸ hvP
        have huy : F.Adj y u.1 := (Finset.mem_filter.mp huT).2
        have hvy : F.Adj y v.1 := (Finset.mem_filter.mp hvT).2
        exact Finset.mem_filter.mpr ⟨hyY, φ.toHom.map_rel huy.symm, φ.toHom.map_rel hvy.symm⟩
      · intro y₁ _ y₂ _ h; exact φ.injective h
    have hmax : max (H.degree (φ u.1)) (H.degree (φ v.1)) ≤ Γ * b :=
      max_le (hdeg_phi_le u.1 (Finset.mem_filter.mp u.2).1)
        (hdeg_phi_le v.1 (Finset.mem_filter.mp v.2).1)
    have hlow : b ≤ 16 * M * (LowRow P).card := by
      rcases hP_surv with ⟨h1, h2⟩
      nlinarith
    have hbound : max (H.degree (φ u.1)) (H.degree (φ v.1)) ≤
        16 * M * Γ * (Y.filter (fun y => H.Adj (φ u.1) y ∧ H.Adj (φ v.1) y)).card := by
      calc max (H.degree (φ u.1)) (H.degree (φ v.1))
          ≤ Γ * b := hmax
        _ ≤ Γ * (16 * M * (LowRow P).card) := Nat.mul_le_mul_left Γ hlow
        _ = 16 * M * Γ * (LowRow P).card := by ring
        _ ≤ 16 * M * Γ * (Y.filter (fun y => H.Adj (φ u.1) y ∧ H.Adj (φ v.1) y)).card :=
            Nat.mul_le_mul_left _ hcodeg
    exact hQ_def (φ u.1) (φ v.1) hne_phi hdu hdv hbound
  -- Components of Gpat
  let Comp := Gpat.ConnectedComponent
  let Uset (comp : Comp) : Finset (Fin n) :=
    (Finset.univ.filter
      (fun u : {x : Fin n // x ∈ Aplus} => Gpat.connectedComponentMk u = comp)).image
      Subtype.val
  have hU_sub : ∀ comp : Comp, Uset comp ⊆ Aplus := by
    intro comp x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact u.2
  have hU_card : ∀ comp : Comp, (Uset comp).card ≤ a := fun comp =>
    (Finset.card_le_card ((hU_sub comp).trans (Finset.filter_subset _ Ai))).trans hAi_le
  have hW_conn : ∀ comp : Comp, (inducedFin Q ((Uset comp).image φ)).Connected := by
    intro comp
    set W := (Uset comp).image φ
    have hWne : W.Nonempty := by
      rcases comp.exists_rep with ⟨u₀, rfl⟩
      exact ⟨φ u₀.1, Finset.mem_image.mpr ⟨u₀.1, Finset.mem_image.mpr
        ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩⟩
    have : Nonempty (Fin W.card) := ⟨⟨0, Finset.card_pos.mpr hWne⟩⟩
    refine SimpleGraph.Connected.mk fun ia ib => ?_
    have ha := Finset.orderEmbOfFin_mem W rfl ia
    have hb := Finset.orderEmbOfFin_mem W rfl ib
    rcases Finset.mem_image.mp ha with ⟨xa, hxa, haeq⟩
    rcases Finset.mem_image.mp hb with ⟨xb, hxb, hbeq⟩
    rcases Finset.mem_image.mp hxa with ⟨ua, hua, rfl⟩
    rcases Finset.mem_image.mp hxb with ⟨ub, hub, rfl⟩
    have hreach : Gpat.Reachable ua ub :=
      SimpleGraph.ConnectedComponent.exact
        ((Finset.mem_filter.mp hua).2.trans (Finset.mem_filter.mp hub).2.symm)
    rcases hreach with ⟨p⟩
    suffices hwalk : ∀ {x y : {x : Fin n // x ∈ Aplus}} (pw : Gpat.Walk x y)
        (hx : Gpat.connectedComponentMk x = comp)
        (i j : Fin W.card),
        W.orderEmbOfFin rfl i = φ x.1 → W.orderEmbOfFin rfl j = φ y.1 →
        (inducedFin Q W).Reachable i j by
      exact hwalk p (Finset.mem_filter.mp hua).2 ia ib haeq.symm hbeq.symm
    intro x y pw
    induction pw with
    | nil =>
      intro _ i j hi hj
      have hij : i = j := (W.orderEmbOfFin rfl).injective (hi.trans hj.symm)
      subst hij
      exact SimpleGraph.Reachable.refl i
    | @cons x z y hxz pw' ih =>
      intro hx i j hi hj
      have hz : Gpat.connectedComponentMk z = comp :=
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxz).symm).trans hx
      have hzW : φ z.1 ∈ W := Finset.mem_image.mpr ⟨z.1, Finset.mem_image.mpr
        ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩, rfl⟩
      have hz_rng : φ z.1 ∈ Set.range (W.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hzW
      rcases hz_rng with ⟨iz, hiz⟩
      have hadj : (inducedFin Q W).Adj i iz := by
        change Q.Adj (W.orderEmbOfFin rfl i) (W.orderEmbOfFin rfl iz)
        rw [hi, hiz]
        exact hGpat_Q x z hxz
      exact (SimpleGraph.Adj.reachable hadj).trans (ih hz iz j hiz hj)
  -- Partial injective test τ_comp for each component comp
  let τcomp (comp : Comp) : {x : Fin n // x ∈ Ai} → Option (Fin K) := fun x =>
    if x.1 ∈ Uset comp then some (c (φ x.1)) else none
  have hτ_inj : ∀ comp : Comp, ∀ x₁ x₂ k,
      τcomp comp x₁ = some k → τcomp comp x₂ = some k → x₁ = x₂ := by
    intro comp x₁ x₂ k h₁ h₂
    by_cases hx₁ : x₁.1 ∈ Uset comp
    · by_cases hx₂ : x₂.1 ∈ Uset comp
      · simp only [τcomp, hx₁, hx₂, ↓reduceIte, Option.some.injEq] at h₁ h₂
        have hWcard : ((Uset comp).image φ).card ≤ a :=
          Finset.card_image_le.trans (hU_card comp)
        have hinjW := hc_inj ((Uset comp).image φ) hWcard (hW_conn comp)
        have heq_phi := hinjW (Finset.mem_image_of_mem φ hx₁) (Finset.mem_image_of_mem φ hx₂)
          (h₁.trans h₂.symm)
        exact Subtype.ext (φ.injective heq_phi)
      · simp [τcomp, hx₂] at h₂
    · simp [τcomp, hx₁] at h₁
  let Bcomp (comp : Comp) : Finset (Fin n) :=
    Bstar.filter (fun y => Trow y ⊆ Uset comp)
  let BadC (comp : Comp) : Finset (Fin ℓ) :=
    Finset.univ.filter (fun col : Fin ℓ =>
      let B' := Bstar.filter (fun y => ∀ x : {x // x ∈ Ai}, x.1 ∈ Trow y → (τcomp comp x).isSome)
      B'.card < 4 * ℓ * (B'.filter (fun y => ∃ b : Bool,
        ∀ x : {x // x ∈ Ai}, x.1 ∈ Trow y →
          ∀ k, τcomp comp x = some k → dict k col = b)).card)
  have hBcomp_eq : ∀ comp : Comp, Bcomp comp =
      Bstar.filter (fun y => ∀ x : {x // x ∈ Ai}, x.1 ∈ Trow y → (τcomp comp x).isSome) := by
    intro comp
    ext y
    simp only [Bcomp, Finset.mem_filter, τcomp]
    constructor
    · rintro ⟨hy, hsub⟩
      refine ⟨hy, fun x hx => ?_⟩
      simp [hsub hx]
    · rintro ⟨hy, hall⟩
      refine ⟨hy, fun x hx => ?_⟩
      have hxAi : x ∈ Ai := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hsome := hall ⟨x, hxAi⟩ hx
      by_contra hnot
      simp [hnot] at hsome
  have hBadC_lt : ∀ comp : Comp, (BadC comp).card < J := fun comp =>
    hgood (τcomp comp) (hτ_inj comp)
  -- Every surviving row y ∈ Bsurv belongs to a UNIQUE Bcomp comp
  have hsurv_comp : ∀ y ∈ Bsurv, ∃ comp : Comp, y ∈ Bcomp comp := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyS, _, hP_surv⟩
    have hTy_card : s ≤ (Trow y).card := (Finset.mem_filter.mp hyS).2
    have hs_pos : 0 < s := by dsimp [s]; omega
    rcases Finset.card_pos.mp (lt_of_lt_of_le hs_pos hTy_card) with ⟨x₀, hx₀⟩
    have hx₀A : x₀ ∈ Aplus := (Finset.mem_filter.mp hx₀).1
    let comp := Gpat.connectedComponentMk ⟨x₀, hx₀A⟩
    refine ⟨comp, Finset.mem_filter.mpr ⟨hyS, fun x hx => ?_⟩⟩
    have hxA : x ∈ Aplus := (Finset.mem_filter.mp hx).1
    refine Finset.mem_image.mpr ⟨⟨x, hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    by_cases heq : x = x₀
    · subst heq; rfl
    · have hadj : Gpat.Adj ⟨x, hxA⟩ ⟨x₀, hx₀A⟩ :=
        ⟨fun h => heq (congrArg Subtype.val h), Trow y,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hyS, hP_surv⟩, hx, hx₀⟩
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
  have hBcomp_disj : ((Finset.univ : Finset Comp) : Set Comp).PairwiseDisjoint Bcomp := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_filter.mp hy₁ with ⟨hyS, hsub₁⟩
    have hsub₂ := (Finset.mem_filter.mp hy₂).2
    have hTy_card : s ≤ (Trow y).card := (Finset.mem_filter.mp hyS).2
    have hs_pos : 0 < s := by dsimp [s]; omega
    rcases Finset.card_pos.mp (lt_of_lt_of_le hs_pos hTy_card) with ⟨x₀, hx₀⟩
    rcases Finset.mem_image.mp (hsub₁ hx₀) with ⟨u₁, hu₁, heq₁⟩
    rcases Finset.mem_image.mp (hsub₂ hx₀) with ⟨u₂, hu₂, heq₂⟩
    have hu : u₁ = u₂ := Subtype.ext (heq₁.trans heq₂.symm)
    subst hu
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hsum_Bcomp : ∑ comp : Comp, (Bcomp comp).card ≤ b := by
    rw [← Finset.card_biUnion hBcomp_disj]
    have hsub : Finset.univ.biUnion Bcomp ⊆ Bi := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨comp, _, hyc⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hyc).1).1
    exact Finset.card_le_card hsub
  -- Step 5: At most b/4 surviving rows use a good coordinate
  have hgood_rows_comp : ∀ comp : Comp,
      4 * ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∉ BadC comp)).card ≤
        (Bcomp comp).card := by
    intro comp
    let Sgood := (Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∉ BadC comp)
    let GoodCols := Finset.univ.filter (fun col : Fin ℓ => col ∉ BadC comp)
    have hcov_col : Sgood ⊆ GoodCols.biUnion (fun col =>
        (Bcomp comp).filter (fun y => ∃ b : Bool,
          ∀ x : {x // x ∈ Ai}, x.1 ∈ Trow y →
            ∀ k, τcomp comp x = some k → dict k col = b)) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyIB, hnotbad⟩
      rcases Finset.mem_inter.mp hyIB with ⟨hySurv, hyComp⟩
      have hyY : φ y ∈ Y := (Finset.mem_filter.mp hySurv).2.1
      have hyY_deg : H.degree (φ y) ≤ D := (Finset.mem_filter.mp hyY).2
      refine Finset.mem_biUnion.mpr ⟨coord (φ y),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotbad⟩,
        Finset.mem_filter.mpr ⟨hyComp, b₀, fun x hx k hk => ?_⟩⟩
      have hxU : x.1 ∈ Uset comp := (Finset.mem_filter.mp hyComp).2 hx
      have hk_eq : c (φ x.1) = k := by
        dsimp only [τcomp] at hk
        rw [ite_eq_left hxU] at hk
        exact Option.some.inj hk
      rw [← hk_eq]
      have hxAplus : x.1 ∈ Aplus := (Finset.mem_filter.mp hx).1
      have hxy : F.Adj x.1 y := (Finset.mem_filter.mp hx).2.symm
      exact hmono x.1 y hxy (hdeg_phi x.1 hxAplus) hyY_deg
    have hmul : 4 * ℓ * Sgood.card ≤ ℓ * (Bcomp comp).card := by
      calc 4 * ℓ * Sgood.card
          ≤ 4 * ℓ * (GoodCols.biUnion (fun col =>
              (Bcomp comp).filter (fun y => ∃ b : Bool,
                ∀ x : {x // x ∈ Ai}, x.1 ∈ Trow y →
                  ∀ k, τcomp comp x = some k → dict k col = b))).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hcov_col)
        _ ≤ 4 * ℓ * ∑ col ∈ GoodCols, ((Bcomp comp).filter (fun y => ∃ b : Bool,
              ∀ x : {x // x ∈ Ai}, x.1 ∈ Trow y →
                ∀ k, τcomp comp x = some k → dict k col = b)).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ col ∈ GoodCols, 4 * ℓ * ((Bcomp comp).filter (fun y => ∃ b : Bool,
              ∀ x : {x // x ∈ Ai}, x.1 ∈ Trow y →
                ∀ k, τcomp comp x = some k → dict k col = b)).card := by rw [Finset.mul_sum]
        _ ≤ ∑ _col ∈ GoodCols, (Bcomp comp).card := by
            refine Finset.sum_le_sum fun col hcol => ?_
            have hnb := (Finset.mem_filter.mp hcol).2
            simp only [BadC, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnb
            rw [← hBcomp_eq comp] at hnb
            exact hnb
        _ = GoodCols.card * (Bcomp comp).card := by simp
        _ ≤ ℓ * (Bcomp comp).card :=
            Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
    have : 4 * Sgood.card * ℓ ≤ (Bcomp comp).card * ℓ := by linarith
    exact Nat.le_of_mul_le_mul_right this hℓ_pos
  -- Hence at least b/8 surviving rows use a bad coordinate in their component
  have hsum_bad : b ≤ 8 * ∑ comp : Comp,
      ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∈ BadC comp)).card := by
    have hpart_surv : ∑ comp : Comp, (Bsurv ∩ Bcomp comp).card = Bsurv.card := by
      have hdisj' : ((Finset.univ : Finset Comp) : Set Comp).PairwiseDisjoint
          (fun comp => Bsurv ∩ Bcomp comp) := fun c₁ h₁ c₂ h₂ hne =>
        (hBcomp_disj h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_biUnion hdisj']
      congr 1
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨_, hy, _⟩; exact hy
      · intro hy; rcases hsurv_comp y hy with ⟨comp, hcomp⟩; exact ⟨comp, hy, hcomp⟩
    have hsplit_sum : ∑ comp : Comp, (Bsurv ∩ Bcomp comp).card =
        (∑ comp : Comp, ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∈ BadC comp)).card) +
        (∑ comp : Comp, ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∉ BadC comp)).card) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun comp _ => (Finset.card_filter_add_card_filter_not _).symm
    have hgood_sum : 4 * ∑ comp : Comp,
        ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∉ BadC comp)).card ≤ b := by
      calc 4 * ∑ comp : Comp,
              ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∉ BadC comp)).card
          = ∑ comp : Comp, 4 *
              ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∉ BadC comp)).card := by
            rw [Finset.mul_sum]
        _ ≤ ∑ comp : Comp, (Bcomp comp).card :=
            Finset.sum_le_sum fun comp _ => hgood_rows_comp comp
        _ ≤ b := hsum_Bcomp
    omega
  -- Pigeonhole over components: there are at most a components
  have hcomp_card : Fintype.card Comp ≤ a := by
    have hsurj : Function.Surjective (Gpat.connectedComponentMk) :=
      fun c => c.exists_rep
    have hle : Fintype.card Comp ≤ Fintype.card {x : Fin n // x ∈ Aplus} :=
      Fintype.card_le_of_surjective _ hsurj
    calc Fintype.card Comp ≤ Aplus.card := by simpa using hle
      _ ≤ a := (Finset.card_filter_le _ _).trans hAi_le
  have hex_comp : ∃ comp : Comp,
      b ≤ 8 * a * ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∈ BadC comp)).card := by
    by_contra hall
    push Not at hall
    have hsum_lt : 8 * a * ∑ comp : Comp,
        ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∈ BadC comp)).card <
        a * b := by
      have hne_comp : (Finset.univ : Finset Comp).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty, mul_zero] at hsum_bad
        have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hBi_ge
        omega
      calc 8 * a * ∑ comp : Comp,
              ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∈ BadC comp)).card
          = ∑ comp : Comp, 8 * a *
              ((Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∈ BadC comp)).card := by
            rw [Finset.mul_sum]
        _ < ∑ _comp : Comp, b := Finset.sum_lt_sum_of_nonempty hne_comp fun comp _ => hall comp
        _ = Fintype.card Comp * b := by simp
        _ ≤ a * b := Nat.mul_le_mul_right b hcomp_card
    nlinarith
  rcases hex_comp with ⟨comp, hcomp_bad⟩
  -- Step 6: Contradict hcoord for W = φ(Uset comp), j = Nat.log 2 b, S = BadC comp
  let BadRows := (Bsurv ∩ Bcomp comp).filter (fun y => coord (φ y) ∈ BadC comp)
  have hBadRows_pos : 0 < BadRows.card := by
    have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hBi_ge
    by_contra h0
    have : BadRows.card = 0 := by omega
    rw [this, mul_zero] at hcomp_bad
    omega
  set W := (Uset comp).image φ
  have hW_ne : W.Nonempty := by
    rcases comp.exists_rep with ⟨u₀, rfl⟩
    exact ⟨φ u₀.1, Finset.mem_image.mpr ⟨u₀.1, Finset.mem_image.mpr
      ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩⟩
  have hW_card : W.card ≤ a := Finset.card_image_le.trans (hU_card comp)
  have hW_X : W ⊆ X := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hxU, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_phi x (hU_sub comp hxU)⟩
  -- Every vertex in Uset comp belongs to some surviving pattern, so has degree ≥ b/(8M)
  have hx_in_surv : ∀ x ∈ Uset comp, ∃ P ∈ SurvPat, x ∈ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have hu_eq : Gpat.connectedComponentMk u = comp := (Finset.mem_filter.mp hu).2
    rcases Finset.card_pos.mp hBadRows_pos with ⟨y₀, hy₀⟩
    have hy₀_inter := (Finset.mem_filter.mp hy₀).1
    rcases Finset.mem_inter.mp hy₀_inter with ⟨hy₀Surv, hy₀Comp⟩
    have hP₀ : Trow y₀ ∈ SurvPat :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy₀Surv).1,
        (Finset.mem_filter.mp hy₀Surv).2.2⟩
    have hTy₀_card : s ≤ (Trow y₀).card :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy₀Surv).1).2
    have hs_pos : 0 < s := by dsimp [s]; omega
    rcases Finset.card_pos.mp (lt_of_lt_of_le hs_pos hTy₀_card) with ⟨x₀, hx₀⟩
    have hx₀U : x₀ ∈ Uset comp := (Finset.mem_filter.mp hy₀Comp).2 hx₀
    rcases Finset.mem_image.mp hx₀U with ⟨u₀, hu₀, rfl⟩
    have hu₀_eq : Gpat.connectedComponentMk u₀ = comp := (Finset.mem_filter.mp hu₀).2
    have hreach : Gpat.Reachable u u₀ :=
      SimpleGraph.ConnectedComponent.exact (hu_eq.trans hu₀_eq.symm)
    rcases hreach with ⟨p⟩
    cases p with
    | nil => exact ⟨Trow y₀, hP₀, hx₀⟩
    | @cons _ z _ huz _ =>
      rcases huz with ⟨_, P, hP, huP, _⟩
      exact ⟨P, hP, huP⟩
  let j := Nat.log 2 b
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hBi_ge
  have h2j_le : 2 ^ j ≤ b := Nat.pow_log_le_self 2 (Nat.ne_of_gt hb_pos)
  have hb_lt : b < 2 * 2 ^ j := by
    have h : b < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
    have heq : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [heq] at h
    exact h
  have h8aD_le : 8 * a * D ≤ q * 2 ^ j := by
    have h1 : 8 * a * D = 64 * q ^ 70 := by dsimp [a, D, Γ]; ring
    have h2 : 128 * q ^ 69 ≤ b := hBi_ge
    have h3 : 64 * q ^ 69 < 2 ^ j := by omega
    have h4 : 64 * q ^ 70 = q * (64 * q ^ 69) := by ring
    rw [h1, h4]
    exact Nat.mul_le_mul_left q (le_of_lt h3)
  have hW_deg : ∀ w ∈ W, 2 ^ j ≤ 8 * M * H.degree w ∧ H.degree w < 2 * Γ * 2 ^ j := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hxU, rfl⟩
    constructor
    · rcases hx_in_surv x hxU with ⟨P, hP, hxP⟩
      have hPsurv := (Finset.mem_filter.mp hP).2
      have hdeg_ge : (Row P).card ≤ H.degree (φ x) := by
        have hFdeg : (Row P).card ≤ F.degree x := by
          rw [SimpleGraph.degree]
          refine Finset.card_le_card fun y hy => ?_
          have hTy : Trow y = P := (Finset.mem_filter.mp hy).2
          have hxT : x ∈ Trow y := hTy.symm ▸ hxP
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hxT).2.symm
        have hHdeg : F.degree x ≤ H.degree (φ x) := by
          rw [SimpleGraph.degree, SimpleGraph.degree]
          refine Finset.card_le_card_of_injOn φ ?_ ?_
          · intro u hu
            simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
            exact φ.toHom.map_rel hu
          · intro u₁ _ u₂ _ h; exact φ.injective h
        exact hFdeg.trans hHdeg
      calc 2 ^ j ≤ b := h2j_le
        _ ≤ 8 * M * (Row P).card := hPsurv.1
        _ ≤ 8 * M * H.degree (φ x) := Nat.mul_le_mul_left _ hdeg_ge
    · have hle := hdeg_phi_le x (Finset.mem_filter.mp (hU_sub comp hxU)).1
      calc H.degree (φ x) ≤ Γ * b := hle
        _ < Γ * (2 * 2 ^ j) := Nat.mul_lt_mul_of_pos_left hb_lt hΓ_pos
        _ = 2 * Γ * 2 ^ j := by ring
  have hcoord_bad := hcoord W j (BadC comp) hW_ne hW_card hW_X (hW_conn comp)
    h8aD_le hW_deg (le_of_lt (hBadC_lt comp))
  have hBad_inj : BadRows.card ≤
      (Y.filter (fun y => (∃ x ∈ W, H.Adj x y) ∧ coord y ∈ BadC comp)).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyIB, hcol⟩
      rcases Finset.mem_inter.mp hyIB with ⟨hySurv, hyComp⟩
      have hyY : φ y ∈ Y := (Finset.mem_filter.mp hySurv).2.1
      have hTy_card : s ≤ (Trow y).card :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hySurv).1).2
      have hs_pos : 0 < s := by dsimp [s]; omega
      rcases Finset.card_pos.mp (lt_of_lt_of_le hs_pos hTy_card) with ⟨x, hxT⟩
      have hxU : x ∈ Uset comp := (Finset.mem_filter.mp hyComp).2 hxT
      have hxy : F.Adj x y := (Finset.mem_filter.mp hxT).2.symm
      exact Finset.mem_filter.mpr ⟨hyY, ⟨φ x, Finset.mem_image_of_mem φ hxU,
        φ.toHom.map_rel hxy⟩, hcol⟩
    · intro y₁ _ y₂ _ h; exact φ.injective h
  have hceil_le : (2 ^ j + 8 * a - 1) / (8 * a) ≤ BadRows.card := by
    have h1 : 2 ^ j ≤ 8 * a * BadRows.card := h2j_le.trans hcomp_bad
    have h2 : 2 ^ j + 8 * a - 1 ≤ BadRows.card * (8 * a) + (8 * a - 1) := by
      have : BadRows.card * (8 * a) = 8 * a * BadRows.card := mul_comm _ _
      omega
    calc (2 ^ j + 8 * a - 1) / (8 * a)
        ≤ (BadRows.card * (8 * a) + (8 * a - 1)) / (8 * a) := Nat.div_le_div_right h2
      _ = BadRows.card := by
          rw [mul_comm BadRows.card (8 * a), Nat.mul_add_div (by positivity),
            Nat.div_eq_of_lt (by omega), add_zero]
  omega

/-- Proposition 3.4 (Dictionary for large-right incidence blocks):
For `q ≥ 2 ^ 32`, any vertex-disjoint union `F` of incidence blocks `(A i, B i)` (`i ∈ I`,
nonempty `I`) with `|A i| ≤ q ^ 20`, `|B i| ≥ 128 * q ^ 69`, and exact right degree `q`
satisfies `(7 / 16) * q ^ 49 * e(F) < sizeRamsey F F`. -/
theorem sizeRamsey_disjoint_blocks_gt {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    {q : ℕ} (hq : 2 ^ 32 ≤ q)
    {ι_blk : Type*} [DecidableEq ι_blk] (I : Finset ι_blk) (hIne : I.Nonempty)
    (A B : ι_blk → Finset (Fin n))
    (hdisj_AB : ∀ i ∈ I, Disjoint (A i) (B i))
    (hdisj_blk : (I : Set ι_blk).PairwiseDisjoint (fun i => A i ∪ B i))
    (hA_le : ∀ i ∈ I, (A i).card ≤ q ^ 20)
    (hB_ge : ∀ i ∈ I, 128 * q ^ 69 ≤ (B i).card)
    (hdeg_B : ∀ i ∈ I, ∀ y ∈ B i, ((A i).filter (F.Adj y)).card = q)
    (hF_edges : ∀ u v : Fin n, F.Adj u v →
      ∃ i ∈ I, (u ∈ A i ∧ v ∈ B i) ∨ (u ∈ B i ∧ v ∈ A i)) :
    (7 : ℝ) / 16 * ((q : ℝ) ^ 49) * (F.edgeSet.ncard : ℝ) < (sizeRamsey F F : ℝ) := by
  classical
  set a := q ^ 20
  set Γ := q ^ 50
  set D := 8 * Γ
  set M := (a + 1) ^ q
  set Rdeg := 16 * M * Γ * D
  set K := (Rdeg + 1) ^ a + 1
  set ℓ := 2 ^ (q / 16 + 1)
  set s := q / 2
  set J := q ^ 43
  have hparams := prop34_param_bounds hq
  -- Compute e(F) = q * ∑ i ∈ I, |B i|
  have hF_Bi : ∀ i ∈ I, ∀ y ∈ B i, ∀ u : Fin n, F.Adj y u → u ∈ A i := by
    intro i hi y hy u hyu
    rcases hF_edges y u hyu with ⟨j, hj, ⟨hyA, _⟩ | ⟨hyB, huA⟩⟩
    · exfalso
      by_cases hij : i = j
      · subst hij; exact Finset.disjoint_left.mp (hdisj_AB i hi) hyA hy
      · exact Finset.disjoint_left.mp (hdisj_blk hi hj hij)
          (Finset.mem_union_right _ hy) (Finset.mem_union_left _ hyA)
    · by_cases hij : i = j
      · subst hij; exact huA
      · exfalso
        exact Finset.disjoint_left.mp (hdisj_blk hi hj hij)
          (Finset.mem_union_right _ hy) (Finset.mem_union_right _ hyB)
  have hF_edges_eq : F.edgeSet.ncard = q * ∑ i ∈ I, (B i).card := by
    let Atot := I.biUnion A
    let Btot := I.biUnion B
    have hdisj_tot : Disjoint Atot Btot := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      rcases Finset.mem_biUnion.mp hvA with ⟨i, hi, hvAi⟩
      rcases Finset.mem_biUnion.mp hvB with ⟨j, hj, hvBj⟩
      by_cases hij : i = j
      · subst hij; exact Finset.disjoint_left.mp (hdisj_AB i hi) hvAi hvBj
      · exact Finset.disjoint_left.mp (hdisj_blk hi hj hij)
          (Finset.mem_union_left _ hvAi) (Finset.mem_union_right _ hvBj)
    have hbip_tot : ∀ u v, F.Adj u v → (u ∈ Atot ∧ v ∈ Btot) ∨ (u ∈ Btot ∧ v ∈ Atot) := by
      intro u v huv
      rcases hF_edges u v huv with ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact Or.inl ⟨Finset.mem_biUnion.mpr ⟨i, hi, hu⟩, Finset.mem_biUnion.mpr ⟨i, hi, hv⟩⟩
      · exact Or.inr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hu⟩, Finset.mem_biUnion.mpr ⟨i, hi, hv⟩⟩
    rw [bipartite_edgeSet_ncard_eq_sum_right F hdisj_tot hbip_tot]
    have hdisj_B : (I : Set ι_blk).PairwiseDisjoint B := fun i hi j hj hij =>
      (hdisj_blk hi hj hij).mono Finset.subset_union_right Finset.subset_union_right
    rw [Finset.sum_biUnion hdisj_B, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hdeg_eq : ∀ y ∈ B i, F.degree y = q := by
      intro y hy
      rw [SimpleGraph.degree]
      have hset : F.neighborFinset y = (A i).filter (F.Adj y) := by
        ext u
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun h => ⟨hF_Bi i hi y hy u h, h⟩, fun h => h.2⟩
      rw [hset, hdeg_B i hi y hy]
    rw [Finset.sum_congr rfl hdeg_eq, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Existence of good dictionary (independent of host H)
  have hq_pos : 0 < q := by omega
  have hK_pos : 0 < K := by dsimp [K]; omega
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero (by positivity)
  have hJ_pos : 1 ≤ J := Nat.one_le_pow _ _ hq_pos
  rcases prop34_exists_good_dictionary F I A B D a K ℓ s J hK_pos hℓ_pos hJ_pos hA_le hparams.1 with
    ⟨dict, hdict⟩
  let IsGood : ι_blk → Prop := fun i =>
    ∀ τ : {x : Fin n // x ∈ A i} → Option (Fin K),
      (∀ x₁ x₂ k, τ x₁ = some k → τ x₂ = some k → x₁ = x₂) →
      (Finset.univ.filter (fun col : Fin ℓ =>
        let Aplus := (A i).filter (fun x => D < F.degree x)
        let Trow := fun y => Aplus.filter (F.Adj y)
        let Bstar := (B i).filter (fun y => s ≤ (Trow y).card)
        let B' := Bstar.filter (fun y => ∀ x : {x // x ∈ A i}, x.1 ∈ Trow y → (τ x).isSome)
        B'.card < 4 * ℓ * (B'.filter (fun y => ∃ b : Bool,
          ∀ x : {x // x ∈ A i}, x.1 ∈ Trow y →
            ∀ k, τ x = some k → dict k col = b)).card)).card < J
  -- Apply sizeRamsey_gt_iff to an arbitrary host H
  rw [sizeRamsey_gt_iff]
  intro N H hH_le
  let Y : Finset (Fin N) := Finset.univ.filter (fun v : Fin N => H.degree v ≤ D)
  let X : Finset (Fin N) := Finset.univ.filter (fun v : Fin N => D < H.degree v)
  let Q : SimpleGraph (Fin N) :=
    { Adj := fun u v => u ≠ v ∧ u ∈ X ∧ v ∈ X ∧
        max (H.degree u) (H.degree v) ≤
          16 * M * Γ * (Y.filter (fun y => H.Adj u y ∧ H.Adj v y)).card
      symm := ⟨fun u v ⟨hne, hu, hv, hb⟩ => by
        refine ⟨hne.symm, hv, hu, ?_⟩
        rw [max_comm]
        have hset : Y.filter (fun y => H.Adj u y ∧ H.Adj v y) =
            Y.filter (fun y => H.Adj v y ∧ H.Adj u y) := by
          ext y; simp only [Finset.mem_filter]; tauto
        rw [← hset]
        exact hb⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hQdeg : ∀ w : Fin N, Q.degree w ≤ Rdeg := by
    intro w
    by_cases hwX : w ∈ X
    · have hw_pos : 0 < H.degree w := by
        have := (Finset.mem_filter.mp hwX).2; omega
      have h1 : Q.degree w * H.degree w ≤
          16 * M * Γ *
            ∑ z ∈ Q.neighborFinset w, (Y.filter (fun y => H.Adj w y ∧ H.Adj z y)).card := by
        rw [Finset.mul_sum]
        calc Q.degree w * H.degree w = ∑ _z ∈ Q.neighborFinset w, H.degree w := by
              rw [SimpleGraph.degree]; simp
          _ ≤ ∑ z ∈ Q.neighborFinset w, max (H.degree w) (H.degree z) :=
              Finset.sum_le_sum fun _ _ => le_max_left _ _
          _ ≤ ∑ z ∈ Q.neighborFinset w,
                16 * M * Γ * (Y.filter (fun y => H.Adj w y ∧ H.Adj z y)).card :=
              Finset.sum_le_sum fun z hz => ((SimpleGraph.mem_neighborFinset Q w z).mp hz).2.2.2
      have h2 : ∑ z ∈ Q.neighborFinset w, (Y.filter (fun y => H.Adj w y ∧ H.Adj z y)).card ≤
          H.degree w * D := by
        calc ∑ z ∈ Q.neighborFinset w, (Y.filter (fun y => H.Adj w y ∧ H.Adj z y)).card
            = ∑ z ∈ Q.neighborFinset w, ∑ y ∈ Y.filter (H.Adj w), if H.Adj z y then 1 else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext y; simp only [Finset.mem_filter]; tauto
          _ = ∑ y ∈ Y.filter (H.Adj w), ∑ z ∈ Q.neighborFinset w, if H.Adj z y then 1 else 0 :=
              Finset.sum_comm
          _ ≤ ∑ y ∈ Y.filter (H.Adj w), H.degree y := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [Finset.sum_boole, Nat.cast_id, SimpleGraph.degree]
              exact Finset.card_le_card fun z hz =>
                (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hz).2.symm
          _ ≤ ∑ _y ∈ Y.filter (H.Adj w), D :=
              Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
          _ = (Y.filter (H.Adj w)).card * D := by simp
          _ ≤ H.degree w * D := Nat.mul_le_mul_right D (by
              rw [SimpleGraph.degree]
              exact Finset.card_le_card fun y hy =>
                (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hy).2)
      have h3 : Q.degree w * H.degree w ≤ Rdeg * H.degree w := by
        calc Q.degree w * H.degree w ≤ 16 * M * Γ * (H.degree w * D) :=
              h1.trans (Nat.mul_le_mul_left _ h2)
          _ = Rdeg * H.degree w := by dsimp [Rdeg]; ring
      exact Nat.le_of_mul_le_mul_right h3 hw_pos
    · have h0 : Q.degree w = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact hwX ((SimpleGraph.mem_neighborFinset Q w z).mp hz).2.1
      rw [h0]; exact Nat.zero_le _
  rcases exists_coloring_injective_on_connected (a := a) Q hQdeg with ⟨c, hc_inj⟩
  rcases prop34_exists_coord_assignment H Q hq hQdeg with ⟨coord, hcoord⟩
  -- Define 2-coloring R ≤ H
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => H.Adj u v ∧
        ((u ∈ X ∧ v ∈ Y ∧ dict (c u) (coord v) = true) ∨
         (v ∈ X ∧ u ∈ Y ∧ dict (c v) (coord u) = true))
      symm := ⟨fun _ _ ⟨hH, h⟩ => ⟨hH.symm, h.symm⟩⟩
      loopless := ⟨fun u ⟨hH, _⟩ => H.loopless.irrefl u hH⟩ }
  have hRF : R ≤ H := fun _ _ h => h.1
  have hno_copy : ∀ (b₀ : Bool) (φ : F.Copy H),
      (∀ u v : Fin n, F.Adj u v →
        D < H.degree (φ u) → H.degree (φ v) ≤ D → dict (c (φ u)) (coord (φ v)) = b₀) →
      False := by
    intro b₀ φ hmono
    let Igood := I.filter IsGood
    have hIgood_ne : Igood.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsum0 : ∑ i ∈ Igood, (B i).card = 0 := by rw [hempty, Finset.sum_empty]
      have hBpos : 0 < ∑ i ∈ I, (B i).card := by
        rcases hIne with ⟨i₀, hi₀⟩
        have hpos₀ : 0 < (B i₀).card := lt_of_lt_of_le (by positivity) (hB_ge i₀ hi₀)
        exact lt_of_lt_of_le hpos₀
          (Finset.single_le_sum (f := fun i => (B i).card) (fun _ _ => Nat.zero_le _) hi₀)
      have hdict' : 7 * ∑ i ∈ I, (B i).card ≤ 8 * ∑ i ∈ Igood, (B i).card := hdict
      omega
    have hcharge : ∀ i ∈ Igood, Γ * (B i).card < ∑ v ∈ A i ∪ B i, H.degree (φ v) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiI, hiGood⟩
      exact prop34_good_block_charge_gt F H hq (A i) (B i) (hdisj_AB i hiI)
        (hA_le i hiI) (hB_ge i hiI) (hdeg_B i hiI) (hF_Bi i hiI) K c dict coord Q
        (fun u v hne hu hv hcodeg =>
          ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hcodeg⟩)
        hc_inj hcoord hiGood φ b₀ hmono
    have hsum_gt : Γ * ∑ i ∈ Igood, (B i).card < 2 * H.edgeSet.ncard := by
      rw [two_mul_edgeSet_ncard_eq_sum_degree, Finset.mul_sum]
      calc ∑ i ∈ Igood, Γ * (B i).card
          < ∑ i ∈ Igood, ∑ v ∈ A i ∪ B i, H.degree (φ v) :=
            Finset.sum_lt_sum_of_nonempty hIgood_ne hcharge
        _ = ∑ v ∈ Igood.biUnion (fun i => A i ∪ B i), H.degree (φ v) :=
            (Finset.sum_biUnion (hdisj_blk.subset (Finset.filter_subset _ I))).symm
        _ = ∑ w ∈ (Igood.biUnion (fun i => A i ∪ B i)).image φ, H.degree w :=
            (Finset.sum_image (f := fun w => H.degree w) (g := fun v => φ v)
              (fun _ _ _ _ h => φ.injective h)).symm
        _ ≤ ∑ w : Fin N, H.degree w := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h78 : 7 * (Γ * ∑ i ∈ I, (B i).card) < 16 * H.edgeSet.ncard := by
      have hdict' : 7 * ∑ i ∈ I, (B i).card ≤ 8 * ∑ i ∈ Igood, (B i).card := hdict
      nlinarith
    have h78_r : (7 : ℝ) / 16 * ((q : ℝ) ^ 49) * (F.edgeSet.ncard : ℝ) <
        (H.edgeSet.ncard : ℝ) := by
      rw [hF_edges_eq]
      have hcast : (7 : ℝ) * (((Γ : ℕ) : ℝ) * ((∑ i ∈ I, (B i).card : ℕ) : ℝ)) <
          16 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast h78
      have hrew : (7 : ℝ) / 16 * ((q : ℝ) ^ 49) * ((q * ∑ i ∈ I, (B i).card : ℕ) : ℝ) =
          (7 * (((Γ : ℕ) : ℝ) * ((∑ i ∈ I, (B i).card : ℕ) : ℝ))) / 16 := by
        dsimp [Γ]; push_cast; ring
      rw [hrew]
      linarith
    linarith
  refine ⟨R, hRF, ?_, ?_⟩
  · rintro ⟨φ⟩
    let φH : F.Copy H := ⟨⟨φ, fun h => hRF (φ.toHom.map_rel h)⟩, φ.injective⟩
    refine hno_copy true φH fun u v huv hu hv => ?_
    have hRuv : R.Adj (φ u) (φ v) := φ.toHom.map_rel huv
    rcases hRuv.2 with ⟨_, _, hdt⟩ | ⟨hvX, _, _⟩
    · exact hdt
    · have hv_gt : D < H.degree (φ v) := (Finset.mem_filter.mp hvX).2
      have hv_le : H.degree (φ v) ≤ D := hv
      omega
  · rintro ⟨φ⟩
    let φH : F.Copy H := ⟨⟨φ, fun h => (φ.toHom.map_rel h).1⟩, φ.injective⟩
    refine hno_copy false φH fun u v huv hu hv => ?_
    have hHR : (H \ R).Adj (φ u) (φ v) := φ.toHom.map_rel huv
    have hHuv : H.Adj (φ u) (φ v) := hHR.1
    have hnotR : ¬R.Adj (φ u) (φ v) := hHR.2
    cases hval : dict (c (φ u)) (coord (φ v))
    · rfl
    · exfalso
      apply hnotR
      exact ⟨hHuv, Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hval⟩⟩

/- ## 3. Proposition 3.5: Strongly Unbalanced Targets -/

/-- Case 1 of Proposition 3.5: when more than half the right rows are concentrated in closed
heavy-pair neighborhoods, `G` contains a disjoint union of large-right blocks to which
Proposition 3.4 applies. -/
private lemma prop35_case_concentrated {d n P : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (hd : 2 ^ 36 ≤ d) (hP : d ^ 200 ≤ P)
    (hdisj : Disjoint A B) (hBne : B.Nonempty)
    (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdegA : ∀ x ∈ A, P ≤ G.degree x ∧ G.degree x ≤ d ^ 4 * P)
    (hdegB : ∀ y ∈ B, G.degree y = d)
    (Gheavy : SimpleGraph (Fin n)) [DecidableRel Gheavy.Adj]
    (hheavy_sub : ∀ u v, Gheavy.Adj u v → u ∈ A ∧ v ∈ A)
    (hheavy_deg : ∀ x : Fin n, Gheavy.degree x ≤ d ^ 17)
    (hconc : B.card < 2 * (B.filter (fun y =>
      ∃ x ∈ A, d / 4 ≤ ((insert x (Gheavy.neighborFinset x)).filter (G.Adj y)).card)).card) :
    (7 : ℝ) / (640 * (5 : ℝ) ^ 49) * ((d : ℝ) ^ 15) * (G.edgeSet.ncard : ℝ) <
      (sizeRamsey G G : ℝ) := by
  classical
  set q := d / 4
  have hd_pos : 0 < d := by omega
  have hq_ge : 2 ^ 32 ≤ q := by dsimp [q]; omega
  have hq_pos : 0 < q := by omega
  have hd_le_5q : d ≤ 5 * q := by dsimp [q]; omega
  let Ball (x : Fin n) : Finset (Fin n) := insert x (Gheavy.neighborFinset x)
  have hBall_sub : ∀ x ∈ A, Ball x ⊆ A := by
    intro x hx u hu
    rcases Finset.mem_insert.mp hu with rfl | huN
    · exact hx
    · exact (hheavy_sub x u ((SimpleGraph.mem_neighborFinset _ _ _).mp huN)).2
  have hBall_card : ∀ x : Fin n, (Ball x).card ≤ q ^ 20 := by
    intro x
    have h1 : (Ball x).card ≤ 1 + d ^ 17 := by
      calc (Ball x).card ≤ (Gheavy.neighborFinset x).card + 1 := Finset.card_insert_le _ _
        _ = Gheavy.degree x + 1 := rfl
        _ ≤ d ^ 17 + 1 := Nat.add_le_add_right (hheavy_deg x) 1
        _ = 1 + d ^ 17 := add_comm _ _
    have h2 : 1 + d ^ 17 ≤ q ^ 20 := by
      have hd17 : d ^ 17 ≤ (5 * q) ^ 17 := Nat.pow_le_pow_left hd_le_5q 17
      have h517 : 5 ^ 17 * 2 ≤ q ^ 3 := by
        have hq3 : (2 ^ 32) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq_ge 3
        have : 5 ^ 17 * 2 ≤ (2 ^ 32) ^ 3 := by norm_num
        exact this.trans hq3
      have h1_le : 1 ≤ (5 * q) ^ 17 := Nat.one_le_pow _ _ (by omega)
      calc 1 + d ^ 17 ≤ 2 * (5 * q) ^ 17 := by omega
        _ = (5 ^ 17 * 2) * q ^ 17 := by ring
        _ ≤ q ^ 3 * q ^ 17 := Nat.mul_le_mul_right _ h517
        _ = q ^ 20 := by ring
    exact h1.trans h2
  let Bconc := B.filter (fun y => ∃ x ∈ A, q ≤ ((Ball x).filter (G.Adj y)).card)
  -- Square graph on vertices whose closed heavy neighborhoods intersect
  let Gsq : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ ¬Disjoint (Ball u) (Ball v)
      symm := ⟨fun _ _ ⟨hne, hnd⟩ => ⟨hne.symm, fun hd' => hnd hd'.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hGsq_deg : ∀ u : Fin n, Gsq.degree u < 2 * d ^ 34 := by
    intro u
    have hsub : Gsq.neighborFinset u ⊆ (Ball u).biUnion Ball := by
      intro v hv
      rcases ((SimpleGraph.mem_neighborFinset Gsq u v).mp hv).2 with hnd
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨w, hwu, hwv⟩
      refine Finset.mem_biUnion.mpr ⟨w, hwu, ?_⟩
      rcases Finset.mem_insert.mp hwv with rfl | hvw
      · exact Finset.mem_insert_self w _
      · exact Finset.mem_insert_of_mem
          ((SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hvw).symm)
    have hle : Gsq.degree u ≤ (1 + d ^ 17) * (1 + d ^ 17) := by
      calc Gsq.degree u = (Gsq.neighborFinset u).card := rfl
        _ ≤ ((Ball u).biUnion Ball).card := Finset.card_le_card hsub
        _ ≤ ∑ w ∈ Ball u, (Ball w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ Ball u, (1 + d ^ 17) := Finset.sum_le_sum fun w _ => by
            calc (Ball w).card ≤ Gheavy.degree w + 1 := Finset.card_insert_le _ _
              _ ≤ d ^ 17 + 1 := Nat.add_le_add_right (hheavy_deg w) 1
              _ = 1 + d ^ 17 := add_comm _ _
        _ = (Ball u).card * (1 + d ^ 17) := by simp
        _ ≤ (1 + d ^ 17) * (1 + d ^ 17) := Nat.mul_le_mul_right _ (by
            calc (Ball u).card ≤ Gheavy.degree u + 1 := Finset.card_insert_le _ _
              _ ≤ d ^ 17 + 1 := Nat.add_le_add_right (hheavy_deg u) 1
              _ = 1 + d ^ 17 := add_comm _ _)
    have hlt : (1 + d ^ 17) * (1 + d ^ 17) < 2 * d ^ 34 := by
      have hd17 : 4 ≤ d ^ 17 := by
        calc 4 ≤ 2 ^ 36 := by norm_num
          _ ≤ d := hd
          _ ≤ d ^ 17 := Nat.le_self_pow (by norm_num) d
      have hexp : (1 + d ^ 17) * (1 + d ^ 17) = d ^ 34 + 2 * d ^ 17 + 1 := by ring
      have hsq : d ^ 34 = d ^ 17 * d ^ 17 := by ring
      nlinarith only [hd17, hexp, hsq]
    exact lt_of_le_of_lt hle hlt
  rcases exists_proper_coloring_of_deg_lt Gsq hGsq_deg with ⟨col, hcol⟩
  -- Pick witnessing center ctr y ∈ A for each y ∈ Bconc
  let ctr (y : Fin n) : Fin n :=
    if h : ∃ x ∈ A, q ≤ ((Ball x).filter (G.Adj y)).card then Classical.choose h else y
  have hctr : ∀ y ∈ Bconc, ctr y ∈ A ∧ q ≤ ((Ball (ctr y)).filter (G.Adj y)).card := by
    intro y hy
    have hex : ∃ x ∈ A, q ≤ ((Ball x).filter (G.Adj y)).card := (Finset.mem_filter.mp hy).2
    simpa only [ctr, dite_eq_left hex] using Classical.choose_spec hex
  -- Pigeonhole over color classes c : Fin (2 * d ^ 34)
  have hCpos : 0 < 2 * d ^ 34 := by positivity
  have hex_c : ∃ c₀ : Fin (2 * d ^ 34),
      Bconc.card ≤ (2 * d ^ 34) * (Bconc.filter (fun y => col (ctr y) = c₀)).card := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (Fin (2 * d ^ 34))).Nonempty := ⟨⟨0, hCpos⟩, Finset.mem_univ _⟩
    have hpart : ∑ c : Fin (2 * d ^ 34), (Bconc.filter (fun y => col (ctr y) = c)).card =
        Bconc.card := by
      have hdisj_c : ((Finset.univ : Finset (Fin (2 * d ^ 34))) : Set _).PairwiseDisjoint
          (fun c => Bconc.filter (fun y => col (ctr y) = c)) := by
        intro c₁ _ c₂ _ hne_c
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y h₁ h₂
        exact hne_c ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      rw [← Finset.card_biUnion hdisj_c]
      congr 1; ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        exists_eq_right']
    have hlt : (2 * d ^ 34) * Bconc.card < (2 * d ^ 34) * Bconc.card := by
      calc (2 * d ^ 34) * Bconc.card
          = ∑ c : Fin (2 * d ^ 34), (2 * d ^ 34) *
              (Bconc.filter (fun y => col (ctr y) = c)).card := by
            rw [← Finset.mul_sum, hpart]
        _ < ∑ _c : Fin (2 * d ^ 34), Bconc.card :=
            Finset.sum_lt_sum_of_nonempty hne fun c _ => hall c
        _ = (2 * d ^ 34) * Bconc.card := by simp
    omega
  rcases hex_c with ⟨c₀, hc₀⟩
  let Bc := Bconc.filter (fun y => col (ctr y) = c₀)
  have hBc_gt : B.card < 4 * d ^ 34 * Bc.card := by
    have : B.card < 2 * Bconc.card := hconc
    nlinarith only [this, hc₀]
  -- Partition Bc by center x ∈ A and drop small fibers (< 128 * q ^ 69)
  let Fib (x : Fin n) : Finset (Fin n) := Bc.filter (fun y => ctr y = x)
  let I : Finset (Fin n) := A.filter (fun x => 128 * q ^ 69 ≤ (Fib x).card)
  have hBc_part : ∑ x ∈ A, (Fib x).card = Bc.card := by
    have hdisj_f : (A : Set (Fin n)).PairwiseDisjoint Fib := by
      intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [← Finset.card_biUnion hdisj_f]
    congr 1; ext y
    simp only [Finset.mem_biUnion, Fib, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hy, _⟩; exact hy
    · intro hy
      exact ⟨ctr y, (hctr y (Finset.mem_filter.mp hy).1).1, hy, rfl⟩
  have hA_bound : A.card * P ≤ B.card * d := by
    have hL := bipartite_edgeSet_ncard_eq_sum_left G hdisj hbip
    have hR := bipartite_edgeSet_ncard_eq_sum_right G hdisj hbip
    have h1 : A.card * P ≤ ∑ x ∈ A, G.degree x := by
      calc A.card * P = ∑ _x ∈ A, P := by simp
        _ ≤ ∑ x ∈ A, G.degree x := Finset.sum_le_sum fun x hx => (hdegA x hx).1
    have h2 : ∑ y ∈ B, G.degree y = B.card * d := by
      rw [Finset.sum_congr rfl hdegB, Finset.sum_const, smul_eq_mul]
    omega
  have hdrop_small : 8 * d ^ 34 *
      (∑ x ∈ A.filter (fun x => ¬(128 * q ^ 69 ≤ (Fib x).card)), (Fib x).card) < B.card := by
    have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hP
    have hsum_le : ∑ x ∈ A.filter (fun x => ¬(128 * q ^ 69 ≤ (Fib x).card)), (Fib x).card ≤
        A.card * (128 * q ^ 69) := by
      calc _ ≤ ∑ _x ∈ A.filter (fun x => ¬(128 * q ^ 69 ≤ (Fib x).card)), (128 * q ^ 69) :=
            Finset.sum_le_sum fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2)
        _ = (A.filter (fun x => ¬(128 * q ^ 69 ≤ (Fib x).card))).card * (128 * q ^ 69) := by simp
        _ ≤ A.card * (128 * q ^ 69) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have hq_le_d : q ≤ d := Nat.div_le_self d 4
    have h1024_lt : 1024 * d ^ 104 < P := by
      have h1024 : 1024 < d := by omega
      calc 1024 * d ^ 104 < d * d ^ 104 := Nat.mul_lt_mul_of_pos_right h1024 (by positivity)
        _ = d ^ 105 := by ring
        _ ≤ d ^ 200 := Nat.pow_le_pow_right hd_pos (by norm_num)
        _ ≤ P := hP
    have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
    have hmul : 8 * d ^ 34 *
        (∑ x ∈ A.filter (fun x => ¬(128 * q ^ 69 ≤ (Fib x).card)), (Fib x).card) * P <
        B.card * P := by
      calc 8 * d ^ 34 *
              (∑ x ∈ A.filter (fun x => ¬(128 * q ^ 69 ≤ (Fib x).card)), (Fib x).card) * P
          ≤ 8 * d ^ 34 * (A.card * (128 * q ^ 69)) * P := by gcongr
        _ = (A.card * P) * (1024 * d ^ 34 * q ^ 69) := by ring
        _ ≤ (B.card * d) * (1024 * d ^ 34 * d ^ 69) := by gcongr
        _ = B.card * (1024 * d ^ 104) := by ring
        _ < B.card * P := Nat.mul_lt_mul_of_pos_left h1024_lt hBpos
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hkeep_gt : B.card < 8 * d ^ 34 * ∑ x ∈ I, (Fib x).card := by
    have hsplit : (∑ x ∈ I, (Fib x).card) +
        (∑ x ∈ A.filter (fun x => ¬(128 * q ^ 69 ≤ (Fib x).card)), (Fib x).card) = Bc.card := by
      rw [← hBc_part]
      exact Finset.sum_filter_add_sum_filter_not A _ _
    have hmul := congrArg (fun x => 8 * d ^ 34 * x) hsplit
    rw [mul_add] at hmul
    have h2 : 2 * B.card < 8 * d ^ 34 * Bc.card := by nlinarith only [hBc_gt]
    omega
  have hIne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty, mul_zero] at hkeep_gt
    omega
  -- Choose exactly q neighbors in Ball i for each y ∈ Fib i
  let SubN (y : Fin n) : Finset (Fin n) :=
    if h : y ∈ Bc then
      Classical.choose (Finset.exists_subset_card_eq (hctr y (Finset.mem_filter.mp h).1).2)
    else ∅
  have hSubN : ∀ y ∈ Bc, SubN y ⊆ (Ball (ctr y)).filter (G.Adj y) ∧ (SubN y).card = q := by
    intro y hy
    simpa only [SubN, dite_eq_left hy] using
      Classical.choose_spec (Finset.exists_subset_card_eq (hctr y (Finset.mem_filter.mp hy).1).2)
  -- Construct subgraph F ≤ G as disjoint union of blocks (Ball i, Fib i)
  let F : SimpleGraph (Fin n) :=
    { Adj := fun u v => ∃ i ∈ I,
        (u ∈ Ball i ∧ v ∈ Fib i ∧ u ∈ SubN v) ∨ (v ∈ Ball i ∧ u ∈ Fib i ∧ v ∈ SubN u)
      symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
      loopless := ⟨fun u ⟨i, hi, h⟩ => by
        have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
        rcases h with ⟨huA, huB, _⟩ | ⟨huA, huB, _⟩
        · exact Finset.disjoint_left.mp hdisj (hBall_sub i hiA huA)
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp huB).1).1).1
        · exact Finset.disjoint_left.mp hdisj (hBall_sub i hiA huA)
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp huB).1).1).1⟩ }
  have hFG : F ≤ G := by
    intro u v ⟨i, _, h⟩
    rcases h with ⟨_, hvF, huS⟩ | ⟨_, huF, hvS⟩
    · have hvBc : v ∈ Bc := (Finset.mem_filter.mp hvF).1
      exact (Finset.mem_filter.mp ((hSubN v hvBc).1 huS)).2.symm
    · have huBc : u ∈ Bc := (Finset.mem_filter.mp huF).1
      exact (Finset.mem_filter.mp ((hSubN u huBc).1 hvS)).2
  have hdisj_AB : ∀ i ∈ I, Disjoint (Ball i) (Fib i) := by
    intro i hi
    have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
    refine hdisj.mono (hBall_sub i hiA) fun y hy =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
  have hdisj_blk : (I : Set (Fin n)).PairwiseDisjoint (fun i => Ball i ∪ Fib i) := by
    intro i hi j hj hij
    change Disjoint _ _
    have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
    have hjA : j ∈ A := (Finset.mem_filter.mp hj).1
    have hcol_eq : col i = col j := by
      have hiF : (Fib i).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (by positivity) (Finset.mem_filter.mp hi).2)
      have hjF : (Fib j).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (by positivity) (Finset.mem_filter.mp hj).2)
      rcases hiF with ⟨yi, hyi⟩
      rcases hjF with ⟨yj, hyj⟩
      have h1 : col i = c₀ := by
        rw [← (Finset.mem_filter.mp hyi).2]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hyi).1).2
      have h2 : col j = c₀ := by
        rw [← (Finset.mem_filter.mp hyj).2]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hyj).1).2
      exact h1.trans h2.symm
    have hBall_disj : Disjoint (Ball i) (Ball j) := by
      by_contra hnd
      exact hcol i j (show Gsq.Adj i j from ⟨hij, hnd⟩) hcol_eq
    have hFib_disj : Disjoint (Fib i) (Fib j) := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact hij ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨hBall_disj, hdisj.mono (hBall_sub i hiA) fun y hy =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1⟩,
      ⟨(hdisj.mono (hBall_sub j hjA) fun y hy =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1).symm,
      hFib_disj⟩⟩
  have hdeg_F : ∀ i ∈ I, ∀ y ∈ Fib i, ((Ball i).filter (F.Adj y)).card = q := by
    intro i hi y hy
    have hyBc : y ∈ Bc := (Finset.mem_filter.mp hy).1
    have hctry : ctr y = i := (Finset.mem_filter.mp hy).2
    have hSub_eq : (Ball i).filter (F.Adj y) = SubN y := by
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨j, hj, ⟨hyB, _, _⟩ | ⟨huB, hyF, huS⟩⟩⟩
        · exfalso
          have hjA : j ∈ A := (Finset.mem_filter.mp hj).1
          exact Finset.disjoint_left.mp hdisj (hBall_sub j hjA hyB)
            (Finset.mem_filter.mp (Finset.mem_filter.mp hyBc).1).1
        · exact huS
      · intro huS
        have huMem := (hSubN y hyBc).1 huS
        rw [hctry] at huMem
        have huBall : u ∈ Ball i := (Finset.mem_filter.mp huMem).1
        exact ⟨huBall, i, hi, Or.inr ⟨huBall, hy, huS⟩⟩
    rw [hSub_eq, (hSubN y hyBc).2]
  have hprop34 := sizeRamsey_disjoint_blocks_gt F hq_ge I hIne Ball Fib hdisj_AB hdisj_blk
    (fun i _ => hBall_card i) (fun i hi => (Finset.mem_filter.mp hi).2) hdeg_F
    (fun u v ⟨i, hi, h⟩ => ⟨i, hi, h.imp (fun h1 => ⟨h1.1, h1.2.1⟩) (fun h2 => ⟨h2.2.1, h2.1⟩)⟩)
  -- Compare e(G) and e(F)
  have hF_edges : F.edgeSet.ncard = q * ∑ i ∈ I, (Fib i).card := by
    let Atot := I.biUnion Ball
    let Btot := I.biUnion Fib
    have hdisj_tot : Disjoint Atot Btot := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj.mono (hBall_sub i (Finset.mem_filter.mp hi).1) fun y hy =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
    have hbip_tot : ∀ u v, F.Adj u v → (u ∈ Atot ∧ v ∈ Btot) ∨ (u ∈ Btot ∧ v ∈ Atot) := by
      intro u v ⟨i, hi, h⟩
      rcases h with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
      · exact Or.inl ⟨Finset.mem_biUnion.mpr ⟨i, hi, hu⟩, Finset.mem_biUnion.mpr ⟨i, hi, hv⟩⟩
      · exact Or.inr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hu⟩, Finset.mem_biUnion.mpr ⟨i, hi, hv⟩⟩
    rw [bipartite_edgeSet_ncard_eq_sum_right F hdisj_tot hbip_tot]
    have hdisj_Fib : (I : Set (Fin n)).PairwiseDisjoint Fib := fun i hi j hj hij =>
      (hdisj_blk hi hj hij).mono Finset.subset_union_right Finset.subset_union_right
    rw [Finset.sum_biUnion hdisj_Fib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hdeg_y : ∀ y ∈ Fib i, F.degree y = q := by
      intro y hy
      rw [SimpleGraph.degree]
      have hset : F.neighborFinset y = (Ball i).filter (F.Adj y) := by
        ext u
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
        rcases h with ⟨j, hj, ⟨hyB, _, _⟩ | ⟨huB, hyF, _⟩⟩
        · exfalso
          exact Finset.disjoint_left.mp hdisj (hBall_sub j (Finset.mem_filter.mp hj).1 hyB)
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
        · have hij : i = j :=
            (Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hyF).2
          subst hij; exact huB
      rw [hset, hdeg_F i hi y hy]
    rw [Finset.sum_congr rfl hdeg_y, Finset.sum_const, smul_eq_mul, mul_comm]
  have hG_edges : G.edgeSet.ncard = B.card * d := by
    rw [bipartite_edgeSet_ncard_eq_sum_right G hdisj hbip, Finset.sum_congr rfl hdegB,
      Finset.sum_const, smul_eq_mul]
  have hG_le_F : G.edgeSet.ncard ≤ 40 * d ^ 34 * F.edgeSet.ncard := by
    rw [hG_edges, hF_edges]
    calc B.card * d ≤ (8 * d ^ 34 * ∑ i ∈ I, (Fib i).card) * (5 * q) :=
          Nat.mul_le_mul (le_of_lt hkeep_gt) hd_le_5q
      _ = 40 * d ^ 34 * (q * ∑ i ∈ I, (Fib i).card) := by ring
  have hmono_R : (sizeRamsey F F : ℝ) ≤ (sizeRamsey G G : ℝ) := by
    exact_mod_cast sizeRamsey_mono_le hFG
  have hq_r : (d : ℝ) / 5 ≤ (q : ℝ) := by
    have : (d : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast hd_le_5q
    linarith
  have hF_r : (G.edgeSet.ncard : ℝ) / (40 * (d : ℝ) ^ 34) ≤ (F.edgeSet.ncard : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : (G.edgeSet.ncard : ℝ) ≤ 40 * (d : ℝ) ^ 34 * (F.edgeSet.ncard : ℝ) := by
      exact_mod_cast hG_le_F
    linarith
  have hq49 : ((d : ℝ) / 5) ^ 49 ≤ (q : ℝ) ^ 49 :=
    pow_le_pow_left₀ (by positivity) hq_r 49
  have hstep : (7 : ℝ) / (640 * (5 : ℝ) ^ 49) * ((d : ℝ) ^ 15) * (G.edgeSet.ncard : ℝ) ≤
      (7 : ℝ) / 16 * ((q : ℝ) ^ 49) * (F.edgeSet.ncard : ℝ) := by
    have heq : (7 : ℝ) / (640 * (5 : ℝ) ^ 49) * ((d : ℝ) ^ 15) * (G.edgeSet.ncard : ℝ) =
        (7 : ℝ) / 16 * ((d : ℝ) / 5) ^ 49 *
          ((G.edgeSet.ncard : ℝ) / (40 * (d : ℝ) ^ 34)) := by
      have hdne : (d : ℝ) ≠ 0 := by positivity
      field_simp [hdne]
      ring
    rw [heq]
    gcongr
  exact lt_of_le_of_lt hstep (lt_of_lt_of_le hprop34 hmono_R)

/-- Dense connected component extraction for Case 2 of Proposition 3.5. -/
private lemma prop35_exists_dense_component {d n P : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A B : Finset (Fin n)) (hd : 2 ^ 36 ≤ d) (hP : d ^ 200 ≤ P)
    (hdisj : Disjoint A B) (hAne : A.Nonempty)
    (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdegA : ∀ x ∈ A, P ≤ G.degree x ∧ G.degree x ≤ d ^ 4 * P)
    (hdegB : ∀ y ∈ B, G.degree y = d)
    (Gheavy : SimpleGraph (Fin n)) [DecidableRel Gheavy.Adj]
    (hheavy_def : ∀ u v, Gheavy.Adj u v ↔
      u ≠ v ∧ u ∈ A ∧ v ∈ A ∧ P / d ^ 12 ≤ (B.filter (fun y => G.Adj u y ∧ G.Adj v y)).card)
    (hnonconc : 2 * (B.filter (fun y =>
      ∃ x ∈ A, d / 4 ≤ ((insert x (Gheavy.neighborFinset x)).filter (G.Adj y)).card)).card ≤
      B.card) :
    let W : ℕ := P / d ^ 12
    let Kband : ℕ := Nat.log 2 W + 1
    let D₀ : ℕ := 1024 * d ^ 20
    ∃ j < Kband,
      let cj : ℕ := 2 ^ (Kband - 1 - j)
      let Dj : ℕ := D₀ * 2 ^ j
      ∃ (k : ℕ) (T : SimpleGraph (Fin k)) (_ : DecidableRel T.Adj) (embT : Fin k ↪ Fin n),
        T.Connected ∧ d ≤ k ∧ (∀ i, embT i ∈ A) ∧
        (∀ i₁ i₂, T.Adj i₁ i₂ →
          cj ≤ (B.filter (fun y => G.Adj (embT i₁) y ∧ G.Adj (embT i₂) y)).card) ∧
        32 * (k : ℝ) * (d : ℝ) ^ 6 * Real.log (Dj : ℝ) ≤ (T.edgeSet.ncard : ℝ) := by
  classical
  intro W Kband D₀
  have hd_pos : 0 < d := by omega
  have hW_ge : d ^ 188 ≤ W := by
    dsimp only [W]
    have hmul : d ^ 188 * d ^ 12 ≤ P := by
      calc d ^ 188 * d ^ 12 = d ^ 200 := by ring
        _ ≤ P := hP
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hmul
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  let W₀ := 2 ^ Kband
  have hW_lt_W₀ : W < W₀ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) W
  have hW₀_le : W₀ ≤ 2 * W := by
    have hlog := Nat.pow_log_le_self 2 (Nat.ne_of_gt hW_pos)
    calc W₀ = 2 * 2 ^ Nat.log 2 W := by dsimp [W₀, Kband]; ring
      _ ≤ 2 * W := Nat.mul_le_mul_left 2 hlog
  -- Step 1: Lower bound ordered light-pair codegree sum ≥ a * P * d / 4
  let Bconc := B.filter (fun y =>
    ∃ x ∈ A, d / 4 ≤ ((insert x (Gheavy.neighborFinset x)).filter (G.Adj y)).card)
  let Bnc := B.filter (fun y =>
    ¬∃ x ∈ A, d / 4 ≤ ((insert x (Gheavy.neighborFinset x)).filter (G.Adj y)).card)
  have hBnc_ge : B.card ≤ 2 * Bnc.card := by
    have hsplit : Bconc.card + Bnc.card = B.card := Finset.card_filter_add_card_filter_not _
    dsimp only [Bconc] at hsplit
    omega
  let codeg (u v : Fin n) : ℕ := (B.filter (fun y => G.Adj u y ∧ G.Adj v y)).card
  let LightPairs : Finset (Fin n × Fin n) :=
    (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬Gheavy.Adj p.1 p.2)
  have hlight_mass : A.card * P * d ≤ 4 * ∑ p ∈ LightPairs, codeg p.1 p.2 := by
    have hsum_ge : Bnc.card * d * (d - d / 4) ≤ ∑ p ∈ LightPairs, codeg p.1 p.2 := by
      have h1 : ∑ y ∈ Bnc, ∑ x ∈ A.filter (G.Adj y),
          ((A.filter (G.Adj y)).filter (fun z => z ≠ x ∧ ¬Gheavy.Adj x z)).card ≤
          ∑ p ∈ LightPairs, codeg p.1 p.2 := by
        calc ∑ y ∈ Bnc, ∑ x ∈ A.filter (G.Adj y),
                ((A.filter (G.Adj y)).filter (fun z => z ≠ x ∧ ¬Gheavy.Adj x z)).card
            = ∑ y ∈ Bnc, ∑ x ∈ A, ∑ z ∈ A,
                if G.Adj y x ∧ G.Adj y z ∧ z ≠ x ∧ ¬Gheavy.Adj x z then 1 else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs with hyx
              · rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext z; simp only [Finset.mem_filter]; tauto
              · symm; exact Finset.sum_eq_zero fun z _ => by simp [hyx]
          _ = ∑ p ∈ A ×ˢ A, ∑ y ∈ Bnc,
                if G.Adj y p.1 ∧ G.Adj y p.2 ∧ p.2 ≠ p.1 ∧ ¬Gheavy.Adj p.1 p.2 then 1 else 0 := by
              rw [Finset.sum_product]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ p ∈ LightPairs, ∑ y ∈ Bnc, if G.Adj p.1 y ∧ G.Adj p.2 y then 1 else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : p.1 ≠ p.2 ∧ ¬Gheavy.Adj p.1 p.2
              · rw [ite_eq_left hp]
                refine Finset.sum_congr rfl fun y _ => by
                  by_cases h1 : G.Adj y p.1 ∧ G.Adj y p.2
                  · simp [h1, hp.1.symm, hp.2, SimpleGraph.adj_comm]
                  · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩),
                      ite_eq_right (fun h => h1 ⟨h.1.symm, h.2.symm⟩)]
              · rw [ite_eq_right hp]
                refine Finset.sum_eq_zero fun y _ => ?_
                have hnot : ¬(G.Adj y p.1 ∧ G.Adj y p.2 ∧ p.2 ≠ p.1 ∧ ¬Gheavy.Adj p.1 p.2) := by
                  intro h; exact hp ⟨h.2.2.1.symm, h.2.2.2⟩
                rw [ite_eq_right hnot]
          _ ≤ ∑ p ∈ LightPairs, codeg p.1 p.2 := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              exact Finset.card_le_card fun y hy => by
                rcases Finset.mem_filter.mp hy with ⟨hyBnc, h1, h2⟩
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyBnc).1, h1, h2⟩
      have h2 : Bnc.card * d * (d - d / 4) ≤ ∑ y ∈ Bnc, ∑ x ∈ A.filter (G.Adj y),
          ((A.filter (G.Adj y)).filter (fun z => z ≠ x ∧ ¬Gheavy.Adj x z)).card := by
        calc Bnc.card * d * (d - d / 4)
            = ∑ _y ∈ Bnc, d * (d - d / 4) := by simp [mul_assoc]
          _ ≤ ∑ y ∈ Bnc, ∑ x ∈ A.filter (G.Adj y),
                ((A.filter (G.Adj y)).filter (fun z => z ≠ x ∧ ¬Gheavy.Adj x z)).card := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
              have hy_not := (Finset.mem_filter.mp hy).2
              have hNy : (A.filter (G.Adj y)).card = d := by
                have hset : A.filter (G.Adj y) = G.neighborFinset y := by
                  ext x; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
                  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
                  rcases hbip y x h with ⟨hyA, _⟩ | ⟨_, hxA⟩
                  · exact absurd hyA (Finset.disjoint_right.mp hdisj hyB)
                  · exact hxA
                rw [hset]; exact hdegB y hyB
              calc d * (d - d / 4) = ∑ _x ∈ A.filter (G.Adj y), (d - d / 4) := by
                    rw [Finset.sum_const, smul_eq_mul, hNy]
                _ ≤ ∑ x ∈ A.filter (G.Adj y),
                      ((A.filter (G.Adj y)).filter (fun z => z ≠ x ∧ ¬Gheavy.Adj x z)).card := by
                    refine Finset.sum_le_sum fun x hx => ?_
                    have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
                    have hlt : ((insert x (Gheavy.neighborFinset x)).filter (G.Adj y)).card <
                        d / 4 := by
                      by_contra hge
                      push Not at hge
                      exact hy_not ⟨x, hxA, hge⟩
                    have hpart : ((A.filter (G.Adj y)).filter
                          (fun z => z ∈ insert x (Gheavy.neighborFinset x))).card +
                        ((A.filter (G.Adj y)).filter
                          (fun z => ¬(z ∈ insert x (Gheavy.neighborFinset x)))).card = d := by
                      rw [Finset.card_filter_add_card_filter_not, hNy]
                    have hle1 : ((A.filter (G.Adj y)).filter
                        (fun z => z ∈ insert x (Gheavy.neighborFinset x))).card ≤
                        ((insert x (Gheavy.neighborFinset x)).filter (G.Adj y)).card :=
                      Finset.card_le_card fun z hz => by
                        rcases Finset.mem_filter.mp hz with ⟨hzN, hzB⟩
                        exact Finset.mem_filter.mpr ⟨hzB, (Finset.mem_filter.mp hzN).2⟩
                    have heq2 : (A.filter (G.Adj y)).filter
                          (fun z => ¬(z ∈ insert x (Gheavy.neighborFinset x))) =
                        (A.filter (G.Adj y)).filter (fun z => z ≠ x ∧ ¬Gheavy.Adj x z) := by
                      ext z
                      simp only [Finset.mem_filter, Finset.mem_insert,
                        SimpleGraph.mem_neighborFinset, not_or]
                    rw [heq2] at hpart
                    omega
      exact h2.trans h1
    have hAP_le : A.card * P ≤ B.card * d := by
      have hL := bipartite_edgeSet_ncard_eq_sum_left G hdisj hbip
      have hR := bipartite_edgeSet_ncard_eq_sum_right G hdisj hbip
      have h1 : A.card * P ≤ ∑ x ∈ A, G.degree x := by
        calc A.card * P = ∑ _x ∈ A, P := by simp
          _ ≤ ∑ x ∈ A, G.degree x := Finset.sum_le_sum fun x hx => (hdegA x hx).1
      have h2 : ∑ y ∈ B, G.degree y = B.card * d := by
        rw [Finset.sum_congr rfl hdegB, Finset.sum_const, smul_eq_mul]
      omega
    have h4d : d ≤ 2 * (d - d / 4) := by omega
    calc A.card * P * d ≤ (B.card * d) * d := Nat.mul_le_mul_right d hAP_le
      _ ≤ (2 * Bnc.card) * d * (2 * (d - d / 4)) := by gcongr
      _ = 4 * (Bnc.card * d * (d - d / 4)) := by ring
      _ ≤ 4 * ∑ p ∈ LightPairs, codeg p.1 p.2 := Nat.mul_le_mul_left 4 hsum_ge
  -- Step 2: Dyadic bands of light pairs
  let Gband (j : ℕ) : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ u ∈ A ∧ v ∈ A ∧ ¬Gheavy.Adj u v ∧
        2 ^ (Kband - 1 - j) ≤ codeg u v ∧ codeg u v < 2 * 2 ^ (Kband - 1 - j)
      symm := ⟨fun u v ⟨hne, hu, hv, hnh, hlo, hhi⟩ => by
        have hce : codeg v u = codeg u v := by
          dsimp only [codeg]; congr 1; ext y; simp only [Finset.mem_filter]; tauto
        refine ⟨hne.symm, hv, hu, fun h => hnh h.symm, ?_, ?_⟩ <;> rwa [hce]⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  -- Sum over bands covers all light-pair codegrees
  have hband_cov : ∑ p ∈ LightPairs, codeg p.1 p.2 ≤
      ∑ j ∈ Finset.range Kband, 4 * (Gband j).edgeSet.ncard * 2 ^ (Kband - 1 - j) := by
    have h1 : ∑ p ∈ LightPairs, codeg p.1 p.2 ≤
        ∑ j ∈ Finset.range Kband,
          ∑ p ∈ LightPairs.filter (fun p => (Gband j).Adj p.1 p.2), codeg p.1 p.2 := by
      have hsub : LightPairs.filter (fun p => 0 < codeg p.1 p.2) ⊆
          (Finset.range Kband).biUnion
            (fun j => LightPairs.filter (fun p => (Gband j).Adj p.1 p.2)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpL, hpos⟩
        rcases Finset.mem_filter.mp hpL with ⟨hpAA, hne, hnh⟩
        rcases Finset.mem_product.mp hpAA with ⟨hp1, hp2⟩
        have hltW : codeg p.1 p.2 < W := by
          by_contra hge
          push Not at hge
          exact hnh ((hheavy_def p.1 p.2).mpr ⟨hne, hp1, hp2, hge⟩)
        have hltW₀ : codeg p.1 p.2 < 2 ^ Kband := lt_trans hltW hW_lt_W₀
        set r := Nat.log 2 (codeg p.1 p.2)
        have hr_lt : r < Kband := by
          have h2r : 2 ^ r ≤ codeg p.1 p.2 := Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)
          have hpow : 2 ^ r < 2 ^ Kband := lt_of_le_of_lt h2r hltW₀
          exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
        let j := Kband - 1 - r
        have hj_lt : j < Kband := by omega
        have hsub_eq : Kband - 1 - j = r := by omega
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
          Finset.mem_filter.mpr ⟨hpL, hne, hp1, hp2, hnh, ?_, ?_⟩⟩
        · rw [hsub_eq]; exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)
        · rw [hsub_eq]
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (codeg p.1 p.2)
          have heq : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
          rwa [heq] at hlt
      calc ∑ p ∈ LightPairs, codeg p.1 p.2
          = ∑ p ∈ LightPairs.filter (fun p => 0 < codeg p.1 p.2), codeg p.1 p.2 := by
            symm
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases h : 0 < codeg p.1 p.2
            · rw [ite_eq_left h]
            · rw [ite_eq_right h]; omega
        _ ≤ ∑ p ∈ (Finset.range Kband).biUnion
              (fun j => LightPairs.filter (fun p => (Gband j).Adj p.1 p.2)), codeg p.1 p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
        _ ≤ ∑ j ∈ Finset.range Kband,
              ∑ p ∈ LightPairs.filter (fun p => (Gband j).Adj p.1 p.2), codeg p.1 p.2 := by
            induction Finset.range Kband using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu : ∑ p ∈ LightPairs.filter (fun p => (Gband a).Adj p.1 p.2) ∪
                    s.biUnion (fun j => LightPairs.filter (fun p => (Gband j).Adj p.1 p.2)),
                    codeg p.1 p.2 ≤
                  (∑ p ∈ LightPairs.filter (fun p => (Gband a).Adj p.1 p.2), codeg p.1 p.2) +
                  (∑ p ∈ s.biUnion (fun j => LightPairs.filter (fun p => (Gband j).Adj p.1 p.2)),
                    codeg p.1 p.2) := by
                have h := Finset.sum_union_inter
                  (s₁ := LightPairs.filter (fun p => (Gband a).Adj p.1 p.2))
                  (s₂ := s.biUnion (fun j => LightPairs.filter (fun p => (Gband j).Adj p.1 p.2)))
                  (f := fun p => codeg p.1 p.2)
                omega
              omega
    refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
    have hcard_eq : (LightPairs.filter (fun p => (Gband j).Adj p.1 p.2)).card =
        2 * (Gband j).edgeSet.ncard := by
      rw [two_mul_edgeSet_ncard_eq_sum_degree]
      calc (LightPairs.filter (fun p => (Gband j).Adj p.1 p.2)).card
          = ∑ x : Fin n, ∑ z : Fin n, if (Gband j).Adj x z then 1 else 0 := by
            rw [← Finset.sum_product']
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext ⟨x, z⟩
            simp only [LightPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and]
            constructor
            · intro h; exact h.2
            · intro h; exact ⟨⟨⟨h.2.1, h.2.2.1⟩, h.1, h.2.2.2.1⟩, h⟩
        _ = ∑ x : Fin n, (Gband j).degree x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_boole, Nat.cast_id, SimpleGraph.degree]
            congr 1; ext z; simp [SimpleGraph.mem_neighborFinset]
    calc ∑ p ∈ LightPairs.filter (fun p => (Gband j).Adj p.1 p.2), codeg p.1 p.2
        ≤ ∑ _p ∈ LightPairs.filter (fun p => (Gband j).Adj p.1 p.2),
            (2 * 2 ^ (Kband - 1 - j)) :=
          Finset.sum_le_sum fun p hp => le_of_lt (Finset.mem_filter.mp hp).2.2.2.2.2.2
      _ = (LightPairs.filter (fun p => (Gband j).Adj p.1 p.2)).card *
            (2 * 2 ^ (Kband - 1 - j)) := by simp
      _ = 4 * (Gband j).edgeSet.ncard * 2 ^ (Kband - 1 - j) := by rw [hcard_eq]; ring
  -- Step 3: Some band j < Kband has e(Gband j) ≥ 32 * a * d^6 * log(D₀ * 2^j)
  have hex_band : ∃ j < Kband,
      32 * (A.card : ℝ) * (d : ℝ) ^ 6 * Real.log ((D₀ * 2 ^ j : ℕ) : ℝ) ≤
        ((Gband j).edgeSet.ncard : ℝ) := by
    by_contra hall
    push Not at hall
    have hmass_r : (A.card : ℝ) * (P : ℝ) * (d : ℝ) ≤
        16 * ∑ j ∈ Finset.range Kband,
          ((Gband j).edgeSet.ncard : ℝ) * ((2 ^ (Kband - 1 - j) : ℕ) : ℝ) := by
      have hnat : A.card * P * d ≤
          16 * ∑ j ∈ Finset.range Kband, (Gband j).edgeSet.ncard * 2 ^ (Kband - 1 - j) := by
        calc A.card * P * d ≤ 4 * ∑ p ∈ LightPairs, codeg p.1 p.2 := hlight_mass
          _ ≤ 4 * ∑ j ∈ Finset.range Kband,
                4 * (Gband j).edgeSet.ncard * 2 ^ (Kband - 1 - j) :=
              Nat.mul_le_mul_left 4 hband_cov
          _ = 16 * ∑ j ∈ Finset.range Kband,
                (Gband j).edgeSet.ncard * 2 ^ (Kband - 1 - j) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      exact_mod_cast hnat
    have hterm : ∀ j ∈ Finset.range Kband,
        ((Gband j).edgeSet.ncard : ℝ) * ((2 ^ (Kband - 1 - j) : ℕ) : ℝ) ≤
        16 * (A.card : ℝ) * (d : ℝ) ^ 6 * (W₀ : ℝ) *
          ((Real.log (D₀ : ℝ) + (j : ℝ) * Real.log 2) / (2 : ℝ) ^ j) := by
      intro j hj
      have hjK : j < Kband := Finset.mem_range.mp hj
      have hlt := le_of_lt (hall j hjK)
      have hpow_eq : ((2 ^ (Kband - 1 - j) : ℕ) : ℝ) = (W₀ : ℝ) / (2 * (2 : ℝ) ^ j) := by
        have hnat : 2 ^ (Kband - 1 - j) * (2 * 2 ^ j) = W₀ := by
          dsimp [W₀]
          calc 2 ^ (Kband - 1 - j) * (2 * 2 ^ j)
              = 2 ^ (Kband - 1 - j + 1 + j) := by ring
            _ = 2 ^ Kband := by congr 1; omega
        have hr : ((2 ^ (Kband - 1 - j) : ℕ) : ℝ) * (2 * (2 : ℝ) ^ j) = (W₀ : ℝ) := by
          exact_mod_cast hnat
        rw [eq_div_iff (by positivity)]
        exact hr
      have hlog_eq :
          Real.log ((D₀ * 2 ^ j : ℕ) : ℝ) = Real.log (D₀ : ℝ) + (j : ℝ) * Real.log 2 := by
        push_cast
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      calc ((Gband j).edgeSet.ncard : ℝ) * ((2 ^ (Kband - 1 - j) : ℕ) : ℝ)
          ≤ (32 * (A.card : ℝ) * (d : ℝ) ^ 6 * Real.log ((D₀ * 2 ^ j : ℕ) : ℝ)) *
              ((2 ^ (Kband - 1 - j) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hlt (by positivity)
        _ = 16 * (A.card : ℝ) * (d : ℝ) ^ 6 * (W₀ : ℝ) *
              ((Real.log (D₀ : ℝ) + (j : ℝ) * Real.log 2) / (2 : ℝ) ^ j) := by
            rw [hpow_eq, hlog_eq]; ring
    have hsum_bound : ∑ j ∈ Finset.range Kband,
        ((Real.log (D₀ : ℝ) + (j : ℝ) * Real.log 2) / (2 : ℝ) ^ j) ≤
        2 * Real.log (D₀ : ℝ) + 2 := by
      have hrew : ∀ j : ℕ, (Real.log (D₀ : ℝ) + (j : ℝ) * Real.log 2) / (2 : ℝ) ^ j =
          Real.log (D₀ : ℝ) * (1 / 2 : ℝ) ^ j + Real.log 2 * ((j : ℝ) * (1 / 2 : ℝ) ^ j) := by
        intro j; rw [one_div_pow]; ring
      rw [Finset.sum_congr rfl fun j _ => hrew j]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hlogD0 : 0 ≤ Real.log (D₀ : ℝ) := Real.log_nonneg (by
        have : 1 ≤ D₀ := by
          dsimp [D₀]
          have : 1 ≤ d ^ 20 := Nat.one_le_pow _ _ hd_pos
          omega
        exact_mod_cast this)
      have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left (geom_half_sum_le Kband) hlogD0
      have h2 := mul_le_mul_of_nonneg_left (weighted_geom_half_sum_le Kband) hlog2_pos
      have hlt1 := log_two_lt_one
      linarith only [h1, h2, hlt1]
    have htot : (A.card : ℝ) * (P : ℝ) * (d : ℝ) ≤
        256 * (A.card : ℝ) * (d : ℝ) ^ 6 * (W₀ : ℝ) * (2 * Real.log (D₀ : ℝ) + 2) := by
      calc (A.card : ℝ) * (P : ℝ) * (d : ℝ)
          ≤ 16 * ∑ j ∈ Finset.range Kband,
              ((Gband j).edgeSet.ncard : ℝ) * ((2 ^ (Kband - 1 - j) : ℕ) : ℝ) := hmass_r
        _ ≤ 16 * ∑ j ∈ Finset.range Kband,
              16 * (A.card : ℝ) * (d : ℝ) ^ 6 * (W₀ : ℝ) *
                ((Real.log (D₀ : ℝ) + (j : ℝ) * Real.log 2) / (2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
        _ = 256 * (A.card : ℝ) * (d : ℝ) ^ 6 * (W₀ : ℝ) *
              ∑ j ∈ Finset.range Kband,
                ((Real.log (D₀ : ℝ) + (j : ℝ) * Real.log 2) / (2 : ℝ) ^ j) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ 256 * (A.card : ℝ) * (d : ℝ) ^ 6 * (W₀ : ℝ) * (2 * Real.log (D₀ : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    -- Show RHS < LHS using W₀ ≤ 2P/d^12 and log D₀ ≤ 21 d
    have hW₀_P : (W₀ : ℝ) * (d : ℝ) ^ 12 ≤ 2 * (P : ℝ) := by
      have hnat : W₀ * d ^ 12 ≤ 2 * P := by
        calc W₀ * d ^ 12 ≤ (2 * W) * d ^ 12 := Nat.mul_le_mul_right _ hW₀_le
          _ = 2 * (W * d ^ 12) := by ring
          _ ≤ 2 * P := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self P (d ^ 12))
      exact_mod_cast hnat
    have hlogD₀_le : 2 * Real.log (D₀ : ℝ) + 2 ≤ 44 * (d : ℝ) := by
      have hD₀_le : (D₀ : ℝ) ≤ (d : ℝ) ^ 21 := by
        have hnat : D₀ ≤ d ^ 21 := by
          have h1024 : 1024 ≤ d := by omega
          calc D₀ = 1024 * d ^ 20 := rfl
            _ ≤ d * d ^ 20 := Nat.mul_le_mul_right _ h1024
            _ = d ^ 21 := by ring
        exact_mod_cast hnat
      have hlog1 : Real.log (D₀ : ℝ) ≤ 21 * Real.log (d : ℝ) := by
        calc Real.log (D₀ : ℝ) ≤ Real.log ((d : ℝ) ^ 21) :=
              Real.log_le_log (by positivity) hD₀_le
          _ = 21 * Real.log (d : ℝ) := by rw [Real.log_pow]; norm_num
      have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ))]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      linarith only [hlog1, hlogd, hd1]
    have hAP_pos : (0 : ℝ) < (A.card : ℝ) * (P : ℝ) := by
      have hApos : 0 < A.card := Finset.card_pos.mpr hAne
      have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hP
      positivity
    have hmul12 : (A.card : ℝ) * (P : ℝ) * (d : ℝ) ^ 13 ≤
        (A.card : ℝ) * (P : ℝ) * (22528 * (d : ℝ) ^ 7) := by
      calc (A.card : ℝ) * (P : ℝ) * (d : ℝ) ^ 13
          = ((A.card : ℝ) * (P : ℝ) * (d : ℝ)) * (d : ℝ) ^ 12 := by ring
        _ ≤ (256 * (A.card : ℝ) * (d : ℝ) ^ 6 * (W₀ : ℝ) * (2 * Real.log (D₀ : ℝ) + 2)) *
              (d : ℝ) ^ 12 := mul_le_mul_of_nonneg_right htot (by positivity)
        _ = 256 * (A.card : ℝ) * (d : ℝ) ^ 6 * ((W₀ : ℝ) * (d : ℝ) ^ 12) *
              (2 * Real.log (D₀ : ℝ) + 2) := by ring
        _ ≤ 256 * (A.card : ℝ) * (d : ℝ) ^ 6 * (2 * (P : ℝ)) * (44 * (d : ℝ)) := by
            gcongr
        _ = (A.card : ℝ) * (P : ℝ) * (22528 * (d : ℝ) ^ 7) := by ring
    have hd13 : (d : ℝ) ^ 13 ≤ 22528 * (d : ℝ) ^ 7 := le_of_mul_le_mul_left hmul12 hAP_pos
    have hd6_gt : (22528 : ℝ) < (d : ℝ) ^ 6 := by
      have hnat : 22528 < d ^ 6 := by
        calc 22528 < 2 ^ 36 := by norm_num
          _ ≤ d := hd
          _ ≤ d ^ 6 := Nat.le_self_pow (by norm_num) d
      exact_mod_cast hnat
    have hd7_pos : (0 : ℝ) < (d : ℝ) ^ 7 := by positivity
    have hgt : 22528 * (d : ℝ) ^ 7 < (d : ℝ) ^ 13 := by
      calc 22528 * (d : ℝ) ^ 7 < (d : ℝ) ^ 6 * (d : ℝ) ^ 7 :=
            mul_lt_mul_of_pos_right hd6_gt hd7_pos
        _ = (d : ℝ) ^ 13 := by ring
    linarith only [hd13, hgt]
  rcases hex_band with ⟨j, hjK, hband_ge⟩
  -- Step 4: Extract a dense connected component T of inducedFin (Gband j) A
  let GA := inducedFin (Gband j) A
  have hGA_edges : GA.edgeSet.ncard = (Gband j).edgeSet.ncard := by
    have h2 : 2 * GA.edgeSet.ncard = 2 * (Gband j).edgeSet.ncard := by
      rw [two_mul_inducedFin_edgeSet_ncard, two_mul_edgeSet_ncard_eq_sum_degree]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [SimpleGraph.degree]
        congr 1; ext z
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨h.2.2.1, h⟩⟩
      · intro x _ hxA
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact hxA ((SimpleGraph.mem_neighborFinset _ _ _).mp hz).2.1
    omega
  let Vc (comp : GA.ConnectedComponent) : Finset (Fin A.card) :=
    Finset.univ.filter (fun v => GA.connectedComponentMk v = comp)
  have hsum_k : ∑ comp : GA.ConnectedComponent, (Vc comp).card = A.card := by
    have hdisj_c : ((Finset.univ : Finset GA.ConnectedComponent) : Set _).PairwiseDisjoint Vc := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [← Finset.card_biUnion hdisj_c]
    have huniv : (Finset.univ : Finset GA.ConnectedComponent).biUnion Vc = Finset.univ := by
      ext v; simp [Vc]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hsum_f : ∑ comp : GA.ConnectedComponent, (inducedFin GA (Vc comp)).edgeSet.ncard =
      GA.edgeSet.ncard := by
    have h2 : 2 * ∑ comp : GA.ConnectedComponent, (inducedFin GA (Vc comp)).edgeSet.ncard =
        2 * GA.edgeSet.ncard := by
      rw [Finset.mul_sum, two_mul_edgeSet_ncard_eq_sum_degree]
      have hterm : ∀ comp : GA.ConnectedComponent,
          2 * (inducedFin GA (Vc comp)).edgeSet.ncard = ∑ v ∈ Vc comp, GA.degree v := by
        intro comp
        rw [two_mul_inducedFin_edgeSet_ncard]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [SimpleGraph.degree]
        congr 1; ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ w, ?_⟩
        exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable h).symm).trans
          (Finset.mem_filter.mp hv).2
      simp_rw [hterm]
      have hdisj_c :
          ((Finset.univ : Finset GA.ConnectedComponent) : Set _).PairwiseDisjoint Vc := by
        intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      rw [← Finset.sum_biUnion hdisj_c]
      have huniv : (Finset.univ : Finset GA.ConnectedComponent).biUnion Vc = Finset.univ := by
        ext v; simp [Vc]
      rw [huniv]
    omega
  have hex_comp : ∃ comp : GA.ConnectedComponent,
      32 * ((Vc comp).card : ℝ) * (d : ℝ) ^ 6 * Real.log ((D₀ * 2 ^ j : ℕ) : ℝ) ≤
        ((inducedFin GA (Vc comp)).edgeSet.ncard : ℝ) := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset GA.ConnectedComponent).Nonempty := by
      have hpos : 0 < A.card := Finset.card_pos.mpr hAne
      exact ⟨GA.connectedComponentMk ⟨0, hpos⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun comp _ => hall comp
    have hlhs : ∑ comp : GA.ConnectedComponent,
        ((inducedFin GA (Vc comp)).edgeSet.ncard : ℝ) = ((Gband j).edgeSet.ncard : ℝ) := by
      rw [← Nat.cast_sum, hsum_f, hGA_edges]
    have hrhs : ∑ comp : GA.ConnectedComponent,
        32 * ((Vc comp).card : ℝ) * (d : ℝ) ^ 6 * Real.log ((D₀ * 2 ^ j : ℕ) : ℝ) =
        32 * (A.card : ℝ) * (d : ℝ) ^ 6 * Real.log ((D₀ * 2 ^ j : ℕ) : ℝ) := by
      have hrew : ∀ comp : GA.ConnectedComponent,
          32 * ((Vc comp).card : ℝ) * (d : ℝ) ^ 6 * Real.log ((D₀ * 2 ^ j : ℕ) : ℝ) =
          ((Vc comp).card : ℝ) * (32 * (d : ℝ) ^ 6 * Real.log ((D₀ * 2 ^ j : ℕ) : ℝ)) := by
        intro _; ring
      simp_rw [hrew, ← Finset.sum_mul, ← Nat.cast_sum, hsum_k]
      ring
    linarith only [hlt, hlhs, hrhs, hband_ge]
  rcases hex_comp with ⟨comp, hcomp_ge⟩
  let k := (Vc comp).card
  let T := inducedFin GA (Vc comp)
  have hT_conn : T.Connected := by
    have hVne : (Vc comp).Nonempty := by
      rcases comp.exists_rep with ⟨v₀, rfl⟩
      exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have : Nonempty (Fin k) := ⟨⟨0, Finset.card_pos.mpr hVne⟩⟩
    refine SimpleGraph.Connected.mk fun ia ib => ?_
    have ha := Finset.orderEmbOfFin_mem (Vc comp) rfl ia
    have hb := Finset.orderEmbOfFin_mem (Vc comp) rfl ib
    have hreach : GA.Reachable ((Vc comp).orderEmbOfFin rfl ia) ((Vc comp).orderEmbOfFin rfl ib) :=
      SimpleGraph.ConnectedComponent.exact
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    rcases hreach with ⟨p⟩
    suffices hw : ∀ {u v : Fin A.card} (pw : GA.Walk u v) (hu : u ∈ Vc comp)
        (i₁ i₂ : Fin k), (Vc comp).orderEmbOfFin rfl i₁ = u →
        (Vc comp).orderEmbOfFin rfl i₂ = v → T.Reachable i₁ i₂ by
      exact hw p ha ia ib rfl rfl
    intro u v pw
    induction pw with
    | nil =>
      intro _ i₁ i₂ h1 h2
      have : i₁ = i₂ := ((Vc comp).orderEmbOfFin rfl).injective (h1.trans h2.symm)
      subst this; exact SimpleGraph.Reachable.refl i₁
    | @cons u z v huz pw' ih =>
      intro hu i₁ i₂ h1 h2
      have hz : z ∈ Vc comp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huz).symm).trans
          (Finset.mem_filter.mp hu).2⟩
      have hz_rng : z ∈ Set.range ((Vc comp).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hz
      rcases hz_rng with ⟨iz, hiz⟩
      have hadj : T.Adj i₁ iz := by
        change GA.Adj ((Vc comp).orderEmbOfFin rfl i₁) ((Vc comp).orderEmbOfFin rfl iz)
        rw [h1, hiz]; exact huz
      exact (SimpleGraph.Adj.reachable hadj).trans (ih hz iz i₂ hiz h2)
  have hk_ge_d : d ≤ k := by
    have hf_le : T.edgeSet.ncard ≤ k * k := by
      have h2 := two_mul_edgeSet_ncard_eq_sum_degree T
      have hsum_le : 2 * T.edgeSet.ncard ≤ k * k := by
        calc 2 * T.edgeSet.ncard = _ := h2
          _ ≤ ∑ _v : Fin (Vc comp).card, k :=
              Finset.sum_le_sum fun v _ => (Finset.card_le_univ _).trans (by simp [k])
          _ = k * k := by simp [k]
      omega
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((D₀ * 2 ^ j : ℕ) : ℝ) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hD3 : (3 : ℝ) ≤ ((D₀ * 2 ^ j : ℕ) : ℝ) := by
        have hnat : 3 ≤ D₀ * 2 ^ j := by
          have h1 : 3 ≤ D₀ := by
            dsimp [D₀]
            have : 1 ≤ d ^ 20 := Nat.one_le_pow _ _ hd_pos
            omega
          have h2 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
          nlinarith only [h1, h2]
        exact_mod_cast hnat
      linarith only [he, hD3]
    have hk_pos : 0 < k := by
      rcases comp.exists_rep with ⟨v₀, rfl⟩
      exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hf_r : (T.edgeSet.ncard : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast hf_le
    have h1 : 32 * (k : ℝ) * (d : ℝ) ^ 6 ≤ (k : ℝ) * (k : ℝ) := by
      calc 32 * (k : ℝ) * (d : ℝ) ^ 6
          = 32 * (k : ℝ) * (d : ℝ) ^ 6 * 1 := by ring
        _ ≤ 32 * (k : ℝ) * (d : ℝ) ^ 6 * Real.log ((D₀ * 2 ^ j : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
        _ ≤ (T.edgeSet.ncard : ℝ) := hcomp_ge
        _ ≤ (k : ℝ) * (k : ℝ) := hf_r
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hdk : (d : ℝ) ≤ (k : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hd6 : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ hd1 (by norm_num)
      nlinarith only [h1, hk_pos_r, hd6, hd1]
    exact_mod_cast hdk
  let embT : Fin k ↪ Fin n :=
    ((Vc comp).orderEmbOfFin rfl).toEmbedding.trans (A.orderEmbOfFin rfl).toEmbedding
  refine ⟨j, hjK, k, T, inferInstance, embT, hT_conn, hk_ge_d, ?_, ?_, hcomp_ge⟩
  · intro i
    exact Finset.orderEmbOfFin_mem A rfl ((Vc comp).orderEmbOfFin rfl i)
  · intro i₁ i₂ hadj
    exact hadj.2.2.2.2.1

/-- Pair-marking conditional LLL step for Case 2 of Proposition 3.5. -/
private lemma prop35_pair_marking_lll {d N k Dj DR : ℕ}
    (H Hband : SimpleGraph (Fin N)) [DecidableRel H.Adj] [DecidableRel Hband.Adj]
    (T : SimpleGraph (Fin k)) [DecidableRel T.Adj]
    (hd : 2 ^ 36 ≤ d) (hT_conn : T.Connected) (hk_ge : d ≤ k)
    (hDj_ge : 1024 * d ^ 20 ≤ Dj) (hHband_deg : ∀ u : Fin N, Hband.degree u ≤ Dj)
    (hT_dense : 32 * (k : ℝ) * (d : ℝ) ^ 6 * Real.log (Dj : ℝ) ≤ (T.edgeSet.ncard : ℝ))
    (VL : Finset (Fin N)) (hVL_deg : ∀ y ∈ VL, H.degree y ≤ DR)
    (hDR_sq : DR ^ 2 ≤ 1024 * d ^ 5) :
    ∃ ω : { e : Sym2 (Fin N) // e ∈ Hband.edgeFinset } → Bool,
      (∀ ψ : T.Copy Hband, ∃ u v : Fin k, ∃ h : s(ψ u, ψ v) ∈ Hband.edgeFinset,
        T.Adj u v ∧ ω ⟨s(ψ u, ψ v), h⟩ = true) ∧
      ((VL.filter (fun y =>
        d / 4 ≤ (Finset.univ.filter (fun e : { e : Sym2 (Fin N) // e ∈ Hband.edgeFinset } =>
          (∃ u v, e.1 = s(u, v) ∧ H.Adj y u ∧ H.Adj y v) ∧ ω e = true)).card)).card : ℝ) ≤
        2 / (d : ℝ) ^ 8 * (VL.card : ℝ) := by
  classical
  set ι := { e : Sym2 (Fin N) // e ∈ Hband.edgeFinset }
  set f := T.edgeSet.ncard
  let ρ : ℝ := 1 / (d : ℝ) ^ 6
  have hd_pos : 0 < d := by omega
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    dsimp only [ρ]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast hd_pos)
  let Pmark := bernoulliDist (ι := ι) (fun _ => ρ) (fun _ => hρ0) (fun _ => hρ1)
  let κ := { ψ : Fin k → Fin N // Function.Injective ψ ∧ ∀ u v, T.Adj u v → Hband.Adj (ψ u) (ψ v) }
  let supp (ψ : κ) : Finset ι :=
    Finset.univ.filter (fun e : ι => ∃ u v : Fin k, T.Adj u v ∧ e.1 = s(ψ.1 u, ψ.1 v))
  let evA (ψ : κ) (ω : ι → Bool) : Prop := ∀ e ∈ supp ψ, ω e = false
  let wt : κ → ℝ := fun _ => Real.exp (-ρ * (f : ℝ) / 2)
  -- Support cardinality equals f = T.edgeSet.ncard
  have hsupp_card : ∀ ψ : κ, (supp ψ).card = f := by
    intro ψ
    have hTedge : T.edgeFinset.card = f := by
      dsimp only [f]
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [← hTedge]
    symm
    refine Finset.card_bij (fun e he =>
      (⟨Sym2.map ψ.1 e, by
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ u v => exact ψ.2.2 u v he⟩ : ι)) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, v, he, rfl⟩
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective ψ.2.1 (congrArg Subtype.val h)
    · intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨u, v, huv, heq⟩
      refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, Subtype.ext ?_⟩
      exact heq.symm
  have hdepA : ∀ ψ : κ, DependsOn (supp ψ) (evA ψ) := by
    intro ψ ω₁ ω₂ h
    apply propext
    exact forall_congr' fun e => imp_congr_right fun he => by rw [h e he]
  have hprobA : ∀ ψ : κ, prob Pmark (evA ψ) ≤ (wt ψ) ^ 2 := by
    intro ψ
    have hbf := prob_bernoulli_all_false (fun _ : ι => ρ) (fun _ => hρ0) (fun _ => hρ1) (supp ψ)
    have hprod : ∏ _e ∈ supp ψ, (1 - ρ) = (1 - ρ) ^ f := by
      rw [Finset.prod_const, hsupp_card ψ]
    have hle_exp : (1 - ρ) ^ f ≤ Real.exp (-ρ * (f : ℝ)) := by
      calc (1 - ρ) ^ f ≤ (Real.exp (-ρ)) ^ f :=
            pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg ρ) f
        _ = Real.exp ((f : ℝ) * (-ρ)) := (Real.exp_nat_mul (-ρ) f).symm
        _ = Real.exp (-ρ * (f : ℝ)) := by ring_nf
    have hsq : Real.exp (-ρ * (f : ℝ)) = (wt ψ) ^ 2 := by
      dsimp only [wt]
      rw [sq, ← Real.exp_add]
      congr 1; ring
    change prob Pmark (fun ω => ∀ e ∈ supp ψ, ω e = false) ≤ (wt ψ) ^ 2
    rw [hbf, hprod, ← hsq]
    exact hle_exp
  -- Per-edge copy count and weight sum
  let qlll : ℝ := 1 / (d : ℝ) ^ 13
  have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hDj_pos : 0 < Dj := by
    have : 0 < 1024 * d ^ 20 := by positivity
    omega
  have hDj_r_pos : (0 : ℝ) < (Dj : ℝ) := Nat.cast_pos.mpr hDj_pos
  have hlogDj_ge1 : (1 : ℝ) ≤ Real.log (Dj : ℝ) := by
    rw [Real.le_log_iff_exp_le hDj_r_pos]
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (Dj : ℝ) := by
      have : 3 ≤ Dj := by
        have : 3 ≤ 1024 * d ^ 20 := by
          have : 1 ≤ d ^ 20 := Nat.one_le_pow _ _ hd_pos
          omega
        omega
      exact_mod_cast this
    linarith only [he, h3]
  have hwt_pos : ∀ ψ : κ, 0 < wt ψ := fun _ => Real.exp_pos _
  have hwt_le_exp : ∀ ψ : κ, wt ψ ≤ Real.exp (-16 * (k : ℝ) * Real.log (Dj : ℝ)) := by
    intro ψ
    dsimp only [wt]
    apply Real.exp_le_exp.mpr
    have hρf : 32 * (k : ℝ) * Real.log (Dj : ℝ) ≤ ρ * (f : ℝ) := by
      have hd6 : (0 : ℝ) < (d : ℝ) ^ 6 := by positivity
      have hmul : 32 * (k : ℝ) * Real.log (Dj : ℝ) * (d : ℝ) ^ 6 ≤ (f : ℝ) := by
        linarith only [hT_dense]
      have hdiv := (le_div_iff₀ hd6).mpr hmul
      dsimp only [ρ]
      linarith only [hdiv, show (1 : ℝ) / (d : ℝ) ^ 6 * (f : ℝ) = (f : ℝ) / (d : ℝ) ^ 6 by ring]
    linarith only [hρf]
  have hvar_sum : ∀ e : ι,
      ∑ ψ ∈ Finset.univ.filter (fun ψ : κ => e ∈ supp ψ), wt ψ ≤ qlll := by
    intro e
    obtain ⟨x₀, y₀, hexy⟩ : ∃ x₀ y₀ : Fin N, e.1 = s(x₀, y₀) := by
      induction e.1 using Sym2.ind with
      | _ a b => exact ⟨a, b, rfl⟩
    have hcnt : (Finset.univ.filter (fun ψ : κ => e ∈ supp ψ)).card ≤ k ^ 2 * Dj ^ (k - 2) := by
      have hsub : Finset.univ.filter (fun ψ : κ => e ∈ supp ψ) ⊆
          (Finset.univ : Finset (Fin k × Fin k)).biUnion (fun p =>
            Finset.univ.filter (fun ψ : κ => T.Adj p.1 p.2 ∧ ψ.1 p.1 = x₀ ∧ ψ.1 p.2 = y₀)) := by
        intro ψ hψ
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hψ).2).2 with ⟨u, v, huv, heuv⟩
        have hsym : s(ψ.1 u, ψ.1 v) = s(x₀, y₀) := heuv.symm.trans hexy
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, h1, h2⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨(v, u), Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, h2, h1⟩⟩
      calc (Finset.univ.filter (fun ψ : κ => e ∈ supp ψ)).card
          ≤ ((Finset.univ : Finset (Fin k × Fin k)).biUnion (fun p =>
              Finset.univ.filter (fun ψ : κ =>
                T.Adj p.1 p.2 ∧ ψ.1 p.1 = x₀ ∧ ψ.1 p.2 = y₀))).card := Finset.card_le_card hsub
        _ ≤ ∑ p : Fin k × Fin k, (Finset.univ.filter (fun ψ : κ =>
              T.Adj p.1 p.2 ∧ ψ.1 p.1 = x₀ ∧ ψ.1 p.2 = y₀)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p : Fin k × Fin k, Dj ^ (k - 2) := by
            refine Finset.sum_le_sum fun p _ => ?_
            by_cases hp : T.Adj p.1 p.2
            · let S := Finset.univ.filter (fun ψ : κ =>
                T.Adj p.1 p.2 ∧ ψ.1 p.1 = x₀ ∧ ψ.1 p.2 = y₀)
              have hinj : Function.Injective (fun ψ : S =>
                  (⟨⟨⟨ψ.1.1, fun {a b} h => ψ.1.2.2 a b h⟩, ψ.1.2.1⟩,
                    (Finset.mem_filter.mp ψ.2).2.2.1,
                    (Finset.mem_filter.mp ψ.2).2.2.2⟩ :
                    { φ : T.Copy Hband // φ p.1 = x₀ ∧ φ p.2 = y₀ })) := by
                intro a b h
                apply Subtype.ext; apply Subtype.ext
                funext i
                have hcopy : (⟨⟨a.1.1, fun {u v} hu => a.1.2.2 u v hu⟩, a.1.2.1⟩ : T.Copy Hband) =
                    ⟨⟨b.1.1, fun {u v} hu => b.1.2.2 u v hu⟩, b.1.2.1⟩ :=
                  congrArg Subtype.val h
                exact congrFun (congrArg (fun (φ : T.Copy Hband) => (φ : Fin k → Fin N)) hcopy) i
              calc S.card = Nat.card S := (Nat.card_eq_fintype_card.trans (Fintype.card_coe S)).symm
                _ ≤ Nat.card { φ : T.Copy Hband // φ p.1 = x₀ ∧ φ p.2 = y₀ } :=
                    Nat.card_le_card_of_injective _ hinj
                _ ≤ Dj ^ (k - 2) := card_copy_fixing_edge_le T Hband hT_conn Dj hHband_deg
                    p.1 p.2 hp x₀ y₀
            · have hempty : Finset.univ.filter (fun ψ : κ =>
                  T.Adj p.1 p.2 ∧ ψ.1 p.1 = x₀ ∧ ψ.1 p.2 = y₀) = ∅ := by
                ext ψ; simp [hp]
              rw [hempty, Finset.card_empty]
              exact Nat.zero_le _
        _ = k ^ 2 * Dj ^ (k - 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul, sq]
    calc ∑ ψ ∈ Finset.univ.filter (fun ψ : κ => e ∈ supp ψ), wt ψ
        ≤ ∑ _ψ ∈ Finset.univ.filter (fun ψ : κ => e ∈ supp ψ),
            Real.exp (-16 * (k : ℝ) * Real.log (Dj : ℝ)) :=
          Finset.sum_le_sum fun ψ _ => hwt_le_exp ψ
      _ = ((Finset.univ.filter (fun ψ : κ => e ∈ supp ψ)).card : ℝ) *
            Real.exp (-16 * (k : ℝ) * Real.log (Dj : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k ^ 2 * Dj ^ (k - 2) : ℕ) : ℝ) * Real.exp (-16 * (k : ℝ) * Real.log (Dj : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (Real.exp_pos _).le
      _ ≤ qlll := by
          have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          have hk_exp : (k : ℝ) ^ 2 ≤ Real.exp (2 * (k : ℝ) * Real.log (Dj : ℝ)) := by
            calc (k : ℝ) ^ 2 ≤ (Real.exp (k : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) 2
              _ = Real.exp (2 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; norm_cast
              _ ≤ Real.exp (2 * (k : ℝ) * Real.log (Dj : ℝ)) := by
                  apply Real.exp_le_exp.mpr
                  nlinarith only [hlogDj_ge1, hk_ge1]
          have hDj_exp : ((Dj ^ (k - 2) : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * Real.log (Dj : ℝ)) := by
            have h1 : Dj ^ (k - 2) ≤ Dj ^ k :=
              Nat.pow_le_pow_right hDj_pos (Nat.sub_le k 2)
            have h1r : ((Dj ^ (k - 2) : ℕ) : ℝ) ≤ (Dj : ℝ) ^ k := by exact_mod_cast h1
            have h2 : (Dj : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (Dj : ℝ)) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos hDj_r_pos, mul_comm]
            linarith only [h1r, h2]
          have hprod_le : ((k ^ 2 * Dj ^ (k - 2) : ℕ) : ℝ) *
              Real.exp (-16 * (k : ℝ) * Real.log (Dj : ℝ)) ≤
              Real.exp (-13 * Real.log (Dj : ℝ)) := by
            have hcast : ((k ^ 2 * Dj ^ (k - 2) : ℕ) : ℝ) =
                (k : ℝ) ^ 2 * ((Dj ^ (k - 2) : ℕ) : ℝ) := by push_cast; rfl
            rw [hcast]
            calc (k : ℝ) ^ 2 * ((Dj ^ (k - 2) : ℕ) : ℝ) *
                  Real.exp (-16 * (k : ℝ) * Real.log (Dj : ℝ))
                ≤ Real.exp (2 * (k : ℝ) * Real.log (Dj : ℝ)) *
                    Real.exp ((k : ℝ) * Real.log (Dj : ℝ)) *
                    Real.exp (-16 * (k : ℝ) * Real.log (Dj : ℝ)) := by
                  have hmul := mul_le_mul hk_exp hDj_exp (by positivity) (Real.exp_pos _).le
                  exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
              _ = Real.exp (-13 * (k : ℝ) * Real.log (Dj : ℝ)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-13 * Real.log (Dj : ℝ)) := by
                  apply Real.exp_le_exp.mpr
                  nlinarith only [hk_ge1, hlogDj_ge1]
          have hpow13 : Real.exp (-13 * Real.log (Dj : ℝ)) = 1 / (Dj : ℝ) ^ 13 := by
            have h1 : Real.exp (13 * Real.log (Dj : ℝ)) = (Dj : ℝ) ^ 13 := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos hDj_r_pos, mul_comm]; norm_num
            rw [show (-13 : ℝ) * Real.log (Dj : ℝ) = -(13 * Real.log (Dj : ℝ)) by ring,
              Real.exp_neg, h1, one_div]
          have hDj_ge_d : (d : ℝ) ≤ (Dj : ℝ) := by
            have hnat : d ≤ Dj := by
              have : d ≤ d ^ 20 := Nat.le_self_pow (by norm_num) d
              omega
            exact_mod_cast hnat
          have hdiv_le : 1 / (Dj : ℝ) ^ 13 ≤ 1 / (d : ℝ) ^ 13 :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hd_r_pos.le hDj_ge_d 13)
          exact hprod_le.trans (hpow13 ▸ hdiv_le)
  have hqlll_half : qlll ≤ 1 / 2 := by
    dsimp only [qlll]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    exact le_trans h2 (le_self_pow₀ (by linarith only [h2]) (by norm_num))
  have hwt_lt1 : ∀ ψ : κ, wt ψ < 1 := by
    intro ψ
    have hle := hwt_le_exp ψ
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hexp_lt : Real.exp (-16 * (k : ℝ) * Real.log (Dj : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith only [hk1, hlogDj_ge1]
    linarith only [hle, hexp_lt]
  have hlll : ∀ ψ : κ, prob Pmark (evA ψ) ≤
      wt ψ * ∏ ψ' ∈ Finset.univ.filter (fun ψ' : κ => ψ' ≠ ψ ∧ ¬Disjoint (supp ψ) (supp ψ')),
        (1 - wt ψ') := by
    intro ψ
    have hfac := cond_lll_exp_factor supp wt (fun ψ' => (hwt_pos ψ').le) (supp ψ) hqlll_half
      (fun e _ => hvar_sum e)
    have h2q : 2 * qlll ≤ ρ / 2 := by
      dsimp only [qlll, ρ]
      have hd7 : (4 : ℝ) ≤ (d : ℝ) ^ 7 := by
        have h4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 4 ≤ d by omega)
        exact le_trans h4 (le_self_pow₀ (by linarith only [h4]) (by norm_num))
      have hd6 : (0 : ℝ) < (d : ℝ) ^ 6 := by positivity
      have hd13 : (d : ℝ) ^ 13 = (d : ℝ) ^ 6 * (d : ℝ) ^ 7 := by ring
      rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hd7, hd6, hd13]
    have hfac2 : ∏ ψ' ∈ Finset.univ.filter (fun ψ' : κ => ¬Disjoint (supp ψ) (supp ψ')),
        (1 - wt ψ')⁻¹ ≤ (wt ψ)⁻¹ := by
      have hexp : Real.exp (2 * qlll * ((supp ψ).card : ℝ)) ≤ (wt ψ)⁻¹ := by
        rw [hsupp_card ψ]
        dsimp only [wt]
        rw [← Real.exp_neg]
        apply Real.exp_le_exp.mpr
        have hf0 : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
        nlinarith only [h2q, hf0]
      exact hfac.trans hexp
    have hprod_pos : 0 < ∏ ψ' ∈ Finset.univ.filter (fun ψ' : κ => ¬Disjoint (supp ψ) (supp ψ')),
        (1 - wt ψ') := Finset.prod_pos fun ψ' _ => by linarith only [hwt_lt1 ψ']
    rw [Finset.prod_inv_distrib, inv_le_inv₀ hprod_pos (hwt_pos ψ)] at hfac2
    have hsub_prod :
        ∏ ψ' ∈ Finset.univ.filter (fun ψ' : κ => ¬Disjoint (supp ψ) (supp ψ')), (1 - wt ψ') ≤
        ∏ ψ' ∈ Finset.univ.filter (fun ψ' : κ => ψ' ≠ ψ ∧ ¬Disjoint (supp ψ) (supp ψ')),
          (1 - wt ψ') := by
      have hsub : Finset.univ.filter (fun ψ' : κ => ψ' ≠ ψ ∧ ¬Disjoint (supp ψ) (supp ψ')) ⊆
          Finset.univ.filter (fun ψ' : κ => ¬Disjoint (supp ψ) (supp ψ')) := by
        intro ψ' h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
      rw [← Finset.prod_sdiff hsub]
      have hle1 : ∏ ψ' ∈ (Finset.univ.filter (fun ψ' : κ => ¬Disjoint (supp ψ) (supp ψ'))) \
          (Finset.univ.filter (fun ψ' : κ => ψ' ≠ ψ ∧ ¬Disjoint (supp ψ) (supp ψ'))),
          (1 - wt ψ') ≤ 1 :=
        Finset.prod_le_one₀ (fun ψ' _ => by linarith only [hwt_lt1 ψ'])
          (fun ψ' _ => by linarith only [hwt_pos ψ'])
      have hp2 : 0 ≤ ∏ ψ' ∈ Finset.univ.filter
          (fun ψ' : κ => ψ' ≠ ψ ∧ ¬Disjoint (supp ψ) (supp ψ')), (1 - wt ψ') :=
        Finset.prod_nonneg fun ψ' _ => by linarith only [hwt_lt1 ψ']
      nlinarith only [hle1, hp2]
    calc prob Pmark (evA ψ) ≤ (wt ψ) ^ 2 := hprobA ψ
      _ = wt ψ * wt ψ := sq _
      _ ≤ wt ψ * ∏ ψ' ∈ Finset.univ.filter (fun ψ' : κ => ¬Disjoint (supp ψ) (supp ψ')),
            (1 - wt ψ') := mul_le_mul_of_nonneg_left hfac2 (hwt_pos ψ).le
      _ ≤ wt ψ * ∏ ψ' ∈ Finset.univ.filter (fun ψ' : κ => ψ' ≠ ψ ∧ ¬Disjoint (supp ψ) (supp ψ')),
            (1 - wt ψ') := mul_le_mul_of_nonneg_left hsub_prod (hwt_pos ψ).le
  -- Row events for VL
  let Trow (y : Fin N) : Finset ι :=
    Finset.univ.filter (fun e : ι => ∃ u v, e.1 = s(u, v) ∧ H.Adj y u ∧ H.Adj y v)
  let Brow (y : Fin N) (ω : ι → Bool) : Prop :=
    d / 4 ≤ ((Trow y).filter (fun e => ω e = true)).card
  have hdepB : ∀ y ∈ VL, DependsOn (Trow y) (Brow y) := by
    intro y _ ω₁ ω₂ h
    dsimp only [Brow]
    have hfilt : (Trow y).filter (fun e => ω₁ e = true) =
        (Trow y).filter (fun e => ω₂ e = true) :=
      Finset.filter_congr fun e he => by rw [h e he]
    rw [hfilt]
  have hTrow_card : ∀ y ∈ VL, (Trow y).card ≤ 1024 * d ^ 5 := by
    intro y hy
    have hle_DR : (Trow y).card ≤ DR ^ 2 := by
      let fpair : ι → Fin N × Fin N := fun e =>
        if h : ∃ u v, e.1 = s(u, v) ∧ H.Adj y u ∧ H.Adj y v then
          (Classical.choose h, Classical.choose (Classical.choose_spec h))
        else (y, y)
      have hcard : (Trow y).card ≤ (H.neighborFinset y ×ˢ H.neighborFinset y).card := by
        refine Finset.card_le_card_of_injOn fpair ?_ ?_
        · intro e he
          have hex : ∃ u v, e.1 = s(u, v) ∧ H.Adj y u ∧ H.Adj y v := (Finset.mem_filter.mp he).2
          have hspec := Classical.choose_spec (Classical.choose_spec hex)
          simp only [fpair, dite_eq_left hex, Finset.mem_coe, Finset.mem_product,
            SimpleGraph.mem_neighborFinset]
          exact ⟨hspec.2.1, hspec.2.2⟩
        · intro e₁ he₁ e₂ he₂ heq
          have hex₁ : ∃ u v, e₁.1 = s(u, v) ∧ H.Adj y u ∧ H.Adj y v := (Finset.mem_filter.mp he₁).2
          have hex₂ : ∃ u v, e₂.1 = s(u, v) ∧ H.Adj y u ∧ H.Adj y v := (Finset.mem_filter.mp he₂).2
          simp only [fpair, dite_eq_left hex₁, dite_eq_left hex₂, Prod.mk.injEq] at heq
          have hs₁ := (Classical.choose_spec (Classical.choose_spec hex₁)).1
          have hs₂ := (Classical.choose_spec (Classical.choose_spec hex₂)).1
          exact Subtype.ext (by rw [hs₁, hs₂]; exact congrArg₂ (fun a b => s(a, b)) heq.1 heq.2)
      calc (Trow y).card ≤ (H.neighborFinset y ×ˢ H.neighborFinset y).card := hcard
        _ = (H.degree y) ^ 2 := by rw [Finset.card_product, sq]; rfl
        _ ≤ DR ^ 2 := Nat.pow_le_pow_left (hVL_deg y hy) 2
    exact hle_DR.trans hDR_sq
  have hprobB : ∀ y ∈ VL, prob Pmark (Brow y) ≤ 1 / (d : ℝ) ^ 8 := by
    intro y hy
    let r := d / 4
    have hr_ge8 : 8 ≤ r := by dsimp [r]; omega
    have hr_pos : 0 < r := by omega
    have hd_le_5r : d ≤ 5 * r := by dsimp [r]; omega
    have htail : prob Pmark (Brow y) ≤ (((Trow y).card.choose r : ℕ) : ℝ) * ρ ^ r :=
      prob_card_ge_le_choose_pow Pmark (Trow y) (fun e ω => ω e = true) (fun e => {e})
        (fun e _ ω₁ ω₂ h => by simp [h e (Finset.mem_singleton_self e)])
        (fun e₁ _ e₂ _ hne => Finset.disjoint_singleton.mpr hne)
        hρ0 (fun e _ => le_of_eq (prob_bernoulli_single _ _ _ e)) r
    have hch := choose_le_exp_pow (Trow y).card r hr_pos
    have hbase_le : Real.exp 1 * ((Trow y).card : ℝ) / (r : ℝ) * ρ ≤ 1 / (d : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hcard_r : ((Trow y).card : ℝ) ≤ 1024 * (d : ℝ) ^ 5 := by exact_mod_cast hTrow_card y hy
      have hr_r : (d : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast hd_le_5r
      have hr_r_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      have h15360 : (15360 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 15360 ≤ d by omega)
      dsimp only [ρ]
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) hd_r_pos]
      have hnum : Real.exp 1 * ((Trow y).card : ℝ) ≤ 3072 * (d : ℝ) ^ 5 := by
        nlinarith only [he3, hcard_r]
      have hmul1 : Real.exp 1 * ((Trow y).card : ℝ) * (d : ℝ) ≤ 3072 * (d : ℝ) ^ 6 := by
        nlinarith only [hnum, hd_r_pos]
      have hmul2 : 3072 * (d : ℝ) ^ 6 * 5 ≤ (d : ℝ) * (d : ℝ) ^ 6 := by
        have hd6 : (0 : ℝ) < (d : ℝ) ^ 6 := by positivity
        nlinarith only [h15360, hd6]
      have hmul3 : (d : ℝ) * (d : ℝ) ^ 6 ≤ 5 * (r : ℝ) * (d : ℝ) ^ 6 := by
        have hd6 : (0 : ℝ) < (d : ℝ) ^ 6 := by positivity
        nlinarith only [hr_r, hd6]
      linarith only [hmul1, hmul2, hmul3]
    calc prob Pmark (Brow y)
        ≤ (((Trow y).card.choose r : ℕ) : ℝ) * ρ ^ r := htail
      _ ≤ (Real.exp 1 * ((Trow y).card : ℝ) / (r : ℝ)) ^ r * ρ ^ r :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = (Real.exp 1 * ((Trow y).card : ℝ) / (r : ℝ) * ρ) ^ r := (mul_pow _ _ r).symm
      _ ≤ (1 / (d : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hbase_le r
      _ ≤ (1 / (d : ℝ)) ^ 8 :=
          pow_le_pow_of_le_one (by positivity)
            ((div_le_one hd_r_pos).mpr (by exact_mod_cast hd_pos)) hr_ge8
      _ = 1 / (d : ℝ) ^ 8 := by rw [one_div_pow]
  have hcond_le2 : ∀ y ∈ VL,
      ∏ ψ ∈ Finset.univ.filter (fun ψ : κ => ¬Disjoint (Trow y) (supp ψ)), (1 - wt ψ)⁻¹ ≤ 2 := by
    intro y hy
    have hfac := cond_lll_exp_factor supp wt (fun ψ => (hwt_pos ψ).le) (Trow y) hqlll_half
      (fun e _ => hvar_sum e)
    have hexp_half : 2 * qlll * ((Trow y).card : ℝ) ≤ 1 / 2 := by
      have hcard_r : ((Trow y).card : ℝ) ≤ 1024 * (d : ℝ) ^ 5 := by exact_mod_cast hTrow_card y hy
      have hd8 : (4096 : ℝ) ≤ (d : ℝ) ^ 8 := by
        have h4096 : (4096 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 4096 ≤ d by omega)
        exact le_trans h4096 (le_self_pow₀ (by linarith only [h4096]) (by norm_num))
      dsimp only [qlll]
      have hd5 : (0 : ℝ) < (d : ℝ) ^ 5 := by positivity
      have hd13 : (d : ℝ) ^ 13 = (d : ℝ) ^ 5 * (d : ℝ) ^ 8 := by ring
      rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hcard_r, hd8, hd5, hd13]
    have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [sq, ← Real.exp_add]
        have : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
        rw [this]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact hfac.trans ((Real.exp_le_exp.mpr hexp_half).trans hexp2)
  obtain ⟨ω, havoid, hcost⟩ := cond_lll_exists_le Pmark evA supp hdepA wt hwt_pos hwt_lt1 hlll
    VL (fun _ => (1 : ℝ)) (fun _ _ => by norm_num) Brow Trow hdepB
  refine ⟨ω, ?_, ?_⟩
  · intro ψ
    let ψκ : κ := ⟨ψ, ψ.injective, fun u v h => ψ.toHom.map_rel h⟩
    have hnot := havoid ψκ
    dsimp only [evA] at hnot
    push Not at hnot
    rcases hnot with ⟨e, he_supp, hne_false⟩
    have htrue : ω e = true := by cases h : ω e <;> simp_all
    rcases (Finset.mem_filter.mp he_supp).2 with ⟨u, v, huv, heq⟩
    have hmem : s(ψ u, ψ v) ∈ Hband.edgeFinset := heq ▸ e.2
    refine ⟨u, v, hmem, huv, ?_⟩
    have he_eq : (⟨s(ψ u, ψ v), hmem⟩ : ι) = e := Subtype.ext heq.symm
    rw [he_eq]
    exact htrue
  · have hsum_lhs : ∑ y ∈ VL, (if Brow y ω then (1 : ℝ) else 0) =
        ((VL.filter (fun y =>
          d / 4 ≤ (Finset.univ.filter (fun e : ι =>
            (∃ u v, e.1 = s(u, v) ∧ H.Adj y u ∧ H.Adj y v) ∧ ω e = true)).card)).card : ℝ) := by
      rw [Finset.sum_boole]
      congr 1; congr 1
      refine Finset.filter_congr fun y _ => ?_
      dsimp only [Brow, Trow]
      rw [Finset.filter_filter]
    have hsum_rhs : ∑ y ∈ VL, (1 : ℝ) * prob Pmark (Brow y) *
        ∏ ψ ∈ Finset.univ.filter (fun ψ : κ => ¬Disjoint (Trow y) (supp ψ)), (1 - wt ψ)⁻¹ ≤
        2 / (d : ℝ) ^ 8 * (VL.card : ℝ) := by
      calc ∑ y ∈ VL, (1 : ℝ) * prob Pmark (Brow y) *
            ∏ ψ ∈ Finset.univ.filter (fun ψ : κ => ¬Disjoint (Trow y) (supp ψ)), (1 - wt ψ)⁻¹
          ≤ ∑ _y ∈ VL, (1 : ℝ) * (1 / (d : ℝ) ^ 8) * 2 := by
            refine Finset.sum_le_sum fun y hy => ?_
            rw [one_mul, one_mul]
            exact mul_le_mul (hprobB y hy) (hcond_le2 y hy)
              (Finset.prod_nonneg fun ψ _ => by
                have : 0 < 1 - wt ψ := by linarith only [hwt_lt1 ψ]
                positivity)
              (by positivity)
        _ = 2 / (d : ℝ) ^ 8 * (VL.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith only [hcost, hsum_lhs, hsum_rhs]

/-- Case 2 of Proposition 3.5: when at most half the right rows are concentrated in closed
heavy-pair neighborhoods, `sizeRamsey G G > M * d * e(G)`. -/
private lemma prop35_case_unconcentrated {d n P Mnat : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A B : Finset (Fin n)) (hd : 2 ^ 36 ≤ d) (hMnat_pos : 1 ≤ Mnat)
    (hMnat_sq : Mnat ^ 2 ≤ d) (hP : d ^ 200 ≤ P) (hdisj : Disjoint A B) (hBne : B.Nonempty)
    (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdegA : ∀ x ∈ A, P ≤ G.degree x ∧ G.degree x ≤ d ^ 4 * P)
    (hdegB : ∀ y ∈ B, G.degree y = d)
    (Gheavy : SimpleGraph (Fin n)) [DecidableRel Gheavy.Adj]
    (hheavy_def : ∀ u v, Gheavy.Adj u v ↔
      u ≠ v ∧ u ∈ A ∧ v ∈ A ∧ P / d ^ 12 ≤ (B.filter (fun y => G.Adj u y ∧ G.Adj v y)).card)
    (hnonconc : 2 * (B.filter (fun y =>
      ∃ x ∈ A, d / 4 ≤ ((insert x (Gheavy.neighborFinset x)).filter (G.Adj y)).card)).card ≤
      B.card) :
    Mnat * d * G.edgeSet.ncard < sizeRamsey G G := by
  classical
  have hd_pos : 0 < d := by omega
  have heG_eq_Bd : G.edgeSet.ncard = B.card * d := by
    rw [bipartite_edgeSet_ncard_eq_sum_right G hdisj hbip,
      Finset.sum_congr rfl hdegB, Finset.sum_const, smul_eq_mul]
  have heG_pos : 0 < G.edgeSet.ncard := by
    rw [heG_eq_Bd]
    exact Nat.mul_pos (Finset.card_pos.mpr hBne) hd_pos
  have hAne : A.Nonempty := by
    rcases hBne with ⟨y₀, hy₀⟩
    have hdeg_pos : 0 < G.degree y₀ := by rw [hdegB y₀ hy₀]; exact hd_pos
    rcases Finset.card_pos.mp hdeg_pos with ⟨x₀, hx₀⟩
    have hadj : G.Adj y₀ x₀ := (SimpleGraph.mem_neighborFinset _ _ _).mp hx₀
    rcases hbip y₀ x₀ hadj with ⟨hyA, _⟩ | ⟨_, hxA⟩
    · exact absurd hyA (Finset.disjoint_right.mp hdisj hy₀)
    · exact ⟨x₀, hxA⟩
  -- Step 1: Extract dense connected auxiliary graph T inside A
  obtain ⟨j, hjK, k, T, _, embT, hT_conn, hk_ge_d, hembA, hT_codeg, hT_dense⟩ :=
    prop35_exists_dense_component G A B hd hP hdisj hAne hbip hdegA hdegB Gheavy hheavy_def
      hnonconc
  let W : ℕ := P / d ^ 12
  let Kband : ℕ := Nat.log 2 W + 1
  let D₀ : ℕ := 1024 * d ^ 20
  let cj : ℕ := 2 ^ (Kband - 1 - j)
  let Dj : ℕ := D₀ * 2 ^ j
  have hW_pos : 0 < W := by
    have hmul : d ^ 188 * d ^ 12 ≤ P := by
      calc d ^ 188 * d ^ 12 = d ^ 200 := by ring
        _ ≤ P := hP
    have hge : d ^ 188 ≤ W := (Nat.le_div_iff_mul_le (by positivity)).mpr hmul
    exact lt_of_lt_of_le (by positivity) hge
  have hcj_pos : 0 < cj := by positivity
  have hP_le_band : P ≤ 2 * cj * 2 ^ j * d ^ 12 := by
    have h1 : P < (W + 1) * d ^ 12 := by
      have hdiv := Nat.div_add_mod P (d ^ 12)
      have hmod := Nat.mod_lt P (show 0 < d ^ 12 by positivity)
      dsimp only [W]
      nlinarith only [hdiv, hmod]
    have h2 : W + 1 ≤ 2 ^ Kband := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) W
    have h3 : 2 ^ Kband = 2 * cj * 2 ^ j := by
      dsimp only [cj]
      rw [mul_assoc, ← pow_add, show Kband - 1 - j + j = Kband - 1 by dsimp [Kband, W]; omega,
        ← pow_succ']
      rfl
    have h4 : P ≤ (W + 1) * d ^ 12 := le_of_lt h1
    exact h4.trans (Nat.mul_le_mul_right _ (h3 ▸ h2))
  -- Step 2: Suppose for contradiction sizeRamsey G G ≤ Mnat * d * e(G)
  by_contra hle
  push Not at hle
  rcases exists_min_sizeRamsey_host G with ⟨N, H, hHe_eq, hHram⟩
  have hHe_le : H.edgeSet.ncard ≤ Mnat * d * G.edgeSet.ncard := hHe_eq ▸ hle
  let DL := 16 * Mnat * d ^ 5 * P
  let DR := 16 * Mnat * d ^ 2
  have hMnat_le_d : Mnat ≤ d := by
    have : Mnat ≤ Mnat ^ 2 := Nat.le_self_pow (by norm_num) Mnat
    omega
  have hDR_lt_P : DR < P := by
    have h1 : DR ≤ 16 * d ^ 3 := by
      dsimp only [DR]
      calc 16 * Mnat * d ^ 2 ≤ 16 * d * d ^ 2 := by gcongr
        _ = 16 * d ^ 3 := by ring
    have h2 : 16 * d ^ 3 < d ^ 200 := by
      have h16 : 16 < d := by omega
      have hpow : d ^ 4 ≤ d ^ 200 := Nat.pow_le_pow_right hd_pos (by norm_num)
      calc 16 * d ^ 3 < d * d ^ 3 := Nat.mul_lt_mul_of_pos_right h16 (by positivity)
        _ = d ^ 4 := by ring
        _ ≤ d ^ 200 := hpow
    omega
  have hDR_sq : DR ^ 2 ≤ 1024 * d ^ 5 := by
    calc DR ^ 2 = 256 * Mnat ^ 2 * d ^ 4 := by dsimp [DR]; ring
      _ ≤ 256 * d * d ^ 4 := by gcongr
      _ = 256 * d ^ 5 := by ring
      _ ≤ 1024 * d ^ 5 := by omega
  let VH : Finset (Fin N) := Finset.univ.filter (fun u => P ≤ H.degree u ∧ H.degree u ≤ DL)
  let VL : Finset (Fin N) := Finset.univ.filter (fun v => 0 < H.degree v ∧ H.degree v ≤ DR)
  have hVH_VL_disj : Disjoint VH VL := by
    rw [Finset.disjoint_left]
    intro u huH huL
    have h1 := (Finset.mem_filter.mp huH).2.1
    have h2 := (Finset.mem_filter.mp huL).2.2
    omega
  let Hband : SimpleGraph (Fin N) :=
    { Adj := fun u v => u ≠ v ∧ u ∈ VH ∧ v ∈ VH ∧
        cj ≤ (VL.filter (fun y => H.Adj u y ∧ H.Adj v y)).card
      symm := ⟨fun u v ⟨hne, hu, hv, hc⟩ => by
        refine ⟨hne.symm, hv, hu, ?_⟩
        convert hc using 2; ext y; simp only [Finset.mem_filter]; tauto⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hHband_deg : ∀ u : Fin N, Hband.degree u ≤ Dj := by
    intro u
    by_cases hu : u ∈ VH
    · have hu_deg : H.degree u ≤ DL := (Finset.mem_filter.mp hu).2.2
      have hmul : Hband.degree u * cj ≤ DL * DR := by
        calc Hband.degree u * cj
            = ∑ _v ∈ Hband.neighborFinset u, cj := by
              rw [Finset.sum_const, smul_eq_mul]; rfl
          _ ≤ ∑ v ∈ Hband.neighborFinset u,
                (VL.filter (fun y => H.Adj u y ∧ H.Adj v y)).card :=
              Finset.sum_le_sum fun v hv => ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).2.2.2
          _ ≤ ∑ v : Fin N, ∑ y ∈ VL, if H.Adj u y ∧ H.Adj v y then 1 else 0 :=
              (Finset.sum_le_sum fun v _ => by rw [Finset.sum_boole, Nat.cast_id]).trans
                (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
          _ = ∑ y ∈ VL, if H.Adj u y then H.degree y else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases huy : H.Adj u y
              · simp only [huy, true_and, ite_true, Finset.sum_boole, Nat.cast_id,
                  SimpleGraph.degree]
                congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
              · simp [huy]
          _ ≤ ∑ y ∈ H.neighborFinset u, DR := by
              rw [← Finset.sum_filter]
              calc ∑ y ∈ VL.filter (H.Adj u), H.degree y
                  ≤ ∑ _y ∈ VL.filter (H.Adj u), DR :=
                    Finset.sum_le_sum fun y hy =>
                      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2
                _ ≤ ∑ _y ∈ H.neighborFinset u, DR :=
                    Finset.sum_le_sum_of_subset fun y hy =>
                      (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hy).2
          _ = H.degree u * DR := by rw [Finset.sum_const, smul_eq_mul]; rfl
          _ ≤ DL * DR := Nat.mul_le_mul_right DR hu_deg
      have hDLDR_le : DL * DR ≤ Dj * cj := by
        calc DL * DR = 256 * Mnat ^ 2 * d ^ 7 * P := by dsimp [DL, DR]; ring
          _ ≤ 256 * d * d ^ 7 * P := by gcongr
          _ = 256 * d ^ 8 * P := by ring
          _ ≤ 256 * d ^ 8 * (2 * cj * 2 ^ j * d ^ 12) := Nat.mul_le_mul_left _ hP_le_band
          _ = 512 * d ^ 20 * 2 ^ j * cj := by ring
          _ ≤ 1024 * d ^ 20 * 2 ^ j * cj := by
              have : 512 ≤ 1024 := by norm_num
              gcongr
          _ = Dj * cj := by dsimp [Dj, D₀]
      exact Nat.le_of_mul_le_mul_right (hmul.trans hDLDR_le) hcj_pos
    · have h0 : Hband.degree u = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        exact hu ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).2.1
      rw [h0]; exact Nat.zero_le _
  have hDj_ge : 1024 * d ^ 20 ≤ Dj := by
    dsimp only [Dj, D₀]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  -- Step 3: Apply pair-marking LLL
  obtain ⟨ω, hω_hit, hω_bad⟩ := prop35_pair_marking_lll H Hband T hd hT_conn hk_ge_d hDj_ge
    hHband_deg hT_dense VL (fun y hy => (Finset.mem_filter.mp hy).2.2) hDR_sq
  -- Step 4: Define red subgraph R ≤ H
  let isGood (u v : Fin N) : Prop :=
    ¬∃ w : Fin N, ∃ h : s(u, w) ∈ Hband.edgeFinset, H.Adj v w ∧ ω ⟨s(u, w), h⟩ = true
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => H.Adj u v ∧
        ((u ∈ VH ∧ v ∈ VL ∧ isGood u v) ∨ (v ∈ VH ∧ u ∈ VL ∧ isGood v u))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ => H.loopless.irrefl x h⟩ }
  have hRH : R ≤ H := fun _ _ h => h.1
  rcases hHram R hRH with hR | hB
  · -- Red copy: impossible because embT maps T into a Hband-copy inside VH
    rcases hR with ⟨φ⟩
    have hφA : ∀ x ∈ A, φ x ∈ VH := by
      intro x hx
      have hdegP : P ≤ R.degree (φ x) := by
        calc P ≤ G.degree x := (hdegA x hx).1
          _ ≤ R.degree (φ x) := by
            rw [SimpleGraph.degree, SimpleGraph.degree]
            refine Finset.card_le_card_of_injOn φ ?_ ?_
            · intro y hy
              rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
              exact φ.toHom.map_rel hy
            · intro _ _ _ _ h; exact φ.injective h
      have hdeg_pos : 0 < R.degree (φ x) := lt_of_lt_of_le (by positivity) (hP.trans hdegP)
      rcases Finset.card_pos.mp hdeg_pos with ⟨w, hw⟩
      have hadj := (SimpleGraph.mem_neighborFinset R (φ x) w).mp hw
      have hHdeg : P ≤ H.degree (φ x) := hdegP.trans
        (Finset.card_le_card fun z hz => (SimpleGraph.mem_neighborFinset H _ _).mpr
          ((SimpleGraph.mem_neighborFinset R _ _).mp hz).1)
      rcases hadj.2 with ⟨hxH, _⟩ | ⟨_, hxL, _⟩
      · exact hxH
      · have hle := (Finset.mem_filter.mp hxL).2.2; omega
    have hφB : ∀ y ∈ B, φ y ∈ VL := by
      intro y hy
      have hpos : 0 < G.degree y := by rw [hdegB y hy]; exact hd_pos
      rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
      have hxy : G.Adj y x := (SimpleGraph.mem_neighborFinset G y x).mp hx
      have hxA : x ∈ A := by
        rcases hbip y x hxy with ⟨hyA, _⟩ | ⟨_, hxA⟩
        · exact absurd hyA (Finset.disjoint_right.mp hdisj hy)
        · exact hxA
      have hRxy : R.Adj (φ x) (φ y) := φ.toHom.map_rel hxy.symm
      rcases hRxy.2 with ⟨_, hyL, _⟩ | ⟨hyH, hxL, _⟩
      · exact hyL
      · exact absurd hxL (Finset.disjoint_left.mp hVH_VL_disj (hφA x hxA))
    let ψ : T.Copy Hband :=
      { toHom :=
          { toFun := fun i => φ (embT i)
            map_rel' := by
              intro i₁ i₂ hadj
              refine ⟨fun h => T.ne_of_adj hadj (embT.injective (φ.injective h)),
                hφA _ (hembA i₁), hφA _ (hembA i₂), ?_⟩
              calc cj ≤ (B.filter (fun y => G.Adj (embT i₁) y ∧ G.Adj (embT i₂) y)).card :=
                    hT_codeg i₁ i₂ hadj
                _ ≤ (VL.filter (fun z => H.Adj (φ (embT i₁)) z ∧
                      H.Adj (φ (embT i₂)) z)).card := by
                    refine Finset.card_le_card_of_injOn φ ?_ (fun _ _ _ _ h => φ.injective h)
                    intro y hy
                    rcases Finset.mem_filter.mp hy with ⟨hyB, h1, h2⟩
                    exact Finset.mem_filter.mpr ⟨hφB y hyB,
                      (φ.toHom.map_rel h1).1, (φ.toHom.map_rel h2).1⟩ }
        injective' := φ.injective.comp embT.injective }
    rcases hω_hit ψ with ⟨i₁, i₂, hmem, hadj, htrue⟩
    have hcn_pos : 0 < (B.filter (fun y => G.Adj (embT i₁) y ∧ G.Adj (embT i₂) y)).card :=
      lt_of_lt_of_le hcj_pos (hT_codeg i₁ i₂ hadj)
    rcases Finset.card_pos.mp hcn_pos with ⟨y, hy⟩
    rcases Finset.mem_filter.mp hy with ⟨hyB, h1, h2⟩
    have hR1 : R.Adj (φ (embT i₁)) (φ y) := φ.toHom.map_rel h1
    have hH2 : H.Adj (φ y) (φ (embT i₂)) := (φ.toHom.map_rel h2).1.symm
    rcases hR1.2 with ⟨_, _, hgood⟩ | ⟨hyH, _, _⟩
    · exact hgood ⟨φ (embT i₂), hmem, hH2, htrue⟩
    · exact Finset.disjoint_left.mp hVH_VL_disj hyH (hφB y hyB)
  · -- Blue copy: 4 edge buckets sum to ≤ 7/8 * e(G) < e(G)
    rcases hB with ⟨φ⟩
    let ι := { e : Sym2 (Fin N) // e ∈ Hband.edgeFinset }
    let BadLow : Finset (Fin N) := VL.filter (fun v =>
      d / 4 ≤ (Finset.univ.filter (fun e : ι =>
        (∃ u w, e.1 = s(u, w) ∧ H.Adj v u ∧ H.Adj v w) ∧ ω e = true)).card)
    let Eall := (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)
    have hEall_card : Eall.card = G.edgeSet.ncard := by
      rw [bipartite_edgeSet_ncard_eq_sum_left G hdisj hbip]
      calc Eall.card = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
            rw [← Finset.sum_product', Finset.sum_boole, Nat.cast_id]
        _ = ∑ x ∈ A, G.degree x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.sum_boole, Nat.cast_id, SimpleGraph.degree]
            congr 1; ext y; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
            rcases hbip x y h with ⟨_, hyB⟩ | ⟨hxB, _⟩
            · exact hyB
            · exact absurd hxB (Finset.disjoint_left.mp hdisj hx)
    let E1 := Eall.filter (fun p => DL < H.degree (φ p.1))
    let E2 := Eall.filter (fun p => DR < H.degree (φ p.2))
    let E3 := Eall.filter (fun p => φ p.2 ∈ BadLow)
    let E4 := Eall.filter (fun p => φ p.1 ∈ VH ∧ φ p.2 ∈ VL ∧ φ p.2 ∉ BadLow ∧
      ¬isGood (φ p.1) (φ p.2))
    have hE_cov : Eall ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpAB, hGadj⟩
      rcases Finset.mem_product.mp hpAB with ⟨hxA, hyB⟩
      have hBlue : (H \ R).Adj (φ p.1) (φ p.2) := φ.toHom.map_rel hGadj
      have hHadj : H.Adj (φ p.1) (φ p.2) := hBlue.1
      have hnotR : ¬R.Adj (φ p.1) (φ p.2) := hBlue.2
      have hHx_ge : P ≤ H.degree (φ p.1) := by
        calc P ≤ G.degree p.1 := (hdegA p.1 hxA).1
          _ ≤ H.degree (φ p.1) := by
            rw [SimpleGraph.degree, SimpleGraph.degree]
            refine Finset.card_le_card_of_injOn φ ?_ (fun _ _ _ _ h => φ.injective h)
            intro y hy
            rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
            exact (φ.toHom.map_rel hy).1
      have hHy_pos : 0 < H.degree (φ p.2) := by
        refine Finset.card_pos.mpr ⟨φ p.1, (SimpleGraph.mem_neighborFinset H _ _).mpr hHadj.symm⟩
      by_cases h1 : DL < H.degree (φ p.1)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hp, h1⟩)))
      · by_cases h2 : DR < H.degree (φ p.2)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp, h2⟩)))
        · by_cases h3 : φ p.2 ∈ BadLow
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h3⟩))
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, ?_, ?_, h3, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHx_ge, by omega⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHy_pos, by omega⟩
            · intro hgood
              exact hnotR ⟨hHadj, Or.inl
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHx_ge, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHy_pos, by omega⟩, hgood⟩⟩
    have hE_sum : Eall.card ≤ E1.card + E2.card + E3.card + E4.card := by
      calc Eall.card ≤ (E1 ∪ E2 ∪ E3 ∪ E4).card := Finset.card_le_card hE_cov
        _ ≤ (E1 ∪ E2 ∪ E3).card + E4.card := Finset.card_union_le _ _
        _ ≤ (E1 ∪ E2).card + E3.card + E4.card := by
            have := Finset.card_union_le (E1 ∪ E2) E3; omega
        _ ≤ E1.card + E2.card + E3.card + E4.card := by
            have := Finset.card_union_le E1 E2; omega
    -- Bound E1: 8 * E1.card ≤ e(G)
    have hE1 : 8 * E1.card ≤ G.edgeSet.ncard := by
      let HbigL := Finset.univ.filter (fun u : Fin N => DL < H.degree u)
      have hHbigL : HbigL.card * DL ≤ 2 * (Mnat * d * G.edgeSet.ncard) := by
        calc HbigL.card * DL = ∑ _u ∈ HbigL, DL := by simp
          _ ≤ ∑ u ∈ HbigL, H.degree u := Finset.sum_le_sum fun u hu =>
              le_of_lt (Finset.mem_filter.mp hu).2
          _ ≤ ∑ u : Fin N, H.degree u := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 * H.edgeSet.ncard := (two_mul_edgeSet_ncard_eq_sum_degree H).symm
          _ ≤ 2 * (Mnat * d * G.edgeSet.ncard) := Nat.mul_le_mul_left 2 hHe_le
      have hE1_le : E1.card ≤ HbigL.card * (d ^ 4 * P) := by
        let Abig := A.filter (fun x => DL < H.degree (φ x))
        have hAbig : Abig.card ≤ HbigL.card := by
          refine Finset.card_le_card_of_injOn φ ?_ (fun _ _ _ _ h => φ.injective h)
          intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        have hle : E1.card ≤ ∑ x ∈ Abig, G.degree x := by
          calc E1.card = ∑ x ∈ Abig, (B.filter (G.Adj x)).card := by
                have h1 : E1 = (Abig ×ˢ B).filter (fun p => G.Adj p.1 p.2) := by
                  ext ⟨x, y⟩; simp only [E1, Eall, Abig, Finset.mem_filter, Finset.mem_product]
                  tauto
                rw [h1, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
                refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_boole, Nat.cast_id]
            _ ≤ ∑ x ∈ Abig, G.degree x := Finset.sum_le_sum fun x _ =>
                Finset.card_le_card fun y hy =>
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hy).2
        calc E1.card ≤ ∑ x ∈ Abig, G.degree x := hle
          _ ≤ ∑ _x ∈ Abig, (d ^ 4 * P) := Finset.sum_le_sum fun x hx =>
              (hdegA x (Finset.mem_filter.mp hx).1).2
          _ = Abig.card * (d ^ 4 * P) := by simp
          _ ≤ HbigL.card * (d ^ 4 * P) := Nat.mul_le_mul_right _ hAbig
      have hDL_pos : 0 < DL := by
        dsimp only [DL]
        have : 0 < P := lt_of_lt_of_le (by positivity) hP
        positivity
      have hmul : (8 * E1.card) * DL ≤ G.edgeSet.ncard * DL := by
        calc (8 * E1.card) * DL
            ≤ 8 * (HbigL.card * (d ^ 4 * P)) * DL := by gcongr
          _ = 8 * (HbigL.card * DL) * (d ^ 4 * P) := by ring
          _ ≤ 8 * (2 * (Mnat * d * G.edgeSet.ncard)) * (d ^ 4 * P) := by gcongr
          _ = G.edgeSet.ncard * DL := by dsimp [DL]; ring
      exact Nat.le_of_mul_le_mul_right hmul hDL_pos
    -- Bound E2: 8 * E2.card ≤ e(G)
    have hE2 : 8 * E2.card ≤ G.edgeSet.ncard := by
      let HbigR := Finset.univ.filter (fun v : Fin N => DR < H.degree v)
      have hHbigR : HbigR.card * DR ≤ 2 * (Mnat * d * G.edgeSet.ncard) := by
        calc HbigR.card * DR = ∑ _v ∈ HbigR, DR := by simp
          _ ≤ ∑ v ∈ HbigR, H.degree v := Finset.sum_le_sum fun v hv =>
              le_of_lt (Finset.mem_filter.mp hv).2
          _ ≤ ∑ v : Fin N, H.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 * H.edgeSet.ncard := (two_mul_edgeSet_ncard_eq_sum_degree H).symm
          _ ≤ 2 * (Mnat * d * G.edgeSet.ncard) := Nat.mul_le_mul_left 2 hHe_le
      have hE2_le : E2.card ≤ HbigR.card * d := by
        let Bbig := B.filter (fun y => DR < H.degree (φ y))
        have hBbig : Bbig.card ≤ HbigR.card := by
          refine Finset.card_le_card_of_injOn φ ?_ (fun _ _ _ _ h => φ.injective h)
          intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        have hle : E2.card ≤ ∑ y ∈ Bbig, G.degree y := by
          calc E2.card = ∑ y ∈ Bbig, (A.filter (fun x => G.Adj x y)).card := by
                have h1 : E2 = (A ×ˢ Bbig).filter (fun p => G.Adj p.1 p.2) := by
                  ext ⟨x, y⟩; simp only [E2, Eall, Bbig, Finset.mem_filter, Finset.mem_product]
                  tauto
                rw [h1, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
                refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_boole, Nat.cast_id]
            _ ≤ ∑ y ∈ Bbig, G.degree y := Finset.sum_le_sum fun y _ =>
                Finset.card_le_card fun x hx =>
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hx).2.symm
        calc E2.card ≤ ∑ y ∈ Bbig, G.degree y := hle
          _ = Bbig.card * d := by
              rw [Finset.sum_congr rfl fun y hy => hdegB y (Finset.mem_filter.mp hy).1,
                Finset.sum_const, smul_eq_mul]
          _ ≤ HbigR.card * d := Nat.mul_le_mul_right d hBbig
      have hDR_pos : 0 < DR := by dsimp only [DR]; positivity
      have hmul : (8 * E2.card) * DR ≤ G.edgeSet.ncard * DR := by
        calc (8 * E2.card) * DR
            ≤ 8 * (HbigR.card * d) * DR := by gcongr
          _ = 8 * (HbigR.card * DR) * d := by ring
          _ ≤ 8 * (2 * (Mnat * d * G.edgeSet.ncard)) * d := by gcongr
          _ = G.edgeSet.ncard * DR := by dsimp [DR]; ring
      exact Nat.le_of_mul_le_mul_right hmul hDR_pos
    -- Bound E3: 8 * E3.card ≤ e(G)
    have hE3 : (8 : ℝ) * (E3.card : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
      let Bbad := B.filter (fun y => φ y ∈ BadLow)
      have hBbad : Bbad.card ≤ BadLow.card := by
        refine Finset.card_le_card_of_injOn φ ?_ (fun _ _ _ _ h => φ.injective h)
        intro y hy; exact (Finset.mem_filter.mp hy).2
      have hE3_le : E3.card ≤ BadLow.card * d := by
        have hle : E3.card ≤ ∑ y ∈ Bbad, G.degree y := by
          calc E3.card = ∑ y ∈ Bbad, (A.filter (fun x => G.Adj x y)).card := by
                have h1 : E3 = (A ×ˢ Bbad).filter (fun p => G.Adj p.1 p.2) := by
                  ext ⟨x, y⟩; simp only [E3, Eall, Bbad, Finset.mem_filter, Finset.mem_product]
                  tauto
                rw [h1, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
                refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_boole, Nat.cast_id]
            _ ≤ ∑ y ∈ Bbad, G.degree y := Finset.sum_le_sum fun y _ =>
                Finset.card_le_card fun x hx =>
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hx).2.symm
        calc E3.card ≤ ∑ y ∈ Bbad, G.degree y := hle
          _ = Bbad.card * d := by
              rw [Finset.sum_congr rfl fun y hy => hdegB y (Finset.mem_filter.mp hy).1,
                Finset.sum_const, smul_eq_mul]
          _ ≤ BadLow.card * d := Nat.mul_le_mul_right d hBbad
      have hVL_le : VL.card ≤ 2 * (Mnat * d * G.edgeSet.ncard) := by
        calc VL.card = ∑ _v ∈ VL, 1 := by simp
          _ ≤ ∑ v ∈ VL, H.degree v := Finset.sum_le_sum fun v hv =>
              (Finset.mem_filter.mp hv).2.1
          _ ≤ ∑ v : Fin N, H.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 * H.edgeSet.ncard := (two_mul_edgeSet_ncard_eq_sum_degree H).symm
          _ ≤ 2 * (Mnat * d * G.edgeSet.ncard) := Nat.mul_le_mul_left 2 hHe_le
      have hE3_r : (E3.card : ℝ) ≤ (BadLow.card : ℝ) * (d : ℝ) := by exact_mod_cast hE3_le
      have hVL_r : (VL.card : ℝ) ≤ 2 * (Mnat : ℝ) * (d : ℝ) * (G.edgeSet.ncard : ℝ) := by
        have h : (VL.card : ℝ) ≤ ((2 * (Mnat * d * G.edgeSet.ncard) : ℕ) : ℝ) := by
          exact_mod_cast hVL_le
        push_cast at h; linarith only [h]
      have hM_r : (Mnat : ℝ) ≤ (d : ℝ) := by exact_mod_cast hMnat_le_d
      have h32 : (32 : ℝ) ≤ (d : ℝ) ^ 5 := by
        have h32d : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 32 ≤ d by omega)
        exact le_trans h32d (le_self_pow₀ (by linarith only [h32d]) (by norm_num))
      have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hcoef : (8 : ℝ) * (2 / (d : ℝ) ^ 8 * (2 * (Mnat : ℝ) * (d : ℝ)) * (d : ℝ)) ≤ 1 := by
        have hrew : (8 : ℝ) * (2 / (d : ℝ) ^ 8 * (2 * (Mnat : ℝ) * (d : ℝ)) * (d : ℝ)) =
            32 * (Mnat : ℝ) * (d : ℝ) ^ 2 / (d : ℝ) ^ 8 := by ring
        rw [hrew, div_le_one (by positivity)]
        have h1 : 32 * (Mnat : ℝ) * (d : ℝ) ^ 2 ≤ 32 * (d : ℝ) ^ 3 := by
          have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
          nlinarith only [hM_r, hd2]
        have h2 : 32 * (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 8 := by
          have hd3 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
          have : (d : ℝ) ^ 8 = (d : ℝ) ^ 5 * (d : ℝ) ^ 3 := by ring
          nlinarith only [h32, hd3, this]
        linarith only [h1, h2]
      calc (8 : ℝ) * (E3.card : ℝ)
          ≤ 8 * ((BadLow.card : ℝ) * (d : ℝ)) := by linarith only [hE3_r]
        _ ≤ 8 * ((2 / (d : ℝ) ^ 8 * (VL.card : ℝ)) * (d : ℝ)) := by
            have hd0 : (0 : ℝ) ≤ (d : ℝ) := hd_r.le
            nlinarith only [hω_bad, hd0]
        _ ≤ 8 * ((2 / (d : ℝ) ^ 8 * (2 * (Mnat : ℝ) * (d : ℝ) * (G.edgeSet.ncard : ℝ))) *
              (d : ℝ)) := by
            have hfac : 0 ≤ 8 * (2 / (d : ℝ) ^ 8) * (d : ℝ) := by positivity
            have : (VL.card : ℝ) ≤ 2 * (Mnat : ℝ) * (d : ℝ) * (G.edgeSet.ncard : ℝ) := hVL_r
            nlinarith only [this, hfac]
        _ = (8 * (2 / (d : ℝ) ^ 8 * (2 * (Mnat : ℝ) * (d : ℝ)) * (d : ℝ))) *
              (G.edgeSet.ncard : ℝ) := by ring
        _ ≤ 1 * (G.edgeSet.ncard : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
        _ = (G.edgeSet.ncard : ℝ) := one_mul _
    -- Bound E4: 2 * E4.card ≤ e(G)
    have hE4 : 2 * E4.card ≤ G.edgeSet.ncard := by
      have hcard_E4 : E4.card = ∑ y ∈ B,
          (A.filter (fun x => G.Adj x y ∧ φ x ∈ VH ∧ φ y ∈ VL ∧ φ y ∉ BadLow ∧
            ¬isGood (φ x) (φ y))).card := by
        rw [Finset.card_eq_sum_ones]
        have hE4_eq : E4 = (A ×ˢ B).filter (fun p => G.Adj p.1 p.2 ∧ φ p.1 ∈ VH ∧
            φ p.2 ∈ VL ∧ φ p.2 ∉ BadLow ∧ ¬isGood (φ p.1) (φ p.2)) := by
          ext ⟨x, y⟩
          simp only [E4, Eall, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨⟨hx, hy⟩, hadj⟩, h1, h2, h3, h4⟩
            exact ⟨⟨hx, hy⟩, hadj, h1, h2, h3, h4⟩
          · rintro ⟨⟨hx, hy⟩, hadj, h1, h2, h3, h4⟩
            exact ⟨⟨⟨hx, hy⟩, hadj⟩, h1, h2, h3, h4⟩
        rw [hE4_eq, Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_boole, Nat.cast_id]
      have hper_y : ∀ y ∈ B,
          (A.filter (fun x => G.Adj x y ∧ φ x ∈ VH ∧ φ y ∈ VL ∧ φ y ∉ BadLow ∧
            ¬isGood (φ x) (φ y))).card ≤ d / 2 := by
        intro y _
        let Sy := A.filter (fun x => G.Adj x y ∧ φ x ∈ VH ∧ φ y ∈ VL ∧ φ y ∉ BadLow ∧
          ¬isGood (φ x) (φ y))
        change Sy.card ≤ d / 2
        by_cases hy_ok : φ y ∈ VL ∧ φ y ∉ BadLow
        · let My := Finset.univ.filter (fun e : ι =>
            (∃ u w, e.1 = s(u, w) ∧ H.Adj (φ y) u ∧ H.Adj (φ y) w) ∧ ω e = true)
          have hMy_lt : My.card < d / 4 := by
            have hnot := hy_ok.2
            simp only [BadLow, Finset.mem_filter, hy_ok.1, true_and, not_le] at hnot
            exact hnot
          have hSy_le : Sy.card ≤ 2 * My.card := by
            have h1 : Sy.card ≤ (My.biUnion (fun e : ι => e.1.toFinset)).card := by
              refine Finset.card_le_card_of_injOn φ ?_ (fun _ _ _ _ h => φ.injective h)
              intro x hx
              rcases (Finset.mem_filter.mp hx).2 with ⟨hGxy, _, _, _, hng⟩
              dsimp only [isGood] at hng
              push Not at hng
              rcases hng with ⟨w, hmem, hHyw, htrue⟩
              have hHyx : H.Adj (φ y) (φ x) := (φ.toHom.map_rel hGxy).1.symm
              refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨s(φ x, w), hmem⟩, ?_, ?_⟩)
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨φ x, w, rfl, hHyx, hHyw⟩, htrue⟩
              · exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left (φ x) w)
            calc Sy.card ≤ (My.biUnion (fun e : ι => e.1.toFinset)).card := h1
              _ ≤ ∑ e ∈ My, e.1.toFinset.card := Finset.card_biUnion_le
              _ ≤ ∑ _e ∈ My, 2 := Finset.sum_le_sum fun e _ => by
                  induction e.1 using Sym2.ind with
                  | _ a b =>
                    have hsub : s(a, b).toFinset ⊆ ({a, b} : Finset (Fin N)) := by
                      intro z hz
                      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz) with rfl | rfl <;> simp
                    exact (Finset.card_le_card hsub).trans
                      ((Finset.card_insert_le _ _).trans (by simp))
              _ = 2 * My.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        · have hempty : Sy = ∅ := by
            ext x; simp only [Sy, Finset.mem_filter, Finset.notMem_empty, iff_false]
            intro h; exact hy_ok ⟨h.2.2.2.1, h.2.2.2.2.1⟩
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      have hle_Bd : E4.card ≤ B.card * (d / 2) := by
        rw [hcard_E4]
        calc _ ≤ ∑ _y ∈ B, (d / 2) := Finset.sum_le_sum hper_y
          _ = B.card * (d / 2) := by simp
      calc 2 * E4.card ≤ 2 * (B.card * (d / 2)) := Nat.mul_le_mul_left 2 hle_Bd
        _ = B.card * (2 * (d / 2)) := by ring
        _ ≤ B.card * d := Nat.mul_le_mul_left B.card (by omega)
        _ = G.edgeSet.ncard := heG_eq_Bd.symm
    -- Combine the 4 bounds: e(G) ≤ (1/8 + 1/8 + 1/8 + 1/2) * e(G) = 7/8 * e(G)
    have hEall_r : (G.edgeSet.ncard : ℝ) ≤
        (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) := by
      have : G.edgeSet.ncard ≤ E1.card + E2.card + E3.card + E4.card := hEall_card ▸ hE_sum
      exact_mod_cast this
    have hE1_r : (8 : ℝ) * (E1.card : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast hE1
    have hE2_r : (8 : ℝ) * (E2.card : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast hE2
    have hE4_r : (2 : ℝ) * (E4.card : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast hE4
    have heG_r_pos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr heG_pos
    linarith only [hEall_r, hE1_r, hE2_r, hE3, hE4_r, heG_r_pos]

/-- Proposition 3.5: Strongly unbalanced bipartite graphs with `P ≥ d^200`, left degrees in
`[P, d^4 * P]`, and right degrees `= d` have size-Ramsey number exceeding `M * d * e(G)`. -/
theorem sizeRamsey_strongly_unbalanced_gt {M : ℝ} (_hM : 1 ≤ M) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d n P : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A B : Finset (Fin n)),
        d₀ ≤ d → d ^ 200 ≤ P → Disjoint A B → B.Nonempty →
        (∀ u v : Fin n, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
        (∀ x ∈ A, P ≤ G.degree x ∧ G.degree x ≤ d ^ 4 * P) →
        (∀ y ∈ B, G.degree y = d) →
        M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
  classical
  let Mnat : ℕ := max 1 (Nat.ceil M)
  let d₀ : ℕ := max (2 ^ 36) (max (Mnat ^ 2) (640 * 5 ^ 49 * Mnat))
  refine ⟨d₀, by dsimp [d₀]; omega, ?_⟩
  intro d n P G _ A B hd₀ hP hdisj hBne hbip hdegA hdegB
  have hd36 : 2 ^ 36 ≤ d := le_trans (le_max_left _ _) hd₀
  have hd_pos : 0 < d := by omega
  have hMnat_pos : 1 ≤ Mnat := le_max_left _ _
  have hM_le_Mnat : M ≤ (Mnat : ℝ) :=
    (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 1 (Nat.ceil M))
  have hMnat_sq : Mnat ^ 2 ≤ d :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd₀)
  have hMnat_c1 : 640 * 5 ^ 49 * Mnat ≤ d :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd₀)
  let Gheavy : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ u ∈ A ∧ v ∈ A ∧
        P / d ^ 12 ≤ (B.filter (fun y => G.Adj u y ∧ G.Adj v y)).card
      symm := ⟨fun u v ⟨hne, hu, hv, hc⟩ => by
        refine ⟨hne.symm, hv, hu, ?_⟩
        convert hc using 2; ext y; simp only [Finset.mem_filter]; tauto⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hheavy_deg : ∀ x : Fin n, Gheavy.degree x ≤ d ^ 17 := by
    intro x
    by_cases hx : x ∈ A
    · have hmul : Gheavy.degree x * (P / d ^ 12) ≤ G.degree x * d := by
        calc Gheavy.degree x * (P / d ^ 12)
            = ∑ _z ∈ Gheavy.neighborFinset x, (P / d ^ 12) := by
              rw [Finset.sum_const, smul_eq_mul]; rfl
          _ ≤ ∑ z ∈ Gheavy.neighborFinset x,
                (B.filter (fun y => G.Adj x y ∧ G.Adj z y)).card :=
              Finset.sum_le_sum fun z hz => ((SimpleGraph.mem_neighborFinset _ _ _).mp hz).2.2.2
          _ ≤ ∑ z : Fin n, ∑ y ∈ B, if G.Adj x y ∧ G.Adj z y then 1 else 0 :=
              (Finset.sum_le_sum fun z _ => by rw [Finset.sum_boole, Nat.cast_id]).trans
                (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
          _ = ∑ y ∈ B, if G.Adj x y then G.degree y else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hxy : G.Adj x y
              · simp only [hxy, true_and, ite_true, Finset.sum_boole, Nat.cast_id,
                  SimpleGraph.degree]
                congr 1; ext z; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
              · simp [hxy]
          _ ≤ ∑ y ∈ G.neighborFinset x, d := by
              rw [← Finset.sum_filter]
              calc ∑ y ∈ B.filter (G.Adj x), G.degree y
                  = ∑ _y ∈ B.filter (G.Adj x), d :=
                    Finset.sum_congr rfl fun y hy => hdegB y (Finset.mem_filter.mp hy).1
                _ ≤ ∑ _y ∈ G.neighborFinset x, d :=
                    Finset.sum_le_sum_of_subset fun y hy =>
                      (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hy).2
          _ = G.degree x * d := by rw [Finset.sum_const, smul_eq_mul]; rfl
      have hW_gt : d ^ 17 < P / d ^ 12 := by
        have hmul' : d ^ 188 * d ^ 12 ≤ P := by
          calc d ^ 188 * d ^ 12 = d ^ 200 := by ring
            _ ≤ P := hP
        have hge : d ^ 188 ≤ P / d ^ 12 := (Nat.le_div_iff_mul_le (by positivity)).mpr hmul'
        have hlt : d ^ 17 < d ^ 188 :=
          Nat.pow_lt_pow_right (show 1 < d by omega) (by norm_num)
        exact lt_of_lt_of_le hlt hge
      have hstrict : Gheavy.degree x * (P / d ^ 12) < (d ^ 17 + 1) * (P / d ^ 12) := by
        have hdiv := Nat.div_add_mod P (d ^ 12)
        have hmod := Nat.mod_lt P (show 0 < d ^ 12 by positivity)
        have hP_lt : P < (P / d ^ 12 + 1) * d ^ 12 := by nlinarith only [hdiv, hmod]
        calc Gheavy.degree x * (P / d ^ 12) ≤ G.degree x * d := hmul
          _ ≤ (d ^ 4 * P) * d := Nat.mul_le_mul_right d (hdegA x hx).2
          _ = d ^ 5 * P := by ring
          _ < d ^ 5 * ((P / d ^ 12 + 1) * d ^ 12) :=
              Nat.mul_lt_mul_of_pos_left hP_lt (by positivity)
          _ = d ^ 17 * (P / d ^ 12) + d ^ 17 := by ring
          _ < d ^ 17 * (P / d ^ 12) + (P / d ^ 12) := Nat.add_lt_add_left hW_gt _
          _ = (d ^ 17 + 1) * (P / d ^ 12) := by ring
      have hlt : Gheavy.degree x < d ^ 17 + 1 :=
        Nat.lt_of_mul_lt_mul_right hstrict
      omega
    · have h0 : Gheavy.degree x = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact hx ((SimpleGraph.mem_neighborFinset _ _ _).mp hz).2.1
      rw [h0]; exact Nat.zero_le _
  by_cases hconc : B.card < 2 * (B.filter (fun y =>
      ∃ x ∈ A, d / 4 ≤ ((insert x (Gheavy.neighborFinset x)).filter (G.Adj y)).card)).card
  · have hc1 := prop35_case_concentrated G A B hd36 hP hdisj hBne hbip hdegA hdegB Gheavy
      (fun _ _ h => ⟨h.2.1, h.2.2.1⟩) hheavy_deg hconc
    have hcoef : M * (d : ℝ) ≤ (7 : ℝ) / (640 * (5 : ℝ) ^ 49) * (d : ℝ) ^ 15 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hc_r : 640 * (5 : ℝ) ^ 49 * (Mnat : ℝ) ≤ (d : ℝ) := by exact_mod_cast hMnat_c1
      have hd14 : (d : ℝ) ≤ (d : ℝ) ^ 14 := le_self_pow₀ hd1 (by norm_num)
      have h1 : 640 * (5 : ℝ) ^ 49 * M ≤ (d : ℝ) ^ 14 := by nlinarith only [hc_r, hM_le_Mnat, hd14]
      have hpos : (0 : ℝ) < 640 * (5 : ℝ) ^ 49 := by positivity
      have h2 : M ≤ (7 : ℝ) / (640 * (5 : ℝ) ^ 49) * (d : ℝ) ^ 14 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        have hd14_pos : (0 : ℝ) < (d : ℝ) ^ 14 := by positivity
        nlinarith only [h1, hd14_pos]
      have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      calc M * (d : ℝ) ≤ ((7 : ℝ) / (640 * (5 : ℝ) ^ 49) * (d : ℝ) ^ 14) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hd_r_pos.le
        _ = (7 : ℝ) / (640 * (5 : ℝ) ^ 49) * (d : ℝ) ^ 15 := by ring
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)) hc1
  · push Not at hconc
    have hc2 := prop35_case_unconcentrated G A B hd36 hMnat_pos hMnat_sq hP hdisj hBne hbip hdegA
      hdegB Gheavy (fun _ _ => Iff.rfl) hconc
    have hc2_r : (Mnat : ℝ) * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
      exact_mod_cast hc2
    have hle : M * (d : ℝ) * (G.edgeSet.ncard : ℝ) ≤
        (Mnat : ℝ) * (d : ℝ) * (G.edgeSet.ncard : ℝ) := by
      have h0 : 0 ≤ (d : ℝ) * (G.edgeSet.ncard : ℝ) := by positivity
      nlinarith only [hM_le_Mnat, h0]
    exact lt_of_le_of_lt hle hc2_r

/- ## 4. Proposition 3.2 and Corollary 3.3: High-Degree Piece Normalization -/

/-- Helper: edge count of a subgraph induced on `S` kept on `Fin n` equals
`(inducedFin G S).edgeSet.ncard`. -/
private lemma subgraph_on_finset_edgeSet_ncard {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    ({ Adj := fun u v => G.Adj u v ∧ u ∈ S ∧ v ∈ S
       symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
       loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x h⟩ } : SimpleGraph (Fin n)).edgeSet.ncard =
      (inducedFin G S).edgeSet.ncard := by
  classical
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ u ∈ S ∧ v ∈ S
      symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x h⟩ }
  have h1 := two_mul_edgeSet_ncard_eq_sum_degree G'
  have h2 := two_mul_inducedFin_edgeSet_ncard G S
  have hsum : ∑ v : Fin n, G'.degree v = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [SimpleGraph.degree]
      congr 1; ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, G', hv, true_and]
      tauto
    · intro v _ hv
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact hv ((SimpleGraph.mem_neighborFinset G' v w).mp hw).2.1
  change G'.edgeSet.ncard = (inducedFin G S).edgeSet.ncard
  omega

/-- Step 4–5 of Proposition 3.2: random `q / 2^20`-subset sampling on the right part `B'` via the
symmetric Lovász Local Lemma, preserving left degrees within `[p / 2^27, 5 Λ p]` and edge count
within a `2^24` factor. -/
private lemma high_piece_lll_sample {q n p : ℕ} (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj]
    (A' B' : Finset (Fin n)) (hq : 2 ^ 30 ≤ q) (hp_ge209 : q ^ 209 ≤ p)
    {Λ : ℝ} (hΛ1 : 1 ≤ Λ) (hΛq : Λ ≤ (q : ℝ) ^ 2)
    (hA'B'_disj : Disjoint A' B')
    (hG'_bip : ∀ u v : Fin n, G'.Adj u v → (u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A'))
    (hG'_degA : ∀ x ∈ A', p / 8 ≤ G'.degree x)
    (hG'_degA_up : ∀ x ∈ A', (G'.degree x : ℝ) ≤ 4 * Λ * (p : ℝ))
    (hG'_degB : ∀ y ∈ B', q / 2 ^ 19 ≤ G'.degree y ∧ G'.degree y ≤ 2 * q) :
    ∃ (F : SimpleGraph (Fin n)) (_ : DecidableRel F.Adj),
      F ≤ G' ∧
      (∀ u v : Fin n, F.Adj u v → (u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A')) ∧
      (∀ y ∈ B', F.degree y = q / 2 ^ 20) ∧
      (∀ x ∈ A', p / 2 ^ 27 ≤ F.degree x ∧ (F.degree x : ℝ) ≤ 5 * Λ * (p : ℝ)) ∧
      G'.edgeSet.ncard ≤ 2 ^ 24 * F.edgeSet.ncard := by
  classical
  have hq_pos : 0 < q := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_ge209
  let t : ℕ := q / 2 ^ 20
  have ht_pos : 0 < t := by dsimp [t]; omega
  have ht_le_degB : ∀ y ∈ B', t ≤ G'.degree y := by
    intro y hy
    have h1 : t ≤ q / 2 ^ 19 := Nat.div_le_div_left (by norm_num) (by norm_num)
    exact h1.trans (hG'_degB y hy).1
  have hq_le_21t : q ≤ 2 ^ 21 * t := by dsimp [t]; omega
  let ι := { y : Fin n // y ∈ B' }
  let α (y : ι) := { T : Finset (Fin n) // T ∈ (G'.neighborFinset y.1).powersetCard t }
  have hα_ne : ∀ y : ι, Nonempty (α y) := by
    intro y
    rcases Finset.exists_subset_card_eq (ht_le_degB y.1 y.2) with ⟨T, hTsub, hTcard⟩
    exact ⟨⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩⟩⟩
  let Punif := uniformDist α
  let κ := { x : Fin n // x ∈ A' }
  let Sx (x : κ) : Finset ι := Finset.univ.filter (fun y : ι => G'.Adj x.1 y.1)
  let X (x : κ) (y : ι) (ω : ∀ z : ι, α z) : ℝ := if x.1 ∈ (ω y).1 then 1 else 0
  have hX_exp : ∀ (x : κ) (y : ι), y ∈ Sx x →
      expect Punif (X x y) = (t : ℝ) / (G'.degree y.1 : ℝ) := by
    intro x y hy
    have hadj : G'.Adj x.1 y.1 := (Finset.mem_filter.mp hy).2
    have hxmem : x.1 ∈ G'.neighborFinset y.1 :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
    let Good : Finset (α y) := Finset.univ.filter (fun T : α y => x.1 ∈ T.1)
    have hX_eq : X x y = fun ω => if ω y ∈ Good then (1 : ℝ) else 0 := by
      funext ω; simp [X, Good]
    rw [hX_eq, expect_indicator_eq_prob, prob_uniform_single (α := α) y Good]
    have hGood_card : Good.card =
        (((G'.neighborFinset y.1).powersetCard t).filter (fun T => x.1 ∈ T)).card := by
      refine Finset.card_bij (fun T _ => T.1) ?_ ?_ ?_
      · intro T hT; exact Finset.mem_filter.mpr ⟨T.2, (Finset.mem_filter.mp hT).2⟩
      · intro T₁ _ T₂ _ h; exact Subtype.ext h
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTp, hTx⟩
        exact ⟨⟨T, hTp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTx⟩, rfl⟩
    have hTot_card : Fintype.card (α y) = (G'.degree y.1).choose t := by
      rw [Fintype.card_coe, Finset.card_powersetCard]; rfl
    have hmul_nat : Good.card * G'.degree y.1 = t * (G'.degree y.1).choose t := by
      rw [hGood_card]
      exact card_powersetCard_mem_mul (G'.neighborFinset y.1) hxmem t
    have hdeg_pos : 0 < G'.degree y.1 := lt_of_lt_of_le ht_pos (ht_le_degB y.1 y.2)
    have hch_pos : 0 < (G'.degree y.1).choose t := Nat.choose_pos (ht_le_degB y.1 y.2)
    rw [hTot_card]
    have hmul_r : (Good.card : ℝ) * (G'.degree y.1 : ℝ) =
        (t : ℝ) * ((G'.degree y.1).choose t : ℝ) := by exact_mod_cast hmul_nat
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linarith only [hmul_r]
  let μ (x : κ) : ℝ := ∑ y ∈ Sx x, expect Punif (X x y)
  have hμ_ge : ∀ x : κ, (p : ℝ) / (2 : ℝ) ^ 26 ≤ μ x := by
    intro x
    have hSx_card : p / 8 ≤ (Sx x).card := by
      have h1 : (Sx x).card = G'.degree x.1 := by
        rw [SimpleGraph.degree]
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hy).2
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro y hy
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          have hyB' : y ∈ B' := by
            rcases hG'_bip x.1 y hadj with ⟨_, hyB⟩ | ⟨hxB, _⟩
            · exact hyB
            · exact absurd hxB (Finset.disjoint_left.mp hA'B'_disj x.2)
          exact ⟨⟨y, hyB'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      rw [h1]; exact hG'_degA x.1 x.2
    have hterm_ge : ∀ y ∈ Sx x, (1 : ℝ) / (2 : ℝ) ^ 22 ≤ expect Punif (X x y) := by
      intro y hy
      rw [hX_exp x y hy]
      have hdeg_le : (G'.degree y.1 : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (hG'_degB y.1 y.2).2
      have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ 21 * (t : ℝ) := by exact_mod_cast hq_le_21t
      have hdeg_pos : (0 : ℝ) < (G'.degree y.1 : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le ht_pos (ht_le_degB y.1 y.2))
      rw [div_le_div_iff₀ (by positivity) hdeg_pos]
      nlinarith only [hdeg_le, hq_le]
    have hp8 : (p : ℝ) ≤ 16 * ((p / 8 : ℕ) : ℝ) := by
      have hnat : p ≤ 16 * (p / 8) := by
        have h16 : 16 ≤ p := by
          have : 16 ≤ q ^ 209 := le_trans (by norm_num) (Nat.pow_le_pow_left hq 209)
          omega
        omega
      exact_mod_cast hnat
    calc (p : ℝ) / (2 : ℝ) ^ 26
        ≤ ((p / 8 : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 22) := by linarith only [hp8]
      _ ≤ ((Sx x).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 22) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSx_card) (by positivity)
      _ = ∑ _y ∈ Sx x, ((1 : ℝ) / (2 : ℝ) ^ 22) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Sx x, expect Punif (X x y) := Finset.sum_le_sum hterm_ge
  let Ax (x : κ) (ω : ∀ z : ι, α z) : Prop := ∑ y ∈ Sx x, X x y ω ≤ (1 / 2 : ℝ) * μ x
  have hdepA : ∀ x : κ, DependsOn (Sx x) (Ax x) := by
    intro x ω₁ ω₂ h
    dsimp only [Ax]
    have hsum : ∑ y ∈ Sx x, X x y ω₁ = ∑ y ∈ Sx x, X x y ω₂ :=
      Finset.sum_congr rfl fun y hy => by dsimp only [X]; rw [h y hy]
    rw [hsum]
  have hprobA : ∀ x : κ, prob Punif (Ax x) ≤ Real.exp (-(p : ℝ) / (2 : ℝ) ^ 29) := by
    intro x
    have hch := chernoff_lower_tail Punif (Sx x) (fun y => {y}) (X x)
      (fun y _ ω => by dsimp [X]; split_ifs <;> norm_num)
      (fun y _ ω => by dsimp [X]; split_ifs <;> norm_num)
      (fun y _ ω₁ ω₂ h => by dsimp [X]; rw [h y (Finset.mem_singleton_self y)])
      (fun y₁ _ y₂ _ hne => Finset.disjoint_singleton.mpr hne)
      (δ := 1 / 2) (by norm_num) (by norm_num)
    have heq_prob : prob Punif (Ax x) =
        prob Punif (fun ω => ∑ k ∈ Sx x, X x k ω ≤
          (1 - 1 / 2 : ℝ) * ∑ k ∈ Sx x, expect Punif (X x k)) :=
      prob_congr Punif fun ω => by
        dsimp only [Ax, μ]
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    rw [heq_prob]
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hμx := hμ_ge x
    dsimp only [μ] at hμx
    linarith only [hμx]
  let Dlll : ℕ := 8 * q ^ 3 * p
  have hDlll : ∀ x : κ,
      (Finset.univ.filter (fun x' : κ => x' ≠ x ∧ ¬Disjoint (Sx x) (Sx x'))).card ≤ Dlll := by
    intro x
    have hsub : Finset.univ.filter (fun x' : κ => x' ≠ x ∧ ¬Disjoint (Sx x) (Sx x')) ⊆
        (Sx x).biUnion (fun y => Finset.univ.filter (fun x' : κ => G'.Adj x'.1 y.1)) := by
      intro x' hx'
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx').2.2 with ⟨y, hy1, hy2⟩
      exact Finset.mem_biUnion.mpr ⟨y, hy1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy2).2⟩⟩
    have hSx_le : (Sx x).card ≤ 4 * q ^ 2 * p := by
      have h1 : ((Sx x).card : ℝ) ≤ (G'.degree x.1 : ℝ) := by
        have hnat : (Sx x).card ≤ G'.degree x.1 := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
          intro y hy
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hy).2
        exact_mod_cast hnat
      have h2 := hG'_degA_up x.1 x.2
      have h3 : 4 * Λ * (p : ℝ) ≤ 4 * (q : ℝ) ^ 2 * (p : ℝ) := by
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        nlinarith only [hΛq, hp0]
      have h4 : ((Sx x).card : ℝ) ≤ ((4 * q ^ 2 * p : ℕ) : ℝ) := by
        push_cast; linarith only [h1, h2, h3]
      exact_mod_cast h4
    calc (Finset.univ.filter (fun x' : κ => x' ≠ x ∧ ¬Disjoint (Sx x) (Sx x'))).card
        ≤ ((Sx x).biUnion (fun y => Finset.univ.filter (fun x' : κ => G'.Adj x'.1 y.1))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ Sx x, (Finset.univ.filter (fun x' : κ => G'.Adj x'.1 y.1)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Sx x, (2 * q) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hinj :
              (Finset.univ.filter (fun x' : κ => G'.Adj x'.1 y.1)).card ≤ G'.degree y.1 := by
            refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
            intro x' hx'
            exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hx').2.symm
          exact hinj.trans (hG'_degB y.1 y.2).2
      _ = (Sx x).card * (2 * q) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * q ^ 2 * p) * (2 * q) := Nat.mul_le_mul_right _ hSx_le
      _ = Dlll := by dsimp [Dlll]; ring
  have hlll_cond : Real.exp 1 * Real.exp (-(p : ℝ) / (2 : ℝ) ^ 29) * ((Dlll : ℝ) + 1) ≤ 1 := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hq3_le_p : (q : ℝ) ^ 3 ≤ (p : ℝ) := by
      have hnat : q ^ 3 ≤ p := (Nat.pow_le_pow_right hq_pos (by norm_num : 3 ≤ 209)).trans hp_ge209
      exact_mod_cast hnat
    have hD_le : (Dlll : ℝ) + 1 ≤ 9 * (p : ℝ) ^ 2 := by
      have hcast : (Dlll : ℝ) = 8 * (q : ℝ) ^ 3 * (p : ℝ) := by dsimp [Dlll]; push_cast; ring
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      rw [hcast]; nlinarith only [hq3_le_p, hp1]
    have hexp_ge : ((p : ℝ) / (2 : ℝ) ^ 31) ^ 4 ≤ Real.exp ((p : ℝ) / (2 : ℝ) ^ 29) := by
      calc ((p : ℝ) / (2 : ℝ) ^ 31) ^ 4
          ≤ (Real.exp ((p : ℝ) / (2 : ℝ) ^ 31)) ^ 4 :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp ((p : ℝ) / (2 : ℝ) ^ 31)]) 4
        _ = Real.exp (4 * ((p : ℝ) / (2 : ℝ) ^ 31)) := by
            rw [← Real.exp_nat_mul]; norm_cast
        _ = Real.exp ((p : ℝ) / (2 : ℝ) ^ 29) := by congr 1; ring
    have hp_ge2 : (27 : ℝ) * (2 : ℝ) ^ 124 ≤ (p : ℝ) ^ 2 := by
      have h1 : 27 * 2 ^ 124 ≤ (2 ^ 30) ^ 5 := by norm_num
      have h2 : (2 ^ 30) ^ 5 ≤ q ^ 5 := Nat.pow_le_pow_left hq 5
      have h3 : q ^ 5 ≤ q ^ 209 := Nat.pow_le_pow_right hq_pos (by norm_num)
      have h4 : 27 * 2 ^ 124 ≤ p := le_trans h1 (le_trans h2 (le_trans h3 hp_ge209))
      have h5 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
      have hnat : 27 * 2 ^ 124 ≤ p ^ 2 := le_trans h4 h5
      exact_mod_cast hnat
    have hnum_le : Real.exp 1 * ((Dlll : ℝ) + 1) ≤ Real.exp ((p : ℝ) / (2 : ℝ) ^ 29) := by
      have h1 : Real.exp 1 * ((Dlll : ℝ) + 1) ≤ 27 * (p : ℝ) ^ 2 := by
        nlinarith only [he3, hD_le, Real.exp_pos 1]
      have h2 : 27 * (p : ℝ) ^ 2 ≤ ((p : ℝ) / (2 : ℝ) ^ 31) ^ 4 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have hp2 : (0 : ℝ) ≤ (p : ℝ) ^ 2 := by positivity
        have hrew : (p : ℝ) ^ 4 = (p : ℝ) ^ 2 * (p : ℝ) ^ 2 := by ring
        have hpow : ((2 : ℝ) ^ 31) ^ 4 = (2 : ℝ) ^ 124 := by norm_num
        nlinarith only [hp_ge2, hp2, hrew, hpow]
      linarith only [h1, h2, hexp_ge]
    have hneg : Real.exp (-(p : ℝ) / (2 : ℝ) ^ 29) = (Real.exp ((p : ℝ) / (2 : ℝ) ^ 29))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [show Real.exp 1 * Real.exp (-(p : ℝ) / (2 : ℝ) ^ 29) * ((Dlll : ℝ) + 1) =
        Real.exp 1 * ((Dlll : ℝ) + 1) * Real.exp (-(p : ℝ) / (2 : ℝ) ^ 29) by ring, hneg,
      ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hnum_le
  obtain ⟨ω, havoid⟩ := symmetric_lll Punif Ax Sx hdepA hprobA hDlll hlll_cond
  let F : SimpleGraph (Fin n) :=
    { Adj := fun u v =>
        (∃ hv : v ∈ B', u ∈ (ω ⟨v, hv⟩).1) ∨ (∃ hu : u ∈ B', v ∈ (ω ⟨u, hu⟩).1)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨hx, hmem⟩ | ⟨hx, hmem⟩
        · have hsub := (Finset.mem_powersetCard.mp (ω ⟨x, hx⟩).2).1 hmem
          exact G'.loopless.irrefl x ((SimpleGraph.mem_neighborFinset _ _ _).mp hsub)
        · have hsub := (Finset.mem_powersetCard.mp (ω ⟨x, hx⟩).2).1 hmem
          exact G'.loopless.irrefl x ((SimpleGraph.mem_neighborFinset _ _ _).mp hsub)⟩ }
  have hFG' : F ≤ G' := by
    intro u v h
    rcases h with ⟨hv, hmem⟩ | ⟨hu, hmem⟩
    · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp
        ((Finset.mem_powersetCard.mp (ω ⟨v, hv⟩).2).1 hmem)).symm
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mp
        ((Finset.mem_powersetCard.mp (ω ⟨u, hu⟩).2).1 hmem)
  have hF_bip : ∀ u v : Fin n, F.Adj u v → (u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A') :=
    fun u v h => hG'_bip u v (hFG' h)
  have hF_degB : ∀ y ∈ B', F.degree y = t := by
    intro y hy
    have heq : F.neighborFinset y = (ω ⟨y, hy⟩).1 := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, F]
      constructor
      · rintro (⟨hx, hmem⟩ | ⟨hy', hmem⟩)
        · exfalso
          have hadj : G'.Adj x y := (SimpleGraph.mem_neighborFinset _ _ _).mp
            ((Finset.mem_powersetCard.mp (ω ⟨x, hx⟩).2).1 hmem)
          rcases hG'_bip x y hadj with ⟨hxA', _⟩ | ⟨_, hyA'⟩
          · exact Finset.disjoint_left.mp hA'B'_disj hxA' hx
          · exact Finset.disjoint_left.mp hA'B'_disj hyA' hy
        · exact hmem
      · intro hmem; exact Or.inr ⟨hy, hmem⟩
    rw [SimpleGraph.degree, heq]
    exact (Finset.mem_powersetCard.mp (ω ⟨y, hy⟩).2).2
  have hF_degA : ∀ x ∈ A', p / 2 ^ 27 ≤ F.degree x ∧ (F.degree x : ℝ) ≤ 5 * Λ * (p : ℝ) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hnot := havoid ⟨x, hx⟩
      dsimp only [Ax] at hnot
      push Not at hnot
      have hsum_eq : ∑ y ∈ Sx ⟨x, hx⟩, X ⟨x, hx⟩ y ω = (F.degree x : ℝ) := by
        dsimp only [X]
        rw [Finset.sum_boole]
        congr 1
        rw [SimpleGraph.degree]
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy
          rcases Finset.mem_filter.mp hy with ⟨_, hxmem⟩
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl ⟨y.2, hxmem⟩)
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro y hy
          have hFxy := (SimpleGraph.mem_neighborFinset F x y).mp hy
          have hyB' : y ∈ B' := by
            rcases hF_bip x y hFxy with ⟨_, hyB⟩ | ⟨hxB, _⟩
            · exact hyB
            · exact absurd hxB (Finset.disjoint_left.mp hA'B'_disj hx)
          have hG'xy : G'.Adj x y := hFG' hFxy
          have hxmem : x ∈ (ω ⟨y, hyB'⟩).1 := by
            rcases hFxy with ⟨_, hm⟩ | ⟨hxB, _⟩
            · exact hm
            · exact absurd hxB (Finset.disjoint_left.mp hA'B'_disj hx)
          exact ⟨⟨y, hyB'⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'xy⟩, hxmem⟩, rfl⟩
      have hμx := hμ_ge ⟨x, hx⟩
      have hgt : (p : ℝ) / (2 : ℝ) ^ 27 < (F.degree x : ℝ) := by linarith only [hnot, hsum_eq, hμx]
      have hdiv_le : ((p / 2 ^ 27 : ℕ) : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ 27 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self p (2 ^ 27)
      have hlt : ((p / 2 ^ 27 : ℕ) : ℝ) < (F.degree x : ℝ) := lt_of_le_of_lt hdiv_le hgt
      exact le_of_lt (by exact_mod_cast hlt)
    · have hleG' : (F.degree x : ℝ) ≤ (G'.degree x : ℝ) := by
        have hnat : F.degree x ≤ G'.degree x := Finset.card_le_card fun y hy =>
          (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (hFG' ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))
        exact_mod_cast hnat
      have h4 := hG'_degA_up x hx
      have hΛp : 0 ≤ Λ * (p : ℝ) := mul_nonneg (by linarith only [hΛ1]) (Nat.cast_nonneg p)
      linarith only [hleG', h4, hΛp]
  have hF_edges : G'.edgeSet.ncard ≤ 2 ^ 24 * F.edgeSet.ncard := by
    have hFeq : F.edgeSet.ncard = B'.card * t := by
      rw [bipartite_edgeSet_ncard_eq_sum_right F hA'B'_disj hF_bip,
        Finset.sum_congr rfl hF_degB, Finset.sum_const, smul_eq_mul]
    have hG'le : G'.edgeSet.ncard ≤ B'.card * (2 * q) := by
      rw [bipartite_edgeSet_ncard_eq_sum_right G' hA'B'_disj hG'_bip]
      calc ∑ y ∈ B', G'.degree y ≤ ∑ _y ∈ B', (2 * q) :=
            Finset.sum_le_sum fun y hy => (hG'_degB y hy).2
        _ = B'.card * (2 * q) := by simp
    calc G'.edgeSet.ncard ≤ B'.card * (2 * q) := hG'le
      _ ≤ B'.card * (2 * (2 ^ 21 * t)) := by gcongr
      _ = 2 ^ 22 * (B'.card * t) := by ring
      _ ≤ 2 ^ 24 * (B'.card * t) := by
          have : 2 ^ 22 ≤ 2 ^ 24 := by norm_num
          gcongr
      _ = 2 ^ 24 * F.edgeSet.ncard := by rw [hFeq]
  exact ⟨F, inferInstance, hFG', hF_bip, hF_degB, hF_degA, hF_edges⟩

/-- Proposition 3.2: Normalization of high-degree bipartite pieces under a size-Ramsey upper bound
`sizeRamsey G G ≤ Λ * e(G)` with `1 ≤ Λ ≤ q^2`. -/
theorem high_piece_normalization {q n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (hq : 2 ^ 30 ≤ q) (hdisj : Disjoint A B)
    (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hepos : 0 < G.edgeSet.ncard)
    (hdegB_le : ∀ y ∈ B, G.degree y ≤ 2 * q)
    (hdeg_min : ∀ v : Fin n, 0 < G.degree v → q / 2 ^ 16 ≤ G.degree v)
    (hdegA_min : ∀ x ∈ A, 0 < G.degree x → q ^ 209 ≤ G.degree x)
    {Λ : ℝ} (hΛ1 : 1 ≤ Λ) (hΛq : Λ ≤ (q : ℝ) ^ 2)
    (hram : (sizeRamsey G G : ℝ) ≤ Λ * (G.edgeSet.ncard : ℝ)) :
    ∃ (F : SimpleGraph (Fin n)) (_ : DecidableRel F.Adj) (A' B' : Finset (Fin n)) (p : ℕ),
      F ≤ G ∧ A' ⊆ A ∧ B' ⊆ B ∧ B'.Nonempty ∧ q ^ 209 ≤ p ∧
      (∀ u v : Fin n, F.Adj u v → (u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A')) ∧
      (∀ y ∈ B', F.degree y = q / 2 ^ 20) ∧
      (∀ x ∈ A', p / 2 ^ 27 ≤ F.degree x ∧ (F.degree x : ℝ) ≤ 5 * Λ * (p : ℝ)) ∧
      G.edgeSet.ncard ≤ 2 ^ 26 * F.edgeSet.ncard := by
  classical
  have hq_pos : 0 < q := by omega
  let Apos := A.filter (fun x => 0 < G.degree x)
  let Bpos := B.filter (fun y => 0 < G.degree y)
  have he_sumA : G.edgeSet.ncard = ∑ x ∈ Apos, G.degree x := by
    rw [bipartite_edgeSet_ncard_eq_sum_left G hdisj hbip]
    symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by
      by_cases h : 0 < G.degree x
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; omega
  have he_sumB : G.edgeSet.ncard = ∑ y ∈ Bpos, G.degree y := by
    rw [bipartite_edgeSet_ncard_eq_sum_right G hdisj hbip]
    symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => by
      by_cases h : 0 < G.degree y
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; omega
  -- Step 1: Edge-weighted median p of left degrees
  have hex_med : ∃ m : ℕ, G.edgeSet.ncard ≤
      2 * ∑ x ∈ Apos.filter (fun x => G.degree x ≤ m), G.degree x := by
    refine ⟨n, ?_⟩
    have hfilt : Apos.filter (fun x => G.degree x ≤ n) = Apos := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      exact (Finset.card_le_univ _).trans (by simp)
    rw [hfilt, ← he_sumA]; omega
  let p : ℕ := Nat.find hex_med
  have hp_le : G.edgeSet.ncard ≤ 2 * ∑ x ∈ Apos.filter (fun x => G.degree x ≤ p), G.degree x :=
    Nat.find_spec hex_med
  have hp_ge209 : q ^ 209 ≤ p := by
    by_contra hlt
    push Not at hlt
    have hemp : Apos.filter (fun x => G.degree x ≤ p) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, Apos]
      rintro ⟨hxA, hxpos⟩ hle
      have hge := hdegA_min x hxA hxpos
      omega
    rw [hemp, Finset.sum_empty, mul_zero] at hp_le
    omega
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_ge209
  have hp_ge_half : G.edgeSet.ncard ≤
      2 * ∑ x ∈ Apos.filter (fun x => p ≤ G.degree x), G.degree x := by
    have hlt_prev : 2 * ∑ x ∈ Apos.filter (fun x => G.degree x ≤ p - 1), G.degree x <
        G.edgeSet.ncard := by
      have hnot := Nat.find_min hex_med (show p - 1 < p by omega)
      omega
    have hsplit : (∑ x ∈ Apos.filter (fun x => p ≤ G.degree x), G.degree x) +
        (∑ x ∈ Apos.filter (fun x => ¬(p ≤ G.degree x)), G.degree x) = G.edgeSet.ncard := by
      rw [he_sumA]; exact Finset.sum_filter_add_sum_filter_not Apos _ _
    have heq : Apos.filter (fun x => ¬(p ≤ G.degree x)) =
        Apos.filter (fun x => G.degree x ≤ p - 1) := by
      ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
    rw [heq] at hsplit
    omega
  -- Step 2: Upper bound Δ(G) ≤ 4 * Λ * p via sizeRamsey_degree_edge_bound
  let Ale := Apos.filter (fun x => G.degree x ≤ p)
  let Gle : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ (u ∈ Ale ∨ v ∈ Ale)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x h⟩ }
  have hGle_le : Gle ≤ G := fun _ _ h => h.1
  have hGle_edges : Gle.edgeSet.ncard = ∑ x ∈ Ale, G.degree x := by
    have hbip_le : ∀ u v : Fin n, Gle.Adj u v → (u ∈ Ale ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ Ale) := by
      intro u v ⟨hG, hor⟩
      rcases hbip u v hG with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · rcases hor with hu | hv
        · exact Or.inl ⟨hu, hvB⟩
        · exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
            (Finset.disjoint_right.mp hdisj hvB)
      · rcases hor with hu | hv
        · exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
            (Finset.disjoint_right.mp hdisj huB)
        · exact Or.inr ⟨huB, hv⟩
    have hdisj_le : Disjoint Ale B := hdisj.mono_left fun x hx =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    rw [bipartite_edgeSet_ncard_eq_sum_left Gle hdisj_le hbip_le]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [SimpleGraph.degree, SimpleGraph.degree]
    congr 1; ext y
    simp only [SimpleGraph.mem_neighborFinset, Gle, hx, true_or, and_true]
  have hGle_deg : ∀ v : Fin n, Gle.degree v ≤ p := by
    intro v
    by_cases hvA : v ∈ Ale
    · calc Gle.degree v ≤ G.degree v := Finset.card_le_card fun w hw =>
            (SimpleGraph.mem_neighborFinset _ _ _).mpr
              ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).1
        _ ≤ p := (Finset.mem_filter.mp hvA).2
    · by_cases hvB : v ∈ B
      · have h2q_le_p : 2 * q ≤ p := by
          have h1 : 2 * q ≤ q ^ 209 := by
            have hq2 : 2 ≤ q := by omega
            have hpow : q * q ≤ q ^ 209 := by
              calc q * q = q ^ 2 := (sq q).symm
                _ ≤ q ^ 209 := Nat.pow_le_pow_right hq_pos (by norm_num)
            nlinarith only [hq2, hpow]
          omega
        calc Gle.degree v ≤ G.degree v := Finset.card_le_card fun w hw =>
              (SimpleGraph.mem_neighborFinset _ _ _).mpr
                ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).1
          _ ≤ 2 * q := hdegB_le v hvB
          _ ≤ p := h2q_le_p
      · have h0 : Gle.degree v = 0 := by
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases (SimpleGraph.mem_neighborFinset Gle v w).mp hw with ⟨hG, hvw⟩
          rcases hvw with hv | hw'
          · exact hvA hv
          · have hwA : w ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hw').1).1
            rcases hbip v w hG with ⟨_, hwB⟩ | ⟨hvB', _⟩
            · exact Finset.disjoint_left.mp hdisj hwA hwB
            · exact hvB hvB'
        rw [h0]; exact Nat.zero_le _
  have hG_maxdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ 4 * Λ * (p : ℝ) := by
    intro v
    have hbd := sizeRamsey_degree_edge_bound hGle_le ⟨v, le_rfl⟩ hGle_deg
    have hbd_r : (G.degree v : ℝ) * (Gle.edgeSet.ncard : ℝ) ≤
        2 * (p : ℝ) * (sizeRamsey G G : ℝ) := by exact_mod_cast hbd
    have hGle_pos : 0 < Gle.edgeSet.ncard := by rw [hGle_edges]; dsimp only [Ale]; omega
    have hGle_r_pos : (0 : ℝ) < (Gle.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr hGle_pos
    have he_le2 : (G.edgeSet.ncard : ℝ) ≤ 2 * (Gle.edgeSet.ncard : ℝ) := by
      rw [hGle_edges]; exact_mod_cast hp_le
    have hmul : (G.degree v : ℝ) * (Gle.edgeSet.ncard : ℝ) ≤
        (4 * Λ * (p : ℝ)) * (Gle.edgeSet.ncard : ℝ) := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hΛ0 : (0 : ℝ) ≤ Λ := by linarith only [hΛ1]
      calc (G.degree v : ℝ) * (Gle.edgeSet.ncard : ℝ)
          ≤ 2 * (p : ℝ) * (sizeRamsey G G : ℝ) := hbd_r
        _ ≤ 2 * (p : ℝ) * (Λ * (G.edgeSet.ncard : ℝ)) :=
            mul_le_mul_of_nonneg_left hram (by positivity)
        _ ≤ 2 * (p : ℝ) * (Λ * (2 * (Gle.edgeSet.ncard : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_le2 hΛ0) (by positivity)
        _ = (4 * Λ * (p : ℝ)) * (Gle.edgeSet.ncard : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hGle_r_pos
  -- Step 3: Retain edges at Age := {x ∈ Apos | p ≤ G.degree x}, then peel
  let Age := Apos.filter (fun x => p ≤ G.degree x)
  let Gge : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ ((u ∈ Age ∧ v ∈ Bpos) ∨ (u ∈ Bpos ∧ v ∈ Age))
      symm := ⟨fun _ _ ⟨h1, h2⟩ =>
        ⟨h1.symm, h2.elim (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨hb, ha⟩ => Or.inl ⟨ha, hb⟩)⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x h⟩ }
  have hAge_Bpos_disj : Disjoint Age Bpos :=
    hdisj.mono (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      (fun y hy => (Finset.mem_filter.mp hy).1)
  have hGge_edges : Gge.edgeSet.ncard = ∑ x ∈ Age, G.degree x := by
    rw [bipartite_edgeSet_ncard_eq_sum_left Gge hAge_Bpos_disj (fun _ _ h => h.2)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [SimpleGraph.degree, SimpleGraph.degree]
    congr 1; ext y
    simp only [SimpleGraph.mem_neighborFinset, Gge]
    constructor
    · exact fun h => h.1
    · intro hG
      refine ⟨hG, Or.inl ⟨hx, ?_⟩⟩
      have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hyB : y ∈ B := by
        rcases hbip x y hG with ⟨_, hyB⟩ | ⟨hxB, _⟩
        · exact hyB
        · exact absurd hxB (Finset.disjoint_left.mp hdisj hxA)
      exact Finset.mem_filter.mpr ⟨hyB, Finset.card_pos.mpr
        ⟨x, (SimpleGraph.mem_neighborFinset G y x).mpr hG.symm⟩⟩
  let S₀ := Age ∪ Bpos
  let w (v : Fin n) : ℕ := if v ∈ Age then p / 8 else q / 2 ^ 19
  obtain ⟨S, hSsub, hSdeg, hSedge⟩ := exists_weighted_peeled_core_nat Gge S₀ w
  have hS₀_edges : (inducedFin Gge S₀).edgeSet.ncard = Gge.edgeSet.ncard := by
    rw [← subgraph_on_finset_edgeSet_ncard Gge S₀]
    congr 2; ext u v
    simp only [Gge, S₀, Finset.mem_union]
    tauto
  have hloss : 4 * (∑ v ∈ S₀ \ S, (w v - 1)) ≤ G.edgeSet.ncard := by
    have hsub_sum : ∑ v ∈ S₀ \ S, (w v - 1) ≤ ∑ v ∈ S₀, w v :=
      (Finset.sum_le_sum fun v _ => Nat.sub_le (w v) 1).trans
        (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
    have hsplit_w : ∑ v ∈ S₀, w v = Age.card * (p / 8) + Bpos.card * (q / 2 ^ 19) := by
      dsimp only [S₀]
      rw [Finset.sum_union hAge_Bpos_disj]
      congr 1
      · calc ∑ v ∈ Age, w v = ∑ _v ∈ Age, (p / 8) :=
              Finset.sum_congr rfl fun v hv => ite_eq_left hv
          _ = Age.card * (p / 8) := by simp
      · calc ∑ v ∈ Bpos, w v = ∑ _v ∈ Bpos, (q / 2 ^ 19) :=
              Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.disjoint_right.mp hAge_Bpos_disj hv)
          _ = Bpos.card * (q / 2 ^ 19) := by simp
    have hL : 8 * (Age.card * (p / 8)) ≤ G.edgeSet.ncard := by
      calc 8 * (Age.card * (p / 8)) = Age.card * (8 * (p / 8)) := by ring
        _ ≤ Age.card * p := Nat.mul_le_mul_left _ (by omega)
        _ = ∑ _x ∈ Age, p := by simp
        _ ≤ ∑ x ∈ Age, G.degree x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x ∈ Apos, G.degree x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = G.edgeSet.ncard := he_sumA.symm
    have hR : 8 * (Bpos.card * (q / 2 ^ 19)) ≤ G.edgeSet.ncard := by
      have h8q : 8 * (q / 2 ^ 19) ≤ q / 2 ^ 16 := by
        have h1 : (8 * (q / 2 ^ 19)) * 2 ^ 16 ≤ q := by
          have : (q / 2 ^ 19) * 2 ^ 19 ≤ q := Nat.div_mul_le_self q (2 ^ 19)
          have hpow : (8 * (q / 2 ^ 19)) * 2 ^ 16 = (q / 2 ^ 19) * 2 ^ 19 := by ring
          rw [hpow]; exact this
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h1
      calc 8 * (Bpos.card * (q / 2 ^ 19)) = Bpos.card * (8 * (q / 2 ^ 19)) := by ring
        _ ≤ Bpos.card * (q / 2 ^ 16) := Nat.mul_le_mul_left _ h8q
        _ = ∑ _y ∈ Bpos, (q / 2 ^ 16) := by simp
        _ ≤ ∑ y ∈ Bpos, G.degree y := Finset.sum_le_sum fun y hy =>
            hdeg_min y (Finset.mem_filter.mp hy).2
        _ = G.edgeSet.ncard := he_sumB.symm
    omega
  let A' := S ∩ Age
  let B' := S ∩ Bpos
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v => Gge.Adj u v ∧ u ∈ S ∧ v ∈ S
      symm := ⟨fun _ _ ⟨h1, hu, hv⟩ => ⟨h1.symm, hv, hu⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ => Gge.loopless.irrefl x h⟩ }
  have hG'_edges : G'.edgeSet.ncard = (inducedFin Gge S).edgeSet.ncard :=
    subgraph_on_finset_edgeSet_ncard Gge S
  have hG'_ge_quarter : G.edgeSet.ncard ≤ 4 * G'.edgeSet.ncard := by
    rw [hG'_edges]
    rw [hS₀_edges, hGge_edges] at hSedge
    dsimp only [Age] at hSedge
    omega
  have hA'B'_disj : Disjoint A' B' :=
    hAge_Bpos_disj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hG'_bip : ∀ u v : Fin n, G'.Adj u v → (u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A') := by
    intro u v ⟨⟨_, hside⟩, huS, hvS⟩
    rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Finset.mem_inter.mpr ⟨huS, hu⟩, Finset.mem_inter.mpr ⟨hvS, hv⟩⟩
    · exact Or.inr ⟨Finset.mem_inter.mpr ⟨huS, hu⟩, Finset.mem_inter.mpr ⟨hvS, hv⟩⟩
  have hG'_le : G' ≤ G := fun _ _ h => h.1.1
  have hG'_degA : ∀ x ∈ A', p / 8 ≤ G'.degree x := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxS, hxAge⟩
    have h1 := hSdeg x hxS
    simp only [w, ite_eq_left hxAge] at h1
    have heq : S.filter (Gge.Adj x) = G'.neighborFinset x := by
      ext y; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, G', hxS, true_and]
      tauto
    rwa [heq] at h1
  have hG'_degB : ∀ y ∈ B', q / 2 ^ 19 ≤ G'.degree y ∧ G'.degree y ≤ 2 * q := by
    intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyS, hyBpos⟩
    refine ⟨?_, ?_⟩
    · have h1 := hSdeg y hyS
      simp only [w, ite_eq_right (Finset.disjoint_right.mp hAge_Bpos_disj hyBpos)] at h1
      have heq : S.filter (Gge.Adj y) = G'.neighborFinset y := by
        ext x; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, G', hyS, true_and]
        tauto
      rwa [heq] at h1
    · calc G'.degree y ≤ G.degree y := Finset.card_le_card fun x hx =>
            (SimpleGraph.mem_neighborFinset _ _ _).mpr
              (hG'_le ((SimpleGraph.mem_neighborFinset _ _ _).mp hx))
        _ ≤ 2 * q := hdegB_le y (Finset.mem_filter.mp hyBpos).1
  have hB'ne : B'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : G'.edgeSet.ncard = 0 := by
      rw [bipartite_edgeSet_ncard_eq_sum_right G' hA'B'_disj hG'_bip, hemp, Finset.sum_empty]
    omega
  -- Step 4–5: Random `q / 2^20`-subset sampling on `B'` via `high_piece_lll_sample`
  have hG'_degA_up : ∀ x ∈ A', (G'.degree x : ℝ) ≤ 4 * Λ * (p : ℝ) := by
    intro x _
    have hnat : G'.degree x ≤ G.degree x := Finset.card_le_card fun y hy =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hG'_le ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))
    exact le_trans (by exact_mod_cast hnat) (hG_maxdeg x)
  obtain ⟨F, hFdec, hFG', hF_bip, hF_degB, hF_degA, hF_edges'⟩ :=
    high_piece_lll_sample G' A' B' hq hp_ge209 hΛ1 hΛq
      hA'B'_disj hG'_bip hG'_degA hG'_degA_up hG'_degB
  have hF_edges : G.edgeSet.ncard ≤ 2 ^ 26 * F.edgeSet.ncard := by
    calc G.edgeSet.ncard ≤ 4 * G'.edgeSet.ncard := hG'_ge_quarter
      _ ≤ 4 * (2 ^ 24 * F.edgeSet.ncard) := Nat.mul_le_mul_left 4 hF_edges'
      _ = 2 ^ 26 * F.edgeSet.ncard := by ring
  exact ⟨F, hFdec, A', B', p, hFG'.trans hG'_le,
    fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).1).1,
    fun y hy => (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).1,
    hB'ne, hp_ge209, hF_bip, hF_degB, hF_degA, hF_edges⟩

/-- Corollary 3.3: High-degree bipartite pieces have size-Ramsey number at least `M * q * e(G)`. -/
theorem high_piece_sizeRamsey_gt {M : ℝ} (hM : 1 ≤ M) :
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧
      ∀ (q n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A B : Finset (Fin n)),
        q₀ ≤ q → Disjoint A B →
        (∀ u v : Fin n, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
        (∀ v : Fin n, 0 < G.degree v → q / 2 ^ 16 ≤ G.degree v) →
        (∀ y ∈ B, G.degree y ≤ 2 * q) →
        (∀ x ∈ A, 0 < G.degree x → q ^ 210 / 8 ≤ G.degree x) →
        M * (q : ℝ) * (G.edgeSet.ncard : ℝ) ≤ (sizeRamsey G G : ℝ) := by
  classical
  obtain ⟨d₀, hd₀_pos, hd₀_spec⟩ :=
    sizeRamsey_strongly_unbalanced_gt (M := (2 : ℝ) ^ 47 * M) (by nlinarith only [hM])
  let Mnat : ℕ := max 1 (Nat.ceil M)
  let q₀ : ℕ := max (2 ^ 40 * Mnat) (2 ^ 21 * d₀)
  refine ⟨q₀, by dsimp [q₀]; omega, ?_⟩
  intro q n G _ A B hq₀ hdisj hbip hdeg_min hdegB_le hdegA_min
  by_cases he0 : G.edgeSet.ncard = 0
  · rw [he0, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
  have hepos : 0 < G.edgeSet.ncard := Nat.pos_of_ne_zero he0
  by_contra hlt
  push Not at hlt
  have hMnat_ge : M ≤ (Mnat : ℝ) :=
    (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 1 (Nat.ceil M))
  have hMnat_pos : 1 ≤ Mnat := le_max_left _ _
  have hq30 : 2 ^ 30 ≤ q := by
    have h1 : 2 ^ 40 * Mnat ≤ q := le_trans (le_max_left _ _) hq₀
    have h2 : 2 ^ 30 ≤ 2 ^ 40 * Mnat := by nlinarith only [hMnat_pos]
    omega
  have hq_pos : 0 < q := by omega
  have hΛ1 : 1 ≤ M * (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    nlinarith only [hM, hq1]
  have hΛq : M * (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hMq : M ≤ (q : ℝ) := by
      have hnat : Mnat ≤ q := by
        have h1 : 2 ^ 40 * Mnat ≤ q := le_trans (le_max_left _ _) hq₀
        omega
      linarith only [hMnat_ge, (show (Mnat : ℝ) ≤ (q : ℝ) by exact_mod_cast hnat)]
    nlinarith only [hMq, (show (0 : ℝ) ≤ (q : ℝ) by positivity)]
  have hdegA209 : ∀ x ∈ A, 0 < G.degree x → q ^ 209 ≤ G.degree x := by
    intro x hx hpos
    have h1 : q ^ 209 ≤ q ^ 210 / 8 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have h8 : 8 ≤ q := by omega
      calc q ^ 209 * 8 ≤ q ^ 209 * q := Nat.mul_le_mul_left _ h8
        _ = q ^ 210 := by ring
    exact h1.trans (hdegA_min x hx hpos)
  obtain ⟨F, _, A', B', p, hFG, hA'A, hB'B, hB'ne, hp209, hFbip, hFdegB, hFdegA, hFedges⟩ :=
    high_piece_normalization G A B hq30 hdisj hbip hepos hdegB_le hdeg_min hdegA209
      hΛ1 hΛq (le_of_lt hlt)
  let t : ℕ := q / 2 ^ 20
  let P : ℕ := p / 2 ^ 27
  have ht_ge_d0 : d₀ ≤ t := by
    have h1 : 2 ^ 21 * d₀ ≤ q := le_trans (le_max_right _ _) hq₀
    dsimp [t]; omega
  have hq_le_21t : q ≤ 2 ^ 21 * t := by dsimp [t]; omega
  have hP_ge_t200 : t ^ 200 ≤ P := by
    have ht_le_q : t ≤ q := Nat.div_le_self q _
    have h1 : q ^ 200 * 2 ^ 27 ≤ q ^ 209 := by
      have h27 : 2 ^ 27 ≤ q ^ 9 := by
        have h3 : 2 ^ 3 ≤ q := by omega
        calc 2 ^ 27 = (2 ^ 3) ^ 9 := by norm_num
          _ ≤ q ^ 9 := Nat.pow_le_pow_left h3 9
      calc q ^ 200 * 2 ^ 27 ≤ q ^ 200 * q ^ 9 := Nat.mul_le_mul_left _ h27
        _ = q ^ 209 := by ring
    have h2 : q ^ 200 ≤ P := (Nat.le_div_iff_mul_le (by norm_num)).mpr (h1.trans hp209)
    exact (Nat.pow_le_pow_left ht_le_q 200).trans h2
  have h5M_le : ∀ x ∈ A', F.degree x ≤ t ^ 4 * P := by
    intro x hx
    have hdeg_r := (hFdegA x hx).2
    have hP_r : (p : ℝ) ≤ (2 : ℝ) ^ 28 * (P : ℝ) := by
      have hnat : p ≤ 2 ^ 28 * P := by
        have h28 : 2 ^ 28 ≤ p := le_trans (by norm_num)
          ((Nat.pow_le_pow_left hq30 209).trans hp209)
        dsimp [P]; omega
      exact_mod_cast hnat
    have hq_r : (q : ℝ) ≤ (2 : ℝ) ^ 21 * (t : ℝ) := by exact_mod_cast hq_le_21t
    have hcoef : 5 * M * (q : ℝ) * (2 : ℝ) ^ 112 ≤ (q : ℝ) ^ 4 := by
      have h1 : 2 ^ 40 * Mnat ≤ q := le_trans (le_max_left _ _) hq₀
      have h1r : (2 : ℝ) ^ 40 * M ≤ (q : ℝ) := by
        have h1r' : (2 : ℝ) ^ 40 * (Mnat : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
        nlinarith only [h1r', hMnat_ge]
      have hq3 : ((2 : ℝ) ^ 40 * M) ^ 3 ≤ (q : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1r 3
      have hM1 : M ≤ M ^ 3 := by
        have : M * 1 ≤ M * M := by nlinarith only [hM]
        nlinarith only [hM, this]
      have h112 : 5 * (2 : ℝ) ^ 112 ≤ ((2 : ℝ) ^ 40) ^ 3 := by norm_num
      have h3 : 5 * (2 : ℝ) ^ 112 * M ≤ (q : ℝ) ^ 3 := by
        calc 5 * (2 : ℝ) ^ 112 * M ≤ ((2 : ℝ) ^ 40) ^ 3 * M ^ 3 :=
              mul_le_mul h112 hM1 (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ 40 * M) ^ 3 := by ring
          _ ≤ (q : ℝ) ^ 3 := hq3
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
      calc 5 * M * (q : ℝ) * (2 : ℝ) ^ 112 = (5 * (2 : ℝ) ^ 112 * M) * (q : ℝ) := by ring
        _ ≤ (q : ℝ) ^ 3 * (q : ℝ) := mul_le_mul_of_nonneg_right h3 hq0
        _ = (q : ℝ) ^ 4 := by ring
    have hq4_le : (q : ℝ) ^ 4 ≤ (2 : ℝ) ^ 84 * (t : ℝ) ^ 4 := by
      calc (q : ℝ) ^ 4 ≤ ((2 : ℝ) ^ 21 * (t : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hq_r 4
        _ = (2 : ℝ) ^ 84 * (t : ℝ) ^ 4 := by ring
    have hupper : (F.degree x : ℝ) ≤ ((t ^ 4 * P : ℕ) : ℝ) := by
      push_cast
      have h1 : 5 * (M * (q : ℝ)) * (p : ℝ) * (2 : ℝ) ^ 84 ≤
          (q : ℝ) ^ 4 * (P : ℝ) := by
        calc 5 * (M * (q : ℝ)) * (p : ℝ) * (2 : ℝ) ^ 84
            ≤ 5 * (M * (q : ℝ)) * ((2 : ℝ) ^ 28 * (P : ℝ)) * (2 : ℝ) ^ 84 := by
              have hnn : 0 ≤ 5 * (M * (q : ℝ)) := by positivity
              nlinarith only [hP_r, hnn]
          _ = (5 * M * (q : ℝ) * (2 : ℝ) ^ 112) * (P : ℝ) := by ring
          _ ≤ (q : ℝ) ^ 4 * (P : ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg P)
      have h2 : (q : ℝ) ^ 4 * (P : ℝ) ≤ (2 : ℝ) ^ 84 * (t : ℝ) ^ 4 * (P : ℝ) := by
        have hP0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
        nlinarith only [hq4_le, hP0]
      linarith only [hdeg_r, h1, h2]
    exact_mod_cast hupper
  have hF_ram := hd₀_spec t n P F A' B' ht_ge_d0 hP_ge_t200 (hdisj.mono hA'A hB'B) hB'ne hFbip
    (fun x hx => ⟨(hFdegA x hx).1, h5M_le x hx⟩) hFdegB
  have hmono : (sizeRamsey F F : ℝ) ≤ (sizeRamsey G G : ℝ) := by
    exact_mod_cast sizeRamsey_mono_le hFG
  have hmul_le : M * (q : ℝ) * (G.edgeSet.ncard : ℝ) ≤
      (2 : ℝ) ^ 47 * M * (t : ℝ) * (F.edgeSet.ncard : ℝ) := by
    have hq_r : (q : ℝ) ≤ (2 : ℝ) ^ 21 * (t : ℝ) := by exact_mod_cast hq_le_21t
    have he_r : (G.edgeSet.ncard : ℝ) ≤ (2 : ℝ) ^ 26 * (F.edgeSet.ncard : ℝ) := by
      exact_mod_cast hFedges
    calc M * (q : ℝ) * (G.edgeSet.ncard : ℝ)
        ≤ M * ((2 : ℝ) ^ 21 * (t : ℝ)) * ((2 : ℝ) ^ 26 * (F.edgeSet.ncard : ℝ)) := by
          have h1 : M * (q : ℝ) ≤ M * ((2 : ℝ) ^ 21 * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hq_r (by linarith only [hM])
          exact mul_le_mul h1 he_r (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ 47 * M * (t : ℝ) * (F.edgeSet.ncard : ℝ) := by ring
  linarith only [hlt, hF_ram, hmono, hmul_le]

/- ## 5. Proposition 3.1 and Proposition 3.6: Polynomial Maximum-Degree Reduction -/

/-- Restrict a graph on `Fin n` to edges with both endpoints in `S`. -/
private def restrictToFinset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x h⟩

private lemma restrictToFinset_edgeSet_ncard {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    (restrictToFinset G S).edgeSet.ncard = (inducedFin G S).edgeSet.ncard :=
  subgraph_on_finset_edgeSet_ncard G S

/-- Restrict a graph on `Fin n` to edges crossing between `A` and `B`. -/
private def restrictBipartite {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm := ⟨fun _ _ ⟨h1, h2⟩ =>
    ⟨h1.symm, h2.elim (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨hb, ha⟩ => Or.inl ⟨ha, hb⟩)⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x h⟩

private lemma inducedFin_restrictBipartite_edgeSet_ncard {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A B : Finset (Fin n)) :
    (inducedFin (restrictBipartite G A B) (A ∪ B)).edgeSet.ncard =
      (restrictBipartite G A B).edgeSet.ncard := by
  classical
  rw [← restrictToFinset_edgeSet_ncard]
  congr 2
  ext u v
  simp only [restrictToFinset, restrictBipartite, Finset.mem_union]
  tauto

/-- Per-band bound in Proposition 3.1: split a peeled dyadic band graph `H ≤ G` at `q ^ 210`,
peel both pieces, and bound `e(H)` via the low-piece and high-piece size-Ramsey hypotheses. -/
private lemma dyadic_band_bound {q n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (L' R' : Finset (Fin n)) (hq_ge16 : 2 ^ 16 ≤ q) (hLR'_disj : Disjoint L' R')
    (hH_bip : ∀ u v : Fin n, H.Adj u v → (u ∈ L' ∧ v ∈ R') ∨ (u ∈ R' ∧ v ∈ L'))
    (hH_le_G : H ≤ G)
    (hH_deg_ge : ∀ v ∈ L' ∪ R', q / 128 ≤ H.degree v)
    (hH_degR_le : ∀ y ∈ R', H.degree y ≤ 2 * q)
    {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hlow_q : ∀ (m : ℕ) (K : SimpleGraph (Fin m)) [DecidableRel K.Adj],
      0 < m → (∀ v : Fin m, q / 2 ^ 16 ≤ K.degree v) → (∀ v : Fin m, K.degree v ≤ q ^ 210) →
      M₁ * (q : ℝ) * (K.edgeSet.ncard : ℝ) < (sizeRamsey K K : ℝ))
    (hhigh_q : ∀ (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (A B : Finset (Fin n)),
      Disjoint A B → (∀ u v : Fin n, K.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      (∀ v : Fin n, 0 < K.degree v → q / 2 ^ 16 ≤ K.degree v) →
      (∀ y ∈ B, K.degree y ≤ 2 * q) →
      (∀ x ∈ A, 0 < K.degree x → q ^ 210 / 8 ≤ K.degree x) →
      M₁ * (q : ℝ) * (K.edgeSet.ncard : ℝ) ≤ (sizeRamsey K K : ℝ)) :
    (H.edgeSet.ncard : ℝ) ≤
      (256 : ℝ) / 223 * (2 * (sizeRamsey G G : ℝ) / (M₁ * (q : ℝ))) := by
  classical
  have hq_pos : 0 < q := by omega
  have hR'_card : R'.card * (q / 128) ≤ H.edgeSet.ncard := by
    rw [bipartite_edgeSet_ncard_eq_sum_right H hLR'_disj hH_bip]
    calc R'.card * (q / 128) = ∑ _y ∈ R', (q / 128) := by simp
      _ ≤ ∑ y ∈ R', H.degree y :=
          Finset.sum_le_sum fun y hy => hH_deg_ge y (Finset.mem_union_right _ hy)
  let Llo := L'.filter (fun x => H.degree x ≤ q ^ 210)
  let Lhi := L'.filter (fun x => q ^ 210 < H.degree x)
  let Hlo := restrictBipartite H Llo R'
  let Hhi := restrictBipartite H Lhi R'
  have hLlo_disj : Disjoint Llo R' := hLR'_disj.mono_left (Finset.filter_subset _ _)
  have hLhi_disj : Disjoint Lhi R' := hLR'_disj.mono_left (Finset.filter_subset _ _)
  have hHlo_edges : Hlo.edgeSet.ncard = ∑ x ∈ Llo, H.degree x := by
    rw [bipartite_edgeSet_ncard_eq_sum_left Hlo hLlo_disj (fun _ _ h => h.2)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [SimpleGraph.degree, SimpleGraph.degree]; congr 1; ext y
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    dsimp only [Hlo, restrictBipartite]
    refine ⟨fun h => h.1, fun h => ⟨h, Or.inl ⟨hx, ?_⟩⟩⟩
    rcases hH_bip x y h with ⟨_, hy⟩ | ⟨hxR, _⟩
    · exact hy
    · exact absurd hxR (Finset.disjoint_left.mp hLlo_disj hx)
  have hHhi_edges : Hhi.edgeSet.ncard = ∑ x ∈ Lhi, H.degree x := by
    rw [bipartite_edgeSet_ncard_eq_sum_left Hhi hLhi_disj (fun _ _ h => h.2)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [SimpleGraph.degree, SimpleGraph.degree]; congr 1; ext y
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    dsimp only [Hhi, restrictBipartite]
    refine ⟨fun h => h.1, fun h => ⟨h, Or.inl ⟨hx, ?_⟩⟩⟩
    rcases hH_bip x y h with ⟨_, hy⟩ | ⟨hxR, _⟩
    · exact hy
    · exact absurd hxR (Finset.disjoint_left.mp hLhi_disj hx)
  have hsplit_e : Hlo.edgeSet.ncard + Hhi.edgeSet.ncard = H.edgeSet.ncard := by
    rw [hHlo_edges, hHhi_edges, bipartite_edgeSet_ncard_eq_sum_left H hLR'_disj hH_bip]
    have h1 := Finset.sum_filter_add_sum_filter_not L' (fun x => H.degree x ≤ q ^ 210)
      (fun x => H.degree x)
    have heq : L'.filter (fun x => ¬(H.degree x ≤ q ^ 210)) = Lhi := by
      ext x; simp only [Lhi, Finset.mem_filter]; exact and_congr_right fun _ => by omega
    rwa [heq] at h1
  let wlo (v : Fin n) : ℕ := if v ∈ Llo then H.degree v / 8 else q / 2 ^ 16
  let whi (v : Fin n) : ℕ := if v ∈ Lhi then H.degree v / 8 else q / 2 ^ 16
  obtain ⟨Slo, hSlo_sub, hSlo_deg, hSlo_edge⟩ :=
    exists_weighted_peeled_core_nat Hlo (Llo ∪ R') wlo
  obtain ⟨Shi, hShi_sub, hShi_deg, hShi_edge⟩ :=
    exists_weighted_peeled_core_nat Hhi (Lhi ∪ R') whi
  let Plo := restrictToFinset Hlo Slo
  let Phi := restrictToFinset Hhi Shi
  have hPlo_edges : Plo.edgeSet.ncard = (inducedFin Hlo Slo).edgeSet.ncard :=
    restrictToFinset_edgeSet_ncard Hlo Slo
  have hPhi_edges : Phi.edgeSet.ncard = (inducedFin Hhi Shi).edgeSet.ncard :=
    restrictToFinset_edgeSet_ncard Hhi Shi
  have hHlo_S0 : (inducedFin Hlo (Llo ∪ R')).edgeSet.ncard = Hlo.edgeSet.ncard :=
    inducedFin_restrictBipartite_edgeSet_ncard H Llo R'
  have hHhi_S0 : (inducedFin Hhi (Lhi ∪ R')).edgeSet.ncard = Hhi.edgeSet.ncard :=
    inducedFin_restrictBipartite_edgeSet_ncard H Lhi R'
  have h223 : 223 * H.edgeSet.ncard ≤ 256 * (Plo.edgeSet.ncard + Phi.edgeSet.ncard) := by
    have hloss_lo : ∑ v ∈ (Llo ∪ R') \ Slo, (wlo v - 1) ≤
        (∑ x ∈ Llo, H.degree x / 8) + R'.card * (q / 2 ^ 16) := by
      calc ∑ v ∈ (Llo ∪ R') \ Slo, (wlo v - 1)
          ≤ ∑ v ∈ Llo ∪ R', wlo v :=
            (Finset.sum_le_sum fun _ _ => Nat.sub_le _ 1).trans
              (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
        _ = (∑ v ∈ Llo, wlo v) + ∑ v ∈ R', wlo v := Finset.sum_union hLlo_disj
        _ = (∑ x ∈ Llo, H.degree x / 8) + R'.card * (q / 2 ^ 16) := by
            congr 1
            · exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
            · rw [Finset.sum_congr rfl fun y hy =>
                ite_eq_right (Finset.disjoint_right.mp hLlo_disj hy)]
              simp
    have hloss_hi : ∑ v ∈ (Lhi ∪ R') \ Shi, (whi v - 1) ≤
        (∑ x ∈ Lhi, H.degree x / 8) + R'.card * (q / 2 ^ 16) := by
      calc ∑ v ∈ (Lhi ∪ R') \ Shi, (whi v - 1)
          ≤ ∑ v ∈ Lhi ∪ R', whi v :=
            (Finset.sum_le_sum fun _ _ => Nat.sub_le _ 1).trans
              (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
        _ = (∑ v ∈ Lhi, whi v) + ∑ v ∈ R', whi v := Finset.sum_union hLhi_disj
        _ = (∑ x ∈ Lhi, H.degree x / 8) + R'.card * (q / 2 ^ 16) := by
            congr 1
            · exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
            · rw [Finset.sum_congr rfl fun y hy =>
                ite_eq_right (Finset.disjoint_right.mp hLhi_disj hy)]
              simp
    have hL_tot : 8 * ((∑ x ∈ Llo, H.degree x / 8) + (∑ x ∈ Lhi, H.degree x / 8)) ≤
        H.edgeSet.ncard := by
      have h1 : 8 * ∑ x ∈ Llo, H.degree x / 8 ≤ ∑ x ∈ Llo, H.degree x := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
      have h2 : 8 * ∑ x ∈ Lhi, H.degree x / 8 ≤ ∑ x ∈ Lhi, H.degree x := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
      omega
    have hR_tot : 256 * (2 * (R'.card * (q / 2 ^ 16))) ≤ H.edgeSet.ncard := by
      have hdiv : 512 * (q / 2 ^ 16) ≤ q / 128 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        have : (q / 2 ^ 16) * 2 ^ 16 ≤ q := Nat.div_mul_le_self q (2 ^ 16)
        have hrew : 512 * (q / 2 ^ 16) * 128 = (q / 2 ^ 16) * 2 ^ 16 := by ring
        rw [hrew]; exact this
      calc 256 * (2 * (R'.card * (q / 2 ^ 16))) = R'.card * (512 * (q / 2 ^ 16)) := by ring
        _ ≤ R'.card * (q / 128) := Nat.mul_le_mul_left _ hdiv
        _ ≤ H.edgeSet.ncard := hR'_card
    rw [hHlo_S0, ← hPlo_edges] at hSlo_edge
    rw [hHhi_S0, ← hPhi_edges] at hShi_edge
    omega
  have hPlo_ram : M₁ * (q : ℝ) * (Plo.edgeSet.ncard : ℝ) ≤ (sizeRamsey G G : ℝ) := by
    by_cases hSlo_ne : Slo.Nonempty
    · let Glo := inducedFin Plo Slo
      have hGlo_edges : Glo.edgeSet.ncard = Plo.edgeSet.ncard := by
        rw [← restrictToFinset_edgeSet_ncard Plo Slo]
        congr 2; ext u v; simp only [Plo, restrictToFinset]; tauto
      have hGlo_min : ∀ i : Fin Slo.card, q / 2 ^ 16 ≤ Glo.degree i := by
        intro i
        rw [inducedFin_degree_eq Plo Slo i]
        let v := Slo.orderEmbOfFin rfl i
        have hv : v ∈ Slo := Finset.orderEmbOfFin_mem Slo rfl i
        have h1 := hSlo_deg v hv
        have heq : Slo.filter (Hlo.Adj v) = Slo.filter (Plo.Adj v) := by
          ext w; simp only [Finset.mem_filter, Plo, restrictToFinset, hv, true_and]; tauto
        rw [← heq]
        by_cases hvL : v ∈ Llo
        · simp only [wlo, ite_eq_left hvL] at h1
          have hdeg_ge : q / 128 ≤ H.degree v :=
            hH_deg_ge v (Finset.mem_union_left _ (Finset.mem_filter.mp hvL).1)
          have hdiv : q / 2 ^ 16 ≤ H.degree v / 8 := by
            have h2 : q / 2 ^ 16 ≤ (q / 128) / 8 := by
              rw [Nat.div_div_eq_div_mul]
              exact Nat.div_le_div_left (by norm_num) (by norm_num)
            exact h2.trans (Nat.div_le_div_right hdeg_ge)
          exact hdiv.trans h1
        · simpa only [wlo, ite_eq_right hvL] using h1
      have hGlo_max : ∀ i : Fin Slo.card, Glo.degree i ≤ q ^ 210 := by
        intro i
        rw [inducedFin_degree_eq Plo Slo i]
        let v := Slo.orderEmbOfFin rfl i
        have hv : v ∈ Slo := Finset.orderEmbOfFin_mem Slo rfl i
        have hle_H : (Slo.filter (Plo.Adj v)).card ≤ H.degree v :=
          Finset.card_le_card fun w hw =>
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2.1.1
        rcases Finset.mem_union.mp (hSlo_sub hv) with hvL | hvR
        · exact hle_H.trans (Finset.mem_filter.mp hvL).2
        · have hvG : H.degree v ≤ 2 * q := hH_degR_le v hvR
          have h2q : 2 * q ≤ q ^ 210 := by
            have hq2 : 2 ≤ q := by omega
            have hpow : q * q ≤ q ^ 210 := by
              calc q * q = q ^ 2 := (sq q).symm
                _ ≤ q ^ 210 := Nat.pow_le_pow_right hq_pos (by norm_num)
            nlinarith only [hq2, hpow]
          exact hle_H.trans (hvG.trans h2q)
      have hlow_app := hlow_q Slo.card Glo (Finset.card_pos.mpr hSlo_ne) hGlo_min hGlo_max
      have hmono1 : sizeRamsey Glo Glo ≤ sizeRamsey Plo Plo :=
        sizeRamsey_mono_isContained (inducedFin_isContained Plo Slo)
      have hmono2 : sizeRamsey Plo Plo ≤ sizeRamsey G G :=
        sizeRamsey_mono_le (fun _ _ h => hH_le_G h.1.1)
      have hmono_r : (sizeRamsey Glo Glo : ℝ) ≤ (sizeRamsey G G : ℝ) := by
        exact_mod_cast (hmono1.trans hmono2)
      rw [hGlo_edges] at hlow_app
      linarith only [hlow_app, hmono_r]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSlo_ne
      have h0 : Plo.edgeSet.ncard = 0 := by
        rw [hPlo_edges, hSlo_ne]
        have h2 := two_mul_inducedFin_edgeSet_ncard Hlo ∅
        rw [Finset.sum_empty] at h2
        omega
      rw [h0, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
  have hPhi_ram : M₁ * (q : ℝ) * (Phi.edgeSet.ncard : ℝ) ≤ (sizeRamsey G G : ℝ) := by
    have hPhi_bip : ∀ u v : Fin n, Phi.Adj u v →
        (u ∈ Lhi ∧ v ∈ R') ∨ (u ∈ R' ∧ v ∈ Lhi) := fun _ _ h => h.1.2
    have hPhi_min : ∀ v : Fin n, 0 < Phi.degree v → q / 2 ^ 16 ≤ Phi.degree v := by
      intro v hpos
      rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
      have hv : v ∈ Shi := ((SimpleGraph.mem_neighborFinset Phi v w).mp hw).2.1
      have h1 := hShi_deg v hv
      have heq : Shi.filter (Hhi.Adj v) = Phi.neighborFinset v := by
        ext z
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        dsimp only [Phi, restrictToFinset]
        simp only [hv, true_and]
        tauto
      rw [heq] at h1
      by_cases hvL : v ∈ Lhi
      · simp only [whi, ite_eq_left hvL] at h1
        have hdeg_ge : q / 128 ≤ H.degree v :=
          hH_deg_ge v (Finset.mem_union_left _ (Finset.mem_filter.mp hvL).1)
        have hdiv : q / 2 ^ 16 ≤ H.degree v / 8 := by
          have h2 : q / 2 ^ 16 ≤ (q / 128) / 8 := by
            rw [Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_left (by norm_num) (by norm_num)
          exact h2.trans (Nat.div_le_div_right hdeg_ge)
        exact hdiv.trans h1
      · simp only [whi, ite_eq_right hvL] at h1
        exact h1
    have hPhi_degR : ∀ y ∈ R', Phi.degree y ≤ 2 * q := by
      intro y hy
      have hleH : Phi.degree y ≤ H.degree y := Finset.card_le_card fun w hw =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).1.1
      exact hleH.trans (hH_degR_le y hy)
    have hPhi_degL : ∀ x ∈ Lhi, 0 < Phi.degree x → q ^ 210 / 8 ≤ Phi.degree x := by
      intro x hx hpos
      rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
      have hxS : x ∈ Shi := ((SimpleGraph.mem_neighborFinset Phi x w).mp hw).2.1
      have h1 := hShi_deg x hxS
      have heq : Shi.filter (Hhi.Adj x) = Phi.neighborFinset x := by
        ext z
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        dsimp only [Phi, restrictToFinset]
        simp only [hxS, true_and]
        tauto
      rw [heq] at h1
      simp only [whi, ite_eq_left hx] at h1
      have hgt := (Finset.mem_filter.mp hx).2
      exact (Nat.div_le_div_right (le_of_lt hgt)).trans h1
    have hcor := hhigh_q Phi Lhi R' hLhi_disj hPhi_bip hPhi_min hPhi_degR hPhi_degL
    have hPhi_le : Phi ≤ G := fun _ _ h => hH_le_G h.1.1
    have hmono : (sizeRamsey Phi Phi : ℝ) ≤ (sizeRamsey G G : ℝ) := by
      exact_mod_cast sizeRamsey_mono_le hPhi_le
    exact hcor.trans hmono
  have hM1q_pos : (0 : ℝ) < M₁ * (q : ℝ) := by positivity
  have hsum_P : (Plo.edgeSet.ncard : ℝ) + (Phi.edgeSet.ncard : ℝ) ≤
      2 * (sizeRamsey G G : ℝ) / (M₁ * (q : ℝ)) := by
    rw [le_div_iff₀ hM1q_pos]
    linarith only [hPlo_ram, hPhi_ram]
  have h223_r : (223 : ℝ) * (H.edgeSet.ncard : ℝ) ≤
      256 * ((Plo.edgeSet.ncard : ℝ) + (Phi.edgeSet.ncard : ℝ)) := by exact_mod_cast h223
  linarith only [h223_r, hsum_P]

/-- Proposition 3.1: Dyadic minimum-degree reduction from polynomial-degree low pieces and
high-degree bipartite pieces (handled by Corollary 3.3). -/
theorem dyadic_min_degree_reduction
    (hlow : ∀ M : ℝ, 1 ≤ M → ∃ q₀ : ℕ, 1 ≤ q₀ ∧
      ∀ (q n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        q₀ ≤ q → 0 < n → (∀ v : Fin n, q / 2 ^ 16 ≤ G.degree v) →
        (∀ v : Fin n, G.degree v ≤ q ^ 210) →
        M * (q : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ))
    {M : ℝ} (hM : 1 ≤ M) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n → (∀ v : Fin n, d ≤ G.degree v) →
        M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
  classical
  let M₁ : ℝ := 128 * M
  have hM₁ : 1 ≤ M₁ := by dsimp [M₁]; linarith only [hM]
  obtain ⟨q₁, _, hq₁⟩ := hlow M₁ hM₁
  obtain ⟨q₂, _, hq₂⟩ := high_piece_sizeRamsey_gt hM₁
  let d₀ : ℕ := max (2 ^ 17) (2 * max q₁ q₂)
  refine ⟨d₀, by dsimp [d₀]; omega, ?_⟩
  intro d n G _ hd₀ hn hmin
  have hd_ge17 : 2 ^ 17 ≤ d := le_trans (le_max_left _ _) hd₀
  have hd_pos : 0 < d := by omega
  have heG_pos : 0 < G.edgeSet.ncard := by
    have h1 := minDeg_mul_card_le_two_mul_edges G hmin
    have hdn : 0 < d * n := Nat.mul_pos hd_pos hn
    omega
  -- Step 1: Oriented bipartite subgraph retaining ≥ e(G)/4 edges
  obtain ⟨L, R, G₁, hLR_disj, hG₁_le, hG₁_bip, hG₁_orient, hG₁_quarter⟩ :=
    exists_oriented_bipartite_ge_quarter G
  let j₀ : ℕ := Nat.log 2 d
  let Jmax : ℕ := Nat.log 2 n + 1
  let Band := Finset.Ico j₀ Jmax
  have hd_lt_2j0 : d < 2 * 2 ^ j₀ := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
    have heq : 2 ^ (j₀ + 1) = 2 * 2 ^ j₀ := by ring
    rwa [heq] at h
  have hqj_ge : ∀ j ∈ Band, max q₁ q₂ ≤ 2 ^ j ∧ 2 ^ 16 ≤ 2 ^ j := by
    intro j hj
    have hj0 : j₀ ≤ j := (Finset.mem_Ico.mp hj).1
    have hpow_le : 2 ^ j₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj0
    have h2j0_ge : d / 2 < 2 ^ j₀ := by omega
    have h1 : max q₁ q₂ ≤ 2 ^ j₀ := by
      have : 2 * max q₁ q₂ ≤ d := le_trans (le_max_right _ _) hd₀
      omega
    have h2 : 2 ^ 16 ≤ 2 ^ j₀ := by omega
    exact ⟨h1.trans hpow_le, h2.trans hpow_le⟩
  -- Step 2: Partition R by original degree into dyadic bands
  let Rj (j : ℕ) : Finset (Fin n) :=
    R.filter (fun y => 2 ^ j ≤ G.degree y ∧ G.degree y < 2 * 2 ^ j)
  let Lj (j : ℕ) : Finset (Fin n) := L.filter (fun x => 2 ^ j ≤ G.degree x)
  let Gj (j : ℕ) : SimpleGraph (Fin n) := restrictBipartite G₁ (Lj j) (Rj j)
  have hLRj_disj : ∀ j, Disjoint (Lj j) (Rj j) := fun j =>
    hLR_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hR_band : ∀ y ∈ R, ∃! j ∈ Band, y ∈ Rj j := by
    intro y hy
    have hdeg_ge : d ≤ G.degree y := hmin y
    have hdeg_lt : G.degree y < n := by
      have hne : y ∉ G.neighborFinset y := by simp [SimpleGraph.mem_neighborFinset]
      have hss : G.neighborFinset y ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun h => by
          have : y ∈ G.neighborFinset y := by rw [h]; exact Finset.mem_univ y
          exact hne this
      have hlt : G.degree y < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hss
      rwa [Finset.card_univ, Fintype.card_fin] at hlt
    let jy := Nat.log 2 (G.degree y)
    have hjy_lo : j₀ ≤ jy := Nat.log_mono_right hdeg_ge
    have hjy_hi : jy < Jmax := by
      have h1 : jy ≤ Nat.log 2 n := Nat.log_mono_right (le_of_lt hdeg_lt)
      dsimp [Jmax]; omega
    refine ⟨jy, ⟨Finset.mem_Ico.mpr ⟨hjy_lo, hjy_hi⟩,
      Finset.mem_filter.mpr ⟨hy, ?_, ?_⟩⟩, ?_⟩
    · exact Nat.pow_log_le_self 2 (by omega)
    · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (G.degree y)
      rwa [show 2 ^ (jy + 1) = 2 * 2 ^ jy by ring] at h
    · rintro j' ⟨_, hj'⟩
      rcases (Finset.mem_filter.mp hj').2 with ⟨hlo, hhi⟩
      have hlo2 : 2 ^ jy ≤ G.degree y := Nat.pow_log_le_self 2 (by omega)
      have hhi2 : G.degree y < 2 * 2 ^ jy := by
        have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (G.degree y)
        rwa [show 2 ^ (jy + 1) = 2 * 2 ^ jy by ring] at h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * 2 ^ j' ≤ 2 ^ jy := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 * 2 ^ jy ≤ 2 ^ j' := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  have hGj_degR : ∀ j (y : Fin n), y ∈ Rj j → (Gj j).degree y = G₁.degree y := by
    intro j y hy
    rw [SimpleGraph.degree, SimpleGraph.degree]
    congr 1; ext x
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    dsimp only [Gj, restrictBipartite]
    constructor
    · exact fun h => h.1
    · intro h1
      have hyR : y ∈ R := (Finset.mem_filter.mp hy).1
      have hxL : x ∈ L := by
        rcases hG₁_bip y x h1 with ⟨hyL, _⟩ | ⟨_, hxL⟩
        · exact absurd hyL (Finset.disjoint_right.mp hLR_disj hyR)
        · exact hxL
      have hdeg_le : G.degree y ≤ G.degree x := hG₁_orient x hxL y hyR h1.symm
      have hxLj : x ∈ Lj j :=
        Finset.mem_filter.mpr ⟨hxL, (Finset.mem_filter.mp hy).2.1.trans hdeg_le⟩
      exact ⟨h1, Or.inr ⟨hy, hxLj⟩⟩
  have hsum_Gj : ∑ j ∈ Band, (Gj j).edgeSet.ncard = G₁.edgeSet.ncard := by
    have hlhs : ∑ j ∈ Band, (Gj j).edgeSet.ncard =
        ∑ j ∈ Band, ∑ y ∈ Rj j, G₁.degree y := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bipartite_edgeSet_ncard_eq_sum_right (Gj j) (hLRj_disj j) (fun _ _ h => h.2)]
      exact Finset.sum_congr rfl fun y hy => hGj_degR j y hy
    rw [hlhs, bipartite_edgeSet_ncard_eq_sum_right G₁ hLR_disj hG₁_bip]
    have hdisj_Rj : (Band : Set ℕ).PairwiseDisjoint Rj := by
      intro j₁ hj₁ j₂ hj₂ hne
      change Disjoint (Rj j₁) (Rj j₂)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      have hyR : y ∈ R := (Finset.mem_filter.mp hy₁).1
      rcases hR_band y hyR with ⟨j, _, huniq⟩
      exact hne ((huniq j₁ ⟨hj₁, hy₁⟩).trans (huniq j₂ ⟨hj₂, hy₂⟩).symm)
    rw [← Finset.sum_biUnion hdisj_Rj]
    congr 1; ext y
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨_, _, hy⟩; exact (Finset.mem_filter.mp hy).1
    · intro hy; rcases hR_band y hy with ⟨j, ⟨hjB, hjR⟩, _⟩; exact ⟨j, hjB, hjR⟩
  -- Step 3: First peeling in each band at 2^j / 128
  have hpeel1_ex : ∀ j : ℕ, ∃ S ⊆ Lj j ∪ Rj j,
      (∀ v ∈ S, 2 ^ j / 128 ≤ (S.filter ((Gj j).Adj v)).card) ∧
      (Gj j).edgeSet.ncard ≤ (inducedFin (Gj j) S).edgeSet.ncard +
        ∑ v ∈ (Lj j ∪ Rj j) \ S, (2 ^ j / 128 - 1) := by
    intro j
    obtain ⟨S, hsub, hdeg, hedge⟩ :=
      exists_weighted_peeled_core_nat (Gj j) (Lj j ∪ Rj j) (fun _ => 2 ^ j / 128)
    rw [inducedFin_restrictBipartite_edgeSet_ncard G₁ (Lj j) (Rj j)] at hedge
    exact ⟨S, hsub, hdeg, hedge⟩
  choose Sj hSj_sub hSj_deg hSj_edge using hpeel1_ex
  let Hj (j : ℕ) : SimpleGraph (Fin n) := restrictToFinset (Gj j) (Sj j)
  have hHj_edges : ∀ j, (Hj j).edgeSet.ncard = (inducedFin (Gj j) (Sj j)).edgeSet.ncard :=
    fun j => restrictToFinset_edgeSet_ncard (Gj j) (Sj j)
  have h13_64 : 13 * G.edgeSet.ncard ≤ 64 * ∑ j ∈ Band, (Hj j).edgeSet.ncard := by
    have hloss_band : ∀ j ∈ Band, (Gj j).edgeSet.ncard ≤
        (Hj j).edgeSet.ncard + (Lj j).card * (2 ^ j / 128) + (Rj j).card * (2 ^ j / 128) := by
      intro j _
      rw [hHj_edges j]
      have h1 : ∑ v ∈ (Lj j ∪ Rj j) \ Sj j, (2 ^ j / 128 - 1) ≤
          ((Lj j).card + (Rj j).card) * (2 ^ j / 128) := by
        calc ∑ v ∈ (Lj j ∪ Rj j) \ Sj j, (2 ^ j / 128 - 1)
            ≤ ∑ _v ∈ Lj j ∪ Rj j, (2 ^ j / 128) :=
              (Finset.sum_le_sum fun _ _ => Nat.sub_le _ 1).trans
                (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
          _ = (Lj j ∪ Rj j).card * (2 ^ j / 128) := by simp
          _ = ((Lj j).card + (Rj j).card) * (2 ^ j / 128) := by
              rw [Finset.card_union_of_disjoint (hLRj_disj j)]
      have h2 := hSj_edge j
      nlinarith only [h1, h2]
    have hsum_le : G₁.edgeSet.ncard ≤ (∑ j ∈ Band, (Hj j).edgeSet.ncard) +
        (∑ j ∈ Band, (Lj j).card * (2 ^ j / 128)) +
        (∑ j ∈ Band, (Rj j).card * (2 ^ j / 128)) := by
      rw [← hsum_Gj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hloss_band
    have hL_loss : 32 * ∑ j ∈ Band, (Lj j).card * (2 ^ j / 128) ≤ G.edgeSet.ncard := by
      have h128 : 128 * ∑ j ∈ Band, (Lj j).card * (2 ^ j / 128) ≤ 4 * G.edgeSet.ncard := by
        calc 128 * ∑ j ∈ Band, (Lj j).card * (2 ^ j / 128)
            = ∑ j ∈ Band, (Lj j).card * (128 * (2 ^ j / 128)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ j ∈ Band, (Lj j).card * 2 ^ j :=
              Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (by omega)
          _ = ∑ j ∈ Band, ∑ x ∈ L, if 2 ^ j ≤ G.degree x then 2 ^ j else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          _ = ∑ x ∈ L, ∑ j ∈ Band, if 2 ^ j ≤ G.degree x then 2 ^ j else 0 :=
              Finset.sum_comm
          _ ≤ ∑ x ∈ L, 2 * G.degree x := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [← Finset.sum_filter]
              have hsub : Band.filter (fun j => 2 ^ j ≤ G.degree x) ⊆
                  (Finset.range (G.degree x + 1)).filter (fun j => 2 ^ j ≤ G.degree x) := by
                intro j hj
                have hle : 2 ^ j ≤ G.degree x := (Finset.mem_filter.mp hj).2
                have hlt : j < 2 ^ j := Nat.lt_two_pow_self
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
              calc ∑ j ∈ Band.filter (fun j => 2 ^ j ≤ G.degree x), 2 ^ j
                  ≤ ∑ j ∈ (Finset.range (G.degree x + 1)).filter
                        (fun j => 2 ^ j ≤ G.degree x), 2 ^ j :=
                    Finset.sum_le_sum_of_subset hsub
                _ ≤ 2 * G.degree x := sum_pow_two_le_two_mul (G.degree x)
          _ = 2 * ∑ x ∈ L, G.degree x := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * ∑ x : Fin n, G.degree x :=
              Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
          _ = 4 * G.edgeSet.ncard := by rw [← two_mul_edgeSet_ncard_eq_sum_degree]; ring
      omega
    have hR_loss : 64 * ∑ j ∈ Band, (Rj j).card * (2 ^ j / 128) ≤ G.edgeSet.ncard := by
      have h128 : 128 * ∑ j ∈ Band, (Rj j).card * (2 ^ j / 128) ≤ 2 * G.edgeSet.ncard := by
        have hdisj_Rj : (Band : Set ℕ).PairwiseDisjoint Rj := by
          intro j₁ hj₁ j₂ hj₂ hne
          change Disjoint (Rj j₁) (Rj j₂)
          rw [Finset.disjoint_left]; intro y hy₁ hy₂
          rcases hR_band y (Finset.mem_filter.mp hy₁).1 with ⟨j, _, hu⟩
          exact hne ((hu j₁ ⟨hj₁, hy₁⟩).trans (hu j₂ ⟨hj₂, hy₂⟩).symm)
        calc 128 * ∑ j ∈ Band, (Rj j).card * (2 ^ j / 128)
            = ∑ j ∈ Band, (Rj j).card * (128 * (2 ^ j / 128)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ j ∈ Band, ∑ y ∈ Rj j, G.degree y := by
              refine Finset.sum_le_sum fun j _ => ?_
              calc (Rj j).card * (128 * (2 ^ j / 128))
                  ≤ (Rj j).card * 2 ^ j := Nat.mul_le_mul_left _ (by omega)
                _ = ∑ _y ∈ Rj j, 2 ^ j := by simp
                _ ≤ ∑ y ∈ Rj j, G.degree y :=
                    Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2.1
          _ = ∑ y ∈ Band.biUnion Rj, G.degree y := (Finset.sum_biUnion hdisj_Rj).symm
          _ ≤ ∑ y : Fin n, G.degree y := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 * G.edgeSet.ncard := (two_mul_edgeSet_ncard_eq_sum_degree G).symm
      omega
    omega
  -- Step 4: Bound each peeled band Hj j via dyadic_band_bound
  have hband_bound : ∀ j ∈ Band,
      ((Hj j).edgeSet.ncard : ℝ) ≤
        (256 : ℝ) / 223 * (2 * (sizeRamsey G G : ℝ) / (M₁ * (2 : ℝ) ^ j)) := by
    intro j hj
    have hq_ge := hqj_ge j hj
    have hHj_le_G : Hj j ≤ G := fun _ _ h => hG₁_le h.1.1
    have hres := dyadic_band_bound (q := 2 ^ j) G (Hj j) (Sj j ∩ Lj j) (Sj j ∩ Rj j) hq_ge.2
      ((hLRj_disj j).mono Finset.inter_subset_right Finset.inter_subset_right)
      (fun u v ⟨⟨_, hside⟩, huS, hvS⟩ => by
        rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨Finset.mem_inter.mpr ⟨huS, hu⟩, Finset.mem_inter.mpr ⟨hvS, hv⟩⟩
        · exact Or.inr ⟨Finset.mem_inter.mpr ⟨huS, hu⟩, Finset.mem_inter.mpr ⟨hvS, hv⟩⟩)
      hHj_le_G
      (fun v hv => by
        have hvS : v ∈ Sj j := by
          rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_inter.mp h).1
        have h1 := hSj_deg j v hvS
        have heq : (Sj j).filter ((Gj j).Adj v) = (Hj j).neighborFinset v := by
          ext w
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          dsimp only [Hj, restrictToFinset]
          simp only [hvS, true_and]
          tauto
        rwa [heq] at h1)
      (fun y hy => by
        have hleG : (Hj j).degree y ≤ G.degree y := Finset.card_le_card fun w hw =>
          (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (hHj_le_G ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
        have hlt := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2.2
        omega)
      (by linarith only [hM₁])
      (fun m K _ hm hminK hmaxK => hq₁ (2 ^ j) m K (le_trans (le_max_left _ _) hq_ge.1)
        hm hminK hmaxK)
      (fun K _ A B hd hbip hminK hR hL => hq₂ (2 ^ j) n K A B
        (le_trans (le_max_right _ _) hq_ge.1) hd hbip hminK hR hL)
    simpa [Nat.cast_pow] using hres
  -- Step 5: Sum over dyadic bands using dyadic_recip_sum_le
  have hsum_rec : ∑ j ∈ Band, (1 : ℝ) / (2 : ℝ) ^ j ≤ 4 / (d : ℝ) := by
    have h := dyadic_recip_sum_le (d := d) (by omega) Band (fun j hj => by
      have hj0 : j₀ ≤ j := (Finset.mem_Ico.mp hj).1
      have hpow : 2 ^ j₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj0
      omega)
    simpa [Nat.cast_pow] using h
  have h13_r : (13 : ℝ) * (G.edgeSet.ncard : ℝ) ≤
      64 * ∑ j ∈ Band, ((Hj j).edgeSet.ncard : ℝ) := by
    have hcast : ((13 * G.edgeSet.ncard : ℕ) : ℝ) ≤
        ((64 * ∑ j ∈ Band, (Hj j).edgeSet.ncard : ℕ) : ℝ) := by exact_mod_cast h13_64
    simpa [Nat.cast_sum] using hcast
  have hsum_H : ∑ j ∈ Band, ((Hj j).edgeSet.ncard : ℝ) ≤
      (256 : ℝ) / 223 * (2 * (sizeRamsey G G : ℝ) / M₁) * (4 / (d : ℝ)) := by
    calc ∑ j ∈ Band, ((Hj j).edgeSet.ncard : ℝ)
        ≤ ∑ j ∈ Band, ((256 : ℝ) / 223 * (2 * (sizeRamsey G G : ℝ) / (M₁ * (2 : ℝ) ^ j))) :=
          Finset.sum_le_sum hband_bound
      _ = (256 : ℝ) / 223 * (2 * (sizeRamsey G G : ℝ) / M₁) *
            ∑ j ∈ Band, ((1 : ℝ) / (2 : ℝ) ^ j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (256 : ℝ) / 223 * (2 * (sizeRamsey G G : ℝ) / M₁) * (4 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_rec (by positivity)
  have hfinal : 13 * 223 * M₁ * (d : ℝ) * (G.edgeSet.ncard : ℝ) ≤
      64 * 256 * 8 * (sizeRamsey G G : ℝ) := by
    have h1 : (13 : ℝ) * (G.edgeSet.ncard : ℝ) ≤
        64 * ((256 : ℝ) / 223 * (2 * (sizeRamsey G G : ℝ) / M₁) * (4 / (d : ℝ))) := by
      linarith only [h13_r, hsum_H]
    have h2 : (13 : ℝ) * (G.edgeSet.ncard : ℝ) * (223 * (M₁ * (d : ℝ))) ≤
        64 * ((256 : ℝ) / 223 * (2 * (sizeRamsey G G : ℝ) / M₁) * (4 / (d : ℝ))) *
          (223 * (M₁ * (d : ℝ))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hM1ne : M₁ ≠ 0 := by positivity
    have hdne : (d : ℝ) ≠ 0 := by positivity
    have hrew : 64 * ((256 : ℝ) / 223 * (2 * (sizeRamsey G G : ℝ) / M₁) * (4 / (d : ℝ))) *
        (223 * (M₁ * (d : ℝ))) = 64 * 256 * 8 * (sizeRamsey G G : ℝ) := by
      field_simp [hM1ne, hdne]; ring
    linarith only [h2, hrew]
  -- 13 * 223 * 128 = 371072 > 131072 = 64 * 256 * 8!
  have heG_r_pos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr heG_pos
  have hMd_pos : (0 : ℝ) < M * (d : ℝ) * (G.edgeSet.ncard : ℝ) := by positivity
  dsimp only [M₁] at hfinal
  nlinarith only [hfinal, hMd_pos]

/-- Proposition 3.6: Reduction of uniform superlinear size-Ramsey growth at high average degree
to graphs with minimum degree `≥ d` and polynomial maximum degree `≤ d^B`. -/
theorem poly_degree_reduction
    (hpoly : ∀ B M : ℝ, 1 ≤ B → 1 ≤ M → ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n → (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ B) →
        M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ)) :
    ∀ M : ℝ, 1 ≤ M → ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
        C * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
        M * C * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
  classical
  -- Step 1: Derive the low-piece hypothesis of Proposition 3.1 from hpoly (with B = 211)
  have hlow : ∀ M : ℝ, 1 ≤ M → ∃ q₀ : ℕ, 1 ≤ q₀ ∧
      ∀ (q n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        q₀ ≤ q → 0 < n → (∀ v : Fin n, q / 2 ^ 16 ≤ G.degree v) →
        (∀ v : Fin n, G.degree v ≤ q ^ 210) →
        M * (q : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
    intro M hM
    obtain ⟨d₀, hd₀_pos, hd₀_spec⟩ :=
      hpoly 211 ((2 : ℝ) ^ 17 * M) (by norm_num) (by linarith only [hM])
    let q₀ : ℕ := max ((2 ^ 17) ^ 211) (2 ^ 17 * d₀)
    refine ⟨q₀, le_trans (Nat.one_le_pow 211 (2 ^ 17) (by positivity)) (le_max_left _ _), ?_⟩
    intro q n G _ hq₀ hn hdeg_min hdeg_max
    let d' : ℕ := q / 2 ^ 16
    have hq_ge17 : 2 ^ 17 * d₀ ≤ q := le_trans (le_max_right _ _) hq₀
    have hd'_ge : d₀ ≤ d' := by dsimp [d']; omega
    have hq_le_17d' : q ≤ 2 ^ 17 * d' := by
      have h17 : 2 ^ 17 ≤ q := le_trans (by omega : 2 ^ 17 ≤ 2 ^ 17 * d₀) hq_ge17
      dsimp [d']; omega
    have hdeg_poly : ∀ v : Fin n, (G.degree v : ℝ) ≤ (d' : ℝ) ^ (211 : ℝ) := by
      intro v
      rw [show (211 : ℝ) = ((211 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hnat : q ^ 210 ≤ d' ^ 211 := by
        have hq3587 : (2 ^ 17) ^ 211 ≤ q := le_trans (le_max_left _ _) hq₀
        have hmul : (2 ^ 17) ^ 211 * q ^ 210 ≤ (2 ^ 17) ^ 211 * d' ^ 211 := by
          calc (2 ^ 17) ^ 211 * q ^ 210 ≤ q * q ^ 210 := Nat.mul_le_mul_right _ hq3587
            _ = q ^ 211 := by ring
            _ ≤ (2 ^ 17 * d') ^ 211 := Nat.pow_le_pow_left hq_le_17d' 211
            _ = (2 ^ 17) ^ 211 * d' ^ 211 := by rw [mul_pow]
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      exact_mod_cast (hdeg_max v).trans hnat
    have hres := hd₀_spec d' n G hd'_ge hn hdeg_min hdeg_poly
    have hq_r : (q : ℝ) ≤ (2 : ℝ) ^ 17 * (d' : ℝ) := by exact_mod_cast hq_le_17d'
    have hmul : M * (q : ℝ) * (G.edgeSet.ncard : ℝ) ≤
        (2 : ℝ) ^ 17 * M * (d' : ℝ) * (G.edgeSet.ncard : ℝ) := by
      have hnn : 0 ≤ M * (G.edgeSet.ncard : ℝ) := by positivity
      nlinarith only [hq_r, hnn]
    exact lt_of_le_of_lt hmul hres
  -- Step 2: Apply dyadic_min_degree_reduction at 6 * M, then peel to minimum degree ⌊C/2⌋
  intro M hM
  obtain ⟨d₀, hd₀_pos, hd₀_spec⟩ :=
    dyadic_min_degree_reduction hlow (M := 6 * M) (by linarith only [hM])
  refine ⟨2 * (d₀ : ℝ) + 4, by
    have : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
    linarith only [this], ?_⟩
  intro C hC n G hn hCe
  let t : ℕ := Nat.floor (C / 2)
  have ht_ge_d0 : d₀ ≤ t := by
    have h1 : (d₀ : ℝ) ≤ C / 2 := by linarith only [hC]
    exact (Nat.le_floor_iff (by linarith only [h1, (show (0 : ℝ) ≤ (d₀ : ℝ) by positivity)])).mpr h1
  have ht_pos : 0 < t := lt_of_lt_of_le hd₀_pos ht_ge_d0
  have ht_le_half : (t : ℝ) ≤ C / 2 := Nat.floor_le (by
    have : (0 : ℝ) ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
    linarith only [hC, this])
  have hC_le_3t : C ≤ 3 * (t : ℝ) := by
    have hlt : C / 2 < (t : ℝ) + 1 := Nat.lt_floor_add_one (C / 2)
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by
      have h2 : (2 : ℝ) ≤ C / 2 := by
        have : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
        linarith only [hC, this]
      have hnat : 2 ≤ t := (Nat.le_floor_iff (by linarith only [h2])).mpr h2
      exact_mod_cast hnat
    linarith only [hlt, ht2]
  have htn_le : 2 * (t * n) ≤ G.edgeSet.ncard := by
    have hr : 2 * ((t : ℝ) * (n : ℝ)) ≤ (G.edgeSet.ncard : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith only [ht_le_half, hCe, hn0]
    exact_mod_cast hr
  obtain ⟨S, hSne, _, hSdeg, hSedge⟩ := exists_peeled_core_nonempty G ht_pos hn (by omega)
  let Gs := inducedFin G S
  have hGs_half : G.edgeSet.ncard ≤ 2 * Gs.edgeSet.ncard := by
    have h1 : (t : ℤ) * ((n : ℤ) - (S.card : ℤ)) ≤ (t : ℤ) * (n : ℤ) := by
      have hS0 : (0 : ℤ) ≤ (S.card : ℤ) := Int.natCast_nonneg _
      have ht0 : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg _
      nlinarith only [hS0, ht0]
    have h2 : 2 * ((t : ℤ) * (n : ℤ)) ≤ (G.edgeSet.ncard : ℤ) := by exact_mod_cast htn_le
    have h3 : (G.edgeSet.ncard : ℤ) ≤ 2 * (Gs.edgeSet.ncard : ℤ) := by
      linarith only [hSedge, h1, h2]
    exact_mod_cast h3
  have hGs_min : ∀ i : Fin S.card, t ≤ Gs.degree i := by
    intro i
    rw [inducedFin_degree_eq G S i]
    exact hSdeg (S.orderEmbOfFin rfl i) (Finset.orderEmbOfFin_mem S rfl i)
  have hGs_ram := hd₀_spec t S.card Gs ht_ge_d0 (Finset.card_pos.mpr hSne) hGs_min
  have hmono : (sizeRamsey Gs Gs : ℝ) ≤ (sizeRamsey G G : ℝ) := by
    exact_mod_cast sizeRamsey_mono_isContained (inducedFin_isContained G S)
  have hmul : M * C * (G.edgeSet.ncard : ℝ) ≤ 6 * M * (t : ℝ) * (Gs.edgeSet.ncard : ℝ) := by
    have he_r : (G.edgeSet.ncard : ℝ) ≤ 2 * (Gs.edgeSet.ncard : ℝ) := by exact_mod_cast hGs_half
    have h1 : M * C ≤ M * (3 * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hC_le_3t (by linarith only [hM])
    calc M * C * (G.edgeSet.ncard : ℝ)
        ≤ M * (3 * (t : ℝ)) * (2 * (Gs.edgeSet.ncard : ℝ)) :=
          mul_le_mul h1 he_r (Nat.cast_nonneg _) (by positivity)
      _ = 6 * M * (t : ℝ) * (Gs.edgeSet.ncard : ℝ) := by ring
  linarith only [hmul, hGs_ram, hmono]

end Erdos911Ws44
