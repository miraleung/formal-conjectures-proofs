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
# WS44 Sections 5 & 6: Component-Type Entropy, Dense-Block Extraction, and Refined Threshold

Formalization of Sections 5 and 6 of Howe, Huffman, Kohlmeyer, and Kruer,
*Size Ramsey Numbers at High Average Degree* (Erdős Problem #911):
- Lemma 5.1 (Spanning-forest embedding count)
- Proposition 5.2 (Biased forest entropy bound)
- Lemma 5.3 (Low-entropy classes have small total mass)
- Lemma 5.4 (A dense witness)
- Proposition 6.1 (Dense-block extraction)
- Proposition 6.2 (Refined entropy threshold) and its class-diversity consequence
  `refined_class_diversity_exists`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open SimpleGraph Finset Erdos911

namespace Erdos911Ws44

/- ### Part 1: Elementary Analytic and Asymptotic Helpers -/

private lemma eventually_log_pow_le_rpow (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop, (Real.log (d : ℝ)) ^ p ≤ (d : ℝ) ^ ε := by
  cases p with
  | zero =>
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    simp only [pow_zero]
    exact Real.one_le_rpow (by exact_mod_cast hd) hε.le
  | succ p =>
    have hε' : 0 < ε / ((p + 1 : ℕ) : ℝ) := by positivity
    have h1 : Real.log =o[Filter.atTop] fun x : ℝ => x ^ (ε / ((p + 1 : ℕ) : ℝ)) :=
      isLittleO_log_rpow_atTop hε'
    have h2 : ∀ᶠ x : ℝ in Filter.atTop,
        ‖Real.log x‖ ≤ 1 * ‖x ^ (ε / ((p + 1 : ℕ) : ℝ))‖ :=
      h1.bound one_pos
    have h3 : ∀ᶠ d : ℕ in Filter.atTop,
        ‖Real.log (d : ℝ)‖ ≤ 1 * ‖(d : ℝ) ^ (ε / ((p + 1 : ℕ) : ℝ))‖ :=
      Filter.Tendsto.eventually tendsto_natCast_atTop_atTop h2
    filter_upwards [h3, Filter.eventually_ge_atTop 2] with d hd hd2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (d : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have hrpow_nn : 0 ≤ (d : ℝ) ^ (ε / ((p + 1 : ℕ) : ℝ)) :=
      Real.rpow_nonneg hd_pos.le _
    rw [one_mul, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hd
    have hpow := pow_le_pow_left₀ hlog_nn hd (p + 1)
    have hmul : ((d : ℝ) ^ (ε / ((p + 1 : ℕ) : ℝ))) ^ (p + 1) = (d : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      congr 1
      have hpne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpne]
    rwa [hmul] at hpow

private lemma eventually_const_mul_log_pow_le_rpow (C : ℝ) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop, C * (Real.log (d : ℝ)) ^ p ≤ (d : ℝ) ^ ε := by
  have h1 := eventually_log_pow_le_rpow p (ε := ε / 2) (by linarith)
  have h2 : ∀ᶠ d : ℕ in Filter.atTop, C ≤ (d : ℝ) ^ (ε / 2) := by
    have ht : Filter.Tendsto (fun x : ℝ => x ^ (ε / 2)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by linarith)
    exact (ht.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop C)
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 2] with d hd1 hd2 hd_ge
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog_nn : 0 ≤ (Real.log (d : ℝ)) ^ p :=
    pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))) p
  have hr_eq : (d : ℝ) ^ (ε / 2) * (d : ℝ) ^ (ε / 2) = (d : ℝ) ^ ε := by
    rw [← Real.rpow_add hd_pos]
    congr 1; ring
  calc C * (Real.log (d : ℝ)) ^ p
      ≤ (d : ℝ) ^ (ε / 2) * (Real.log (d : ℝ)) ^ p := mul_le_mul_of_nonneg_right hd2 hlog_nn
    _ ≤ (d : ℝ) ^ (ε / 2) * (d : ℝ) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_left hd1 (Real.rpow_nonneg hd_pos.le _)
    _ = (d : ℝ) ^ ε := hr_eq

private lemma eventually_log_ge (C : ℝ) :
    ∀ᶠ d : ℕ in Filter.atTop, C ≤ Real.log (d : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop C)

private lemma eventually_log_log_ge (C : ℝ) :
    ∀ᶠ d : ℕ in Filter.atTop, C ≤ Real.log (Real.log (d : ℝ)) :=
  (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (Filter.eventually_ge_atTop C)

private lemma eventually_log_log_log_ge (C : ℝ) :
    ∀ᶠ d : ℕ in Filter.atTop, C ≤ Real.log (Real.log (Real.log (d : ℝ))) :=
  (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually
    (Filter.eventually_ge_atTop C)

private lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / ((a : ℝ) ^ 2) ≤ 2 := by
  suffices h : ∀ m : ℕ, 1 ≤ m →
      ∑ a ∈ Finset.Icc 1 m, (1 : ℝ) / ((a : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) by
    cases M with
    | zero => simp
    | succ m =>
      have hm := h (m + 1) (Nat.succ_pos m)
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      linarith [div_pos one_pos hpos]
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := Nat.succ_pos m'
      have hprev := ih hm1
      have hIcc : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((m' + 2 : ℕ) : ℝ) ^ 2) ≤
          1 / ((m' + 1 : ℕ) : ℝ) - 1 / ((m' + 2 : ℕ) : ℝ) := by
        have hdiff : 1 / ((m' + 1 : ℕ) : ℝ) - 1 / ((m' + 2 : ℕ) : ℝ) =
            1 / (((m' + 1 : ℕ) : ℝ) * ((m' + 2 : ℕ) : ℝ)) := by
          field_simp [h1.ne', h2.ne']
          push_cast; ring
        rw [hdiff]
        have hle : ((m' + 1 : ℕ) : ℝ) * ((m' + 2 : ℕ) : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith
        exact one_div_le_one_div_of_le (mul_pos h1 h2) hle
      linarith

private lemma log_four_mul_cube_le {a : ℕ} (ha : 14 ≤ a) :
    Real.log (4 * (a : ℝ) ^ 3) ≤ (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith
  have hloga : Real.log (a : ℝ) ≤ (a : ℝ) / 16 + 3 := by
    have h16 : (a : ℝ) = ((a : ℝ) / 16) * (2 : ℝ) ^ (4 : ℕ) := by ring
    rw [h16, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have hsub := Real.log_le_sub_one_of_pos (div_pos ha_pos (by norm_num : (0 : ℝ) < 16))
    linarith
  rw [Real.log_mul (by norm_num) (pow_ne_zero 3 ha_pos.ne'), Real.log_pow]
  push_cast
  have ha14 : (14 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  linarith

private lemma stirling_factorial_lower (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    have hsum : (((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) ≤
        Real.exp ((m + 1 : ℕ) : ℝ) :=
      Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) (m + 1)
    have hfk : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
    have hexp : Real.exp ((m + 1 : ℕ) : ℝ) = (Real.exp 1) ^ (m + 1) := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp, div_le_iff₀ hfk] at hsum
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) _)]
    linarith

private lemma mul_log_div_mono {C x y : ℝ} (hC : 0 < C) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ C / Real.exp 1) :
    x * Real.log (C / x) ≤ y * Real.log (C / y) := by
  let f : ℝ → ℝ := fun t => t * Real.log (C / t)
  have hf' : ∀ t ∈ Set.Ioo (0 : ℝ) (C / Real.exp 1),
      HasDerivAt f (Real.log (C / t) - 1) t := by
    intro t ht
    have htpos : 0 < t := ht.1
    have h1 : HasDerivAt (fun u => C / u) (-C / t ^ 2) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv htpos.ne').const_mul C
    have h2 : HasDerivAt (fun u => Real.log (C / u)) ((-C / t ^ 2) / (C / t)) t :=
      h1.log (div_pos hC htpos).ne'
    have h3 := (hasDerivAt_id' t).mul h2
    have hval : 1 * Real.log (C / t) + t * ((-C / t ^ 2) / (C / t)) = Real.log (C / t) - 1 := by
      have hne : C / t ≠ 0 := (div_pos hC htpos).ne'
      field_simp [hC.ne', htpos.ne', hne]
      ring
    rwa [hval] at h3
  have hcont : ContinuousOn f (Set.Icc x y) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hx ht.1
    have hdiv : ContinuousAt (fun u => C / u) t :=
      continuousAt_const.div continuousAt_id htpos.ne'
    exact (continuousAt_id.mul (hdiv.log (div_pos hC htpos).ne')).continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) hcont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have htpos : 0 < t := lt_of_lt_of_le hx ht.1.le
      have htlt : t < C / Real.exp 1 := lt_of_lt_of_le ht.2 hy
      exact (hf' t ⟨htpos, htlt⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htpos : 0 < t := lt_of_lt_of_le hx ht.1.le
      have htlt : t < C / Real.exp 1 := lt_of_lt_of_le ht.2 hy
      rw [(hf' t ⟨htpos, htlt⟩).deriv]
      have hge : Real.exp 1 ≤ C / t := by
        rw [le_div_iff₀ htpos]
        have := (lt_div_iff₀ (Real.exp_pos 1)).mp htlt
        linarith
      have hlog : 1 ≤ Real.log (C / t) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hge
      linarith
  exact hmono (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy

private lemma sq_le_pow_four (k : ℕ) : k ^ 2 ≤ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k' =>
      have h1 : (k' + 2) ^ 2 ≤ 4 * (k' + 1) ^ 2 := by
        calc (k' + 2) ^ 2 = k' ^ 2 + 4 * k' + 4 := by ring
          _ ≤ 4 * k' ^ 2 + 8 * k' + 4 := by omega
          _ = 4 * (k' + 1) ^ 2 := by ring
      calc (k' + 2) ^ 2 ≤ 4 * (k' + 1) ^ 2 := h1
        _ ≤ 4 * 4 ^ (k' + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (k' + 2) := by ring

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]

/- ### Part 2: Connected Components, Type Classes, Entropy, and Automorphisms -/

/-- The vertex set of the connected component of `v` in `G`. -/
noncomputable def compOf {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => G.Reachable v u)

/-- The `Finset` of vertex sets of all connected components of `G`. -/
noncomputable def graphComponents {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.image (compOf G)

lemma mem_compOf {n : ℕ} (G : SimpleGraph (Fin n)) {v u : Fin n} :
    u ∈ compOf G v ↔ G.Reachable v u := by
  classical
  simp [compOf]

lemma self_mem_compOf {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    v ∈ compOf G v :=
  (mem_compOf G).mpr (SimpleGraph.Reachable.refl v)

lemma compOf_eq_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) {v u : Fin n}
    (hu : u ∈ compOf G v) : compOf G u = compOf G v := by
  have hvu : G.Reachable v u := (mem_compOf G).mp hu
  ext w
  simp only [mem_compOf]
  exact ⟨fun huw => hvu.trans huw, fun hvw => hvu.symm.trans hvw⟩

lemma compOf_closed {n : ℕ} (G : SimpleGraph (Fin n)) {v u w : Fin n}
    (hu : u ∈ compOf G v) (hadj : G.Adj u w) : w ∈ compOf G v :=
  (mem_compOf G).mpr (((mem_compOf G).mp hu).trans hadj.reachable)

lemma inducedFin_compOf_connected {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (inducedFin G (compOf G v)).Connected := by
  have hpos : 0 < (compOf G v).card := Finset.card_pos.mpr ⟨v, self_mem_compOf G v⟩
  have : Nonempty (Fin (compOf G v).card) := ⟨⟨0, hpos⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  let emb := (compOf G v).orderEmbOfFin rfl
  have ha : emb a ∈ compOf G v := Finset.orderEmbOfFin_mem _ rfl a
  have hb : emb b ∈ compOf G v := Finset.orderEmbOfFin_mem _ rfl b
  have hreach : G.Reachable (emb a) (emb b) :=
    ((mem_compOf G).mp ha).symm.trans ((mem_compOf G).mp hb)
  rcases hreach with ⟨p⟩
  suffices hlift : ∀ {x y : Fin n} (q : G.Walk x y)
      (hx : x ∈ compOf G v) (i j : Fin (compOf G v).card),
      emb i = x → emb j = y → (inducedFin G (compOf G v)).Reachable i j by
    exact hlift p ha a b rfl rfl
  intro x y q
  induction q with
  | nil =>
    intro _ i j hi hj
    have hij : i = j := emb.injective (hi.trans hj.symm)
    subst hij
    exact SimpleGraph.Reachable.refl i
  | @cons x z y hxz q' ih =>
    intro hx i j hi hj
    have hz : z ∈ compOf G v := compOf_closed G hx hxz
    have hz_range : z ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hz
    rcases hz_range with ⟨k, hk⟩
    have hadj' : (inducedFin G (compOf G v)).Adj i k := by
      change G.Adj (emb i) (emb k)
      rw [hi, hk]; exact hxz
    exact hadj'.reachable.trans (ih hz k j hk hj)

lemma mem_graphComponents_spec {n : ℕ} (G : SimpleGraph (Fin n)) {C : Finset (Fin n)}
    (hC : C ∈ graphComponents G) :
    C.Nonempty ∧ (inducedFin G C).Connected ∧ (∀ u ∈ C, ∀ w : Fin n, G.Adj u w → w ∈ C) := by
  classical
  rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
  exact ⟨⟨v, self_mem_compOf G v⟩, inducedFin_compOf_connected G v,
    fun u hu w hadj => compOf_closed G hu hadj⟩

lemma graphComponents_pairwiseDisjoint {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphComponents G : Set (Finset (Fin n))).PairwiseDisjoint id := by
  classical
  intro C₁ h₁ C₂ h₂ hne
  rcases Finset.mem_image.mp h₁ with ⟨v₁, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨v₂, _, rfl⟩
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro u hu₁ hu₂
  exact hne ((compOf_eq_of_mem G hu₁).symm.trans (compOf_eq_of_mem G hu₂))

lemma graphComponents_biUnion {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphComponents G).biUnion id = Finset.univ := by
  classical
  ext v
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨compOf G v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, self_mem_compOf G v⟩

lemma sum_card_graphComponents {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ C ∈ graphComponents G, C.card = n := by
  have h := Finset.card_biUnion (graphComponents_pairwiseDisjoint G)
  rw [graphComponents_biUnion, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma sum_edges_graphComponents {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ C ∈ graphComponents G, (inducedFin G C).edgeSet.ncard = G.edgeSet.ncard := by
  have h2 : 2 * ∑ C ∈ graphComponents G, (inducedFin G C).edgeSet.ncard = 2 * G.edgeSet.ncard := by
    rw [Finset.mul_sum, two_mul_edgeSet_ncard_eq_sum_degree]
    have hcomp : ∀ C ∈ graphComponents G,
        2 * (inducedFin G C).edgeSet.ncard = ∑ u ∈ C, G.degree u := by
      intro C hC
      rw [two_mul_inducedFin_edgeSet_ncard]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hcl := (mem_graphComponents_spec G hC).2.2 u hu
      have heq : C.filter (G.Adj u) = G.neighborFinset u := by
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨hcl w h, h⟩⟩
      rw [heq]; rfl
    rw [Finset.sum_congr rfl hcomp]
    have hbi := Finset.sum_biUnion (graphComponents_pairwiseDisjoint G) (f := fun u => G.degree u)
    rw [graphComponents_biUnion] at hbi
    exact hbi.symm
  omega

lemma graphComponents_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    (graphComponents G).Nonempty := by
  classical
  exact ⟨compOf G ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

lemma component_min_degree_bounds {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hδ : ∀ v, d ≤ G.degree v) {C : Finset (Fin n)} (hC : C ∈ graphComponents G) :
    d + 1 ≤ C.card ∧ d * C.card ≤ 2 * (inducedFin G C).edgeSet.ncard := by
  rcases mem_graphComponents_spec G hC with ⟨⟨u₀, hu₀⟩, _, hcl⟩
  have hcard : d + 1 ≤ C.card := by
    have hsub : insert u₀ (G.neighborFinset u₀) ⊆ C := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hnbr
      · exact hu₀
      · exact hcl u₀ hu₀ w ((SimpleGraph.mem_neighborFinset G u₀ w).mp hnbr)
    have hnot : u₀ ∉ G.neighborFinset u₀ := by
      rw [SimpleGraph.mem_neighborFinset]
      exact G.loopless.irrefl u₀
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hle
    have hdeg := hδ u₀
    change d ≤ (G.neighborFinset u₀).card at hdeg
    omega
  have hedge : d * C.card ≤ 2 * (inducedFin G C).edgeSet.ncard := by
    rw [two_mul_inducedFin_edgeSet_ncard]
    calc d * C.card = ∑ _u ∈ C, d := by simp [mul_comm]
      _ ≤ ∑ u ∈ C, (C.filter (G.Adj u)).card := by
          refine Finset.sum_le_sum fun u hu => ?_
          have heq : C.filter (G.Adj u) = G.neighborFinset u := by
            ext w
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨hcl u hu w h, h⟩⟩
          rw [heq]
          exact hδ u
  exact ⟨hcard, hedge⟩

/-- Isomorphism equivalence classes of connected components of `G`. -/
noncomputable def compTypeClasses {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Finset (Finset (Fin n))) := by
  classical
  exact (graphComponents G).image (fun C =>
    (graphComponents G).filter (fun C' => Nonempty (inducedFin G C ≃g inducedFin G C')))

/-- Total component-type entropy `r * H(w) = ∑_i t_i * log (r / t_i)`. -/
noncomputable def compEntropySum {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ cls ∈ compTypeClasses G,
    (cls.card : ℝ) * Real.log (((graphComponents G).card : ℝ) / (cls.card : ℝ))

lemma compTypeClasses_spec {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∀ cls ∈ compTypeClasses G, cls.Nonempty ∧ cls ⊆ graphComponents G ∧
      (∀ C₁ ∈ cls, ∀ C₂ ∈ cls, Nonempty (inducedFin G C₁ ≃g inducedFin G C₂))) ∧
    (compTypeClasses G : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id ∧
    (compTypeClasses G).biUnion id = graphComponents G ∧
    (∀ cls₁ ∈ compTypeClasses G, ∀ cls₂ ∈ compTypeClasses G, cls₁ ≠ cls₂ →
      ∀ C₁ ∈ cls₁, ∀ C₂ ∈ cls₂, IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂)) := by
  classical
  have h1 : ∀ cls ∈ compTypeClasses G, cls.Nonempty ∧ cls ⊆ graphComponents G ∧
      (∀ C₁ ∈ cls, ∀ C₂ ∈ cls, Nonempty (inducedFin G C₁ ≃g inducedFin G C₂)) := by
    intro cls hcls
    rcases Finset.mem_image.mp hcls with ⟨C, hC, rfl⟩
    refine ⟨⟨C, Finset.mem_filter.mpr ⟨hC, ⟨SimpleGraph.Iso.refl⟩⟩⟩,
      Finset.filter_subset _ _, fun C₁ h₁ C₂ h₂ => ?_⟩
    rcases (Finset.mem_filter.mp h₁).2 with ⟨e₁⟩
    rcases (Finset.mem_filter.mp h₂).2 with ⟨e₂⟩
    exact ⟨e₁.symm.trans e₂⟩
  have hdisj : (compTypeClasses G : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id := by
    intro cls₁ h₁ cls₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨C₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨C₂, _, rfl⟩
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro C hC₁ hC₂
    rcases (Finset.mem_filter.mp hC₁).2 with ⟨e₁⟩
    rcases (Finset.mem_filter.mp hC₂).2 with ⟨e₂⟩
    apply hne
    ext D
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hD, ⟨e⟩⟩ => ⟨hD, ⟨e₂.trans (e₁.symm.trans e)⟩⟩,
      fun ⟨hD, ⟨e⟩⟩ => ⟨hD, ⟨e₁.trans (e₂.symm.trans e)⟩⟩⟩
  have hbi : (compTypeClasses G).biUnion id = graphComponents G := by
    ext C
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨cls, hcls, hC⟩
      exact (h1 cls hcls).2.1 hC
    · intro hC
      refine ⟨(graphComponents G).filter (fun C' => Nonempty (inducedFin G C ≃g inducedFin G C')),
        Finset.mem_image.mpr ⟨C, hC, rfl⟩,
        Finset.mem_filter.mpr ⟨hC, ⟨SimpleGraph.Iso.refl⟩⟩⟩
  have hne_iso : ∀ cls₁ ∈ compTypeClasses G, ∀ cls₂ ∈ compTypeClasses G, cls₁ ≠ cls₂ →
      ∀ C₁ ∈ cls₁, ∀ C₂ ∈ cls₂, IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂) := by
    intro cls₁ h₁ cls₂ h₂ hne C₁ hC₁ C₂ hC₂
    refine ⟨fun e => ?_⟩
    rcases Finset.mem_image.mp h₁ with ⟨R₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨R₂, _, rfl⟩
    rcases (Finset.mem_filter.mp hC₁).2 with ⟨e₁⟩
    rcases (Finset.mem_filter.mp hC₂).2 with ⟨e₂⟩
    have hC₁_in_2 : C₁ ∈ (graphComponents G).filter
        (fun C' => Nonempty (inducedFin G R₂ ≃g inducedFin G C')) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hC₁).1, ⟨e₂.trans e.symm⟩⟩
    exact Finset.disjoint_left.mp (hdisj h₁ h₂ hne) hC₁ hC₁_in_2
  exact ⟨h1, hdisj, hbi, hne_iso⟩

lemma sum_card_compTypeClasses {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ cls ∈ compTypeClasses G, cls.card = (graphComponents G).card := by
  have hspec := compTypeClasses_spec G
  have h := Finset.card_biUnion hspec.2.1
  rw [hspec.2.2.1] at h
  exact h.symm

lemma iso_card_and_edges_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C₁ C₂ : Finset (Fin n)} (hiso : Nonempty (inducedFin G C₁ ≃g inducedFin G C₂)) :
    C₁.card = C₂.card ∧ (inducedFin G C₁).edgeSet.ncard = (inducedFin G C₂).edgeSet.ncard := by
  rcases hiso with ⟨e⟩
  have hcard : C₁.card = C₂.card := by
    have := Fintype.card_congr e.toEquiv
    simpa [Fintype.card_fin] using this
  have h1 : (inducedFin G C₁).IsContained (inducedFin G C₂) :=
    ⟨⟨e.toHom, e.injective⟩⟩
  have h2 : (inducedFin G C₂).IsContained (inducedFin G C₁) :=
    ⟨⟨e.symm.toHom, e.symm.injective⟩⟩
  exact ⟨hcard, le_antisymm (edgeSet_ncard_le_of_isContained h1)
    (edgeSet_ncard_le_of_isContained h2)⟩

/-- Chain rule + Gibbs inequality: if every `(k, a)` class has at most `exp(a * X)` distinct
isomorphism types, then `r * H(w) ≤ e(G) * (X + 1)`. -/
theorem entropy_le_of_class_type_caps {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (hd : 16 ≤ d) (hδ : ∀ v, d ≤ G.degree v) (X : ℝ)
    (hcap : ∀ k a : ℕ,
      (((compTypeClasses G).filter (fun cls =>
        ∀ C ∈ cls, C.card = k ∧ (inducedFin G C).edgeSet.ncard = a)).card : ℝ) ≤
        Real.exp ((a : ℝ) * X)) :
    compEntropySum G ≤ (G.edgeSet.ncard : ℝ) * (X + 1) := by
  classical
  have hspec := compTypeClasses_spec G
  set r : ℕ := (graphComponents G).card
  have hr_pos : 0 < r := (graphComponents_nonempty G hn).card_pos
  have hr_r : (0 : ℝ) < (r : ℝ) := by positivity
  -- Map each type class to its common `(k, a)` signature
  let sig : Finset (Finset (Fin n)) → ℕ × ℕ := fun cls =>
    if h : cls.Nonempty then
      (h.choose.card, (inducedFin G h.choose).edgeSet.ncard)
    else (0, 0)
  have hsig_eq : ∀ cls ∈ compTypeClasses G, ∀ C ∈ cls,
      C.card = (sig cls).1 ∧ (inducedFin G C).edgeSet.ncard = (sig cls).2 := by
    intro cls hcls C hC
    have hne := (hspec.1 cls hcls).1
    simp only [sig, dite_eq_left hne]
    exact iso_card_and_edges_eq G ((hspec.1 cls hcls).2.2 C hC hne.choose hne.choose_spec)
  let P : Finset (ℕ × ℕ) := (compTypeClasses G).image sig
  let Tka : ℕ × ℕ → Finset (Finset (Finset (Fin n))) := fun p =>
    (compTypeClasses G).filter (fun cls => sig cls = p)
  let rka : ℕ × ℕ → ℕ := fun p => ∑ cls ∈ Tka p, cls.card
  have hTka_eq : ∀ p ∈ P, Tka p = (compTypeClasses G).filter (fun cls =>
      ∀ C ∈ cls, C.card = p.1 ∧ (inducedFin G C).edgeSet.ncard = p.2) := by
    intro p _
    ext cls
    simp only [Tka, Finset.mem_filter]
    constructor
    · rintro ⟨hcls, rfl⟩
      exact ⟨hcls, fun C hC => hsig_eq cls hcls C hC⟩
    · rintro ⟨hcls, hall⟩
      refine ⟨hcls, ?_⟩
      rcases (hspec.1 cls hcls).1 with ⟨C₀, hC₀⟩
      have h1 := hsig_eq cls hcls C₀ hC₀
      have h2 := hall C₀ hC₀
      exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  have hrka_pos : ∀ p ∈ P, 0 < rka p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨cls, hcls, rfl⟩
    have hmem : cls ∈ Tka (sig cls) := Finset.mem_filter.mpr ⟨hcls, rfl⟩
    have hcpos : 0 < cls.card := (hspec.1 cls hcls).1.card_pos
    exact lt_of_lt_of_le hcpos
      (Finset.single_le_sum (f := Finset.card) (fun _ _ => Nat.zero_le _) hmem)
  have hsum_rka : ∑ p ∈ P, rka p = r := by
    have h1 : ∑ p ∈ P, ∑ cls ∈ Tka p, cls.card = ∑ cls ∈ compTypeClasses G, cls.card := by
      simpa [P, Tka] using
        (Finset.sum_fiberwise_of_maps_to (s := compTypeClasses G) (t := P) (g := sig)
          (f := Finset.card) (fun cls hcls => Finset.mem_image.mpr ⟨cls, hcls, rfl⟩))
    rw [h1, sum_card_compTypeClasses]
  have hsum_edges : ∑ p ∈ P, p.2 * rka p = G.edgeSet.ncard := by
    rw [← sum_edges_graphComponents G, ← hspec.2.2.1,
      Finset.sum_biUnion hspec.2.1]
    have h1 : ∑ p ∈ P, p.2 * rka p =
        ∑ p ∈ P, ∑ cls ∈ Tka p, ∑ C ∈ cls, (inducedFin G C).edgeSet.ncard := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cls hcls => ?_
      rcases Finset.mem_filter.mp hcls with ⟨hcls_mem, hsig_p⟩
      have heq : ∀ C ∈ cls, (inducedFin G C).edgeSet.ncard = p.2 := fun C hC =>
        (hsig_eq cls hcls_mem C hC).2.trans (congrArg Prod.snd hsig_p)
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1]
    simpa [P, Tka] using
      (Finset.sum_fiberwise_of_maps_to (s := compTypeClasses G) (t := P) (g := sig)
        (f := fun cls => ∑ C ∈ cls, (inducedFin G C).edgeSet.ncard)
        (fun cls hcls => Finset.mem_image.mpr ⟨cls, hcls, rfl⟩))
  -- Split `compEntropySum G` into within-class and between-class sums
  have hsplit : compEntropySum G =
      (∑ p ∈ P, ∑ cls ∈ Tka p, (cls.card : ℝ) * Real.log ((rka p : ℝ) / (cls.card : ℝ))) +
      (∑ p ∈ P, (rka p : ℝ) * Real.log ((r : ℝ) / (rka p : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    unfold compEntropySum
    rw [← Finset.sum_fiberwise_of_maps_to (s := compTypeClasses G) (t := P) (g := sig)
      (fun cls hcls => Finset.mem_image.mpr ⟨cls, hcls, rfl⟩)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hrp_pos : (0 : ℝ) < (rka p : ℝ) := by exact_mod_cast hrka_pos p hp
    have hterm : ∀ cls ∈ Tka p,
        (cls.card : ℝ) * Real.log ((r : ℝ) / (cls.card : ℝ)) =
        (cls.card : ℝ) * Real.log ((rka p : ℝ) / (cls.card : ℝ)) +
        (cls.card : ℝ) * Real.log ((r : ℝ) / (rka p : ℝ)) := by
      intro cls hcls
      have hcls_mem : cls ∈ compTypeClasses G := (Finset.mem_filter.mp hcls).1
      have hc_pos : (0 : ℝ) < (cls.card : ℝ) := by exact_mod_cast (hspec.1 cls hcls_mem).1.card_pos
      rw [Real.log_div hr_r.ne' hc_pos.ne', Real.log_div hrp_pos.ne' hc_pos.ne',
        Real.log_div hr_r.ne' hrp_pos.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 2
    exact (Nat.cast_sum _ _).symm
  -- Bound 1: Within-class entropy
  have hwithin :
      ∑ p ∈ P, ∑ cls ∈ Tka p, (cls.card : ℝ) * Real.log ((rka p : ℝ) / (cls.card : ℝ)) ≤
        (G.edgeSet.ncard : ℝ) * X := by
    have hstep : ∀ p ∈ P,
        ∑ cls ∈ Tka p, (cls.card : ℝ) * Real.log ((rka p : ℝ) / (cls.card : ℝ)) ≤
          ((p.2 * rka p : ℕ) : ℝ) * X := by
      intro p hp
      have hrp_pos : (0 : ℝ) < (rka p : ℝ) := by exact_mod_cast hrka_pos p hp
      have hTne : (Tka p).Nonempty := by
        rcases Finset.mem_image.mp hp with ⟨cls, hcls, rfl⟩
        exact ⟨cls, Finset.mem_filter.mpr ⟨hcls, rfl⟩⟩
      let w : Finset (Finset (Fin n)) → ℝ := fun cls => (cls.card : ℝ) / (rka p : ℝ)
      have hw0 : ∀ cls ∈ Tka p, 0 ≤ w cls := fun cls _ =>
        div_nonneg (Nat.cast_nonneg cls.card) hrp_pos.le
      have hw1 : ∑ cls ∈ Tka p, w cls = 1 := by
        dsimp [w]
        rw [← Finset.sum_div]
        have hs : (∑ cls ∈ Tka p, (cls.card : ℝ)) = (rka p : ℝ) :=
          (Nat.cast_sum (Tka p) Finset.card).symm
        rw [hs, div_self hrp_pos.ne']
      have hent := shannon_entropy_le_log_card (Tka p) w hw0 hw1 hTne
      have hmul := mul_le_mul_of_nonneg_left hent hrp_pos.le
      have hlhs : (rka p : ℝ) * ∑ cls ∈ Tka p, -(w cls * Real.log (w cls)) =
          ∑ cls ∈ Tka p, (cls.card : ℝ) * Real.log ((rka p : ℝ) / (cls.card : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun cls hcls => ?_
        have hcls_mem : cls ∈ compTypeClasses G := (Finset.mem_filter.mp hcls).1
        have hc_pos : (0 : ℝ) < (cls.card : ℝ) := by
          exact_mod_cast (hspec.1 cls hcls_mem).1.card_pos
        dsimp [w]
        rw [Real.log_div hc_pos.ne' hrp_pos.ne', Real.log_div hrp_pos.ne' hc_pos.ne']
        field_simp [hrp_pos.ne']
        ring
      have hlog_cap : Real.log ((Tka p).card : ℝ) ≤ (p.2 : ℝ) * X := by
        rw [hTka_eq p hp]
        have hpos : (0 : ℝ) < (((compTypeClasses G).filter (fun cls =>
            ∀ C ∈ cls, C.card = p.1 ∧ (inducedFin G C).edgeSet.ncard = p.2)).card : ℝ) := by
          rw [← hTka_eq p hp]
          exact_mod_cast hTne.card_pos
        exact (Real.log_le_iff_le_exp hpos).mpr (hcap p.1 p.2)
      calc ∑ cls ∈ Tka p, (cls.card : ℝ) * Real.log ((rka p : ℝ) / (cls.card : ℝ))
          = (rka p : ℝ) * ∑ cls ∈ Tka p, -(w cls * Real.log (w cls)) := hlhs.symm
        _ ≤ (rka p : ℝ) * Real.log ((Tka p).card : ℝ) := hmul
        _ ≤ (rka p : ℝ) * ((p.2 : ℝ) * X) := mul_le_mul_of_nonneg_left hlog_cap hrp_pos.le
        _ = ((p.2 * rka p : ℕ) : ℝ) * X := by push_cast; ring
    calc ∑ p ∈ P, ∑ cls ∈ Tka p, (cls.card : ℝ) * Real.log ((rka p : ℝ) / (cls.card : ℝ))
        ≤ ∑ p ∈ P, ((p.2 * rka p : ℕ) : ℝ) * X := Finset.sum_le_sum hstep
      _ = (∑ p ∈ P, ((p.2 * rka p : ℕ) : ℝ)) * X := (Finset.sum_mul _ _ _).symm
      _ = (G.edgeSet.ncard : ℝ) * X := by
          congr 1; exact_mod_cast hsum_edges
  -- Bound 2: Between-class entropy via Gibbs' inequality with `q(k, a) = 1 / (4 * a^3)`
  have hp_bounds : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 ≤ 2 * p.2 ∧ 14 ≤ p.2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨cls, hcls, rfl⟩
    rcases (hspec.1 cls hcls).1 with ⟨C, hC⟩
    have hCg : C ∈ graphComponents G := (hspec.1 cls hcls).2.1 hC
    have hdeg := component_min_degree_bounds G hδ hCg
    have hse := hsig_eq cls hcls C hC
    rw [← hse.1, ← hse.2]
    refine ⟨by omega, by nlinarith, by nlinarith⟩
  let q : ℕ × ℕ → ℝ := fun p => 1 / (4 * (p.2 : ℝ) ^ 3)
  have hsum_q : ∑ p ∈ P, q p ≤ 1 := by
    let Amax : ℕ := P.sup Prod.snd
    have hPsub : P ⊆ ((Finset.Icc 1 Amax).sigma (fun a => Finset.Icc 1 (2 * a))).image
        (fun x => (x.2, x.1)) := by
      intro p hp
      have hb := hp_bounds p hp
      have ha_le : p.2 ≤ Amax := Finset.le_sup (f := Prod.snd) hp
      refine Finset.mem_image.mpr ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ?_, rfl⟩
      exact ⟨Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 14) hb.2.2, ha_le⟩,
        Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩⟩
    have hq_nn : ∀ p, 0 ≤ q p := fun _ => by dsimp [q]; positivity
    calc ∑ p ∈ P, q p
        ≤ ∑ p ∈ ((Finset.Icc 1 Amax).sigma (fun a => Finset.Icc 1 (2 * a))).image
            (fun x => (x.2, x.1)), q p :=
          Finset.sum_le_sum_of_subset_of_nonneg hPsub fun p _ _ => hq_nn p
      _ = ∑ x ∈ (Finset.Icc 1 Amax).sigma (fun a => Finset.Icc 1 (2 * a)), q (x.2, x.1) := by
          rw [Finset.sum_image]
          intro x _ y _ hxy
          cases x; cases y
          simp only [Prod.mk.injEq] at hxy
          exact Sigma.ext hxy.2 (heq_of_eq hxy.1)
      _ = ∑ a ∈ Finset.Icc 1 Amax, ∑ _k ∈ Finset.Icc 1 (2 * a), (1 : ℝ) / (4 * (a : ℝ) ^ 3) := by
          rw [Finset.sum_sigma]
      _ = (1 / 2 : ℝ) * ∑ a ∈ Finset.Icc 1 Amax, (1 : ℝ) / ((a : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_pos : (0 : ℝ) < (a : ℝ) := by
            have := (Finset.mem_Icc.mp ha).1; positivity
          rw [Finset.sum_const, Nat.card_Icc, show 2 * a + 1 - 1 = 2 * a by omega,
            nsmul_eq_mul]
          push_cast
          field_simp [ha_pos.ne']
          ring
      _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two Amax) (by norm_num)
      _ = 1 := by norm_num
  have hbetween : ∑ p ∈ P, (rka p : ℝ) * Real.log ((r : ℝ) / (rka p : ℝ)) ≤
      (G.edgeSet.ncard : ℝ) := by
    have hterm : ∀ p ∈ P,
        (rka p : ℝ) * Real.log ((r : ℝ) / (rka p : ℝ)) ≤
          ((p.2 * rka p : ℕ) : ℝ) + ((r : ℝ) * q p - (rka p : ℝ)) := by
      intro p hp
      have hb := hp_bounds p hp
      have hrp_pos : (0 : ℝ) < (rka p : ℝ) := by exact_mod_cast hrka_pos p hp
      have ha_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr (by have := hb.2.2; omega)
      have hq_pos : 0 < q p := by dsimp [q]; positivity
      have hgibbs := Real.log_le_sub_one_of_pos (div_pos (mul_pos hr_r hq_pos) hrp_pos)
      have hmul := mul_le_mul_of_nonneg_left hgibbs hrp_pos.le
      have hlog_eq : Real.log ((r : ℝ) * q p / (rka p : ℝ)) =
          Real.log ((r : ℝ) / (rka p : ℝ)) - Real.log (4 * (p.2 : ℝ) ^ 3) := by
        dsimp [q]
        rw [Real.log_div (mul_pos hr_r (by positivity)).ne' hrp_pos.ne',
          Real.log_mul hr_r.ne' (by positivity),
          Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
          Real.log_div hr_r.ne' hrp_pos.ne']
        ring
      have hsimp : (rka p : ℝ) * ((r : ℝ) * q p / (rka p : ℝ) - 1) =
          (r : ℝ) * q p - (rka p : ℝ) := by
        field_simp [hrp_pos.ne']
      rw [hlog_eq, hsimp] at hmul
      have hlog4 := log_four_mul_cube_le hb.2.2
      have hmul4 : (rka p : ℝ) * Real.log (4 * (p.2 : ℝ) ^ 3) ≤ ((p.2 * rka p : ℕ) : ℝ) := by
        push_cast
        nlinarith
      linarith
    calc ∑ p ∈ P, (rka p : ℝ) * Real.log ((r : ℝ) / (rka p : ℝ))
        ≤ ∑ p ∈ P, (((p.2 * rka p : ℕ) : ℝ) + ((r : ℝ) * q p - (rka p : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ P, ((p.2 * rka p : ℕ) : ℝ)) +
          ((r : ℝ) * (∑ p ∈ P, q p) - ∑ p ∈ P, (rka p : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ (G.edgeSet.ncard : ℝ) + ((r : ℝ) * 1 - (r : ℝ)) := by
          have h1 : (∑ p ∈ P, ((p.2 * rka p : ℕ) : ℝ)) = (G.edgeSet.ncard : ℝ) := by
            exact_mod_cast hsum_edges
          have h2 : (∑ p ∈ P, (rka p : ℝ)) = (r : ℝ) := by exact_mod_cast hsum_rka
          rw [h1, h2]
          nlinarith
      _ = (G.edgeSet.ncard : ℝ) := by ring
  linarith

/-- Contrapositive extraction: if `compEntropySum G > e(G) * (X + 1)`, some `(k, a)` class
has at least `exp(a * X)` pairwise non-isomorphic connected components. -/
theorem exists_diverse_class_of_entropy_gt {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0 < n) (hd : 16 ≤ d) (hδ : ∀ v, d ≤ G.degree v) (X : ℝ)
    (hent : (G.edgeSet.ncard : ℝ) * (X + 1) < compEntropySum G) :
    ∃ (k a : ℕ) (𝒞 : Finset (Finset (Fin n))),
      (∀ C ∈ 𝒞, C.Nonempty ∧ (inducedFin G C).Connected ∧
        (∀ u ∈ C, ∀ v : Fin n, G.Adj u v → v ∈ C) ∧
        C.card = k ∧ (inducedFin G C).edgeSet.ncard = a) ∧
      (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂)) ∧
      Real.exp ((a : ℝ) * X) ≤ (𝒞.card : ℝ) := by
  classical
  by_contra hnone
  have hcap : ∀ k a : ℕ,
      (((compTypeClasses G).filter (fun cls =>
        ∀ C ∈ cls, C.card = k ∧ (inducedFin G C).edgeSet.ncard = a)).card : ℝ) ≤
        Real.exp ((a : ℝ) * X) := by
    intro k a
    by_contra hgt
    push Not at hgt
    let Tka := (compTypeClasses G).filter (fun cls =>
      ∀ C ∈ cls, C.card = k ∧ (inducedFin G C).edgeSet.ncard = a)
    have hspec := compTypeClasses_spec G
    let rep : Finset (Finset (Fin n)) → Finset (Fin n) := fun cls =>
      if h : cls.Nonempty then h.choose else ∅
    let 𝒞 : Finset (Finset (Fin n)) := Tka.image rep
    have hrep_mem : ∀ cls ∈ Tka, rep cls ∈ cls := by
      intro cls hcls
      have hne := (hspec.1 cls (Finset.mem_filter.mp hcls).1).1
      simp only [rep, dite_eq_left hne]
      exact hne.choose_spec
    have hinj : Set.InjOn rep (Tka : Set (Finset (Finset (Fin n)))) := by
      intro cls₁ h₁ cls₂ h₂ heq
      by_contra hne
      have hdisj := hspec.2.1 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne
      exact Finset.disjoint_left.mp hdisj (hrep_mem cls₁ h₁) (heq ▸ hrep_mem cls₂ h₂)
    have hcard_eq : 𝒞.card = Tka.card := Finset.card_image_of_injOn hinj
    apply hnone
    refine ⟨k, a, 𝒞, ?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨cls, hcls, rfl⟩
      have hcls_mem := (Finset.mem_filter.mp hcls).1
      have hka := (Finset.mem_filter.mp hcls).2 (rep cls) (hrep_mem cls hcls)
      have hCg := (hspec.1 cls hcls_mem).2.1 (hrep_mem cls hcls)
      have hsp := mem_graphComponents_spec G hCg
      exact ⟨hsp.1, hsp.2.1, hsp.2.2, hka.1, hka.2⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨cls₁, hcls₁, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨cls₂, hcls₂, rfl⟩
      have hcls_ne : cls₁ ≠ cls₂ := fun heq => hne (congrArg rep heq)
      exact hspec.2.2.2 cls₁ (Finset.mem_filter.mp hcls₁).1
        cls₂ (Finset.mem_filter.mp hcls₂).1 hcls_ne _ (hrep_mem cls₁ hcls₁) _ (hrep_mem cls₂ hcls₂)
    · rw [hcard_eq]; exact hgt.le
  linarith [entropy_le_of_class_type_caps G hn hd hδ X hcap]

/-- Edge-image set of a graph copy `φ : G.Copy H`. -/
def edgeImage {n N : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {H : SimpleGraph (Fin N)} (φ : G.Copy H) : Finset (Sym2 (Fin N)) :=
  G.edgeFinset.image (Sym2.map φ)

/-- Permuting isomorphic connected components yields at least `∏ t_i!` distinct copies of `G`
in `H` with the same edge-image set. -/
lemma prod_factorial_le_card_copy_fiber {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin N)) (φ : G.Copy H) :
    ∏ cls ∈ compTypeClasses G, cls.card.factorial ≤
      Nat.card { ψ : G.Copy H // edgeImage ψ = edgeImage φ } := by
  classical
  have hspec := compTypeClasses_spec G
  -- For each class pick a representative and chosen isomorphisms to every member
  let rep : ∀ cls : compTypeClasses G, Finset (Fin n) := fun cls =>
    (hspec.1 cls.1 cls.2).1.choose
  have hrep_mem : ∀ cls : compTypeClasses G, rep cls ∈ cls.1 := fun cls =>
    (hspec.1 cls.1 cls.2).1.choose_spec
  let iso : ∀ (cls : compTypeClasses G) (C : cls.1),
      inducedFin G (rep cls) ≃g inducedFin G C.1 := fun cls C =>
    ((hspec.1 cls.1 cls.2).2.2 (rep cls) (hrep_mem cls) C.1 C.2).some
  -- Class of a vertex `v`
  let clsOf : Fin n → compTypeClasses G := fun v =>
    let C := compOf G v
    have hC : C ∈ graphComponents G := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    let cls := (graphComponents G).filter (fun C' => Nonempty (inducedFin G C ≃g inducedFin G C'))
    ⟨cls, Finset.mem_image.mpr ⟨C, hC, rfl⟩⟩
  have hcomp_in_cls : ∀ v : Fin n, compOf G v ∈ (clsOf v).1 := by
    intro v
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩,
      ⟨SimpleGraph.Iso.refl⟩⟩
  -- Index of `v` in `compOf G v`
  let idxOf : ∀ (C : Finset (Fin n)) (v : Fin n), v ∈ C → Fin C.card := fun C v hv =>
    (Finset.range_orderEmbOfFin C rfl ▸ hv : v ∈ Set.range (C.orderEmbOfFin rfl)).choose
  have hidxOf_spec : ∀ (C : Finset (Fin n)) (v : Fin n) (hv : v ∈ C),
      C.orderEmbOfFin rfl (idxOf C v hv) = v := fun C v hv =>
    (Finset.range_orderEmbOfFin C rfl ▸ hv : v ∈ Set.range (C.orderEmbOfFin rfl)).choose_spec
  -- Build an automorphism of `G` from a tuple of permutations of each type class
  let PermFam := ∀ cls : compTypeClasses G, Equiv.Perm cls.1
  let mapVert : PermFam → Fin n → Fin n := fun σ v =>
    let cls := clsOf v
    let C : cls.1 := ⟨compOf G v, hcomp_in_cls v⟩
    let C' : cls.1 := σ cls C
    let i : Fin C.1.card := idxOf C.1 v (self_mem_compOf G v)
    C'.1.orderEmbOfFin rfl (iso cls C' ((iso cls C).symm i))
  have hmap_mem : ∀ (σ : PermFam) (v : Fin n),
      mapVert σ v ∈ (σ (clsOf v) ⟨compOf G v, hcomp_in_cls v⟩).1 := fun σ v =>
    Finset.orderEmbOfFin_mem _ rfl _
  have hclsOf_eq : ∀ {u v : Fin n}, compOf G u = compOf G v → clsOf u = clsOf v := by
    intro u v heq
    apply Subtype.ext
    dsimp [clsOf]
    rw [heq]
  have hmap_eq : ∀ (σ : PermFam) (v : Fin n) (cls : compTypeClasses G) (C : cls.1)
      (hvC : v ∈ C.1), C.1 = compOf G v → cls = clsOf v →
      mapVert σ v =
        (σ cls C).1.orderEmbOfFin rfl (iso cls (σ cls C) ((iso cls C).symm (idxOf C.1 v hvC))) := by
    intro σ v cls C hvC hC hcls
    subst hcls
    rcases C with ⟨Cval, hCmem⟩
    dsimp only at hC
    subst hC
    rfl
  have hmap_comp : ∀ (σ : PermFam) (v : Fin n),
      compOf G (mapVert σ v) = (σ (clsOf v) ⟨compOf G v, hcomp_in_cls v⟩).1 := by
    intro σ v
    let C' := (σ (clsOf v) ⟨compOf G v, hcomp_in_cls v⟩).1
    have hC'g : C' ∈ graphComponents G :=
      (hspec.1 (clsOf v).1 (clsOf v).2).2.1 (σ (clsOf v) ⟨compOf G v, hcomp_in_cls v⟩).2
    rcases Finset.mem_image.mp hC'g with ⟨w, _, hw⟩
    have hm : mapVert σ v ∈ compOf G w := hw.symm ▸ hmap_mem σ v
    exact (compOf_eq_of_mem G hm).trans hw
  have hmap_inv : ∀ (σ : PermFam) (v : Fin n),
      mapVert (fun cls => (σ cls)⁻¹) (mapVert σ v) = v := by
    intro σ v
    set w := mapVert σ v
    have hcompw : compOf G w = (σ (clsOf v) ⟨compOf G v, hcomp_in_cls v⟩).1 := hmap_comp σ v
    have hclsw : clsOf w = clsOf v := by
      apply Subtype.ext
      by_contra hne
      have hdisj := hspec.2.1 (clsOf w).2 (clsOf v).2 hne
      have hw1 : compOf G w ∈ (clsOf w).1 := hcomp_in_cls w
      have hw2 : compOf G w ∈ (clsOf v).1 := hcompw ▸ (σ (clsOf v) _).2
      exact Finset.disjoint_left.mp hdisj hw1 hw2
    let cls := clsOf v
    let C : cls.1 := ⟨compOf G v, hcomp_in_cls v⟩
    let C' : cls.1 := σ cls C
    have hinv_eq := hmap_eq (fun c => (σ c)⁻¹) w cls C' (hmap_mem σ v) hcompw.symm hclsw.symm
    have hperm : (σ cls)⁻¹ C' = C := Equiv.symm_apply_apply (σ cls) C
    rw [hinv_eq, hperm]
    have hidx : idxOf C'.1 w (hmap_mem σ v) =
        iso cls C' ((iso cls C).symm (idxOf C.1 v (self_mem_compOf G v))) :=
      (C'.1.orderEmbOfFin rfl).injective (hidxOf_spec C'.1 w (hmap_mem σ v))
    rw [hidx, RelIso.symm_apply_apply, RelIso.apply_symm_apply,
      hidxOf_spec C.1 v (self_mem_compOf G v)]
  have hmap_adj : ∀ (σ : PermFam) {u v : Fin n},
      G.Adj u v → G.Adj (mapVert σ u) (mapVert σ v) := by
    intro σ u v huv
    have hcomp_eq : compOf G u = compOf G v :=
      (compOf_eq_of_mem G (compOf_closed G (self_mem_compOf G u) huv)).symm
    have hcls_eq : clsOf u = clsOf v := hclsOf_eq hcomp_eq
    let cls := clsOf u
    let C : cls.1 := ⟨compOf G u, hcomp_in_cls u⟩
    let C' : cls.1 := σ cls C
    have hvC : v ∈ C.1 := compOf_closed G (self_mem_compOf G u) huv
    have hmu : mapVert σ u =
        C'.1.orderEmbOfFin rfl
          (iso cls C' ((iso cls C).symm (idxOf C.1 u (self_mem_compOf G u)))) :=
      rfl
    have hmv : mapVert σ v =
        C'.1.orderEmbOfFin rfl (iso cls C' ((iso cls C).symm (idxOf C.1 v hvC))) :=
      hmap_eq σ v cls C hvC hcomp_eq hcls_eq
    rw [hmu, hmv]
    change (inducedFin G C'.1).Adj _ _
    rw [(iso cls C').map_rel_iff, (iso cls C).symm.map_rel_iff]
    change G.Adj (C.1.orderEmbOfFin rfl (idxOf C.1 u (self_mem_compOf G u)))
      (C.1.orderEmbOfFin rfl (idxOf C.1 v hvC))
    rw [hidxOf_spec C.1 u (self_mem_compOf G u), hidxOf_spec C.1 v hvC]
    exact huv
  -- Inject `PermFam` into the fiber `{ ψ : G.Copy H // edgeImage ψ = edgeImage φ }`
  let mkAut : PermFam → G ≃g G := fun σ =>
    { toFun := mapVert σ
      invFun := mapVert (fun cls => (σ cls)⁻¹)
      left_inv := hmap_inv σ
      right_inv := fun v => by
        have := hmap_inv (fun cls => (σ cls)⁻¹) v
        simpa using this
      map_rel_iff' := by
        intro u v
        refine ⟨fun h => ?_, hmap_adj σ⟩
        have h' := hmap_adj (fun cls => (σ cls)⁻¹) h
        dsimp only [Equiv.coe_fn_mk] at h'
        rwa [hmap_inv σ u, hmap_inv σ v] at h' }
  let mkCopy : PermFam → { ψ : G.Copy H // edgeImage ψ = edgeImage φ } := fun σ =>
    ⟨φ.comp (mkAut σ).toCopy, by
      ext e
      simp only [edgeImage, Finset.mem_image, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨e', he', rfl⟩
        refine ⟨Sym2.map (mkAut σ) e', ?_, ?_⟩
        · induction e' using Sym2.ind with
          | _ u v => exact (mkAut σ).map_rel_iff.mpr he'
        · rw [Sym2.map_map]; rfl
      · rintro ⟨e', he', rfl⟩
        refine ⟨Sym2.map (mkAut σ).symm e', ?_, ?_⟩
        · induction e' using Sym2.ind with
          | _ u v => exact (mkAut σ).symm.map_rel_iff.mpr he'
        · rw [Sym2.map_map]
          have hcomp : (⇑(φ.comp (mkAut σ).toCopy) ∘ ⇑(mkAut σ).symm) = ⇑φ := by
            funext x; simp [SimpleGraph.Copy.comp]
          rw [hcomp]⟩
  have hmk_inj : Function.Injective mkCopy := by
    intro σ₁ σ₂ heq
    have hfun : ∀ v : Fin n, mapVert σ₁ v = mapVert σ₂ v := by
      intro v
      have hv := congrArg (fun x => x.1 v) heq
      exact φ.injective hv
    funext cls
    ext1 C
    rcases (mem_graphComponents_spec G ((hspec.1 cls.1 cls.2).2.1 C.2)).1 with ⟨v, hvC⟩
    have hCv : compOf G v = C.1 := by
      have hCg := (hspec.1 cls.1 cls.2).2.1 C.2
      rcases Finset.mem_image.mp hCg with ⟨w, _, hw⟩
      exact (compOf_eq_of_mem G (hw.symm ▸ hvC)).trans hw
    have hclsv : clsOf v = cls := by
      apply Subtype.ext
      by_contra hne
      have hdisj := hspec.2.1 (clsOf v).2 cls.2 hne
      exact Finset.disjoint_left.mp hdisj (hcomp_in_cls v) (hCv.symm ▸ C.2)
    have h1 := hmap_comp σ₁ v
    have h2 := hmap_comp σ₂ v
    rw [hfun v] at h1
    have h3 : (σ₁ (clsOf v) ⟨compOf G v, hcomp_in_cls v⟩).1 =
        (σ₂ (clsOf v) ⟨compOf G v, hcomp_in_cls v⟩).1 := h1.symm.trans h2
    apply Subtype.ext
    subst hclsv
    have hCeq' : (⟨compOf G v, hcomp_in_cls v⟩ : (clsOf v).1) = C := Subtype.ext hCv
    rwa [hCeq'] at h3
  have : Finite (G.Copy H) :=
    Finite.of_injective (fun ψ : G.Copy H => (ψ : Fin n → Fin N))
      (fun _ _ h => SimpleGraph.Copy.ext (congrFun h))
  have hcard_perm : Nat.card PermFam = ∏ cls ∈ compTypeClasses G, cls.card.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    calc ∏ cls : compTypeClasses G, Fintype.card (Equiv.Perm cls.1)
        = ∏ cls : compTypeClasses G, cls.1.card.factorial := by
          refine Finset.prod_congr rfl fun cls _ => ?_
          rw [Fintype.card_perm, Fintype.card_coe]
      _ = ∏ cls ∈ compTypeClasses G, cls.card.factorial := by
          rw [← Finset.prod_attach (compTypeClasses G) (fun cls => cls.card.factorial)]
          rfl
  rw [← hcard_perm]
  exact Nat.card_le_card_of_injective mkCopy hmk_inj

/- ### Part 3: Section 5.1 — Lemma 5.1 (Spanning-Forest Embedding Count) -/

private lemma exists_crossing_walk {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {a b : Fin n} (p : G.Walk a b) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ u ∈ U, ∃ z ∉ U, G.Adj u z := by
  induction p with
  | nil => exact absurd ha hb
  | @cons a c b hac p' ih =>
    by_cases hc : c ∈ U
    · exact ih hc hb
    · exact ⟨a, ha, c, hc, hac⟩

private lemma exists_spanning_forest_ordering {n : ℕ} (G : SimpleGraph (Fin n)) :
    let r := (graphComponents G).card
    ∃ L : Fin n ≃ Fin n,
      ∀ i : Fin n, r ≤ i.1 → ∃ j : Fin n, j.1 < i.1 ∧ G.Adj (L j) (L i) := by
  classical
  dsimp only
  set r := (graphComponents G).card
  have hspec : ∀ {C}, C ∈ graphComponents G →
      C.Nonempty ∧ (inducedFin G C).Connected ∧
        ∀ u ∈ C, ∀ v : Fin n, G.Adj u v → v ∈ C :=
    fun hC => mem_graphComponents_spec G hC
  -- Pick one root per component
  let compEmb : Fin r ≃ graphComponents G := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let rootFun : Fin r → Fin n := fun i => (hspec (compEmb i).2).1.choose
  have hroot_mem : ∀ i : Fin r, rootFun i ∈ (compEmb i).1 := fun i =>
    (hspec (compEmb i).2).1.choose_spec
  have hroot_inj : Function.Injective rootFun := by
    intro i₁ i₂ heq
    by_contra hne
    have hcomp_ne : (compEmb i₁).1 ≠ (compEmb i₂).1 := fun h =>
      hne (compEmb.injective (Subtype.ext h))
    have hdisj := graphComponents_pairwiseDisjoint G (compEmb i₁).2 (compEmb i₂).2 hcomp_ne
    exact Finset.disjoint_left.mp hdisj (hroot_mem i₁) (heq ▸ hroot_mem i₂)
  let L₀ : Fin r ↪ Fin n := ⟨rootFun, hroot_inj⟩
  have hr_le : r ≤ n := by
    have := sum_card_graphComponents G
    calc r = ∑ _C ∈ graphComponents G, 1 := by simp [r]
      _ ≤ ∑ C ∈ graphComponents G, C.card :=
          Finset.sum_le_sum fun C hC => (hspec hC).1.card_pos
      _ = n := this
  have hext : ∀ d, r + d ≤ n →
      ∃ L : Fin (r + d) ↪ Fin n,
        (∀ i : Fin r, L ⟨i.1, by omega⟩ = L₀ i) ∧
        (∀ i : Fin (r + d), r ≤ i.1 → ∃ j : Fin (r + d), j.1 < i.1 ∧ G.Adj (L j) (L i)) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨L₀, fun _ => rfl, fun i hi => by omega⟩
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨L, hLext, hLadj⟩
      let U : Finset (Fin n) := Finset.univ.image L
      have hUcard : U.card = r + d := by
        rw [Finset.card_image_of_injective _ L.injective, Finset.card_univ, Fintype.card_fin]
      have hex_out : ∃ y : Fin n, y ∉ U := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card
          (show (Finset.univ : Finset (Fin n)) ⊆ U from fun y _ => hall y)
        rw [Finset.card_univ, Fintype.card_fin, hUcard] at hle
        omega
      rcases hex_out with ⟨y, hy⟩
      have hCy : compOf G y ∈ graphComponents G := Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
      let ic : Fin r := compEmb.symm ⟨compOf G y, hCy⟩
      have hroot_y : rootFun ic ∈ compOf G y := by
        have h := hroot_mem ic
        simpa [ic] using h
      have hroot_U : rootFun ic ∈ U := by
        refine Finset.mem_image.mpr ⟨⟨ic.1, by omega⟩, Finset.mem_univ _, ?_⟩
        exact hLext ic
      have hreach : G.Reachable (rootFun ic) y := ((mem_compOf G).mp hroot_y).symm
      rcases hreach with ⟨p⟩
      rcases exists_crossing_walk p hroot_U hy with ⟨u, huU, z, hzU, huz⟩
      rcases Finset.mem_image.mp huU with ⟨j₀, _, rfl⟩
      let f : Fin (r + d + 1) → Fin n := fun i =>
        if h : i.1 < r + d then L ⟨i.1, h⟩ else z
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ hx
        by_cases h₁ : x₁.1 < r + d <;> by_cases h₂ : x₂.1 < r + d
        · simp only [f, dite_eq_left h₁, dite_eq_left h₂] at hx
          exact Fin.ext (by simpa using congrArg Fin.val (L.injective hx))
        · simp only [f, dite_eq_left h₁, dite_eq_right h₂] at hx
          exact absurd (hx ▸ Finset.mem_image.mpr ⟨⟨x₁.1, h₁⟩, Finset.mem_univ _, rfl⟩) hzU
        · simp only [f, dite_eq_right h₁, dite_eq_left h₂] at hx
          exact absurd (hx.symm ▸ Finset.mem_image.mpr ⟨⟨x₂.1, h₂⟩, Finset.mem_univ _, rfl⟩) hzU
        · exact Fin.ext (by omega)
      refine ⟨⟨f, hf_inj⟩, ?_, ?_⟩
      · intro i
        change f ⟨i.1, by omega⟩ = L₀ i
        simp only [f, dite_eq_left (show i.1 < r + d by omega)]
        exact hLext i
      · intro i hi
        by_cases hilt : i.1 < r + d
        · rcases hLadj ⟨i.1, hilt⟩ hi with ⟨j, hjlt, hjadj⟩
          refine ⟨⟨j.1, by omega⟩, hjlt, ?_⟩
          change G.Adj (f ⟨j.1, by omega⟩) (f i)
          simp only [f, dite_eq_left j.2, dite_eq_left hilt]
          exact hjadj
        · refine ⟨⟨j₀.1, by omega⟩, by show j₀.1 < i.1; omega, ?_⟩
          change G.Adj (f ⟨j₀.1, by omega⟩) (f i)
          simp only [f, dite_eq_left j₀.2, dite_eq_right hilt]
          exact huz
  rcases hext (n - r) (by omega) with ⟨L, _, hLadj⟩
  have hsum : r + (n - r) = n := by omega
  let e : Fin n ≃ Fin (r + (n - r)) := finCongr hsum.symm
  let L' : Fin n ↪ Fin n := e.toEmbedding.trans L
  have hbij : Function.Bijective L' := Finite.injective_iff_bijective.mp L'.injective
  refine ⟨Equiv.ofBijective L' hbij, fun i hi => ?_⟩
  rcases hLadj (e i) (by simpa [e] using hi) with ⟨j, hjlt, hjadj⟩
  exact ⟨e.symm j, by simpa [e] using hjlt, by simpa [L', e] using hjadj⟩

private lemma partial_forest_weight_sum_le_one {N : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (r : ℕ) (parent : ℕ → ℕ) (hpar : ∀ i, r ≤ i → parent i < i)
    (Vpos : Finset (Fin N)) :
    ∀ t : ℕ,
      ∑ f ∈ (Finset.univ : Finset (Fin t → Fin N)).filter (fun f =>
          (∀ i : Fin t, i.1 < r → f i ∈ Vpos) ∧
          (∀ i : Fin t, ∀ h : r ≤ i.1,
            H.Adj (f ⟨parent i.1, lt_trans (hpar i.1 h) i.2⟩) (f i))),
        (∏ i : Fin t,
          if h : r ≤ i.1 then
            (H.degree (f ⟨parent i.1, lt_trans (hpar i.1 h) i.2⟩) : ℝ)⁻¹
          else (Vpos.card : ℝ)⁻¹) ≤ 1 := by
  intro t
  induction t with
  | zero =>
    have hsub : (Finset.univ : Finset (Fin 0 → Fin N)).filter (fun f =>
        (∀ i : Fin 0, i.1 < r → f i ∈ Vpos) ∧
        (∀ i : Fin 0, ∀ h : r ≤ i.1,
          H.Adj (f ⟨parent i.1, lt_trans (hpar i.1 h) i.2⟩) (f i))) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    rw [hsub, Finset.sum_singleton]
    simp
  | succ t ih =>
    classical
    let Sprev : Finset (Fin t → Fin N) :=
      Finset.univ.filter (fun g =>
        (∀ i : Fin t, i.1 < r → g i ∈ Vpos) ∧
        (∀ i : Fin t, ∀ h : r ≤ i.1,
          H.Adj (g ⟨parent i.1, lt_trans (hpar i.1 h) i.2⟩) (g i)))
    let Scurr : Finset (Fin (t + 1) → Fin N) :=
      Finset.univ.filter (fun f =>
        (∀ i : Fin (t + 1), i.1 < r → f i ∈ Vpos) ∧
        (∀ i : Fin (t + 1), ∀ h : r ≤ i.1,
          H.Adj (f ⟨parent i.1, lt_trans (hpar i.1 h) i.2⟩) (f i)))
    let wPrev : (Fin t → Fin N) → ℝ := fun g =>
      ∏ i : Fin t,
        if h : r ≤ i.1 then
          (H.degree (g ⟨parent i.1, lt_trans (hpar i.1 h) i.2⟩) : ℝ)⁻¹
        else (Vpos.card : ℝ)⁻¹
    let wCurr : (Fin (t + 1) → Fin N) → ℝ := fun f =>
      ∏ i : Fin (t + 1),
        if h : r ≤ i.1 then
          (H.degree (f ⟨parent i.1, lt_trans (hpar i.1 h) i.2⟩) : ℝ)⁻¹
        else (Vpos.card : ℝ)⁻¹
    let choices : (Fin t → Fin N) → Finset (Fin N) := fun g =>
      if h : r ≤ t then H.neighborFinset (g ⟨parent t, hpar t h⟩) else Vpos
    let target : Finset (Σ _ : Fin t → Fin N, Fin N) := Sprev.sigma choices
    have hbij : ∑ f ∈ Scurr, wCurr f =
        ∑ p ∈ target, wPrev p.1 * ((choices p.1).card : ℝ)⁻¹ := by
      refine Finset.sum_bij
        (fun f _ => ⟨fun i => f i.castSucc, f (Fin.last t)⟩) ?_ ?_ ?_ ?_
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hroot, hadj⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro i hi; exact hroot i.castSucc hi
        · intro i hi; exact hadj i.castSucc hi
        · dsimp only [choices]
          split_ifs with hrt
          · rw [SimpleGraph.mem_neighborFinset]
            exact hadj (Fin.last t) hrt
          · exact hroot (Fin.last t) (by omega)
      · intro f₁ _ f₂ _ heq
        have h1 : (fun i : Fin t => f₁ i.castSucc) = (fun i => f₂ i.castSucc) :=
          congrArg Sigma.fst heq
        have h2 : f₁ (Fin.last t) = f₂ (Fin.last t) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        funext i
        exact Fin.lastCases h2 (fun i' => congrFun h1 i') i
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        rcases (Finset.mem_filter.mp hp1).2 with ⟨hroot, hadj⟩
        let f : Fin (t + 1) → Fin N := Fin.snoc p.1 p.2
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hi
            dsimp only [f]
            rw [Fin.snoc_last]
            have hnot : ¬(r ≤ t) := by
              simp only [Fin.val_last] at hi
              omega
            simpa [choices, hnot] using hp2
          · intro hi
            dsimp only [f]
            rw [Fin.snoc_castSucc]
            exact hroot i' hi
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hi
            dsimp only [f]
            rw [Fin.snoc_last]
            have hrt : r ≤ t := hi
            have hp2' : H.Adj (p.1 ⟨parent t, hpar t hrt⟩) p.2 := by
              simpa [choices, hrt, SimpleGraph.mem_neighborFinset] using hp2
            have hcast : (⟨parent (Fin.last t).1,
                lt_trans (hpar (Fin.last t).1 hi) (Fin.last t).2⟩ : Fin (t + 1)) =
                (⟨parent t, hpar t hrt⟩ : Fin t).castSucc := Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]
            exact hp2'
          · intro hi
            dsimp only [f]
            have hcast : (⟨parent i'.castSucc.1,
                lt_trans (hpar i'.castSucc.1 hi) i'.castSucc.2⟩ : Fin (t + 1)) =
                (⟨parent i'.1, lt_trans (hpar i'.1 hi) i'.2⟩ : Fin t).castSucc := Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hadj i' hi
        · refine Sigma.ext ?_ ?_
          · funext i; simp [f]
          · exact heq_of_eq (by simp [f])
      · intro f _
        dsimp only [wCurr, wPrev, choices]
        rw [Fin.prod_univ_castSucc]
        congr 1
        simp only [Fin.val_last]
        split_ifs with hrt
        · rfl
        · rfl
    rw [hbij, Finset.sum_sigma]
    calc ∑ g ∈ Sprev, ∑ _x ∈ choices g, wPrev g * ((choices g).card : ℝ)⁻¹
        = ∑ g ∈ Sprev, wPrev g * ((choices g).card * ((choices g).card : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ g ∈ Sprev, wPrev g * 1 := by
          refine Finset.sum_le_sum fun g _ => ?_
          have hw_nn : 0 ≤ wPrev g :=
            Finset.prod_nonneg fun i _ => by split_ifs <;> positivity
          refine mul_le_mul_of_nonneg_left ?_ hw_nn
          by_cases hc : (choices g).card = 0
          · simp [hc]
          · have hpos : (0 : ℝ) < ((choices g).card : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
            rw [mul_inv_cancel₀ hpos.ne']
      _ = ∑ g ∈ Sprev, wPrev g := by simp
      _ ≤ 1 := ih

/-- Lemma 5.1 (Spanning-forest embedding count, `Δ^S` form):
for `G` with `r` connected components, `S = n - r > 0`, `∀ v, 1 ≤ G.degree v`,
`∀ v, G.degree v ≤ Δ`, and host `H` with `m > 0` edges, the number of copies of `G` in `H`
is at most `(2m)^r * (2m / S)^S * Δ^S`. -/
theorem card_copy_spanning_forest_le {n N Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hδ : ∀ v : Fin n, 1 ≤ G.degree v) (hΔ : ∀ v : Fin n, G.degree v ≤ Δ)
    (hS : 0 < n - (graphComponents G).card) (hm : 0 < H.edgeSet.ncard) :
    let r := (graphComponents G).card
    let S := n - r
    let m := H.edgeSet.ncard
    (Nat.card (G.Copy H) : ℝ) ≤
      (2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S := by
  classical
  set r := (graphComponents G).card
  set S := n - r
  set m := H.edgeSet.ncard
  rcases exists_spanning_forest_ordering G with ⟨L, hLadj⟩
  have hpar_ex : ∀ (i : ℕ), r ≤ i → ∀ (hin : i < n),
      ∃ j : Fin n, j.1 < i ∧ G.Adj (L j) (L ⟨i, hin⟩) :=
    fun i hri hin => hLadj ⟨i, hin⟩ hri
  let parent : ℕ → ℕ := fun i =>
    if h : r ≤ i ∧ i < n then (hpar_ex i h.1 h.2).choose.1 else i - 1
  have hpar_lt : ∀ i, r ≤ i → parent i < i := by
    intro i hri
    dsimp only [parent]
    split_ifs with h
    · exact (hpar_ex i h.1 h.2).choose_spec.1
    · have hi0 : 0 < i := by
        by_contra h0
        have hi : i = 0 := by omega
        subst hi
        have hr0 : r = 0 := by omega
        have hn0 : n = 0 := by omega
        omega
      omega
  have hpar_adj : ∀ (i : Fin n) (h : r ≤ i.1),
      G.Adj (L ⟨parent i.1, lt_trans (hpar_lt i.1 h) i.2⟩) (L i) := by
    intro i h
    have hcond : r ≤ i.1 ∧ i.1 < n := ⟨h, i.2⟩
    have hspec := (hpar_ex i.1 h i.2).choose_spec.2
    have hpeq : (⟨parent i.1, lt_trans (hpar_lt i.1 h) i.2⟩ : Fin n) =
        (hpar_ex i.1 h i.2).choose := by
      apply Fin.ext
      simp only [parent, dite_eq_left hcond]
    rw [hpeq]
    exact hspec
  let Vpos : Finset (Fin N) := Finset.univ.filter (fun w => 0 < H.degree w)
  have hVpos_le : (Vpos.card : ℝ) ≤ 2 * (m : ℝ) := by
    have hnat : Vpos.card ≤ 2 * m := by
      rw [show 2 * m = ∑ w : Fin N, H.degree w from two_mul_edgeSet_ncard_eq_sum_degree H]
      calc Vpos.card = ∑ _w ∈ Vpos, 1 := by simp
        _ ≤ ∑ w ∈ Vpos, H.degree w :=
            Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
        _ ≤ ∑ w : Fin N, H.degree w := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact_mod_cast hnat
  -- Child counts `s j` for each `j : Fin n`
  let nonroots : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => r ≤ i.1)
  let s : Fin n → ℕ := fun j =>
    (nonroots.filter (fun i => parent i.1 = j.1)).card
  have hsum_s : ∑ j : Fin n, s j = S := by
    have h1 : ∑ j : Fin n, s j = nonroots.card := by
      simp only [s]
      have hfib := Finset.sum_card_fiberwise_eq_card_filter nonroots (Finset.univ : Finset (Fin n))
        (fun i => (⟨parent i.1, by
          by_cases h : r ≤ i.1
          · exact lt_trans (hpar_lt i.1 h) i.2
          · simp only [parent, dite_eq_right (by omega : ¬(r ≤ i.1 ∧ i.1 < n))]; omega⟩ : Fin n))
      simpa [Fin.ext_iff] using hfib
    rw [h1]
    have hnr : nonroots.card = n - r := by
      have hr_le : r ≤ n := by omega
      have hcompl : (Finset.univ.filter (fun i : Fin n => i.1 < r)).card = r := by
        trans (Finset.univ : Finset (Fin r)).card
        · refine Finset.card_bij (fun (i : Fin n) hi =>
              (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin r)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := r)) h)
          · intro j _
            exact ⟨⟨j.1, lt_of_lt_of_le j.2 hr_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · exact Fintype.card_fin r
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i : Fin n => i.1 < r)
      have hnot : Finset.univ.filter (fun i : Fin n => ¬i.1 < r) = nonroots := by
        ext i; simp [nonroots, not_lt]
      rw [hcompl, hnot, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    exact hnr
  have hs_le_deg : ∀ j : Fin n, s j ≤ G.degree (L j) := by
    intro j
    rw [SimpleGraph.degree]
    refine Finset.card_le_card_of_injOn (fun i => L i) ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hinr, hpeq⟩
      have hri : r ≤ i.1 := (Finset.mem_filter.mp hinr).2
      have hadj := hpar_adj i hri
      have hjeq : (⟨parent i.1, lt_trans (hpar_lt i.1 hri) i.2⟩ : Fin n) = j := Fin.ext hpeq
      rw [hjeq] at hadj
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    · intro i₁ _ i₂ _ h; exact L.injective h
  have hs_le_Δ : ∀ j : Fin n, s j ≤ Δ := fun j => (hs_le_deg j).trans (hΔ (L j))
  -- Weighted AM-GM for any copy `φ : G.Copy H`
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcopy_weight_ge : ∀ φ : G.Copy H,
      ((2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S)⁻¹ ≤
      ∏ i : Fin n,
        if h : r ≤ i.1 then
          (H.degree (φ (L ⟨parent i.1, lt_trans (hpar_lt i.1 h) i.2⟩)) : ℝ)⁻¹
        else (Vpos.card : ℝ)⁻¹ := by
    intro φ
    have hdeg_ge : ∀ v : Fin n, G.degree v ≤ H.degree (φ v) := by
      intro v
      rw [SimpleGraph.degree, SimpleGraph.degree]
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro u hu
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
        exact φ.toHom.map_rel hu
      · intro u₁ _ u₂ _ h; exact φ.injective h
    have hVpos_pos : 0 < Vpos.card := by
      have hn_pos : 0 < n := by omega
      exact Finset.card_pos.mpr ⟨φ ⟨0, hn_pos⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le (hδ ⟨0, hn_pos⟩) (hdeg_ge ⟨0, hn_pos⟩)⟩⟩
    have hVpos_r : (0 : ℝ) < (Vpos.card : ℝ) := by positivity
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
      have hn_pos : 0 < n := by omega
      have h1 : 1 ≤ Δ := (hδ ⟨0, hn_pos⟩).trans (hΔ ⟨0, hn_pos⟩)
      positivity
    -- Split product into roots and nonroots
    have hprod_split :
        (∏ i : Fin n,
          if h : r ≤ i.1 then
            (H.degree (φ (L ⟨parent i.1, lt_trans (hpar_lt i.1 h) i.2⟩)) : ℝ)⁻¹
          else (Vpos.card : ℝ)⁻¹) =
        ((Vpos.card : ℝ) ^ r * ∏ j : Fin n, (H.degree (φ (L j)) : ℝ) ^ (s j))⁻¹ := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => r ≤ i.1)]
      have hroots_card : (Finset.univ.filter (fun i : Fin n => ¬r ≤ i.1)).card = r := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun i : Fin n => r ≤ i.1)
        have hnr_eq : (Finset.univ.filter (fun i : Fin n => r ≤ i.1)).card = n - r := by
          have hr_le : r ≤ n := by omega
          have hlt : (Finset.univ.filter (fun i : Fin n => i.1 < r)).card = r := by
            trans (Finset.univ : Finset (Fin r)).card
            · refine Finset.card_bij (fun (i : Fin n) hi =>
                  (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin r)) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := r)) h)
              · intro j _
                exact ⟨⟨j.1, lt_of_lt_of_le j.2 hr_le⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
            · exact Fintype.card_fin r
          have hsum2 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n => i.1 < r)
          have hnot2 : Finset.univ.filter (fun i : Fin n => ¬i.1 < r) =
              Finset.univ.filter (fun i : Fin n => r ≤ i.1) := by
            ext i; simp [not_lt]
          rw [hlt, hnot2, Finset.card_univ, Fintype.card_fin] at hsum2
          omega
        rw [hnr_eq, Finset.card_univ, Fintype.card_fin] at hsum
        omega
      have hroots_prod :
          (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬r ≤ i.1),
            if h : r ≤ i.1 then
              (H.degree (φ (L ⟨parent i.1, lt_trans (hpar_lt i.1 h) i.2⟩)) : ℝ)⁻¹
            else (Vpos.card : ℝ)⁻¹) = ((Vpos.card : ℝ) ^ r)⁻¹ := by
        have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬r ≤ i.1),
            (if h : r ≤ i.1 then
              (H.degree (φ (L ⟨parent i.1, lt_trans (hpar_lt i.1 h) i.2⟩)) : ℝ)⁻¹
            else (Vpos.card : ℝ)⁻¹) = (Vpos.card : ℝ)⁻¹ := by
          intro i hi
          rw [dite_eq_right (Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hroots_card, inv_pow]
      have hnonroots_prod :
          (∏ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ i.1),
            if h : r ≤ i.1 then
              (H.degree (φ (L ⟨parent i.1, lt_trans (hpar_lt i.1 h) i.2⟩)) : ℝ)⁻¹
            else (Vpos.card : ℝ)⁻¹) =
          (∏ j : Fin n, (H.degree (φ (L j)) : ℝ) ^ (s j))⁻¹ := by
        have hcongr : ∀ i ∈ nonroots,
            (if h : r ≤ i.1 then
              (H.degree (φ (L ⟨parent i.1, lt_trans (hpar_lt i.1 h) i.2⟩)) : ℝ)⁻¹
            else (Vpos.card : ℝ)⁻¹) =
            (H.degree (φ (L ⟨parent i.1, by
              by_cases h : r ≤ i.1
              · exact lt_trans (hpar_lt i.1 h) i.2
              · simp only [parent, dite_eq_right (by omega : ¬(r ≤ i.1 ∧ i.1 < n))]; omega⟩)) : ℝ)⁻¹ := by
          intro i hi
          have hri : r ≤ i.1 := (Finset.mem_filter.mp hi).2
          rw [dite_eq_left hri]
        change (∏ i ∈ nonroots, _) = _
        rw [Finset.prod_congr rfl hcongr]
        let pFin : Fin n → Fin n := fun i => ⟨parent i.1, by
          by_cases h : r ≤ i.1
          · exact lt_trans (hpar_lt i.1 h) i.2
          · simp only [parent, dite_eq_right (by omega : ¬(r ≤ i.1 ∧ i.1 < n))]; omega⟩
        rw [← Finset.prod_fiberwise_of_maps_to (s := nonroots) (t := Finset.univ) (g := pFin)
          (fun _ _ => Finset.mem_univ _)]
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hfilt : nonroots.filter (fun i => pFin i = j) =
            nonroots.filter (fun i => parent i.1 = j.1) := by
          ext i; simp [pFin, Fin.ext_iff]
        rw [hfilt]
        have hconst : ∀ i ∈ nonroots.filter (fun i => parent i.1 = j.1),
            (H.degree (φ (L (pFin i))) : ℝ)⁻¹ = (H.degree (φ (L j)) : ℝ)⁻¹ := by
          intro i hi
          have hpeq : pFin i = j := Fin.ext (Finset.mem_filter.mp hi).2
          rw [hpeq]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, inv_pow]
      rw [hroots_prod, hnonroots_prod, mul_inv_rev, mul_comm]
    rw [hprod_split]
    have hprod_pos : 0 < (Vpos.card : ℝ) ^ r * ∏ j : Fin n, (H.degree (φ (L j)) : ℝ) ^ (s j) := by
      refine mul_pos (pow_pos hVpos_r r) (Finset.prod_pos fun j _ => pow_pos ?_ _)
      have : 1 ≤ H.degree (φ (L j)) := (hδ (L j)).trans (hdeg_ge (L j))
      positivity
    rw [inv_le_inv₀ (by positivity) hprod_pos]
    -- Bound `∏ j, deg_H(φ(L j))^(s j) ≤ (2m/S)^S * Δ^S` via weighted AM-GM (`log x ≤ x - 1`)
    have hamgm : ∏ j : Fin n, (H.degree (φ (L j)) : ℝ) ^ (s j) ≤
        ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S := by
      let Jpos : Finset (Fin n) := Finset.univ.filter (fun j => 0 < s j)
      have hsum_J : ∑ j ∈ Jpos, (s j : ℝ) = (S : ℝ) := by
        have hnat : ∑ j ∈ Jpos, s j = ∑ j : Fin n, s j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with h
          · rfl
          · omega
        rw [← hsum_s]; exact_mod_cast hnat
      have hprod_J : ∏ j : Fin n, (H.degree (φ (L j)) : ℝ) ^ (s j) =
          ∏ j ∈ Jpos, (H.degree (φ (L j)) : ℝ) ^ (s j) := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
        have hs0 : s j = 0 := by
          have := Finset.mem_filter.not.mp hnot
          simp only [Finset.mem_univ, true_and, not_lt, Nat.le_zero] at this
          exact this
        rw [hs0, pow_zero]
      have hprod_s : ∏ j ∈ Jpos, (s j : ℝ) ^ (s j) ≤ (Δ : ℝ) ^ S := by
        calc ∏ j ∈ Jpos, (s j : ℝ) ^ (s j)
            ≤ ∏ j ∈ Jpos, (Δ : ℝ) ^ (s j) :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs_le_Δ j) _
          _ = (Δ : ℝ) ^ (∑ j ∈ Jpos, s j) := Finset.prod_pow_eq_pow_sum _ _ _
          _ = (Δ : ℝ) ^ S := by
              congr 1
              have hnat : ∑ j ∈ Jpos, s j = S := by exact_mod_cast hsum_J
              exact hnat
      have hsum_deg : ∑ j ∈ Jpos, (H.degree (φ (L j)) : ℝ) ≤ 2 * (m : ℝ) := by
        have hnat : ∑ j ∈ Jpos, H.degree (φ (L j)) ≤ 2 * m := by
          rw [show 2 * m = ∑ w : Fin N, H.degree w from two_mul_edgeSet_ncard_eq_sum_degree H]
          calc ∑ j ∈ Jpos, H.degree (φ (L j))
              = ∑ w ∈ Jpos.image (fun j => φ (L j)), H.degree w := by
                rw [Finset.sum_image]
                intro j₁ _ j₂ _ heq
                exact L.injective (φ.injective heq)
            _ ≤ ∑ w : Fin N, H.degree w :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        exact_mod_cast hnat
      have hlog_le : ∑ j ∈ Jpos, (s j : ℝ) *
          Real.log ((H.degree (φ (L j)) : ℝ) / ((s j : ℝ) * (2 * (m : ℝ) / (S : ℝ)))) ≤ 0 := by
        calc ∑ j ∈ Jpos, (s j : ℝ) *
              Real.log ((H.degree (φ (L j)) : ℝ) / ((s j : ℝ) * (2 * (m : ℝ) / (S : ℝ))))
            ≤ ∑ j ∈ Jpos, (s j : ℝ) *
                ((H.degree (φ (L j)) : ℝ) / ((s j : ℝ) * (2 * (m : ℝ) / (S : ℝ))) - 1) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hsj : (0 : ℝ) < (s j : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
              have hdj : (0 : ℝ) < (H.degree (φ (L j)) : ℝ) := by
                have : 1 ≤ H.degree (φ (L j)) := (hδ (L j)).trans (hdeg_ge (L j))
                positivity
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (by positivity)) hsj.le
          _ = ∑ j ∈ Jpos, ((S : ℝ) / (2 * (m : ℝ)) * (H.degree (φ (L j)) : ℝ) - (s j : ℝ)) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hsj : (0 : ℝ) < (s j : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
              field_simp [hsj.ne', hm_pos.ne', hS_pos.ne']
          _ = (S : ℝ) / (2 * (m : ℝ)) * (∑ j ∈ Jpos, (H.degree (φ (L j)) : ℝ)) -
              ∑ j ∈ Jpos, (s j : ℝ) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ ≤ (S : ℝ) / (2 * (m : ℝ)) * (2 * (m : ℝ)) - (S : ℝ) := by
              rw [hsum_J]
              have := mul_le_mul_of_nonneg_left hsum_deg
                (by positivity : 0 ≤ (S : ℝ) / (2 * (m : ℝ)))
              linarith
          _ = 0 := by field_simp [hm_pos.ne']; ring
      have hexp_le : ∏ j ∈ Jpos,
          ((H.degree (φ (L j)) : ℝ) / ((s j : ℝ) * (2 * (m : ℝ) / (S : ℝ)))) ^ (s j) ≤ 1 := by
        have hrew : ∏ j ∈ Jpos,
            ((H.degree (φ (L j)) : ℝ) / ((s j : ℝ) * (2 * (m : ℝ) / (S : ℝ)))) ^ (s j) =
            Real.exp (∑ j ∈ Jpos, (s j : ℝ) *
              Real.log ((H.degree (φ (L j)) : ℝ) / ((s j : ℝ) * (2 * (m : ℝ) / (S : ℝ))))) := by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hsj : (0 : ℝ) < (s j : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
          have hdj : (0 : ℝ) < (H.degree (φ (L j)) : ℝ) := by
            have : 1 ≤ H.degree (φ (L j)) := (hδ (L j)).trans (hdeg_ge (L j))
            positivity
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
        rw [hrew, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr hlog_le
      have hdenom_pos : 0 < ∏ j ∈ Jpos, ((s j : ℝ) * (2 * (m : ℝ) / (S : ℝ))) ^ (s j) := by
        refine Finset.prod_pos fun j hj => pow_pos ?_ _
        have hsj : (0 : ℝ) < (s j : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hj).2
        exact mul_pos hsj (div_pos (mul_pos two_pos hm_pos) hS_pos)
      have hdiv_prod :
          ∏ j ∈ Jpos, ((H.degree (φ (L j)) : ℝ) / ((s j : ℝ) * (2 * (m : ℝ) / (S : ℝ)))) ^ (s j) =
          (∏ j ∈ Jpos, (H.degree (φ (L j)) : ℝ) ^ (s j)) /
            ∏ j ∈ Jpos, ((s j : ℝ) * (2 * (m : ℝ) / (S : ℝ))) ^ (s j) := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun j _ => div_pow _ _ _
      rw [hdiv_prod] at hexp_le
      have hprod_le := (div_le_one hdenom_pos).mp hexp_le
      have hdenom_eq : ∏ j ∈ Jpos, ((s j : ℝ) * (2 * (m : ℝ) / (S : ℝ))) ^ (s j) =
          (∏ j ∈ Jpos, (s j : ℝ) ^ (s j)) * ((2 * (m : ℝ)) / (S : ℝ)) ^ S := by
        rw [Finset.prod_congr rfl (fun j _ => mul_pow _ _ _), Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        exact_mod_cast hsum_J
      rw [hprod_J]
      have hrat_nn : 0 ≤ ((2 * (m : ℝ)) / (S : ℝ)) ^ S :=
        pow_nonneg (div_nonneg (mul_nonneg zero_le_two hm_pos.le) hS_pos.le) S
      calc ∏ j ∈ Jpos, (H.degree (φ (L j)) : ℝ) ^ (s j)
          ≤ (∏ j ∈ Jpos, (s j : ℝ) ^ (s j)) * ((2 * (m : ℝ)) / (S : ℝ)) ^ S := by
            rwa [hdenom_eq] at hprod_le
        _ ≤ (Δ : ℝ) ^ S * ((2 * (m : ℝ)) / (S : ℝ)) ^ S :=
            mul_le_mul_of_nonneg_right hprod_s hrat_nn
        _ = ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S := mul_comm _ _
    have hVpow : (Vpos.card : ℝ) ^ r ≤ (2 * (m : ℝ)) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hVpos_le r
    calc (Vpos.card : ℝ) ^ r * ∏ j : Fin n, (H.degree (φ (L j)) : ℝ) ^ (s j)
        ≤ (2 * (m : ℝ)) ^ r * (((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S) :=
          mul_le_mul hVpow hamgm
            (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
            (pow_nonneg (mul_nonneg zero_le_two hm_pos.le) r)
      _ = (2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S := by ring
  -- Inject `G.Copy H` into the valid tuples of `partial_forest_weight_sum_le_one`
  let Valid : Finset (Fin n → Fin N) :=
    Finset.univ.filter (fun f =>
      (∀ i : Fin n, i.1 < r → f i ∈ Vpos) ∧
      (∀ i : Fin n, ∀ h : r ≤ i.1,
        H.Adj (f ⟨parent i.1, lt_trans (hpar_lt i.1 h) i.2⟩) (f i)))
  let wFun : (Fin n → Fin N) → ℝ := fun f =>
    ∏ i : Fin n,
      if h : r ≤ i.1 then
        (H.degree (f ⟨parent i.1, lt_trans (hpar_lt i.1 h) i.2⟩) : ℝ)⁻¹
      else (Vpos.card : ℝ)⁻¹
  have hsum_valid : ∑ f ∈ Valid, wFun f ≤ 1 :=
    partial_forest_weight_sum_le_one H r parent hpar_lt Vpos n
  have : Fintype (G.Copy H) := Fintype.ofFinite (G.Copy H)
  let embCopy : G.Copy H → Fin n → Fin N := fun φ i => φ (L i)
  have hemb_inj : Function.Injective embCopy := by
    intro φ₁ φ₂ heq
    apply SimpleGraph.Copy.ext
    intro v
    have := congrFun heq (L.symm v)
    simpa [embCopy] using this
  have hemb_mem : ∀ φ : G.Copy H, embCopy φ ∈ Valid := by
    intro φ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hdeg_le : G.degree (L i) ≤ H.degree (φ (L i)) := by
        rw [SimpleGraph.degree, SimpleGraph.degree]
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro u hu
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
          exact φ.toHom.map_rel hu
        · intro u₁ _ u₂ _ h; exact φ.injective h
      exact lt_of_lt_of_le (hδ (L i)) hdeg_le
    · intro i hi
      exact φ.toHom.map_rel (hpar_adj i hi)
  have hBpos : 0 < (2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S := by
    have hn_pos : 0 < n := by omega
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
      have : 1 ≤ Δ := (hδ ⟨0, hn_pos⟩).trans (hΔ ⟨0, hn_pos⟩)
      positivity
    positivity
  have hcard_mul : (Nat.card (G.Copy H) : ℝ) *
      ((2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S)⁻¹ ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    calc (Fintype.card (G.Copy H) : ℝ) *
          ((2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S)⁻¹
        = ∑ _φ : G.Copy H,
            ((2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ φ : G.Copy H, wFun (embCopy φ) := Finset.sum_le_sum fun φ _ => hcopy_weight_ge φ
      _ = ∑ f ∈ Finset.univ.image embCopy, wFun f := by
          rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      _ ≤ ∑ f ∈ Valid, wFun f :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun f hf => by
              rcases Finset.mem_image.mp hf with ⟨φ, _, rfl⟩
              exact hemb_mem φ)
            (fun f _ _ => Finset.prod_nonneg fun i _ => by split_ifs <;> positivity)
      _ ≤ 1 := hsum_valid
  exact (mul_inv_le_iff₀ hBpos).mp hcard_mul |> fun h => by simpa using h

/-- Distinct edge-image sets of copies of `G` in `H`, bounded in terms of `compEntropySum G`. -/
theorem card_edgeImageSets_le_exp {n N Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hδ : ∀ v : Fin n, 1 ≤ G.degree v) (hΔ : ∀ v : Fin n, G.degree v ≤ Δ)
    (hn : 0 < n) (hS : 0 < n - (graphComponents G).card) (hm : 0 < H.edgeSet.ncard) :
    let r := (graphComponents G).card
    let S := n - r
    let m := H.edgeSet.ncard
    letI : Fintype (G.Copy H) := Fintype.ofFinite (G.Copy H)
    (((Finset.univ : Finset (G.Copy H)).image edgeImage).card : ℝ) ≤
      Real.exp (compEntropySum G +
        (r : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / (r : ℝ)) +
        (S : ℝ) * Real.log (2 * (m : ℝ) / (S : ℝ)) +
        (S : ℝ) * Real.log (Δ : ℝ)) := by
  classical
  dsimp only
  set r := (graphComponents G).card
  set S := n - r
  set m := H.edgeSet.ncard
  let _ : Fintype (G.Copy H) := Fintype.ofFinite (G.Copy H)
  let Img : Finset (Finset (Sym2 (Fin N))) := (Finset.univ : Finset (G.Copy H)).image edgeImage
  let Pfact : ℕ := ∏ cls ∈ compTypeClasses G, cls.card.factorial
  have hPfact_pos : (0 : ℝ) < (Pfact : ℝ) := by
    have : 0 < Pfact := Finset.prod_pos fun cls _ => Nat.factorial_pos _
    positivity
  have hfiber : Img.card * Pfact ≤ Nat.card (G.Copy H) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hsum : (Finset.univ : Finset (G.Copy H)).card =
        ∑ E ∈ Img, (Finset.univ.filter (fun ψ : G.Copy H => edgeImage ψ = E)).card := by
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset (G.Copy H)) Img edgeImage
      have hfilt : (Finset.univ : Finset (G.Copy H)).filter
          (fun ψ => edgeImage ψ ∈ Img) = Finset.univ := by
        ext ψ; simp [Img]
      rw [hfilt] at h
      exact h.symm
    rw [hsum]
    calc Img.card * Pfact = ∑ _E ∈ Img, Pfact := by simp
      _ ≤ ∑ E ∈ Img, (Finset.univ.filter (fun ψ : G.Copy H => edgeImage ψ = E)).card := by
          refine Finset.sum_le_sum fun E hE => ?_
          rcases Finset.mem_image.mp hE with ⟨φ, _, rfl⟩
          have hle := prod_factorial_le_card_copy_fiber G H φ
          have heq : Nat.card { ψ : G.Copy H // edgeImage ψ = edgeImage φ } =
              (Finset.univ.filter (fun ψ : G.Copy H => edgeImage ψ = edgeImage φ)).card := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rwa [heq] at hle
  have hcopy := card_copy_spanning_forest_le G H hδ hΔ hS hm
  have hImg_le : (Img.card : ℝ) ≤
      (2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S / (Pfact : ℝ) := by
    rw [le_div_iff₀ hPfact_pos]
    calc (Img.card : ℝ) * (Pfact : ℝ) ≤ (Nat.card (G.Copy H) : ℝ) := by exact_mod_cast hfiber
      _ ≤ (2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S := hcopy
  -- Lower bound `Pfact` via Stirling: `∏ (t_i / e)^{t_i} ≤ Pfact`
  have hstirling : ∏ cls ∈ compTypeClasses G, ((cls.card : ℝ) / Real.exp 1) ^ cls.card ≤
      (Pfact : ℝ) := by
    dsimp only [Pfact]
    rw [Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun cls _ =>
      stirling_factorial_lower cls.card
  have hspec := compTypeClasses_spec G
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (graphComponents_nonempty G hn).card_pos
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
    have : 1 ≤ Δ := (hδ ⟨0, hn⟩).trans (hΔ ⟨0, hn⟩)
    positivity
  have hprod_st_pos : 0 < ∏ cls ∈ compTypeClasses G, ((cls.card : ℝ) / Real.exp 1) ^ cls.card := by
    refine Finset.prod_pos fun cls hcls => pow_pos ?_ _
    have hc : 0 < cls.card := (hspec.1 cls hcls).1.card_pos
    positivity
  have hPfact_log : Real.exp ((r : ℝ) * Real.log (r : ℝ) - compEntropySum G - (r : ℝ)) ≤
      (Pfact : ℝ) := by
    refine le_trans ?_ hstirling
    have heq : ∏ cls ∈ compTypeClasses G, ((cls.card : ℝ) / Real.exp 1) ^ cls.card =
        Real.exp ((r : ℝ) * Real.log (r : ℝ) - compEntropySum G - (r : ℝ)) := by
      have h1 : ∀ cls ∈ compTypeClasses G,
          ((cls.card : ℝ) / Real.exp 1) ^ cls.card =
          Real.exp ((cls.card : ℝ) * Real.log (cls.card : ℝ) - (cls.card : ℝ)) := by
        intro cls hcls
        have hc : (0 : ℝ) < (cls.card : ℝ) := by exact_mod_cast (hspec.1 cls hcls).1.card_pos
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
          Real.log_div hc.ne' (Real.exp_pos 1).ne', Real.log_exp]
        ring_nf
      rw [Finset.prod_congr rfl h1, ← Real.exp_sum]
      congr 1
      have hsum_t : ∑ cls ∈ compTypeClasses G, (cls.card : ℝ) = (r : ℝ) := by
        exact_mod_cast sum_card_compTypeClasses G
      have hent_eq : compEntropySum G = (r : ℝ) * Real.log (r : ℝ) -
          ∑ cls ∈ compTypeClasses G, (cls.card : ℝ) * Real.log (cls.card : ℝ) := by
        unfold compEntropySum
        have hterm : ∀ cls ∈ compTypeClasses G,
            (cls.card : ℝ) * Real.log ((r : ℝ) / (cls.card : ℝ)) =
            (cls.card : ℝ) * Real.log (r : ℝ) - (cls.card : ℝ) * Real.log (cls.card : ℝ) := by
          intro cls hcls
          have hc : (0 : ℝ) < (cls.card : ℝ) := by exact_mod_cast (hspec.1 cls hcls).1.card_pos
          rw [Real.log_div hr_pos.ne' hc.ne']; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_t]
      rw [Finset.sum_sub_distrib, hsum_t, hent_eq]
      ring
    rw [heq]
  have hnum_eq : (2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S =
      Real.exp ((r : ℝ) * Real.log (2 * (m : ℝ)) +
        (S : ℝ) * Real.log (2 * (m : ℝ) / (S : ℝ)) + (S : ℝ) * Real.log (Δ : ℝ)) := by
    rw [Real.exp_add, Real.exp_add, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
      Real.rpow_def_of_pos hΔ_pos]
    congr 1 <;> [congr 1 <;> (congr 1; ring); (congr 1; ring)]
  calc (Img.card : ℝ)
      ≤ (2 * (m : ℝ)) ^ r * ((2 * (m : ℝ)) / (S : ℝ)) ^ S * (Δ : ℝ) ^ S / (Pfact : ℝ) := hImg_le
    _ ≤ Real.exp ((r : ℝ) * Real.log (2 * (m : ℝ)) +
          (S : ℝ) * Real.log (2 * (m : ℝ) / (S : ℝ)) + (S : ℝ) * Real.log (Δ : ℝ)) /
        Real.exp ((r : ℝ) * Real.log (r : ℝ) - compEntropySum G - (r : ℝ)) := by
        rw [hnum_eq]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hPfact_log
    _ = Real.exp (compEntropySum G +
          (r : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / (r : ℝ)) +
          (S : ℝ) * Real.log (2 * (m : ℝ) / (S : ℝ)) + (S : ℝ) * Real.log (Δ : ℝ)) := by
        rw [← Real.exp_sub]
        congr 1
        have hlog1 : Real.log (2 * Real.exp 1 * (m : ℝ)) =
            Real.log 2 + 1 + Real.log (m : ℝ) := by
          rw [Real.log_mul (by positivity) hm_pos.ne',
            Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
        have hlog2 : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
          Real.log_mul (by norm_num) hm_pos.ne'
        rw [Real.log_div (by positivity) hr_pos.ne', hlog1, hlog2]
        ring

/- ### Part 4: Pruning, LLL Wrapper, Proposition 5.2, and Lemma 5.3 -/

/-- Subgraph of `H` obtained by deleting all vertices of degree strictly greater than `D`. -/
def pruneDegGraph {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (D : ℕ) :
    SimpleGraph (Fin N) where
  Adj u v := H.Adj u v ∧ H.degree u ≤ D ∧ H.degree v ≤ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

lemma pruneDegGraph_le {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (D : ℕ) :
    pruneDegGraph H D ≤ H :=
  fun _ _ h => h.1

lemma pruneDegGraph_degree_le {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (D : ℕ) [DecidableRel (pruneDegGraph H D).Adj] (w : Fin N) :
    (pruneDegGraph H D).degree w ≤ D := by
  classical
  by_cases hw : H.degree w ≤ D
  · exact (SimpleGraph.degree_le_of_le (pruneDegGraph_le H D)).trans hw
  · have hemp : (pruneDegGraph H D).neighborFinset w = ∅ := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      intro hadj
      exact hw hadj.2.1
    rw [SimpleGraph.degree, hemp, Finset.card_empty]
    exact Nat.zero_le D

lemma pruneDegGraph_lost_edges_le {n N Δ D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    [DecidableRel (pruneDegGraph H D).Adj]
    (hΔ : ∀ v : Fin n, G.degree v ≤ Δ) (hD : 0 < D) (φ : G.Copy H) :
    ((G.edgeFinset.filter
        (fun e => Sym2.map φ e ∉ (pruneDegGraph H D).edgeFinset)).card : ℝ) ≤
      2 * (H.edgeSet.ncard : ℝ) * (Δ : ℝ) / (D : ℝ) := by
  classical
  let Vhi : Finset (Fin N) := Finset.univ.filter (fun w => D < H.degree w)
  have hVhi : D * Vhi.card ≤ 2 * H.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard_eq_sum_degree H]
    calc D * Vhi.card = ∑ _w ∈ Vhi, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ Vhi, H.degree w :=
          Finset.sum_le_sum fun w hw => Nat.le_of_lt (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w : Fin N, H.degree w :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  let Uhi : Finset (Fin n) := Finset.univ.filter (fun v => φ v ∈ Vhi)
  have hUhi_le : Uhi.card ≤ Vhi.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact φ.injective h
  let Lost := G.edgeFinset.filter (fun e => Sym2.map φ e ∉ (pruneDegGraph H D).edgeFinset)
  have hLost_le : Lost.card ≤ Uhi.card * Δ := by
    have hsub : Lost ⊆ Uhi.biUnion (fun v => (G.neighborFinset v).image (fun u => s(v, u))) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hnot⟩
      rw [SimpleGraph.mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := heG
        have hHuv : H.Adj (φ u) (φ v) := φ.toHom.map_rel huv
        have hnot' : ¬(H.degree (φ u) ≤ D ∧ H.degree (φ v) ≤ D) := by
          intro hboth
          apply hnot
          rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk]
          exact ⟨hHuv, hboth.1, hboth.2⟩
        rw [not_and_or, not_le, not_le] at hnot'
        rcases hnot' with hu | hv
        · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩,
            Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv, rfl⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩,
            Finset.mem_image.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm,
              Sym2.eq_swap⟩⟩
    calc Lost.card
        ≤ (Uhi.biUnion (fun v => (G.neighborFinset v).image (fun u => s(v, u)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Uhi, ((G.neighborFinset v).image (fun u => s(v, u))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Uhi, G.degree v :=
          Finset.sum_le_sum fun v _ => Finset.card_image_le
      _ ≤ ∑ _v ∈ Uhi, Δ := Finset.sum_le_sum fun v _ => hΔ v
      _ = Uhi.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [le_div_iff₀ hDpos]
  have hnat : Lost.card * D ≤ 2 * H.edgeSet.ncard * Δ := by
    calc Lost.card * D ≤ Uhi.card * Δ * D := Nat.mul_le_mul_right D hLost_le
      _ = D * Uhi.card * Δ := by ring
      _ ≤ D * Vhi.card * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left D hUhi_le)
      _ ≤ 2 * H.edgeSet.ncard * Δ := Nat.mul_le_mul_right Δ hVhi
  exact_mod_cast hnat

/-- Subgraph of `H` obtained by deleting edges whose endpoints both have degree above `P`. -/
def pruneHighHighGraph {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (P : ℕ) :
    SimpleGraph (Fin N) where
  Adj u v := H.Adj u v ∧ (H.degree u ≤ P ∨ H.degree v ≤ P)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

lemma pruneHighHighGraph_le {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (P : ℕ) :
    pruneHighHighGraph H P ≤ H :=
  fun _ _ h => h.1

lemma pruneHighHighGraph_induced_edges_le {N : ℕ} (H J : SimpleGraph (Fin N))
    [DecidableRel H.Adj] [DecidableRel J.Adj] (P : ℕ)
    (hJ : J ≤ pruneHighHighGraph H P) (W : Finset (Fin N)) :
    (inducedFin J W).edgeSet.ncard ≤ P * W.card := by
  classical
  let emb := W.orderEmbOfFin rfl
  let Wlow : Finset (Fin N) := W.filter (fun w => H.degree w ≤ P)
  let Pairs : Finset (Σ _ : Fin N, Fin N) := Wlow.sigma (fun w => H.neighborFinset w)
  have hcard_pairs : Pairs.card ≤ P * W.card := by
    rw [Finset.card_sigma]
    calc ∑ w ∈ Wlow, (H.neighborFinset w).card
        ≤ ∑ _w ∈ Wlow, P := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      _ = Wlow.card * P := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ W.card * P := Nat.mul_le_mul_right P (Finset.card_le_card (Finset.filter_subset _ _))
      _ = P * W.card := mul_comm _ _
  have hncard : (inducedFin J W).edgeSet.ncard = (inducedFin J W).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [hncard]
  refine le_trans ?_ hcard_pairs
  let toPair : Sym2 (Fin W.card) → Σ _ : Fin N, Fin N := fun e =>
    let u := emb e.out.1
    let v := emb e.out.2
    if H.degree u ≤ P then ⟨u, v⟩ else ⟨v, u⟩
  refine Finset.card_le_card_of_injOn toPair ?_ ?_
  · intro e he
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
    have he' : (inducedFin J W).Adj e.out.1 e.out.2 := by
      have hmk : s(e.out.1, e.out.2) = e := Quot.out_eq e
      rwa [← hmk] at he
    have hJadj : J.Adj (emb e.out.1) (emb e.out.2) := (inducedFin_adj J W _ _).mp he'
    have hP := hJ hJadj
    dsimp only [toPair]
    split_ifs with h1
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem W rfl _, h1⟩,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hP.1⟩
    · have h2 : H.degree (emb e.out.2) ≤ P := hP.2.resolve_left h1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem W rfl _, h2⟩,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hP.1.symm⟩
  · intro e₁ _ e₂ _ heq
    have hset : s(emb e₁.out.1, emb e₁.out.2) = s(emb e₂.out.1, emb e₂.out.2) := by
      dsimp only [toPair] at heq
      split_ifs at heq with h1 h2 h2
      · have hfst : emb e₁.out.1 = emb e₂.out.1 := congrArg Sigma.fst heq
        have hsnd : emb e₁.out.2 = emb e₂.out.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        rw [hfst, hsnd]
      · have hfst : emb e₁.out.1 = emb e₂.out.2 := congrArg Sigma.fst heq
        have hsnd : emb e₁.out.2 = emb e₂.out.1 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        rw [hfst, hsnd, Sym2.eq_swap]
      · have hfst : emb e₁.out.2 = emb e₂.out.1 := congrArg Sigma.fst heq
        have hsnd : emb e₁.out.1 = emb e₂.out.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        rw [hfst, hsnd, Sym2.eq_swap]
      · have hfst : emb e₁.out.2 = emb e₂.out.2 := congrArg Sigma.fst heq
        have hsnd : emb e₁.out.1 = emb e₂.out.1 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        rw [hfst, hsnd]
    have hsym : Sym2.map emb e₁ = Sym2.map emb e₂ := by
      rw [← Quot.out_eq e₁, ← Quot.out_eq e₂]
      exact hset
    exact Sym2.map.injective emb.injective hsym

lemma pruneHighHighGraph_lost_edges_le {n N P : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    [DecidableRel (pruneHighHighGraph H P).Adj]
    (s : ℝ) (hs : 0 ≤ s)
    (hdens : ∀ U : Finset (Fin n), ((inducedFin G U).edgeSet.ncard : ℝ) ≤ s * (U.card : ℝ))
    (hP : 0 < P) (φ : G.Copy H) :
    ((G.edgeFinset.filter
        (fun e => Sym2.map φ e ∉ (pruneHighHighGraph H P).edgeFinset)).card : ℝ) ≤
      s * (2 * (H.edgeSet.ncard : ℝ) / (P : ℝ)) := by
  classical
  let Vhi : Finset (Fin N) := Finset.univ.filter (fun w => P < H.degree w)
  have hVhi : P * Vhi.card ≤ 2 * H.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard_eq_sum_degree H]
    calc P * Vhi.card = ∑ _w ∈ Vhi, P := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ Vhi, H.degree w :=
          Finset.sum_le_sum fun w hw => Nat.le_of_lt (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w : Fin N, H.degree w :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  let Uhi : Finset (Fin n) := Finset.univ.filter (fun v => φ v ∈ Vhi)
  have hUhi_le : Uhi.card ≤ Vhi.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact φ.injective h
  let Lost := G.edgeFinset.filter (fun e => Sym2.map φ e ∉ (pruneHighHighGraph H P).edgeFinset)
  have hLost_le : Lost.card ≤ (inducedFin G Uhi).edgeSet.ncard := by
    rw [inducedFin_edgeSet_ncard G Uhi]
    refine Finset.card_le_card fun e he => ?_
    rcases Finset.mem_filter.mp he with ⟨heG, hnot⟩
    refine Finset.mem_filter.mpr ⟨heG, ?_⟩
    rw [SimpleGraph.mem_edgeFinset] at heG
    induction e using Sym2.ind with
    | _ u v =>
      intro x hx
      have hHuv : H.Adj (φ u) (φ v) := φ.toHom.map_rel heG
      have hboth : P < H.degree (φ u) ∧ P < H.degree (φ v) := by
        by_contra h
        rw [not_and_or, not_lt, not_lt] at h
        apply hnot
        rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk]
        exact ⟨hHuv, h⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩⟩
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hVhi_r : (Vhi.card : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (P : ℝ) := by
    rw [le_div_iff₀ hPpos]
    have hnat : Vhi.card * P ≤ 2 * H.edgeSet.ncard := by rwa [mul_comm]
    exact_mod_cast hnat
  calc (Lost.card : ℝ)
      ≤ ((inducedFin G Uhi).edgeSet.ncard : ℝ) := by exact_mod_cast hLost_le
    _ ≤ s * (Uhi.card : ℝ) := hdens Uhi
    _ ≤ s * (Vhi.card : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hUhi_le) hs
    _ ≤ s * (2 * (H.edgeSet.ncard : ℝ) / (P : ℝ)) := mul_le_mul_of_nonneg_left hVhi_r hs

/-- Reusable conditional-LLL wrapper for independent `Bernoulli(p)` variables: avoids all
all-`false` red events `S k` while bounding a linear combination of all-`true` blue events `T r`. -/
theorem exists_bernoulli_red_avoiding_le {ι κ ρ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : κ → Finset ι) (x : κ → ℝ) (hx0 : ∀ k, 0 < x k) (hx1 : ∀ k, x k < 1)
    (q : ℝ) (_hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2)
    (hvar : ∀ i : ι, ∑ k ∈ Finset.univ.filter (fun k => i ∈ S k), x k ≤ q)
    (hprob : ∀ k : κ, (1 - p) ^ (S k).card ≤ x k * Real.exp (-(2 * q * ((S k).card : ℝ))))
    (R : Finset ρ) (c : ρ → ℝ) (hc : ∀ r ∈ R, 0 ≤ c r) (T : ρ → Finset ι) :
    ∃ ω : ι → Bool,
      (∀ k : κ, ∃ i ∈ S k, ω i = true) ∧
      (∑ r ∈ R, if ∀ i ∈ T r, ω i = true then c r else 0) ≤
        ∑ r ∈ R, c r * p ^ (T r).card * Real.exp (2 * q * ((T r).card : ℝ)) := by
  classical
  let P := bernoulliDist (fun _ : ι => p) (fun _ => hp0) (fun _ => hp1)
  let A : κ → (ι → Bool) → Prop := fun k ω => ∀ i ∈ S k, ω i = false
  let B : ρ → (ι → Bool) → Prop := fun r ω => ∀ i ∈ T r, ω i = true
  have hdepA : ∀ k, DependsOn (S k) (A k) := fun k ω₁ ω₂ h =>
    propext ⟨fun h1 i hi => by rw [← h i hi]; exact h1 i hi,
      fun h2 i hi => by rw [h i hi]; exact h2 i hi⟩
  have hdepB : ∀ r ∈ R, DependsOn (T r) (B r) := fun r _ ω₁ ω₂ h =>
    propext ⟨fun h1 i hi => by rw [← h i hi]; exact h1 i hi,
      fun h2 i hi => by rw [h i hi]; exact h2 i hi⟩
  have hlll : ∀ k : κ, prob P (A k) ≤
      x k * ∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)), (1 - x j) := by
    intro k
    have hPA : prob P (A k) = (1 - p) ^ (S k).card := by
      rw [prob_bernoulli_all_false _ _ _ (S k)]
      simp
    rw [hPA]
    have hexp := cond_lll_exp_factor S x (fun j => (hx0 j).le) (S k) hqhalf
      (fun i _ => hvar i)
    have hsub_prod :
        ∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)), (1 - x j)⁻¹ ≤
        ∏ j ∈ Finset.univ.filter (fun j => ¬Disjoint (S k) (S j)), (1 - x j)⁻¹ := by
      let A1 := Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j))
      let A2 := Finset.univ.filter (fun j => ¬Disjoint (S k) (S j))
      have hsub : A1 ⊆ A2 := fun j hj => by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩
      rw [← Finset.prod_sdiff hsub]
      have h1 : 0 ≤ ∏ j ∈ A1, (1 - x j)⁻¹ :=
        Finset.prod_nonneg fun j _ => inv_nonneg.mpr (sub_pos.mpr (hx1 j)).le
      have h2 : 1 ≤ ∏ j ∈ A2 \ A1, (1 - x j)⁻¹ := by
        conv_lhs => rw [← Finset.prod_const_one (s := A2 \ A1)]
        exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ =>
          (one_le_inv₀ (sub_pos.mpr (hx1 j))).mpr (by linarith [hx0 j])
      nlinarith
    have hinv_le : ∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)),
        (1 - x j)⁻¹ ≤ Real.exp (2 * q * ((S k).card : ℝ)) :=
      hsub_prod.trans hexp
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)),
        (1 - x j) :=
      Finset.prod_pos fun j _ => sub_pos.mpr (hx1 j)
    have hle_prod : Real.exp (-(2 * q * ((S k).card : ℝ))) ≤
        ∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)), (1 - x j) := by
      rw [Real.exp_neg, ← inv_inv (∏ j ∈ _, (1 - x j))]
      refine (inv_le_inv₀ (Real.exp_pos _) (inv_pos.mpr hprod_pos)).mpr ?_
      rw [← Finset.prod_inv_distrib]
      exact hinv_le
    calc (1 - p) ^ (S k).card
        ≤ x k * Real.exp (-(2 * q * ((S k).card : ℝ))) := hprob k
      _ ≤ x k * ∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)), (1 - x j) :=
          mul_le_mul_of_nonneg_left hle_prod (hx0 k).le
  rcases cond_lll_exists_le P A S hdepA x hx0 hx1 hlll R c hc B T hdepB with ⟨ω, hAvoid, hBound⟩
  refine ⟨ω, fun k => ?_, ?_⟩
  · by_contra hall
    push Not at hall
    exact hAvoid k fun i hi => Bool.eq_false_iff.mpr (hall i hi)
  · refine hBound.trans (Finset.sum_le_sum fun r hr => ?_)
    have hPB : prob P (B r) = p ^ (T r).card := by
      rw [prob_bernoulli_all_true _ _ _ (T r)]
      simp
    rw [hPB]
    have hfac := cond_lll_exp_factor S x (fun j => (hx0 j).le) (T r) hqhalf
      (fun i _ => hvar i)
    exact mul_le_mul_of_nonneg_left hfac (mul_nonneg (hc r hr) (pow_nonneg hp0 _))

/-- Number of copies of a connected graph `F` (order `k`) in a max-degree-`D` host `J`
whose edge image contains a fixed edge `e₀` is at most `k^2 * D^(k - 2)`. -/
lemma card_copy_containing_edge_le {k N D : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (hconn : F.Connected) (hD : ∀ w, J.degree w ≤ D) (e₀ : Sym2 (Fin N)) :
    Nat.card { φ : F.Copy J // e₀ ∈ edgeImage φ } ≤ k ^ 2 * D ^ (k - 2) := by
  classical
  have : Finite (F.Copy J) :=
    Finite.of_injective (fun φ : F.Copy J => (φ : Fin k → Fin N))
      (fun _ _ h => SimpleGraph.Copy.ext (congrFun h))
  let _ : Fintype (F.Copy J) := Fintype.ofFinite (F.Copy J)
  induction e₀ using Sym2.ind with
  | _ x₀ y₀ =>
    have hset_eq : Nat.card { φ : F.Copy J // s(x₀, y₀) ∈ edgeImage φ } =
        (Finset.univ.filter (fun φ : F.Copy J => s(x₀, y₀) ∈ edgeImage φ)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hset_eq]
    have hsub : Finset.univ.filter (fun φ : F.Copy J => s(x₀, y₀) ∈ edgeImage φ) ⊆
        F.edgeFinset.biUnion (fun e => Finset.univ.filter (fun φ : F.Copy J =>
          Sym2.map φ e = s(x₀, y₀))) := by
      intro φ hφ
      have hmem := (Finset.mem_filter.mp hφ).2
      rcases Finset.mem_image.mp hmem with ⟨e, heF, heq⟩
      exact Finset.mem_biUnion.mpr ⟨e, heF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    have hbi : (Finset.univ.filter (fun φ : F.Copy J => s(x₀, y₀) ∈ edgeImage φ)).card ≤
        ∑ e ∈ F.edgeFinset,
          (Finset.univ.filter (fun φ : F.Copy J => Sym2.map φ e = s(x₀, y₀))).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have heach : ∀ e ∈ F.edgeFinset,
        (Finset.univ.filter (fun φ : F.Copy J => Sym2.map φ e = s(x₀, y₀))).card ≤
          2 * D ^ (k - 2) := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u₀ v₀ =>
        have hle := card_copy_fixing_sym2_edge_le F J hconn D hD u₀ v₀ he x₀ y₀
        have heq : Nat.card { φ : F.Copy J // s(φ u₀, φ v₀) = s(x₀, y₀) } =
            (Finset.univ.filter (fun φ : F.Copy J => Sym2.map φ s(u₀, v₀) = s(x₀, y₀))).card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rfl
        rwa [heq] at hle
    have h2e : 2 * F.edgeFinset.card ≤ k ^ 2 := by
      have hnc : F.edgeFinset.card = F.edgeSet.ncard := by
        rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      rw [hnc, two_mul_edgeSet_ncard_eq_sum_degree F]
      calc ∑ v : Fin k, F.degree v ≤ ∑ _v : Fin k, k :=
            Finset.sum_le_sum fun v _ => (F.degree_lt_card_verts v).le.trans (by simp)
        _ = k * k := by simp [smul_eq_mul]
        _ = k ^ 2 := (sq k).symm
    calc (Finset.univ.filter (fun φ : F.Copy J => s(x₀, y₀) ∈ edgeImage φ)).card
        ≤ ∑ e ∈ F.edgeFinset,
            (Finset.univ.filter (fun φ : F.Copy J => Sym2.map φ e = s(x₀, y₀))).card := hbi
      _ ≤ ∑ _e ∈ F.edgeFinset, (2 * D ^ (k - 2)) := Finset.sum_le_sum heach
      _ = F.edgeFinset.card * (2 * D ^ (k - 2)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * F.edgeFinset.card) * D ^ (k - 2) := by ring
      _ ≤ k ^ 2 * D ^ (k - 2) := Nat.mul_le_mul_right _ h2e

private lemma card_filter_edgeImage_eq {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H J : SimpleGraph (Fin N)) [DecidableRel J.Adj] (φ : G.Copy H) :
    (Finset.univ.filter (fun e : J.edgeFinset => e.1 ∈ edgeImage φ)).card =
      (G.edgeFinset.filter (fun e' => Sym2.map φ e' ∈ J.edgeFinset)).card := by
  symm
  refine Finset.card_bij
    (fun e' he' => (⟨Sym2.map φ e', (Finset.mem_filter.mp he').2⟩ : J.edgeFinset)) ?_ ?_ ?_
  · intro e' he'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨e', (Finset.mem_filter.mp he').1, rfl⟩⟩
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective (show Function.Injective (φ : Fin n → Fin N) from φ.injective)
      (congrArg Subtype.val heq)
  · intro e' he'
    rcases Finset.mem_image.mp (Finset.mem_filter.mp he').2 with ⟨eg, heg, hmap⟩
    refine ⟨eg, Finset.mem_filter.mpr ⟨heg, hmap.symm ▸ e'.2⟩, Subtype.ext hmap⟩

private lemma edgeImageSets_card_le_exp_entropy_add_e {n N d : ℕ} {A B : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] [Fintype (G.Copy H)]
    (hA : 1 ≤ A) (_hB : 1 ≤ B) (hd16 : 16 ≤ d) (hn : 0 < n) (hm_pos : 0 < H.edgeSet.ncard)
    (hδ : ∀ v : Fin n, d ≤ G.degree v)
    (hΔ : ∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ B)
    (hm_le : (H.edgeSet.ncard : ℝ) ≤ (d : ℝ) ^ A * (G.edgeSet.ncard : ℝ))
    (hlog4 : 4 ≤ Real.log (d : ℝ))
    (h3 : 4 * (2 * A + B + 4) * Real.log (d : ℝ) ≤ (d : ℝ)) :
    (((Finset.univ : Finset (G.Copy H)).image edgeImage).card : ℝ) ≤
      Real.exp (compEntropySum G + (G.edgeSet.ncard : ℝ)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let e := G.edgeSet.ncard
  have he_ge_dn : d * n ≤ 2 * e := minDeg_mul_card_le_two_mul_edges G hδ
  have he_pos : 0 < e := by
    have hdn : 0 < d * n := Nat.mul_pos (by omega) hn
    omega
  have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  let Λ : ℝ := (d : ℝ) ^ A
  have hΛ_ge_d : (d : ℝ) ≤ Λ := by
    calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d : ℝ) ^ A := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d)) hA
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le hd_pos hΛ_ge_d
  let Δ : ℕ := Nat.floor ((d : ℝ) ^ B)
  have hΔ_deg : ∀ v : Fin n, G.degree v ≤ Δ := fun v => Nat.le_floor (hΔ v)
  have hΔ_le : (Δ : ℝ) ≤ (d : ℝ) ^ B := Nat.floor_le (by positivity)
  have hΔ_ge_d : d ≤ Δ := (hδ ⟨0, hn⟩).trans (hΔ_deg ⟨0, hn⟩)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  let m := H.edgeSet.ncard
  let r := (graphComponents G).card
  let S := n - r
  have hr_pos : 0 < r := (graphComponents_nonempty G hn).card_pos
  have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have h2r_le_n : 2 * r ≤ n := by
    rw [← sum_card_graphComponents G]
    calc 2 * r = ∑ _C ∈ graphComponents G, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ C ∈ graphComponents G, C.card := Finset.sum_le_sum fun C hC => by
          have := (component_min_degree_bounds G hδ hC).1; omega
  have hS_pos : 0 < S := by omega
  have hS_r : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hImg_card := card_edgeImageSets_le_exp G H (fun v => le_trans (by omega) (hδ v))
    hΔ_deg hn hS_pos hm_pos
  have hr_le : (r : ℝ) ≤ 2 * (e : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have hnat : r * d ≤ 2 * e := (Nat.mul_le_mul_right d (by omega : r ≤ n)).trans
      (by rwa [mul_comm])
    exact_mod_cast hnat
  have hS_le : (S : ℝ) ≤ 2 * (e : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have hnat : S * d ≤ 2 * e := (Nat.mul_le_mul_right d (Nat.sub_le n r)).trans
      (by rwa [mul_comm])
    exact_mod_cast hnat
  let Mtop : ℝ := 2 * Real.exp 1 * Λ * (e : ℝ)
  have hMtop_pos : 0 < Mtop := by dsimp [Mtop]; positivity
  have h2ed_le : 2 * (e : ℝ) / (d : ℝ) ≤ Mtop / Real.exp 1 := by
    dsimp [Mtop]
    have h1 : (2 * Real.exp 1 * Λ * (e : ℝ)) / Real.exp 1 = 2 * Λ * (e : ℝ) := by
      field_simp [(Real.exp_pos 1).ne']
    rw [h1, div_le_iff₀ hd_pos]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hΛ1 : (1 : ℝ) ≤ Λ * (d : ℝ) := one_le_mul_of_one_le_of_one_le (hd1.trans hΛ_ge_d) hd1
    have h2' := mul_le_mul_of_nonneg_right hΛ1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he_r.le)
    linarith only [h2']
  have hrat_eq : Real.log (Mtop / (2 * (e : ℝ) / (d : ℝ))) = 1 + (A + 1) * Real.log (d : ℝ) := by
    have hrat : Mtop / (2 * (e : ℝ) / (d : ℝ)) = Real.exp 1 * (d : ℝ) ^ (A + 1) := by
      dsimp [Mtop, Λ]
      rw [Real.rpow_add hd_pos, Real.rpow_one]
      field_simp [he_r.ne', hd_pos.ne']
    rw [hrat, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_rpow hd_pos]
  have hterm_r : (r : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / (r : ℝ)) ≤
      (2 * (e : ℝ) / (d : ℝ)) * (1 + (A + 1) * Real.log (d : ℝ)) := by
    have hm_M : 2 * Real.exp 1 * (m : ℝ) / (r : ℝ) ≤ Mtop / (r : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hr_r.le
      dsimp [Mtop, m, e, Λ]
      have h1' := mul_le_mul_of_nonneg_left hm_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos 1).le)
      linarith only [h1']
    calc (r : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / (r : ℝ))
        ≤ (r : ℝ) * Real.log (Mtop / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hm_M) hr_r.le
      _ ≤ (2 * (e : ℝ) / (d : ℝ)) * Real.log (Mtop / (2 * (e : ℝ) / (d : ℝ))) :=
          mul_log_div_mono hMtop_pos hr_r hr_le h2ed_le
      _ = (2 * (e : ℝ) / (d : ℝ)) * (1 + (A + 1) * Real.log (d : ℝ)) := by rw [hrat_eq]
  have hterm_S : (S : ℝ) * Real.log (2 * (m : ℝ) / (S : ℝ)) ≤
      (2 * (e : ℝ) / (d : ℝ)) * (1 + (A + 1) * Real.log (d : ℝ)) := by
    have hm_M : 2 * (m : ℝ) / (S : ℝ) ≤ Mtop / (S : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hS_r.le
      dsimp [Mtop, m, e, Λ]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hm1 : 2 * (H.edgeSet.ncard : ℝ) ≤ 2 * (d : ℝ) ^ A * (G.edgeSet.ncard : ℝ) := by
        linarith only [hm_le]
      have h1' := mul_le_mul_of_nonneg_right he1
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΛ_pos.le) he_r.le)
      linarith only [hm1, h1']
    calc (S : ℝ) * Real.log (2 * (m : ℝ) / (S : ℝ))
        ≤ (S : ℝ) * Real.log (Mtop / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hm_M) hS_r.le
      _ ≤ (2 * (e : ℝ) / (d : ℝ)) * Real.log (Mtop / (2 * (e : ℝ) / (d : ℝ))) :=
          mul_log_div_mono hMtop_pos hS_r hS_le h2ed_le
      _ = (2 * (e : ℝ) / (d : ℝ)) * (1 + (A + 1) * Real.log (d : ℝ)) := by rw [hrat_eq]
  have hterm_Δ : (S : ℝ) * Real.log (Δ : ℝ) ≤
      (2 * (e : ℝ) / (d : ℝ)) * (B * Real.log (d : ℝ)) := by
    have hlogΔ : Real.log (Δ : ℝ) ≤ B * Real.log (d : ℝ) := by
      calc Real.log (Δ : ℝ) ≤ Real.log ((d : ℝ) ^ B) := Real.log_le_log hΔ_pos hΔ_le
        _ = B * Real.log (d : ℝ) := Real.log_rpow hd_pos B
    have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Δ))
    calc (S : ℝ) * Real.log (Δ : ℝ)
        ≤ (2 * (e : ℝ) / (d : ℝ)) * Real.log (Δ : ℝ) :=
          mul_le_mul_of_nonneg_right hS_le hlogΔ_nn
      _ ≤ (2 * (e : ℝ) / (d : ℝ)) * (B * Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogΔ (div_nonneg (mul_nonneg (by norm_num) he_r.le) hd_pos.le)
  have hoverhead_le :
      (r : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / (r : ℝ)) +
      (S : ℝ) * Real.log (2 * (m : ℝ) / (S : ℝ)) +
      (S : ℝ) * Real.log (Δ : ℝ) ≤ (e : ℝ) := by
    have hcoef : 2 * (2 + (2 * A + B + 2) * Real.log (d : ℝ)) ≤ (d : ℝ) := by
      nlinarith only [hlog4, hA, h3]
    have hsum :
        (r : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / (r : ℝ)) +
        (S : ℝ) * Real.log (2 * (m : ℝ) / (S : ℝ)) +
        (S : ℝ) * Real.log (Δ : ℝ) ≤
        (2 * (e : ℝ) / (d : ℝ)) * (2 + (2 * A + B + 2) * Real.log (d : ℝ)) := by
      linarith only [hterm_r, hterm_S, hterm_Δ]
    calc _ ≤ (2 * (e : ℝ) / (d : ℝ)) * (2 + (2 * A + B + 2) * Real.log (d : ℝ)) := hsum
      _ = (e : ℝ) * (2 * (2 + (2 * A + B + 2) * Real.log (d : ℝ)) / (d : ℝ)) := by ring
      _ ≤ (e : ℝ) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hd_pos).mpr hcoef) he_r.le
      _ = (e : ℝ) := mul_one _
  have hImg_eq :
      (@Finset.univ (G.Copy H) _).image edgeImage =
      (@Finset.univ (G.Copy H) (Fintype.ofFinite (G.Copy H))).image edgeImage := by
    congr 1; exact Finset.ext fun _ => by simp
  rw [hImg_eq]
  refine hImg_card.trans (Real.exp_le_exp.mpr ?_)
  linarith only [hoverhead_le]

private lemma sum_blue_image_lt_one {ι α : Type*} [DecidableEq α]
    (Img : Finset α) (T_img : α → Finset ι) (p q H_val e_val η : ℝ)
    (hp_pos : 0 < p) (hpeq_le1 : p * Real.exp (2 * q) ≤ 1)
    (hImg_exp : (Img.card : ℝ) ≤ Real.exp (H_val + e_val))
    (hT_ge : ∀ E ∈ Img, (1 - η) * e_val ≤ ((T_img E).card : ℝ))
    (hexp_neg : H_val + e_val + (1 - η) * e_val * Real.log (p * Real.exp (2 * q)) < 0) :
    ∑ E ∈ Img, (1 : ℝ) * p ^ (T_img E).card * Real.exp (2 * q * ((T_img E).card : ℝ)) < 1 := by
  have hpeq_pos : 0 < p * Real.exp (2 * q) := mul_pos hp_pos (Real.exp_pos _)
  have hlog_neg : Real.log (p * Real.exp (2 * q)) ≤ 0 := Real.log_nonpos hpeq_pos.le hpeq_le1
  have hterm : ∀ E ∈ Img,
      (1 : ℝ) * p ^ (T_img E).card * Real.exp (2 * q * ((T_img E).card : ℝ)) ≤
        Real.exp ((1 - η) * e_val * Real.log (p * Real.exp (2 * q))) := by
    intro E hE
    rw [one_mul, show Real.exp (2 * q * ((T_img E).card : ℝ)) =
        (Real.exp (2 * q)) ^ (T_img E).card by rw [← Real.exp_nat_mul]; congr 1; ring,
      ← mul_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hpeq_pos]
    exact Real.exp_le_exp.mpr (by
      rw [mul_comm]; exact mul_le_mul_of_nonpos_right (hT_ge E hE) hlog_neg)
  have hsum_le :
      ∑ E ∈ Img, (1 : ℝ) * p ^ (T_img E).card * Real.exp (2 * q * ((T_img E).card : ℝ)) ≤
      (Img.card : ℝ) * Real.exp ((1 - η) * e_val * Real.log (p * Real.exp (2 * q))) := by
    calc _ ≤ ∑ _E ∈ Img, Real.exp ((1 - η) * e_val * Real.log (p * Real.exp (2 * q))) :=
          Finset.sum_le_sum hterm
      _ = (Img.card : ℝ) * Real.exp ((1 - η) * e_val * Real.log (p * Real.exp (2 * q))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hprod_le :
      (Img.card : ℝ) * Real.exp ((1 - η) * e_val * Real.log (p * Real.exp (2 * q))) ≤
      Real.exp (H_val + e_val + (1 - η) * e_val * Real.log (p * Real.exp (2 * q))) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right hImg_exp (Real.exp_pos _).le
  calc _ ≤ Real.exp (H_val + e_val + (1 - η) * e_val * Real.log (p * Real.exp (2 * q))) :=
        hsum_le.trans hprod_le
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
    _ = 1 := Real.exp_zero

private lemma exists_coloring_avoiding {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H J : SimpleGraph (Fin N)) [DecidableRel H.Adj] [DecidableRel J.Adj]
    (hJH : J ≤ H) (C₀ : Finset (Fin n))
    (ω : J.edgeFinset → Bool)
    (hRed : ∀ φ : (inducedFin G C₀).Copy J, ∃ e : J.edgeFinset, e.1 ∈ edgeImage φ ∧ ω e = true)
    (hBlue : ∀ φ : G.Copy H, ∃ e : J.edgeFinset, e.1 ∈ edgeImage φ ∧ ω e = false) :
    ∃ R : SimpleGraph (Fin N), R ≤ H ∧ ¬(G ⊑ R) ∧ ¬(G ⊑ H \ R) := by
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => ∃ h : s(u, v) ∈ J.edgeFinset, ω ⟨s(u, v), h⟩ = false
      symm := ⟨fun u v ⟨h, hω⟩ =>
        ⟨by rwa [Sym2.eq_swap], by convert hω using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => J.loopless.irrefl u (SimpleGraph.mem_edgeFinset.mp h)⟩ }
  have hRH : R ≤ H := fun u v ⟨h, _⟩ => hJH (SimpleGraph.mem_edgeFinset.mp h)
  refine ⟨R, hRH, ?_, ?_⟩
  · rintro ⟨φ⟩
    have hRJ : R ≤ J := fun u v ⟨h, _⟩ => SimpleGraph.mem_edgeFinset.mp h
    let φJ : G.Copy J := ⟨⟨φ, fun huv => hRJ (φ.toHom.map_rel huv)⟩, φ.injective⟩
    let φF : (inducedFin G C₀).Copy J := φJ.comp (inducedFin_isContained G C₀).some
    rcases hRed φF with ⟨e', he_img, hωe'⟩
    rcases Finset.mem_image.mp he_img with ⟨ef, hefF, heq⟩
    rw [SimpleGraph.mem_edgeFinset] at hefF
    induction ef using Sym2.ind with
    | _ u v =>
      have huv : G.Adj ((inducedFin_isContained G C₀).some u)
          ((inducedFin_isContained G C₀).some v) :=
        (inducedFin_isContained G C₀).some.toHom.map_rel hefF
      rcases φ.toHom.map_rel huv with ⟨hmem, hωf⟩
      have hpair : s(φ ((inducedFin_isContained G C₀).some u),
          φ ((inducedFin_isContained G C₀).some v)) = e'.1 := by
        simpa [φF, φJ, SimpleGraph.Copy.comp] using heq
      have hsubeq : (⟨s(φ ((inducedFin_isContained G C₀).some u),
          φ ((inducedFin_isContained G C₀).some v)), hmem⟩ : J.edgeFinset) = e' :=
        Subtype.ext hpair
      change ω ⟨s(φ ((inducedFin_isContained G C₀).some u),
        φ ((inducedFin_isContained G C₀).some v)), hmem⟩ = false at hωf
      rw [hsubeq, hωe'] at hωf
      exact Bool.noConfusion hωf
  · rintro ⟨φ⟩
    let φH : G.Copy H := ⟨⟨φ, fun huv => (φ.toHom.map_rel huv).1⟩, φ.injective⟩
    rcases hBlue φH with ⟨e', he_img, hωe'⟩
    rcases Finset.mem_image.mp he_img with ⟨eg, hegG, heq⟩
    rw [SimpleGraph.mem_edgeFinset] at hegG
    induction eg using Sym2.ind with
    | _ u v =>
      have hnotR : ¬R.Adj (φ u) (φ v) := (φ.toHom.map_rel hegG).2
      have hpair : s(φ u, φ v) = e'.1 := by simpa [φH] using heq
      apply hnotR
      refine ⟨hpair.symm ▸ e'.2, ?_⟩
      convert hωe' using 2
      exact Subtype.ext hpair

private lemma exists_red_avoiding_for_component {k₀ N d D : ℕ}
    (F : SimpleGraph (Fin k₀)) [DecidableRel F.Adj]
    (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (hF_conn : F.Connected) (hd16 : 16 ≤ d) (hD_ge16 : 16 ≤ D) (hd_le_D : d ≤ D)
    (hk₀_ge : d + 1 ≤ k₀) (ha₀_ge : d * k₀ ≤ 2 * F.edgeSet.ncard)
    (hJ_deg : ∀ w, J.degree w ≤ D)
    (hp_le_half : 32 * Real.log (D : ℝ) / (d : ℝ) ≤ 1 / 2)
    {β : Type*} [DecidableEq β] (R : Finset β) (T_ev : β → Finset J.edgeFinset) :
    let p : ℝ := 32 * Real.log (D : ℝ) / (d : ℝ)
    let q : ℝ := ((D : ℝ) ^ 5)⁻¹
    ∃ ω : J.edgeFinset → Bool,
      (∀ φ : F.Copy J, ∃ e : J.edgeFinset, e.1 ∈ edgeImage φ ∧ ω e = true) ∧
      ∑ r ∈ R, (if ∀ e ∈ T_ev r, ω e = true then (1 : ℝ) else 0) ≤
        ∑ r ∈ R, (1 : ℝ) * p ^ (T_ev r).card * Real.exp (2 * q * ((T_ev r).card : ℝ)) := by
  classical
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogD_ge1 : 1 ≤ Real.log (D : ℝ) := by
    have : Real.exp 1 ≤ (D : ℝ) := by
      have h16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge16
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hD_pos).mpr this
  let p : ℝ := 32 * Real.log (D : ℝ) / (d : ℝ)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  let a₀ := F.edgeSet.ncard
  have : Finite (F.Copy J) :=
    Finite.of_injective (fun φ : F.Copy J => (φ : Fin k₀ → Fin N))
      (fun _ _ h => SimpleGraph.Copy.ext (congrFun h))
  let _ : Fintype (F.Copy J) := Fintype.ofFinite (F.Copy J)
  let S_ev : F.Copy J → Finset J.edgeFinset := fun φ =>
    Finset.univ.filter (fun e : J.edgeFinset => e.1 ∈ edgeImage φ)
  have hS_card : ∀ φ : F.Copy J, (S_ev φ).card = a₀ := by
    intro φ
    have hsub : edgeImage φ ⊆ J.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at he' ⊢
      induction e' using Sym2.ind with
      | _ u v => exact φ.toHom.map_rel he'
    have hbij : (S_ev φ).card = (edgeImage φ).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact (Finset.mem_filter.mp he).2
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        exact ⟨⟨e, hsub he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    rw [hbij, edgeImage, Finset.card_image_of_injective _
      (Sym2.map.injective (show Function.Injective (φ : Fin k₀ → Fin N) from φ.injective))]
    rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
  let x : ℝ := Real.exp (-(p * (a₀ : ℝ) / 2))
  have hx_pos : 0 < x := Real.exp_pos _
  have hpa₀_ge : 8 * (k₀ : ℝ) * Real.log (D : ℝ) ≤ p * (a₀ : ℝ) / 2 := by
    have ha₀r : (d : ℝ) * (k₀ : ℝ) ≤ 2 * (a₀ : ℝ) := by exact_mod_cast ha₀_ge
    dsimp [p]
    have h1' : 16 * Real.log (D : ℝ) * ((d : ℝ) * (k₀ : ℝ)) ≤
        16 * Real.log (D : ℝ) * (2 * (a₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left ha₀r (by positivity)
    have h2' : 8 * (k₀ : ℝ) * Real.log (D : ℝ) * (d : ℝ) ≤
        (32 * Real.log (D : ℝ) * (a₀ : ℝ)) / 2 := by linarith only [h1']
    have hdiv := (le_div_iff₀ hd_pos).mpr h2'
    have h4 : 32 * Real.log (D : ℝ) / (d : ℝ) * (a₀ : ℝ) / 2 =
        32 * Real.log (D : ℝ) * (a₀ : ℝ) / 2 / (d : ℝ) := by ring
    linarith only [hdiv, h4]
  have hx_le_Dpow : x ≤ ((D : ℝ) ^ (8 * k₀))⁻¹ := by
    have h1' : x ≤ Real.exp (-(8 * (k₀ : ℝ) * Real.log (D : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith only [hpa₀_ge])
    have heq : Real.exp (-(8 * (k₀ : ℝ) * Real.log (D : ℝ))) = ((D : ℝ) ^ (8 * k₀))⁻¹ := by
      rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hD_pos]
      congr 2; push_cast; ring
    rwa [heq] at h1'
  have hx_lt1 : x < 1 := by
    have hpa_pos : 0 < p * (a₀ : ℝ) / 2 := by
      have hk0 : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos : 0 < 8 * (k₀ : ℝ) * Real.log (D : ℝ) := by positivity
      linarith only [hpos, hpa₀_ge]
    exact Real.exp_lt_one_iff.mpr (by linarith only [hpa_pos])
  let q : ℝ := ((D : ℝ) ^ 5)⁻¹
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq_half : q ≤ 1 / 2 := by
    dsimp [q]
    have h16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge16
    have hD5 : (2 : ℝ) ≤ (D : ℝ) ^ 5 :=
      le_trans (by linarith only [h16])
        (le_self_pow₀ (by linarith only [h16] : (1 : ℝ) ≤ (D : ℝ)) (by omega))
    rw [inv_le_comm₀ (pow_pos hD_pos 5) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hD5]
  have hvar : ∀ e : J.edgeFinset,
      ∑ _φ ∈ Finset.univ.filter (fun φ : F.Copy J => e ∈ S_ev φ), x ≤ q := by
    intro e
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcnt : (Finset.univ.filter (fun φ : F.Copy J => e ∈ S_ev φ)).card ≤
        k₀ ^ 2 * D ^ (k₀ - 2) := by
      have heq : (Finset.univ.filter (fun φ : F.Copy J => e ∈ S_ev φ)).card =
          Nat.card { φ : F.Copy J // e.1 ∈ edgeImage φ } := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1; ext φ; simp only [S_ev, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]
      exact card_copy_containing_edge_le F J hF_conn hJ_deg e.1
    have hk_le_pow : k₀ ≤ D ^ k₀ :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega : 2 ≤ D) k₀)
    have hcnt_D : (k₀ ^ 2 * D ^ (k₀ - 2) : ℕ) ≤ D ^ (3 * k₀) := by
      have h1' : k₀ ^ 2 ≤ D ^ (2 * k₀) := by
        calc k₀ ^ 2 ≤ (D ^ k₀) ^ 2 := Nat.pow_le_pow_left hk_le_pow 2
          _ = D ^ (2 * k₀) := by rw [← pow_mul, mul_comm]
      have h2' : D ^ (k₀ - 2) ≤ D ^ k₀ := Nat.pow_le_pow_right (by omega) (Nat.sub_le k₀ 2)
      calc k₀ ^ 2 * D ^ (k₀ - 2) ≤ D ^ (2 * k₀) * D ^ k₀ := Nat.mul_le_mul h1' h2'
        _ = D ^ (3 * k₀) := by rw [← pow_add]; congr 1; omega
    have hcnt_r : ((Finset.univ.filter (fun φ : F.Copy J => e ∈ S_ev φ)).card : ℝ) ≤
        (D : ℝ) ^ (3 * k₀) := by exact_mod_cast (hcnt.trans hcnt_D)
    calc ((Finset.univ.filter (fun φ : F.Copy J => e ∈ S_ev φ)).card : ℝ) * x
        ≤ (D : ℝ) ^ (3 * k₀) * ((D : ℝ) ^ (8 * k₀))⁻¹ :=
          mul_le_mul hcnt_r hx_le_Dpow hx_pos.le (pow_nonneg hD_pos.le _)
      _ = ((D : ℝ) ^ (5 * k₀))⁻¹ := by
          have hpow : (D : ℝ) ^ (8 * k₀) = (D : ℝ) ^ (3 * k₀) * (D : ℝ) ^ (5 * k₀) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD_pos.ne'), one_mul]
      _ ≤ ((D : ℝ) ^ 5)⁻¹ := by
          have hle : (D : ℝ) ^ 5 ≤ (D : ℝ) ^ (5 * k₀) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ D)) (by omega)
          exact (inv_le_inv₀ (pow_pos hD_pos _) (pow_pos hD_pos _)).mpr hle
  have h4q_le_p : 4 * q ≤ p := by
    dsimp [q, p]
    have hD_ge_d : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd_le_D
    have hD5 : (d : ℝ) ≤ (D : ℝ) ^ 5 :=
      le_trans hD_ge_d (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ D)) (by omega : 5 ≠ 0))
    calc 4 * ((D : ℝ) ^ 5)⁻¹ = 4 / (D : ℝ) ^ 5 := by ring
      _ ≤ 4 / (d : ℝ) := div_le_div_of_nonneg_left (by norm_num) hd_pos hD5
      _ ≤ 32 * Real.log (D : ℝ) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hlogD_ge1]) hd_pos.le
  have hprob_lll : ∀ φ : F.Copy J,
      (1 - p) ^ (S_ev φ).card ≤ x * Real.exp (-(2 * q * ((S_ev φ).card : ℝ))) := by
    intro φ
    rw [hS_card φ]
    calc (1 - p) ^ a₀
        ≤ (Real.exp (-p)) ^ a₀ :=
          pow_le_pow_left₀ (by linarith only [hp_le_half]) (one_sub_le_exp_neg p) a₀
      _ = Real.exp (-(p * (a₀ : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = x * Real.exp (-(p * (a₀ : ℝ) / 2)) := by
          dsimp [x]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ x * Real.exp (-(2 * q * (a₀ : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx_pos.le
          have h2q_le : 2 * q ≤ p / 2 := by linarith only [h4q_le_p]
          have hmul := mul_le_mul_of_nonneg_right h2q_le (Nat.cast_nonneg a₀)
          linarith only [hmul]
  rcases exists_bernoulli_red_avoiding_le p hp_pos.le (by linarith only [hp_le_half]) S_ev
      (fun _ => x) (fun _ => hx_pos) (fun _ => hx_lt1) q hq0 hq_half hvar hprob_lll
      R (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) T_ev with ⟨ω, hAvoid, hBlue⟩
  exact ⟨ω, fun φ => by
    rcases hAvoid φ with ⟨e', he', hωe'⟩
    exact ⟨e', (Finset.mem_filter.mp he').2, hωe'⟩, hBlue⟩

/-- Proposition 5.2 (Biased forest-counting entropy bound): if `G` has minimum degree `≥ d`,
maximum degree `≤ d^B`, and component-type entropy `r H(w) ≤ e(G) (log d - log log d - C)`,
then `sizeRamsey G G > d^A * e(G)`. -/
theorem biased_forest_entropy_bound (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 16 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ B) →
        compEntropySum G ≤
          (G.edgeSet.ncard : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - C) →
        (d : ℝ) ^ A * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
  classical
  let C : ℝ := Real.log (A + B + 2) + Real.log 32 + 5
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ Real.log (A + B + 2) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
    linarith
  have hev1 := eventually_const_mul_log_pow_le_rpow 2 2 (ε := 1) (by norm_num)
  have hev2 := eventually_const_mul_log_pow_le_rpow (64 * (A + B + 2)) 1 (ε := 1) (by norm_num)
  have hev3 := eventually_const_mul_log_pow_le_rpow (4 * (2 * A + B + 4)) 1 (ε := 1) (by norm_num)
  have hev4 := eventually_log_ge (max 4 (Real.log (A + B + 2) + Real.log 32 + 2))
  have hev5 := eventually_log_log_ge 2
  have hev := (((hev1.and hev2).and (hev3.and hev4)).and hev5)
  rcases Filter.eventually_atTop.mp hev with ⟨d₁, hd₁⟩
  let d₀ : ℕ := max 16 d₁
  refine ⟨C, hC0, d₀, le_max_left _ _, ?_⟩
  intro d n G _ hd hn hδ hΔ hent
  rcases hd₁ d (le_trans (le_max_right _ _) hd) with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩
  have hd16 : 16 ≤ d := le_trans (le_max_left _ _) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogd_ge4 : 4 ≤ Real.log (d : ℝ) := le_trans (le_max_left _ _) h4
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
  have hloglogd_ge2 : 2 ≤ Real.log (Real.log (d : ℝ)) := h5
  -- Basic target graph parameters
  let e := G.edgeSet.ncard
  have he_ge_dn : d * n ≤ 2 * e := minDeg_mul_card_le_two_mul_edges G hδ
  have he_pos : 0 < e := by
    have : 16 * 1 ≤ d * n := Nat.mul_le_mul hd16 hn
    omega
  have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  let Λ : ℝ := (d : ℝ) ^ A
  have hΛ_ge_d : (d : ℝ) ≤ Λ := by
    calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d : ℝ) ^ A := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d)) hA
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le hd_pos hΛ_ge_d
  let Δ : ℕ := Nat.floor ((d : ℝ) ^ B)
  have hΔ_deg : ∀ v : Fin n, G.degree v ≤ Δ := fun v => Nat.le_floor (hΔ v)
  have hΔ_le : (Δ : ℝ) ≤ (d : ℝ) ^ B := Nat.floor_le (by positivity)
  have hΔ_ge_d : d ≤ Δ := (hδ ⟨0, hn⟩).trans (hΔ_deg ⟨0, hn⟩)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Use `sizeRamsey_gt_iff`
  rw [sizeRamsey_gt_iff]
  intro N H hm_le
  classical
  by_cases hm0 : H.edgeSet.ncard = 0
  · refine ⟨⊥, bot_le, ?_, ?_⟩
    · intro hsub
      have hle := edgeSet_ncard_le_of_isContained hsub
      have hbot : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
      omega
    · intro hsub
      have hle := edgeSet_ncard_le_of_isContained
        (isContained_trans hsub (isContained_of_le (sdiff_le : H \ ⊥ ≤ H)))
      omega
  have hm_pos : 0 < H.edgeSet.ncard := Nat.pos_of_ne_zero hm0
  let m := H.edgeSet.ncard
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  -- Pruning parameters
  let η : ℝ := (Real.log (d : ℝ))⁻¹ ^ 2
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 16 := by
    dsimp [η]
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 16)]
    nlinarith
  let D : ℕ := Nat.ceil (2 * Λ * (Δ : ℝ) / η)
  have hD_ge_real : 2 * Λ * (Δ : ℝ) / η ≤ (D : ℝ) := Nat.le_ceil _
  have hD_ge_sq : (d : ℝ) ^ 2 ≤ (D : ℝ) := by
    have hη_inv : (16 : ℝ) ≤ η⁻¹ := by
      dsimp [η]; rw [inv_pow, inv_inv]; nlinarith
    have h1' : 2 * (d : ℝ) * (d : ℝ) * 16 ≤ 2 * Λ * (Δ : ℝ) * η⁻¹ := by
      have hΔr : (d : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge_d
      have h21 : 2 * (d : ℝ) * (d : ℝ) ≤ 2 * Λ * (Δ : ℝ) := by nlinarith
      exact mul_le_mul h21 hη_inv (by norm_num) (by positivity)
    rw [div_eq_mul_inv] at hD_ge_real
    nlinarith
  have hD_ge16 : 16 ≤ D := by
    have : (16 : ℝ) ≤ (D : ℝ) := by
      have : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
      nlinarith
    exact_mod_cast this
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_le_pow : (D : ℝ) ≤ (d : ℝ) ^ (A + B + 2) := by
    have hceil : (D : ℝ) ≤ 2 * Λ * (Δ : ℝ) / η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2l : 2 * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) := by simpa [Real.rpow_one] using h1
    have hmul : 2 * Λ * (Δ : ℝ) / η ≤ (d : ℝ) ^ (A + B + 1) := by
      dsimp [η, Λ]
      rw [div_eq_mul_inv, inv_pow, inv_inv]
      calc 2 * (d : ℝ) ^ A * (Δ : ℝ) * (Real.log (d : ℝ)) ^ 2
          ≤ 2 * (d : ℝ) ^ A * (d : ℝ) ^ B * (Real.log (d : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hΔ_le (by positivity)) (by positivity)
        _ = (d : ℝ) ^ A * (d : ℝ) ^ B * (2 * (Real.log (d : ℝ)) ^ 2) := by ring
        _ ≤ (d : ℝ) ^ A * (d : ℝ) ^ B * (d : ℝ) :=
            mul_le_mul_of_nonneg_left h2l (by positivity)
        _ = (d : ℝ) ^ (A + B + 1) := by
            rw [Real.rpow_add hd_pos, Real.rpow_add hd_pos, Real.rpow_one]
    have hpow_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (A + B + 1) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ d)) (by linarith)
    calc (D : ℝ) ≤ (d : ℝ) ^ (A + B + 1) + 1 := by linarith
      _ ≤ 2 * (d : ℝ) ^ (A + B + 1) := by linarith
      _ ≤ (d : ℝ) * (d : ℝ) ^ (A + B + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ d)) (by linarith)
      _ = (d : ℝ) ^ (A + B + 2) := by
          calc (d : ℝ) * (d : ℝ) ^ (A + B + 1)
              = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (A + B + 1) := by rw [Real.rpow_one]
            _ = (d : ℝ) ^ (1 + (A + B + 1)) := (Real.rpow_add hd_pos _ _).symm
            _ = (d : ℝ) ^ (A + B + 2) := by congr 1; ring
  have hlogD_le : Real.log (D : ℝ) ≤ (A + B + 2) * Real.log (d : ℝ) := by
    calc Real.log (D : ℝ) ≤ Real.log ((d : ℝ) ^ (A + B + 2)) :=
          Real.log_le_log hD_pos hD_le_pow
      _ = (A + B + 2) * Real.log (d : ℝ) := Real.log_rpow hd_pos _
  have hlogD_ge1 : 1 ≤ Real.log (D : ℝ) := by
    have : Real.exp 1 ≤ (D : ℝ) := by
      have h16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge16
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hD_pos).mpr this
  -- Blue probability `p`
  let p : ℝ := 32 * Real.log (D : ℝ) / (d : ℝ)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le_half : p ≤ 1 / 2 := by
    have h2'' : 64 * (A + B + 2) * Real.log (d : ℝ) ≤ (d : ℝ) := by
      simpa [pow_one, Real.rpow_one] using h2
    dsimp [p]
    rw [div_le_iff₀ hd_pos]
    calc 32 * Real.log (D : ℝ)
        ≤ 32 * ((A + B + 2) * Real.log (d : ℝ)) := by linarith only [hlogD_le]
      _ = (64 * (A + B + 2) * Real.log (d : ℝ)) / 2 := by ring
      _ ≤ (d : ℝ) / 2 := by linarith only [h2'']
      _ = 1 / 2 * (d : ℝ) := by ring
  -- Pruned host `J` and one fixed component `F` of `G`
  let J := pruneDegGraph H D
  have hJ_deg : ∀ w, J.degree w ≤ D := pruneDegGraph_degree_le H D
  rcases graphComponents_nonempty G hn with ⟨C₀, hC₀⟩
  have hC₀_spec := mem_graphComponents_spec G hC₀
  have hC₀_deg := component_min_degree_bounds G hδ hC₀
  let F := inducedFin G C₀
  let k₀ := C₀.card
  let a₀ := F.edgeSet.ncard
  have hk₀_ge : d + 1 ≤ k₀ := hC₀_deg.1
  have ha₀_ge : d * k₀ ≤ 2 * a₀ := hC₀_deg.2
  -- Apply `exists_red_avoiding_for_component` to distinct edge-image sets `Img` of `G` in `H`
  have : Finite (G.Copy H) :=
    Finite.of_injective (fun φ : G.Copy H => (φ : Fin n → Fin N))
      (fun _ _ h => SimpleGraph.Copy.ext (congrFun h))
  let _ : Fintype (G.Copy H) := Fintype.ofFinite (G.Copy H)
  let Img : Finset (Finset (Sym2 (Fin N))) := (Finset.univ : Finset (G.Copy H)).image edgeImage
  let T_img : Finset (Sym2 (Fin N)) → Finset J.edgeFinset := fun E =>
    Finset.univ.filter (fun e : J.edgeFinset => e.1 ∈ E)
  have hd_le_D : d ≤ D := by
    have h1' : (d : ℝ) ≤ (D : ℝ) :=
      le_trans (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by omega : 2 ≠ 0)) hD_ge_sq
    exact_mod_cast h1'
  let q : ℝ := ((D : ℝ) ^ 5)⁻¹
  have hq_half : q ≤ 1 / 2 := by
    dsimp [q]
    have h16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge16
    have hD5 : (2 : ℝ) ≤ (D : ℝ) ^ 5 :=
      le_trans (by linarith only [h16])
        (le_self_pow₀ (by linarith only [h16] : (1 : ℝ) ≤ (D : ℝ)) (by omega))
    rw [inv_le_comm₀ (pow_pos hD_pos 5) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hD5]
  rcases exists_red_avoiding_for_component F J hC₀_spec.2.1 hd16 hD_ge16 hd_le_D hk₀_ge ha₀_ge
      hJ_deg hp_le_half Img T_img with ⟨ω, hAvoidF, hBlueSum⟩
  -- Show the RHS of `hBlueSum` is strictly less than 1
  have hT_card_ge : ∀ E ∈ Img, (1 - η) * (e : ℝ) ≤ ((T_img E).card : ℝ) := by
    intro E hE
    rcases Finset.mem_image.mp hE with ⟨φ, _, rfl⟩
    have hlost := pruneDegGraph_lost_edges_le G H hΔ_deg (by omega : 0 < D) φ
    have hlost_η : ((G.edgeFinset.filter
        (fun e' => Sym2.map φ e' ∉ J.edgeFinset)).card : ℝ) ≤ η * (e : ℝ) := by
      have hm_le' : (H.edgeSet.ncard : ℝ) ≤ Λ * (e : ℝ) := hm_le
      calc ((G.edgeFinset.filter (fun e' => Sym2.map φ e' ∉ J.edgeFinset)).card : ℝ)
          ≤ 2 * (H.edgeSet.ncard : ℝ) * (Δ : ℝ) / (D : ℝ) := hlost
        _ ≤ 2 * (Λ * (e : ℝ)) * (Δ : ℝ) / (D : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le' (by norm_num))
                hΔ_pos.le)
              hD_pos.le
        _ ≤ 2 * (Λ * (e : ℝ)) * (Δ : ℝ) / (2 * Λ * (Δ : ℝ) / η) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hΛ_pos.le he_r.le)) hΔ_pos.le)
              (div_pos (mul_pos (mul_pos (by norm_num) hΛ_pos) hΔ_pos) hη_pos) hD_ge_real
        _ = η * (e : ℝ) := by field_simp [hΛ_pos.ne', hΔ_pos.ne', hη_pos.ne']
    have hkept_eq : (T_img (edgeImage φ)).card =
        (G.edgeFinset.filter (fun e' => Sym2.map φ e' ∈ J.edgeFinset)).card :=
      card_filter_edgeImage_eq G H J φ
    have hpart := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
      (fun e' => Sym2.map φ e' ∈ J.edgeFinset)
    have hGcard : G.edgeFinset.card = e := by
      rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
    rw [hGcard, ← hkept_eq] at hpart
    have hpart_r : ((T_img (edgeImage φ)).card : ℝ) +
        ((G.edgeFinset.filter (fun e' => Sym2.map φ e' ∉ J.edgeFinset)).card : ℝ) = (e : ℝ) := by
      exact_mod_cast hpart
    linarith only [hpart_r, hlost_η]
  -- Bound `Img.card` using `edgeImageSets_card_le_exp_entropy_add_e`
  have hImg_exp : (Img.card : ℝ) ≤ Real.exp (compEntropySum G + (e : ℝ)) :=
    edgeImageSets_card_le_exp_entropy_add_e G H hA hB hd16 hn hm_pos hδ hΔ hm_le hlogd_ge4
      (by simpa [pow_one, Real.rpow_one] using h3)
  -- Bound each summand in `hBlueSum`
  have hpeq_le1 : p * Real.exp (2 * q) ≤ 1 := by
    have h2q : Real.exp (2 * q) ≤ 2 := by
      have h1 : 2 * q ≤ 1 / 2 := by
        dsimp [q]
        have h16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge16
        have hD5 : (4 : ℝ) ≤ (D : ℝ) ^ 5 :=
          le_trans (by linarith only [h16])
            (le_self_pow₀ (by linarith only [h16] : (1 : ℝ) ≤ (D : ℝ)) (by omega))
        have hinv : ((D : ℝ) ^ 5)⁻¹ ≤ 1 / 4 := by
          rw [inv_le_comm₀ (pow_pos hD_pos 5) (by norm_num : (0 : ℝ) < 1 / 4)]
          linarith only [hD5]
        linarith only [hinv]
      exact (Real.exp_le_exp.mpr h1).trans exp_half_le_two
    have hmul := mul_le_mul_of_nonneg_left h2q hp_pos.le
    linarith only [hmul, hp_le_half]
  have hlog_peq : Real.log (p * Real.exp (2 * q)) ≤
      -(Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) -
        (Real.log (A + B + 2) + Real.log 32 + 1)) := by
    rw [Real.log_mul hp_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlogD_pos : 0 < Real.log (D : ℝ) := by linarith only [hlogD_ge1]
    have hp_log : Real.log p = Real.log 32 + Real.log (Real.log (D : ℝ)) - Real.log (d : ℝ) := by
      dsimp [p]
      rw [Real.log_div (mul_pos (by norm_num) hlogD_pos).ne' hd_pos.ne',
        Real.log_mul (by norm_num) hlogD_pos.ne']
    have hloglogD : Real.log (Real.log (D : ℝ)) ≤
        Real.log (A + B + 2) + Real.log (Real.log (d : ℝ)) := by
      calc Real.log (Real.log (D : ℝ))
          ≤ Real.log ((A + B + 2) * Real.log (d : ℝ)) :=
            Real.log_le_log hlogD_pos hlogD_le
        _ = Real.log (A + B + 2) + Real.log (Real.log (d : ℝ)) :=
            Real.log_mul (by linarith only [hA, hB]) hlogd_pos.ne'
    linarith only [hp_log, hloglogD, hq_half]
  have hexp_neg : compEntropySum G + (e : ℝ) +
      (1 - η) * (e : ℝ) * Real.log (p * Real.exp (2 * q)) < 0 := by
    have h1mη_nn : 0 ≤ 1 - η := by linarith only [hη_le]
    have hmid : (1 - η) * (e : ℝ) * Real.log (p * Real.exp (2 * q)) ≤
        -(1 - η) * (e : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) -
          (Real.log (A + B + 2) + Real.log 32 + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_peq (mul_nonneg h1mη_nn he_r.le)
      linarith only [hmul]
    have hη_mul : η * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) -
        (Real.log (A + B + 2) + Real.log 32 + 1)) ≤ 1 := by
      dsimp [η]
      have hle_logd : Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) -
          (Real.log (A + B + 2) + Real.log 32 + 1) ≤ Real.log (d : ℝ) := by
        have h1' : 0 ≤ Real.log (A + B + 2) := Real.log_nonneg (by linarith only [hA, hB])
        have h2' : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
        linarith only [h1', h2', hloglogd_ge2]
      calc (Real.log (d : ℝ))⁻¹ ^ 2 * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) -
            (Real.log (A + B + 2) + Real.log 32 + 1))
          ≤ (Real.log (d : ℝ))⁻¹ ^ 2 * Real.log (d : ℝ) :=
            mul_le_mul_of_nonneg_left hle_logd (sq_nonneg _)
        _ = (Real.log (d : ℝ))⁻¹ := by field_simp [hlogd_pos.ne']
        _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hlogd_ge4])
    have hcoef_lt : (e : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - C) + (e : ℝ) -
        (1 - η) * (e : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) -
          (Real.log (A + B + 2) + Real.log 32 + 1)) < 0 := by
      have hstep := mul_le_mul_of_nonneg_left hη_mul he_r.le
      dsimp [C]
      nlinarith only [hstep, he_r]
    linarith only [hent, hmid, hcoef_lt]
  have hrhs_lt1 :
      ∑ E ∈ Img, (1 : ℝ) * p ^ (T_img E).card * Real.exp (2 * q * ((T_img E).card : ℝ)) < 1 :=
    sum_blue_image_lt_one Img T_img p q (compEntropySum G) (e : ℝ) η
      hp_pos hpeq_le1 hImg_exp hT_card_ge hexp_neg
  -- Hence NO `E ∈ Img` has all its `J`-edges blue
  have hno_blue_img : ∀ E ∈ Img, ∃ e' ∈ T_img E, ω e' = false := by
    intro E hE
    by_contra hall
    push Not at hall
    have hall_true : ∀ e' ∈ T_img E, ω e' = true := fun e' he' =>
      Bool.eq_true_of_not_eq_false (hall e' he')
    have hge1 : (1 : ℝ) ≤ ∑ E' ∈ Img, if ∀ e' ∈ T_img E', ω e' = true then (1 : ℝ) else 0 := by
      have hs := Finset.single_le_sum
        (f := fun E' => if ∀ e' ∈ T_img E', ω e' = true then (1 : ℝ) else 0)
        (fun E' _ => by split_ifs <;> norm_num) hE
      rwa [ite_eq_left hall_true] at hs
    linarith only [hge1, hBlueSum, hrhs_lt1]
  exact exists_coloring_avoiding G H J (pruneDegGraph_le H D) C₀ ω hAvoidF
    (fun φH => by
      rcases hno_blue_img (edgeImage φH)
          (Finset.mem_image.mpr ⟨φH, Finset.mem_univ _, rfl⟩) with ⟨e', he', hωe'⟩
      exact ⟨e', (Finset.mem_filter.mp he').2, hωe'⟩)

/-- Lemma 5.3 (Low-entropy classes have small total mass): selecting at most
`exp(a * (log d - log log d - K₀))` distinct component types per `(k, a)` class yields
total edge mass `< M * d^(1 - L) * e(G)` whenever `sizeRamsey G G ≤ M * d * e(G)`. -/
theorem low_entropy_classes_small_mass (M B L : ℝ) (hM : 1 ≤ M) (hB : 1 ≤ B) (hL : 1 < L) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ d₀ : ℕ, 16 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ B) →
        (sizeRamsey G G : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ) →
        ∀ (Sel : Finset (Finset (Finset (Fin n)))),
          Sel ⊆ compTypeClasses G →
          (∀ k a : ℕ,
            ((Sel.filter (fun cls =>
              ∀ C ∈ cls, C.card = k ∧ (inducedFin G C).edgeSet.ncard = a)).card : ℝ) ≤
              Real.exp ((a : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - K₀))) →
          ((∑ cls ∈ Sel, ∑ C ∈ cls, (inducedFin G C).edgeSet.ncard : ℕ) : ℝ) <
            M * (d : ℝ) ^ (1 - L) * (G.edgeSet.ncard : ℝ) := by
  classical
  rcases biased_forest_entropy_bound L B hL.le hB with ⟨C, hC0, d₀, hd₀16, hprop⟩
  refine ⟨C + 1, by linarith, d₀, hd₀16, ?_⟩
  intro d n G _ hd hn hδ hΔ hsr Sel hSel hcap
  have hd16 : 16 ≤ d := le_trans hd₀16 hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have he_pos : 0 < G.edgeSet.ncard := by
    have := minDeg_mul_card_le_two_mul_edges G hδ
    have : 16 * 1 ≤ d * n := Nat.mul_le_mul hd16 hn
    omega
  let U : Finset (Fin n) := (Sel.biUnion id).biUnion id
  by_cases hU : U = ∅
  · have hzero : ∑ cls ∈ Sel, ∑ C ∈ cls, (inducedFin G C).edgeSet.ncard = 0 := by
      refine Finset.sum_eq_zero fun cls hcls => Finset.sum_eq_zero fun C hC => ?_
      have hCemp : C = ∅ := by
        ext v
        simp only [Finset.notMem_empty, iff_false]
        intro hv
        have : v ∈ U := Finset.mem_biUnion.mpr
          ⟨C, Finset.mem_biUnion.mpr ⟨cls, hcls, hC⟩, hv⟩
        rw [hU] at this
        exact Finset.notMem_empty v this
      rw [hCemp, inducedFin_edgeSet_ncard]
      have hemp : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ (∅ : Finset (Fin n))) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hall
        induction e using Sym2.ind with
        | _ u v => exact hall u (Sym2.mem_mk_left u v)
      rw [hemp, Finset.card_empty]
    rw [hzero, Nat.cast_zero]
    positivity
  have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
  let W := inducedFin G U
  have hspec := compTypeClasses_spec G
  have hU_closed : ∀ u ∈ U, ∀ v : Fin n, G.Adj u v → v ∈ U := by
    intro u hu v huv
    rcases Finset.mem_biUnion.mp hu with ⟨C, hCmem, huC⟩
    rcases Finset.mem_biUnion.mp hCmem with ⟨cls, hcls, hCcls⟩
    have hCg := (hspec.1 cls (hSel hcls)).2.1 hCcls
    have hvC := (mem_graphComponents_spec G hCg).2.2 u huC v huv
    exact Finset.mem_biUnion.mpr ⟨C, hCmem, hvC⟩
  have hW_deg_eq : ∀ u : Fin U.card, W.degree u = G.degree (U.orderEmbOfFin rfl u) := by
    intro u
    rw [inducedFin_degree_eq G U u]
    congr 1
    ext v
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
    exact fun huv => hU_closed _ (Finset.orderEmbOfFin_mem U rfl u) v huv
  have hW_δ : ∀ u : Fin U.card, d ≤ W.degree u := fun u => by rw [hW_deg_eq]; exact hδ _
  have hW_Δ : ∀ u : Fin U.card, (W.degree u : ℝ) ≤ (d : ℝ) ^ B := fun u => by
    rw [hW_deg_eq]; exact hΔ _
  -- Identify `W`'s components and edge count with `Sel.biUnion id`
  let emb := U.orderEmbOfFin rfl
  let pull : Finset (Fin n) → Finset (Fin U.card) := fun C =>
    Finset.univ.filter (fun u => emb u ∈ C)
  have hpull_iso : ∀ C ∈ Sel.biUnion id, Nonempty (inducedFin W (pull C) ≃g inducedFin G C) := by
    intro C hC
    have hCU : C ⊆ U := fun v hv => Finset.mem_biUnion.mpr ⟨C, hC, hv⟩
    have hcard : (pull C).card = C.card := by
      refine Finset.card_bij (fun u _ => emb u) ?_ ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact emb.injective h
      · intro v hv
        rcases (Finset.range_orderEmbOfFin U rfl ▸ hCU hv : v ∈ Set.range emb) with ⟨u, rfl⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    let f : Fin (pull C).card → Fin C.card := fun i =>
      let v := emb ((pull C).orderEmbOfFin rfl i)
      have hvC : v ∈ C := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (pull C) rfl i)).2
      (Finset.range_orderEmbOfFin C rfl ▸ hvC : v ∈ Set.range (C.orderEmbOfFin rfl)).choose
    have hf_spec : ∀ i, C.orderEmbOfFin rfl (f i) = emb ((pull C).orderEmbOfFin rfl i) := fun i =>
      (Finset.range_orderEmbOfFin C rfl ▸
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (pull C) rfl i)).2 :
        _ ∈ Set.range (C.orderEmbOfFin rfl)).choose_spec
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 := hf_spec i₁
      have h2 := hf_spec i₂
      rw [heq] at h1
      exact ((pull C).orderEmbOfFin rfl).injective (emb.injective (h1.symm.trans h2))
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩
    refine ⟨{ Equiv.ofBijective f hf_bij with map_rel_iff' := ?_ }⟩
    intro i j
    change G.Adj (C.orderEmbOfFin rfl (f i)) (C.orderEmbOfFin rfl (f j)) ↔
      G.Adj (emb ((pull C).orderEmbOfFin rfl i)) (emb ((pull C).orderEmbOfFin rfl j))
    rw [hf_spec i, hf_spec j]
  have hcompW_eq : ∀ u : Fin U.card, compOf W u = pull (compOf G (emb u)) := by
    intro u
    ext w
    simp only [mem_compOf, pull, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p⟩
      exact ⟨p.map ⟨emb, fun h => h⟩⟩
    · rintro ⟨p⟩
      have hwalk : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ U →
          ∀ (ua ub : Fin U.card), emb ua = a → emb ub = b → W.Reachable ua ub := by
        intro a b q
        induction q with
        | nil =>
          intro _ ua ub ha hb
          have : ua = ub := emb.injective (ha.trans hb.symm)
          subst this; exact SimpleGraph.Reachable.refl ua
        | @cons a c b hac q' ih =>
          intro haU ua ub ha hb
          have hcU : c ∈ U := hU_closed a haU c hac
          rcases (Finset.range_orderEmbOfFin U rfl ▸ hcU : c ∈ Set.range emb) with ⟨uc, huc⟩
          have hadj : W.Adj ua uc := by
            change G.Adj (emb ua) (emb uc); rw [ha, huc]; exact hac
          exact hadj.reachable.trans (ih hcU uc ub huc hb)
      exact hwalk p (Finset.orderEmbOfFin_mem U rfl u) u w rfl rfl
  have hgraphCompW : graphComponents W = (Sel.biUnion id).image pull := by
    ext D
    simp only [graphComponents, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      have huU : emb u ∈ U := Finset.orderEmbOfFin_mem U rfl u
      rcases Finset.mem_biUnion.mp huU with ⟨C, hCmem, huC⟩
      rcases Finset.mem_biUnion.mp hCmem with ⟨cls, hcls, hCcls⟩
      have hCg := (hspec.1 cls (hSel hcls)).2.1 hCcls
      rcases Finset.mem_image.mp hCg with ⟨v₀, _, hv₀⟩
      have hCeq : compOf G (emb u) = C := (compOf_eq_of_mem G (hv₀.symm ▸ huC)).trans hv₀
      exact ⟨C, hCmem, by rw [hcompW_eq u, hCeq]⟩
    · rintro ⟨C, hCmem, rfl⟩
      rcases Finset.mem_biUnion.mp hCmem with ⟨cls, hcls, hCcls⟩
      have hCg := (hspec.1 cls (hSel hcls)).2.1 hCcls
      rcases (mem_graphComponents_spec G hCg).1 with ⟨v, hvC⟩
      have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨C, hCmem, hvC⟩
      rcases (Finset.range_orderEmbOfFin U rfl ▸ hvU : v ∈ Set.range emb) with ⟨u, rfl⟩
      rcases Finset.mem_image.mp hCg with ⟨v₀, _, hv₀⟩
      have hCeq : compOf G (emb u) = C := (compOf_eq_of_mem G (hv₀.symm ▸ hvC)).trans hv₀
      exact ⟨u, by rw [hcompW_eq u, hCeq]⟩
  -- Bound type classes of `W` per `(k, a)` by `exp(a * (log d - log log d - (C + 1)))`
  have hW_cap : ∀ k a : ℕ,
      (((compTypeClasses W).filter (fun clsW =>
        ∀ D ∈ clsW, D.card = k ∧ (inducedFin W D).edgeSet.ncard = a)).card : ℝ) ≤
        Real.exp ((a : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - (C + 1))) := by
    intro k a
    have hspecW := compTypeClasses_spec W
    let T_W := (compTypeClasses W).filter (fun clsW =>
      ∀ D ∈ clsW, D.card = k ∧ (inducedFin W D).edgeSet.ncard = a)
    let T_Sel := Sel.filter (fun cls =>
      ∀ C ∈ cls, C.card = k ∧ (inducedFin G C).edgeSet.ncard = a)
    have hcard_le : T_W.card ≤ T_Sel.card := by
      let mapCls : Finset (Finset (Fin U.card)) → Finset (Finset (Fin n)) := fun clsW =>
        if h : clsW.Nonempty then
          let D := h.choose
          if hD : D ∈ (Sel.biUnion id).image pull then
            let C := (Finset.mem_image.mp hD).choose
            have hCmem := (Finset.mem_image.mp hD).choose_spec.1
            (Finset.mem_biUnion.mp hCmem).choose
          else ∅
        else ∅
      refine Finset.card_le_card_of_injOn mapCls ?_ ?_
      · intro clsW hclsW
        have hclsW_mem := (Finset.mem_filter.mp hclsW).1
        have hkaW := (Finset.mem_filter.mp hclsW).2
        have hne := (hspecW.1 clsW hclsW_mem).1
        have hDg : hne.choose ∈ graphComponents W :=
          (hspecW.1 clsW hclsW_mem).2.1 hne.choose_spec
        have hDimg : hne.choose ∈ (Sel.biUnion id).image pull := hgraphCompW ▸ hDg
        let C := (Finset.mem_image.mp hDimg).choose
        have hCspec := (Finset.mem_image.mp hDimg).choose_spec
        let cls := (Finset.mem_biUnion.mp hCspec.1).choose
        have hcls_spec := (Finset.mem_biUnion.mp hCspec.1).choose_spec
        have hmeq : mapCls clsW = cls := by simp only [mapCls, dite_eq_left hne, dite_eq_left hDimg]; rfl
        rw [Finset.mem_coe, hmeq]
        refine Finset.mem_filter.mpr ⟨hcls_spec.1, fun C' hC' => ?_⟩
        have hiso1 : Nonempty (inducedFin W hne.choose ≃g inducedFin G C) := by
          rw [← hCspec.2]; exact hpull_iso C hCspec.1
        have hiso2 : Nonempty (inducedFin G C ≃g inducedFin G C') :=
          (hspec.1 cls (hSel hcls_spec.1)).2.2 C hcls_spec.2 C' hC'
        rcases hiso1 with ⟨e1⟩
        rcases hiso2 with ⟨e2⟩
        let e12 : inducedFin W hne.choose ≃g inducedFin G C' := e1.trans e2
        have hcardC' : C'.card = hne.choose.card := by
          have := Fintype.card_congr e12.toEquiv; simpa using this.symm
        have hedgeC' : (inducedFin G C').edgeSet.ncard =
            (inducedFin W hne.choose).edgeSet.ncard := by
          have h1 := edgeSet_ncard_le_of_isContained ⟨e12.toCopy⟩
          have h2 := edgeSet_ncard_le_of_isContained ⟨e12.symm.toCopy⟩
          omega
        have hka := hkaW hne.choose hne.choose_spec
        exact ⟨hcardC'.trans hka.1, hedgeC'.trans hka.2⟩
      · intro clsW₁ h₁ clsW₂ h₂ heq
        by_contra hne_cls
        have hmem₁ := (Finset.mem_filter.mp h₁).1
        have hmem₂ := (Finset.mem_filter.mp h₂).1
        have hne₁ := (hspecW.1 clsW₁ hmem₁).1
        have hne₂ := (hspecW.1 clsW₂ hmem₂).1
        have hD₁ : hne₁.choose ∈ (Sel.biUnion id).image pull :=
          hgraphCompW ▸ (hspecW.1 clsW₁ hmem₁).2.1 hne₁.choose_spec
        have hD₂ : hne₂.choose ∈ (Sel.biUnion id).image pull :=
          hgraphCompW ▸ (hspecW.1 clsW₂ hmem₂).2.1 hne₂.choose_spec
        let C₁ := (Finset.mem_image.mp hD₁).choose
        let C₂ := (Finset.mem_image.mp hD₂).choose
        have hC₁s := (Finset.mem_image.mp hD₁).choose_spec
        have hC₂s := (Finset.mem_image.mp hD₂).choose_spec
        let cls₁ := (Finset.mem_biUnion.mp hC₁s.1).choose
        let cls₂ := (Finset.mem_biUnion.mp hC₂s.1).choose
        have hcls₁s := (Finset.mem_biUnion.mp hC₁s.1).choose_spec
        have hcls₂s := (Finset.mem_biUnion.mp hC₂s.1).choose_spec
        have hm₁ : mapCls clsW₁ = cls₁ := by simp only [mapCls, dite_eq_left hne₁, dite_eq_left hD₁]; rfl
        have hm₂ : mapCls clsW₂ = cls₂ := by simp only [mapCls, dite_eq_left hne₂, dite_eq_left hD₂]; rfl
        have hcls_eq : cls₁ = cls₂ := hm₁.symm.trans (heq.trans hm₂)
        have hiso1 : Nonempty (inducedFin W hne₁.choose ≃g inducedFin G C₁) := by
          rw [← hC₁s.2]; exact hpull_iso C₁ hC₁s.1
        have hiso2 : Nonempty (inducedFin W hne₂.choose ≃g inducedFin G C₂) := by
          rw [← hC₂s.2]; exact hpull_iso C₂ hC₂s.1
        have hiso12 : Nonempty (inducedFin G C₁ ≃g inducedFin G C₂) :=
          (hspec.1 cls₁ (hSel hcls₁s.1)).2.2 C₁ hcls₁s.2 C₂ (hcls_eq ▸ hcls₂s.2)
        rcases hiso1 with ⟨e1⟩
        rcases hiso2 with ⟨e2⟩
        rcases hiso12 with ⟨e12⟩
        exact (hspecW.2.2.2 clsW₁ hmem₁ clsW₂ hmem₂ hne_cls hne₁.choose hne₁.choose_spec
          hne₂.choose hne₂.choose_spec).false ((e1.trans e12).trans e2.symm)
    exact (Nat.cast_le.mpr hcard_le).trans (hcap k a)
  have hentW : compEntropySum W ≤
      (W.edgeSet.ncard : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - C) := by
    have h1 := entropy_le_of_class_type_caps W hUne.card_pos hd16 hW_δ
      (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - (C + 1)) hW_cap
    have heq : Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - (C + 1) + 1 =
        Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - C := by ring
    rwa [heq] at h1
  have hsrW := hprop d U.card W hd hUne.card_pos hW_δ hW_Δ hentW
  have hsr_le : (sizeRamsey W W : ℝ) ≤ (sizeRamsey G G : ℝ) := by
    exact_mod_cast sizeRamsey_mono_isContained (inducedFin_isContained G U)
  -- Express `W.edgeSet.ncard` as `∑ cls ∈ Sel, ∑ C ∈ cls, (inducedFin G C).edgeSet.ncard`
  have hW_edges : W.edgeSet.ncard = ∑ cls ∈ Sel, ∑ C ∈ cls, (inducedFin G C).edgeSet.ncard := by
    rw [← sum_edges_graphComponents W, hgraphCompW]
    have hpull_inj : Set.InjOn pull (Sel.biUnion id : Set (Finset (Fin n))) := by
      intro C₁ hC₁ C₂ hC₂ heq
      have hC₁U : C₁ ⊆ U := fun v hv => Finset.mem_biUnion.mpr ⟨C₁, hC₁, hv⟩
      have hC₂U : C₂ ⊆ U := fun v hv => Finset.mem_biUnion.mpr ⟨C₂, hC₂, hv⟩
      ext v
      constructor
      · intro hv
        rcases (Finset.range_orderEmbOfFin U rfl ▸ hC₁U hv : v ∈ Set.range emb) with ⟨u, rfl⟩
        have hu1 : u ∈ pull C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        rw [heq] at hu1
        exact (Finset.mem_filter.mp hu1).2
      · intro hv
        rcases (Finset.range_orderEmbOfFin U rfl ▸ hC₂U hv : v ∈ Set.range emb) with ⟨u, rfl⟩
        have hu2 : u ∈ pull C₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        rw [← heq] at hu2
        exact (Finset.mem_filter.mp hu2).2
    rw [Finset.sum_image hpull_inj]
    have hcongr : ∑ C ∈ Sel.biUnion id, (inducedFin W (pull C)).edgeSet.ncard =
        ∑ C ∈ Sel.biUnion id, (inducedFin G C).edgeSet.ncard := by
      refine Finset.sum_congr rfl fun C hC => ?_
      rcases hpull_iso C hC with ⟨e⟩
      have h1 := edgeSet_ncard_le_of_isContained ⟨e.toCopy⟩
      have h2 := edgeSet_ncard_le_of_isContained ⟨e.symm.toCopy⟩
      omega
    rw [hcongr]
    exact Finset.sum_biUnion (hspec.2.1.subset hSel)
  have hlt : (d : ℝ) ^ L * (W.edgeSet.ncard : ℝ) < M * (d : ℝ) * (G.edgeSet.ncard : ℝ) :=
    lt_of_lt_of_le hsrW (hsr_le.trans hsr)
  rw [hW_edges] at hlt
  have hdL_pos : 0 < (d : ℝ) ^ L := Real.rpow_pos_of_pos hd_pos L
  calc ((∑ cls ∈ Sel, ∑ C ∈ cls, (inducedFin G C).edgeSet.ncard : ℕ) : ℝ)
      < (M * (d : ℝ) * (G.edgeSet.ncard : ℝ)) / (d : ℝ) ^ L :=
        (lt_div_iff₀ hdL_pos).mpr (by linarith)
    _ = M * (d : ℝ) ^ (1 - L) * (G.edgeSet.ncard : ℝ) := by
        rw [Real.rpow_sub hd_pos, Real.rpow_one]
        field_simp [hdL_pos.ne']

/-- High-diversity class corollary of Proposition 5.2: if `sizeRamsey G G ≤ d^2 * e(G)`,
then some `(k, a)` class contains at least `exp(a * (log d - log log d - K₀))` pairwise
non-isomorphic connected components. -/
theorem exists_high_diversity_class_of_sizeRamsey_le (A : ℝ) (hA : 1 ≤ A) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ d₀ : ℕ, 16 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ A) →
        (sizeRamsey G G : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) * (G.edgeSet.ncard : ℝ) →
        ∃ (k a : ℕ) (𝒞 : Finset (Finset (Fin n))),
          (∀ C ∈ 𝒞, C.Nonempty ∧ (inducedFin G C).Connected ∧
            (∀ u ∈ C, ∀ v : Fin n, G.Adj u v → v ∈ C) ∧
            C.card = k ∧ (inducedFin G C).edgeSet.ncard = a) ∧
          (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ →
            IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂)) ∧
          Real.exp ((a : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - K₀)) ≤
            (𝒞.card : ℝ) := by
  rcases biased_forest_entropy_bound 2 A (by norm_num) hA with ⟨C, hC0, d₀, hd₀16, hprop⟩
  refine ⟨C + 1, by linarith, d₀, hd₀16, ?_⟩
  intro d n G _ hd hn hδ hΔ hsr
  have hent : (G.edgeSet.ncard : ℝ) *
      ((Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - (C + 1)) + 1) < compEntropySum G := by
    by_contra hle
    push Not at hle
    have hle' : compEntropySum G ≤
        (G.edgeSet.ncard : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - C) := by
      have : Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - (C + 1) + 1 =
          Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - C := by ring
      rwa [this] at hle
    linarith [hprop d n G hd hn hδ hΔ hle']
  exact exists_diverse_class_of_entropy_gt G hn (le_trans hd₀16 hd) hδ _ hent

/- ### Part 5: Section 5.4 — Lemma 5.4 (Dense Witness Size Ramsey Bound) -/

/-- Lemma 5.4 (Dense witness): if `G` has `e > 0` edges, max degree `≤ Δ`, and a nonempty vertex
subset `U` with induced edge density `s = e(G[U]) / |U|`, then
`sizeRamsey G G > (1 / 10000) * (s / log (Δ + 1)) * e`. -/
theorem dense_witness_sizeRamsey_bound {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (he : 0 < G.edgeSet.ncard) (hΔ : ∀ v : Fin n, G.degree v ≤ Δ)
    (U : Finset (Fin n)) (hU : U.Nonempty) :
    ((1 : ℝ) / 10000) * (((inducedFin G U).edgeSet.ncard : ℝ) / (U.card : ℝ)) /
      Real.log ((Δ : ℝ) + 1) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
  classical
  let e := G.edgeSet.ncard
  let s : ℝ := ((inducedFin G U).edgeSet.ncard : ℝ) / (U.card : ℝ)
  have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  have hΔ_ge1 : 1 ≤ Δ := by
    have hsum := two_mul_edgeSet_ncard_eq_sum_degree G
    by_contra h0
    have hΔ0 : Δ = 0 := by omega
    have hdeg0 : ∑ v : Fin n, G.degree v = 0 :=
      Finset.sum_eq_zero fun v _ => Nat.le_zero.mp (hΔ0 ▸ hΔ v)
    omega
  have hlogΔ_pos : 0 < Real.log ((Δ : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Δ + 1))
  have hs_le_halfΔ : s ≤ (Δ : ℝ) / 2 := by
    have h2e := two_mul_inducedFin_edgeSet_ncard G U
    have hsum_le : ∑ v ∈ U, (U.filter (G.Adj v)).card ≤ U.card * Δ := by
      calc ∑ v ∈ U, (U.filter (G.Adj v)).card
          ≤ ∑ v ∈ U, G.degree v := Finset.sum_le_sum fun v _ => by
            rw [SimpleGraph.degree]
            exact Finset.card_le_card fun w hw =>
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
        _ ≤ ∑ _v ∈ U, Δ := Finset.sum_le_sum fun v _ => hΔ v
        _ = U.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
    have hnat : 2 * (inducedFin G U).edgeSet.ncard ≤ U.card * Δ := h2e.symm ▸ hsum_le
    have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
    dsimp [s]
    rw [div_le_div_iff₀ hUpos two_pos]
    have hr : (2 : ℝ) * ((inducedFin G U).edgeSet.ncard : ℝ) ≤ (U.card : ℝ) * (Δ : ℝ) := by
      exact_mod_cast hnat
    linarith
  let c : ℝ := 1 / 10000
  let Λ : ℝ := c * s / Real.log ((Δ : ℝ) + 1)
  change Λ * (e : ℝ) < (sizeRamsey G G : ℝ)
  by_cases hΛ : Λ < 1
  · have hge : (e : ℝ) ≤ (sizeRamsey G G : ℝ) := by exact_mod_cast edgeCount_le_sizeRamsey G
    have : Λ * (e : ℝ) < 1 * (e : ℝ) := mul_lt_mul_of_pos_right hΛ he_r
    linarith
  push Not at hΛ
  -- Now `1 ≤ Λ`, hence `s ≥ 10000 * log(Δ + 1) ≥ 6900`, `Δ ≥ 13800`, `Λ ≤ Δ`
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((Δ : ℝ) + 1) := by
    have h1 : Real.log 2 ≤ Real.log ((Δ : ℝ) + 1) :=
      Real.log_le_log two_pos (by exact_mod_cast (by omega : 2 ≤ Δ + 1))
    linarith [Real.log_two_gt_d9]
  have hcs_ge : Real.log ((Δ : ℝ) + 1) ≤ c * s := (one_le_div hlogΔ_pos).mp hΛ
  have hs_ge : (5000 : ℝ) ≤ s := by dsimp [c] at hcs_ge; linarith
  have hs_pos : 0 < s := by linarith
  have hΔ_ge : (10000 : ℝ) ≤ (Δ : ℝ) := by linarith
  have hΛ_le_Δ : Λ ≤ (Δ : ℝ) := by
    dsimp [Λ, c]
    rw [div_le_iff₀ hlogΔ_pos]
    nlinarith
  -- Pick a connected component `C` of `inducedFin G U` with `e(C) ≥ s * |C|`
  let GU := inducedFin G U
  have hGU_comp : ∃ C ∈ graphComponents GU,
      s * (C.card : ℝ) ≤ ((inducedFin GU C).edgeSet.ncard : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hne := graphComponents_nonempty GU hU.card_pos
    have hlt := Finset.sum_lt_sum_of_nonempty hne hnone
    have h1 : (∑ C ∈ graphComponents GU, ((inducedFin GU C).edgeSet.ncard : ℝ)) =
        (GU.edgeSet.ncard : ℝ) := by exact_mod_cast sum_edges_graphComponents GU
    have h2 : (∑ C ∈ graphComponents GU, s * (C.card : ℝ)) = s * (U.card : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast sum_card_graphComponents GU
    have h3 : s * (U.card : ℝ) = (GU.edgeSet.ncard : ℝ) := by
      dsimp [s, GU]
      have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
      field_simp [hUpos.ne']
    linarith
  rcases hGU_comp with ⟨C, hC, hC_dens⟩
  have hC_spec := mem_graphComponents_spec GU hC
  let F := inducedFin GU C
  let k := C.card
  let a := F.edgeSet.ncard
  have hk_pos : 0 < k := hC_spec.1.card_pos
  have ha_ge : s * (k : ℝ) ≤ (a : ℝ) := hC_dens
  have hFG : F ⊑ G := isContained_trans (inducedFin_isContained GU C) (inducedFin_isContained G U)
  -- Apply `sizeRamsey_gt_iff`
  rw [sizeRamsey_gt_iff]
  intro N H hm_le
  classical
  by_cases hm0 : H.edgeSet.ncard = 0
  · refine ⟨⊥, bot_le, ?_, ?_⟩
    · intro hsub
      have hle := edgeSet_ncard_le_of_isContained hsub
      have hbot : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
      omega
    · intro hsub
      have hle := edgeSet_ncard_le_of_isContained
        (isContained_trans hsub (isContained_of_le (sdiff_le : H \ ⊥ ≤ H)))
      omega
  let D : ℕ := Nat.ceil (16 * Λ * (Δ : ℝ))
  have hD_ge_real : 16 * Λ * (Δ : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
  have hD_ge_32s : 32 * s ≤ (D : ℝ) := by nlinarith
  have hD_ge_100 : 100 ≤ D := by
    have : (100 : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast this
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD_le_cube : (D : ℝ) ≤ ((Δ : ℝ) + 1) ^ 3 := by
    have hceil : (D : ℝ) ≤ 16 * Λ * (Δ : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : 16 * Λ * (Δ : ℝ) + 1 ≤ 16 * (Δ : ℝ) ^ 2 + 1 := by nlinarith
    nlinarith
  have hlogD_le : Real.log (D : ℝ) ≤ 3 * Real.log ((Δ : ℝ) + 1) := by
    calc Real.log (D : ℝ) ≤ Real.log (((Δ : ℝ) + 1) ^ 3) :=
          Real.log_le_log hD_pos hD_le_cube
      _ = 3 * Real.log ((Δ : ℝ) + 1) := by rw [Real.log_pow]; norm_num
  have hlogD_ge1 : 1 ≤ Real.log (D : ℝ) := by
    have : Real.exp 1 ≤ (D : ℝ) := by
      have : (100 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge_100
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hD_pos).mpr this
  let J := pruneDegGraph H D
  have hJ_deg : ∀ w, J.degree w ≤ D := pruneDegGraph_degree_le H D
  let p : ℝ := 16 * Real.log (D : ℝ) / s
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp [p]
    rw [div_le_iff₀ hs_pos]
    dsimp [c] at hcs_ge
    linarith
  have hpΛ_le : p * Λ ≤ 1 / 100 := by
    have heq : p * Λ = 16 * c * (Real.log (D : ℝ) / Real.log ((Δ : ℝ) + 1)) := by
      dsimp [p, Λ]; field_simp [hs_pos.ne', hlogΔ_pos.ne']
    rw [heq]
    have hrat : Real.log (D : ℝ) / Real.log ((Δ : ℝ) + 1) ≤ 3 :=
      (div_le_iff₀ hlogΔ_pos).mpr (by linarith)
    dsimp [c]
    linarith
  -- Red LLL on `J.edgeFinset`
  have : Finite (F.Copy J) :=
    Finite.of_injective (fun φ : F.Copy J => (φ : Fin k → Fin N))
      (fun _ _ h => SimpleGraph.Copy.ext (congrFun h))
  let _ : Fintype (F.Copy J) := Fintype.ofFinite (F.Copy J)
  let S_ev : F.Copy J → Finset J.edgeFinset := fun φ =>
    Finset.univ.filter (fun e' : J.edgeFinset => e'.1 ∈ edgeImage φ)
  have hS_card : ∀ φ : F.Copy J, (S_ev φ).card = a := by
    intro φ
    have hsub : edgeImage φ ⊆ J.edgeFinset := by
      intro e' he'
      rcases Finset.mem_image.mp he' with ⟨ef, hef, rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at hef ⊢
      induction ef using Sym2.ind with
      | _ u v => exact φ.toHom.map_rel hef
    have hbij : (S_ev φ).card = (edgeImage φ).card := by
      refine Finset.card_bij (fun e' _ => e'.1) ?_ ?_ ?_
      · intro e' he'; exact (Finset.mem_filter.mp he').2
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e' he'
        exact ⟨⟨e', hsub he'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩, rfl⟩
    rw [hbij, edgeImage, Finset.card_image_of_injective _
      (Sym2.map.injective (show Function.Injective (φ : Fin k → Fin N) from φ.injective))]
    rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
  let x : ℝ := Real.exp (-(p * (a : ℝ) / 2))
  have hx_pos : 0 < x := Real.exp_pos _
  have hpa_ge : 8 * (k : ℝ) * Real.log (D : ℝ) ≤ p * (a : ℝ) / 2 := by
    dsimp [p]
    have h1 := mul_le_mul_of_nonneg_left ha_ge (by positivity : 0 ≤ 8 * Real.log (D : ℝ))
    have h2 : 8 * (k : ℝ) * Real.log (D : ℝ) * s ≤ 8 * Real.log (D : ℝ) * (a : ℝ) := by linarith
    have h3 := (le_div_iff₀ hs_pos).mpr h2
    have h4 : 16 * Real.log (D : ℝ) / s * (a : ℝ) / 2 = 8 * Real.log (D : ℝ) * (a : ℝ) / s := by
      ring
    linarith
  have hx_le_Dpow : x ≤ ((D : ℝ) ^ (8 * k))⁻¹ := by
    have h1 : x ≤ Real.exp (-(8 * (k : ℝ) * Real.log (D : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have heq : Real.exp (-(8 * (k : ℝ) * Real.log (D : ℝ))) = ((D : ℝ) ^ (8 * k))⁻¹ := by
      rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hD_pos]
      congr 2; push_cast; ring
    rwa [heq] at h1
  have hx_lt1 : x < 1 := by
    have : 0 < 8 * (k : ℝ) * Real.log (D : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  let q : ℝ := ((D : ℝ) ^ 5)⁻¹
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq_half : q ≤ 1 / 2 := by
    dsimp [q]
    have h100 : (100 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge_100
    have : (2 : ℝ) ≤ (D : ℝ) ^ 5 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ (D : ℝ)) (by omega))
    rw [inv_le_comm₀ (pow_pos hD_pos 5) (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hvar : ∀ e' : J.edgeFinset,
      ∑ _φ ∈ Finset.univ.filter (fun φ : F.Copy J => e' ∈ S_ev φ), x ≤ q := by
    intro e'
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcnt : (Finset.univ.filter (fun φ : F.Copy J => e' ∈ S_ev φ)).card ≤
        k ^ 2 * D ^ (k - 2) := by
      have heq : (Finset.univ.filter (fun φ : F.Copy J => e' ∈ S_ev φ)).card =
          Nat.card { φ : F.Copy J // e'.1 ∈ edgeImage φ } := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1; ext φ; simp only [S_ev, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]
      exact card_copy_containing_edge_le F J hC_spec.2.1 hJ_deg e'.1
    have hk_le_pow : k ≤ D ^ k :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega : 2 ≤ D) k)
    have hcnt_D : (k ^ 2 * D ^ (k - 2) : ℕ) ≤ D ^ (3 * k) := by
      have h1 : k ^ 2 ≤ D ^ (2 * k) := by
        calc k ^ 2 ≤ (D ^ k) ^ 2 := Nat.pow_le_pow_left hk_le_pow 2
          _ = D ^ (2 * k) := by rw [← pow_mul, mul_comm]
      have h2 : D ^ (k - 2) ≤ D ^ k := Nat.pow_le_pow_right (by omega) (Nat.sub_le k 2)
      calc k ^ 2 * D ^ (k - 2) ≤ D ^ (2 * k) * D ^ k := Nat.mul_le_mul h1 h2
        _ = D ^ (3 * k) := by rw [← pow_add]; congr 1; omega
    have hcnt_r : ((Finset.univ.filter (fun φ : F.Copy J => e' ∈ S_ev φ)).card : ℝ) ≤
        (D : ℝ) ^ (3 * k) := by exact_mod_cast (hcnt.trans hcnt_D)
    calc ((Finset.univ.filter (fun φ : F.Copy J => e' ∈ S_ev φ)).card : ℝ) * x
        ≤ (D : ℝ) ^ (3 * k) * ((D : ℝ) ^ (8 * k))⁻¹ :=
          mul_le_mul hcnt_r hx_le_Dpow hx_pos.le (pow_nonneg hD_pos.le _)
      _ = ((D : ℝ) ^ (5 * k))⁻¹ := by
          have hpow : (D : ℝ) ^ (8 * k) = (D : ℝ) ^ (3 * k) * (D : ℝ) ^ (5 * k) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD_pos.ne'), one_mul]
      _ ≤ ((D : ℝ) ^ 5)⁻¹ := by
          have hle : (D : ℝ) ^ 5 ≤ (D : ℝ) ^ (5 * k) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ D)) (by omega)
          exact (inv_le_inv₀ (pow_pos hD_pos _) (pow_pos hD_pos _)).mpr hle
  have h4q_le_p : 4 * q ≤ p := by
    dsimp [q, p]
    have hD5 : s ≤ (D : ℝ) ^ 5 := by
      have h1 : (D : ℝ) ≤ (D : ℝ) ^ 5 :=
        le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ D)) (by omega)
      linarith
    calc 4 * ((D : ℝ) ^ 5)⁻¹ = 4 / (D : ℝ) ^ 5 := by ring
      _ ≤ 4 / s := div_le_div_of_nonneg_left (by norm_num) hs_pos hD5
      _ ≤ 16 * Real.log (D : ℝ) / s := div_le_div_of_nonneg_right (by linarith) hs_pos.le
  have hprob_lll : ∀ φ : F.Copy J,
      (1 - p) ^ (S_ev φ).card ≤ x * Real.exp (-(2 * q * ((S_ev φ).card : ℝ))) := by
    intro φ
    rw [hS_card φ]
    calc (1 - p) ^ a
        ≤ (Real.exp (-p)) ^ a :=
          pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p) a
      _ = Real.exp (-(p * (a : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = x * Real.exp (-(p * (a : ℝ) / 2)) := by dsimp [x]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ x * Real.exp (-(2 * q * (a : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx_pos.le
          have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
          nlinarith
  rcases exists_bernoulli_red_avoiding_le p hp_pos.le (by linarith) S_ev (fun _ => x)
      (fun _ => hx_pos) (fun _ => hx_lt1) q hq0 hq_half hvar hprob_lll
      (Finset.univ : Finset J.edgeFinset) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      (fun e' => {e'}) with ⟨ω, hAvoidF, hBlueCount⟩
  -- Bound the number of blue edges in `J` by `e / 16`
  have hblue_le : ((Finset.univ.filter (fun e' : J.edgeFinset => ω e' = true)).card : ℝ) ≤
      (e : ℝ) / 16 := by
    have hlhs : (∑ e' : J.edgeFinset, if ∀ i ∈ ({e'} : Finset J.edgeFinset), ω i = true
        then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun e' : J.edgeFinset => ω e' = true)).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [hlhs] at hBlueCount
    have h2q : Real.exp (2 * q) ≤ 2 := by
      have h100 : (100 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge_100
      have h4 : (4 : ℝ) ≤ (D : ℝ) ^ 5 :=
        le_trans (by linarith only [h100])
          (le_self_pow₀ (by linarith only [h100] : (1 : ℝ) ≤ (D : ℝ)) (by omega))
      have h1 : 2 * q ≤ 1 / 2 := by
        dsimp [q]
        have hinv : ((D : ℝ) ^ 5)⁻¹ ≤ 1 / 4 := by
          rw [inv_le_comm₀ (pow_pos hD_pos 5) (by norm_num : (0 : ℝ) < 1 / 4)]
          linarith only [h4]
        linarith only [hinv]
      exact (Real.exp_le_exp.mpr h1).trans exp_half_le_two
    have hJ_le_m : (J.edgeFinset.card : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
      have hsub : J.edgeFinset ⊆ H.edgeFinset := by
        intro e' he'
        rw [SimpleGraph.mem_edgeFinset] at he' ⊢
        exact SimpleGraph.edgeSet_mono (pruneDegGraph_le H D) he'
      have hnc : H.edgeFinset.card = H.edgeSet.ncard := by
        rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
      exact_mod_cast (Finset.card_le_card hsub).trans_eq hnc
    have hrhs_le :
        (∑ e' : J.edgeFinset, (1 : ℝ) * p ^ ({e'} : Finset J.edgeFinset).card *
          Real.exp (2 * q * (({e'} : Finset J.edgeFinset).card : ℝ))) ≤ (e : ℝ) / 16 := by
      simp only [Finset.card_singleton, pow_one, Nat.cast_one, mul_one, one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hp2 : p * Real.exp (2 * q) ≤ 2 * p := by
        have := mul_le_mul_of_nonneg_left h2q hp_pos.le
        linarith only [this]
      calc (J.edgeFinset.card : ℝ) * (p * Real.exp (2 * q))
          ≤ (H.edgeSet.ncard : ℝ) * (2 * p) :=
            mul_le_mul hJ_le_m hp2 (mul_nonneg hp_pos.le (Real.exp_pos _).le) (Nat.cast_nonneg _)
        _ ≤ (Λ * (e : ℝ)) * (2 * p) :=
            mul_le_mul_of_nonneg_right hm_le (mul_nonneg (by norm_num) hp_pos.le)
        _ = 2 * (p * Λ) * (e : ℝ) := by ring
        _ ≤ 2 * (1 / 100) * (e : ℝ) := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpΛ_le (by norm_num : (0 : ℝ) ≤ 2)) he_r.le
            linarith only [this]
        _ ≤ (e : ℝ) / 16 := by linarith only [he_r]
    exact hBlueCount.trans hrhs_le
  -- Construct the red subgraph `R ≤ H`: retained `J`-edges with `ω = false`
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => ∃ h : s(u, v) ∈ J.edgeFinset, ω ⟨s(u, v), h⟩ = false
      symm := ⟨fun u v ⟨h, hω⟩ =>
        ⟨by rwa [Sym2.eq_swap], by convert hω using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => J.loopless.irrefl u (SimpleGraph.mem_edgeFinset.mp h)⟩ }
  have hRH : R ≤ H := fun u v ⟨h, _⟩ =>
    pruneDegGraph_le H D (SimpleGraph.mem_edgeFinset.mp h)
  refine ⟨R, hRH, ?_, ?_⟩
  · -- No red copy `G ⊑ R`
    rintro ⟨φ⟩
    have hRJ : R ≤ J := fun u v ⟨h, _⟩ => SimpleGraph.mem_edgeFinset.mp h
    let φJ : G.Copy J := ⟨⟨φ, fun huv => hRJ (φ.toHom.map_rel huv)⟩, φ.injective⟩
    let φF : F.Copy J := φJ.comp hFG.some
    rcases hAvoidF φF with ⟨e', he', hωe'⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp he').2 with ⟨ef, hefF, heq⟩
    rw [SimpleGraph.mem_edgeFinset] at hefF
    induction ef using Sym2.ind with
    | _ u v =>
      have huv : G.Adj (hFG.some u) (hFG.some v) := hFG.some.toHom.map_rel hefF
      rcases φ.toHom.map_rel huv with ⟨hmem, hωf⟩
      have hpair : s(φ (hFG.some u), φ (hFG.some v)) = e'.1 := by
        simpa [φF, φJ, SimpleGraph.Copy.comp] using heq
      have hsubeq : (⟨s(φ (hFG.some u), φ (hFG.some v)), hmem⟩ : J.edgeFinset) = e' :=
        Subtype.ext hpair
      change ω ⟨s(φ (hFG.some u), φ (hFG.some v)), hmem⟩ = false at hωf
      rw [hsubeq, hωe'] at hωf
      exact Bool.noConfusion hωf
  · -- No blue copy `G ⊑ H \ R`
    rintro ⟨φ⟩
    let φH : G.Copy H := ⟨⟨φ, fun huv => (φ.toHom.map_rel huv).1⟩, φ.injective⟩
    have hlost := pruneDegGraph_lost_edges_le G H hΔ (by omega : 0 < D) φH
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hΛpos : 0 < Λ := by linarith only [hΛ]
    have hlost_8 : ((G.edgeFinset.filter (fun e' => Sym2.map φH e' ∉ J.edgeFinset)).card : ℝ) ≤
        (e : ℝ) / 8 := by
      calc _ ≤ 2 * (H.edgeSet.ncard : ℝ) * (Δ : ℝ) / (D : ℝ) := hlost
        _ ≤ 2 * (Λ * (e : ℝ)) * (Δ : ℝ) / (D : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 2)) hΔpos.le)
              hD_pos.le
        _ ≤ 2 * (Λ * (e : ℝ)) * (Δ : ℝ) / (16 * Λ * (Δ : ℝ)) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hΛpos.le he_r.le)) hΔpos.le)
              (mul_pos (mul_pos (by norm_num) hΛpos) hΔpos) hD_ge_real
        _ = (e : ℝ) / 8 := by field_simp [hΛpos.ne', hΔpos.ne']; ring
    have hkept_le_blue :
        (G.edgeFinset.filter (fun e' => Sym2.map φH e' ∈ J.edgeFinset)).card ≤
          (Finset.univ.filter (fun e' : J.edgeFinset => ω e' = true)).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      refine Finset.card_le_card_of_injOn (Sym2.map φH) ?_ ?_
      · intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨heG, heJ⟩
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨⟨Sym2.map φH e', heJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [SimpleGraph.mem_edgeFinset] at heG
        induction e' using Sym2.ind with
        | _ u v =>
          have hnotR : ¬R.Adj (φ u) (φ v) := (φ.toHom.map_rel heG).2
          have hne : ω ⟨s(φ u, φ v), heJ⟩ ≠ false := fun hf => hnotR ⟨heJ, hf⟩
          exact Bool.eq_true_of_not_eq_false hne
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective
          (show Function.Injective (φH : Fin n → Fin N) from φH.injective) heq
    have hpart := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
      (fun e' => Sym2.map φH e' ∈ J.edgeFinset)
    have hGcard : G.edgeFinset.card = e := by
      rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
    rw [hGcard] at hpart
    have hpart_r :
        ((G.edgeFinset.filter (fun e' => Sym2.map φH e' ∈ J.edgeFinset)).card : ℝ) +
        ((G.edgeFinset.filter (fun e' => Sym2.map φH e' ∉ J.edgeFinset)).card : ℝ) = (e : ℝ) := by
      exact_mod_cast hpart
    have hkept_r : ((G.edgeFinset.filter (fun e' => Sym2.map φH e' ∈ J.edgeFinset)).card : ℝ) ≤
        (e : ℝ) / 16 := (Nat.cast_le.mpr hkept_le_blue).trans hblue_le
    linarith only [hpart_r, hlost_8, hkept_r, he_r]

/- ### Part 6A: Section 6.1 — Edge Subgraphs and Greedy Dense-Block Extraction -/

/-- The subgraph of `J` keeping only edges in `E`. -/
private def subEdgeGraph {N : ℕ} (J : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) :
    SimpleGraph (Fin N) where
  Adj u v := J.Adj u v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => J.loopless.irrefl u h⟩

private instance instDecidableRelSubEdgeGraph {N : ℕ} (J : SimpleGraph (Fin N))
    [DecidableRel J.Adj] (E : Finset (Sym2 (Fin N))) :
    DecidableRel (subEdgeGraph J E).Adj :=
  fun u v => inferInstanceAs (Decidable (J.Adj u v ∧ s(u, v) ∈ E))

private lemma subEdgeGraph_le {N : ℕ} (J : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) :
    subEdgeGraph J E ≤ J := fun _ _ h => h.1

private lemma subEdgeGraph_edgeFinset {N : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (E : Finset (Sym2 (Fin N))) :
    (subEdgeGraph J E).edgeFinset = J.edgeFinset ∩ E := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_inter]
    rfl

private lemma subEdgeGraph_edgeFinset_of_subset {N : ℕ} (J : SimpleGraph (Fin N))
    [DecidableRel J.Adj] {E : Finset (Sym2 (Fin N))} (hE : E ⊆ J.edgeFinset) :
    (subEdgeGraph J E).edgeFinset = E := by
  rw [subEdgeGraph_edgeFinset, Finset.inter_eq_right.mpr hE]

private lemma subEdgeGraph_degree_le {N : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (E : Finset (Sym2 (Fin N))) (w : Fin N) :
    (subEdgeGraph J E).degree w ≤ J.degree w :=
  Finset.card_le_card fun _ hv =>
    (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).1

/-- Edges of `J` crossing between vertex sets `X` and `Y`. -/
private def crossEdges {N : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (X Y : Finset (Fin N)) : Finset (Sym2 (Fin N)) :=
  J.edgeFinset.filter (fun e => ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y))

private lemma crossEdges_card_eq_sum {N : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    {X Y : Finset (Fin N)} (hdisj : Disjoint X Y) :
    (crossEdges J X Y).card = ∑ x ∈ X, (Y.filter (J.Adj x)).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hx, hy⟩
    rcases Finset.mem_filter.mp hy with ⟨hyY, hadj⟩
    exact Finset.mem_filter.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr hadj, p.1, hx, p.2, hyY, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨hx₁, hy₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hx₂, hy₂⟩
    have hy₁Y : p₁.2 ∈ Y := (Finset.mem_filter.mp hy₁).1
    have hy₂Y : p₂.2 ∈ Y := (Finset.mem_filter.mp hy₂).1
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exact absurd (h1 ▸ hx₁) (Finset.disjoint_right.mp hdisj hy₂Y)
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heJ, x, hx, y, hy, rfl⟩
    refine ⟨⟨x, y⟩, Finset.mem_sigma.mpr
      ⟨hx, Finset.mem_filter.mpr ⟨hy, SimpleGraph.mem_edgeFinset.mp heJ⟩⟩, rfl⟩

private lemma crossEdges_card_le {N : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    {X Y : Finset (Fin N)} (hdisj : Disjoint X Y) :
    (crossEdges J X Y).card ≤ X.card * Y.card := by
  rw [crossEdges_card_eq_sum J hdisj]
  calc ∑ x ∈ X, (Y.filter (J.Adj x)).card
      ≤ ∑ _x ∈ X, Y.card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le Y _
    _ = X.card * Y.card := by rw [Finset.sum_const, smul_eq_mul]

/-- Greedy extraction of pairwise edge-disjoint dense blocks of density `≥ 1/4` between
disjoint `ℓ`-sets, leaving a residual graph with no dense `(ℓ, ℓ)` pair. -/
private lemma extract_dense_blocks {N : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∀ m : ℕ, ∀ E : Finset (Sym2 (Fin N)), E.card = m → E ⊆ J.edgeFinset →
      ∃ ℬ : Finset (Finset (Sym2 (Fin N))),
        (∀ b ∈ ℬ, b ⊆ E ∧ ((ℓ : ℝ) ^ 2 / 4 ≤ (b.card : ℝ)) ∧ b.card ≤ ℓ ^ 2 ∧
          ∃ W : Finset (Fin N), W.card ≤ 2 * ℓ ∧ ∀ e ∈ b, ∀ u ∈ e, u ∈ W) ∧
        (ℬ : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id ∧
        (ℬ.card : ℝ) * ((ℓ : ℝ) ^ 2 / 4) ≤ (E.card : ℝ) ∧
        ∀ X Y : Finset (Fin N), X.card = ℓ → Y.card = ℓ → Disjoint X Y →
          ((∑ x ∈ X, (Y.filter ((subEdgeGraph J (E \ ℬ.biUnion id)).Adj x)).card : ℕ) : ℝ) <
            (ℓ : ℝ) ^ 2 / 4 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro E hm hEJ
    classical
    by_cases hex : ∃ X Y : Finset (Fin N), X.card = ℓ ∧ Y.card = ℓ ∧ Disjoint X Y ∧
        (ℓ : ℝ) ^ 2 / 4 ≤ ((∑ x ∈ X, (Y.filter ((subEdgeGraph J E).Adj x)).card : ℕ) : ℝ)
    · rcases hex with ⟨X, Y, hX, hY, hdisj, hdens⟩
      let J_E := subEdgeGraph J E
      let b := crossEdges J_E X Y
      have hbE : b ⊆ E := by
        intro e he
        have heJE : e ∈ J_E.edgeFinset := (Finset.mem_filter.mp he).1
        rwa [subEdgeGraph_edgeFinset_of_subset J hEJ] at heJE
      have hb_card : b.card = ∑ x ∈ X, (Y.filter (J_E.Adj x)).card :=
        crossEdges_card_eq_sum J_E hdisj
      have hb_ge : (ℓ : ℝ) ^ 2 / 4 ≤ (b.card : ℝ) := hb_card ▸ hdens
      have hb_pos : 0 < b.card := by
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 4 := by
          have : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
          positivity
        exact_mod_cast (lt_of_lt_of_le hℓpos hb_ge)
      have hb_le : b.card ≤ ℓ ^ 2 := by
        calc b.card ≤ X.card * Y.card := crossEdges_card_le J_E hdisj
          _ = ℓ ^ 2 := by rw [hX, hY, sq]
      have hb_supp : ∃ W : Finset (Fin N), W.card ≤ 2 * ℓ ∧ ∀ e ∈ b, ∀ u ∈ e, u ∈ W := by
        refine ⟨X ∪ Y, ?_, ?_⟩
        · calc (X ∪ Y).card ≤ X.card + Y.card := Finset.card_union_le X Y
            _ = 2 * ℓ := by rw [hX, hY]; omega
        · intro e he u hu
          rcases (Finset.mem_filter.mp he).2 with ⟨x, hx, y, hy, rfl⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact Finset.mem_union_left Y hx
          · exact Finset.mem_union_right X hy
      let E' := E \ b
      have hE'lt : E'.card < m := by
        have hadd := Finset.card_sdiff_add_card_eq_card hbE
        dsimp [E']
        omega
      rcases ih E'.card hE'lt E' rfl (Finset.sdiff_subset.trans hEJ) with
        ⟨ℬ', hℬ'spec, hℬ'disj, hℬ'card, hℬ'rem⟩
      have hb_not : b ∉ ℬ' := by
        intro hmem
        rcases Finset.card_pos.mp hb_pos with ⟨e, he⟩
        have he' := (hℬ'spec b hmem).1 he
        exact (Finset.mem_sdiff.mp he').2 he
      refine ⟨insert b ℬ', ?_, ?_, ?_, ?_⟩
      · intro b' hb'
        rcases Finset.mem_insert.mp hb' with rfl | hb'mem
        · exact ⟨hbE, hb_ge, hb_le, hb_supp⟩
        · rcases hℬ'spec b' hb'mem with ⟨h1, h2, h3, h4⟩
          exact ⟨h1.trans Finset.sdiff_subset, h2, h3, h4⟩
      · rw [Finset.coe_insert]
        refine Set.pairwiseDisjoint_insert.mpr ⟨hℬ'disj, fun b' hb' _ => ?_⟩
        rw [Finset.disjoint_left]
        intro e heb heb'
        exact (Finset.mem_sdiff.mp ((hℬ'spec b' hb').1 heb')).2 heb
      · rw [Finset.card_insert_of_notMem hb_not, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have hadd : (E'.card : ℝ) + (b.card : ℝ) = (E.card : ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card hbE
        linarith only [hℬ'card, hb_ge, hadd]
      · have hbi : E \ (insert b ℬ').biUnion id = E' \ ℬ'.biUnion id := by
          rw [Finset.biUnion_insert, Finset.sdiff_union_distrib, id_eq]
          ext e; simp only [E', Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [hbi]
        exact hℬ'rem
    · push Not at hex
      refine ⟨∅, by simp, by simp, by simp, ?_⟩
      simpa using hex

/-- Local target sparsity bounds the contribution of any block supported on `≤ 2 ℓ` vertices
to any copy `φ : G.Copy H`. -/
private lemma block_target_capacity_le {n N ℓ : ℕ} {σ : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hσ : 0 ≤ σ)
    (hloc : ∀ U : Finset (Fin n), U.card ≤ 2 * ℓ →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ σ * (U.card : ℝ))
    (b : Finset (Sym2 (Fin N))) (W : Finset (Fin N))
    (hW : W.card ≤ 2 * ℓ) (hbW : ∀ e ∈ b, ∀ u ∈ e, u ∈ W)
    (φ : G.Copy H) :
    ((edgeImage φ ∩ b).card : ℝ) ≤ 2 * σ * (ℓ : ℝ) := by
  let U : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => φ u ∈ W)
  have hUcard : U.card ≤ 2 * ℓ := by
    have hinj : U.card ≤ W.card :=
      Finset.card_le_card_of_injOn (fun u => φ u)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => φ.injective h)
    exact hinj.trans hW
  have hcap_nat : (edgeImage φ ∩ b).card ≤ (inducedFin G U).edgeSet.ncard := by
    rw [inducedFin_edgeSet_ncard]
    have hsub : edgeImage φ ∩ b ⊆
        (G.edgeFinset.filter (fun eg => ∀ u ∈ eg, u ∈ U)).image (Sym2.map φ) := by
      intro e he
      rcases Finset.mem_inter.mp he with ⟨heImg, heb⟩
      rcases Finset.mem_image.mp heImg with ⟨eg, heg, rfl⟩
      refine Finset.mem_image.mpr ⟨eg, Finset.mem_filter.mpr ⟨heg, ?_⟩, rfl⟩
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact hbW (Sym2.map φ eg) heb (φ u) (Sym2.mem_map.mpr ⟨u, hu, rfl⟩)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h1 : ((edgeImage φ ∩ b).card : ℝ) ≤ σ * (U.card : ℝ) :=
    (Nat.cast_le.mpr hcap_nat).trans (hloc U hUcard)
  have h2 : (U.card : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast hUcard
  calc ((edgeImage φ ∩ b).card : ℝ)
      ≤ σ * (U.card : ℝ) := h1
    _ ≤ σ * (2 * (ℓ : ℝ)) := mul_le_mul_of_nonneg_left h2 hσ
    _ = 2 * σ * (ℓ : ℝ) := by ring

/- ### Part 6B: Good Component Selection and Bad-Copy Edge Pruning -/

/-- Two graphs with no isolated vertices whose copies into `J` have the same edge-image set
are isomorphic. -/
private lemma iso_of_edgeImage_eq {k₁ k₂ N : ℕ}
    (F₁ : SimpleGraph (Fin k₁)) [DecidableRel F₁.Adj]
    (F₂ : SimpleGraph (Fin k₂)) [DecidableRel F₂.Adj]
    (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (hno₁ : ∀ u : Fin k₁, ∃ v : Fin k₁, F₁.Adj u v)
    (hno₂ : ∀ u : Fin k₂, ∃ v : Fin k₂, F₂.Adj u v)
    (φ₁ : F₁.Copy J) (φ₂ : F₂.Copy J)
    (heq : edgeImage φ₁ = edgeImage φ₂) :
    Nonempty (F₁ ≃g F₂) := by
  have hrange : ∀ u : Fin k₁, ∃ u' : Fin k₂, φ₂ u' = φ₁ u := by
    intro u
    rcases hno₁ u with ⟨v, huv⟩
    have hmem : s(φ₁ u, φ₁ v) ∈ edgeImage φ₂ := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨e₂, _, he₂⟩
    induction e₂ using Sym2.ind with
    | _ a b =>
      rcases Sym2.eq_iff.mp he₂ with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨a, h1⟩
      · exact ⟨b, h2⟩
  have hrange₂ : ∀ u' : Fin k₂, ∃ u : Fin k₁, φ₁ u = φ₂ u' := by
    intro u'
    rcases hno₂ u' with ⟨v', huv'⟩
    have hmem : s(φ₂ u', φ₂ v') ∈ edgeImage φ₁ := by
      rw [heq]
      exact Finset.mem_image.mpr ⟨s(u', v'), SimpleGraph.mem_edgeFinset.mpr huv', rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨e₁, _, he₁⟩
    induction e₁ using Sym2.ind with
    | _ a b =>
      rcases Sym2.eq_iff.mp he₁ with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨a, h1⟩
      · exact ⟨b, h2⟩
  let f : Fin k₁ → Fin k₂ := fun u => (hrange u).choose
  have hf_eq : ∀ u, φ₂ (f u) = φ₁ u := fun u => (hrange u).choose_spec
  have hf_inj : Function.Injective f := fun u₁ u₂ h =>
    φ₁.injective ((hf_eq u₁).symm.trans ((congrArg φ₂ h).trans (hf_eq u₂)))
  have hf_surj : Function.Surjective f := fun u' => by
    rcases hrange₂ u' with ⟨u, hu⟩
    exact ⟨u, φ₂.injective ((hf_eq u).trans hu)⟩
  refine ⟨{ Equiv.ofBijective f ⟨hf_inj, hf_surj⟩ with map_rel_iff' := ?_ }⟩
  intro u v
  change F₂.Adj (f u) (f v) ↔ F₁.Adj u v
  constructor
  · intro hadj
    have hmem : s(φ₁ u, φ₁ v) ∈ edgeImage φ₁ := by
      rw [heq, ← hf_eq u, ← hf_eq v]
      exact Finset.mem_image.mpr ⟨s(f u, f v), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨e₁, he₁, heq₁⟩
    have hpair : e₁ = s(u, v) :=
      Sym2.map.injective (show Function.Injective (φ₁ : Fin k₁ → Fin N) from φ₁.injective) heq₁
    rw [hpair, SimpleGraph.mem_edgeFinset] at he₁
    exact he₁
  · intro hadj
    have hmem : s(φ₂ (f u), φ₂ (f v)) ∈ edgeImage φ₂ := by
      rw [← heq, hf_eq u, hf_eq v]
      exact Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨e₂, he₂, heq₂⟩
    have hpair : e₂ = s(f u, f v) :=
      Sym2.map.injective (show Function.Injective (φ₂ : Fin k₂ → Fin N) from φ₂.injective) heq₂
    rw [hpair, SimpleGraph.mem_edgeFinset] at he₂
    exact he₂

/-- Partition any finite set `T` into `⌊|T|/2⌋` pairwise disjoint 2-element subsets. -/
private lemma exists_disjoint_pairs_subset {α : Type*} [DecidableEq α] :
    ∀ m : ℕ, ∀ T : Finset α, T.card = m →
      ∃ Q : Finset (Finset α),
        (∀ p ∈ Q, p ⊆ T ∧ p.card = 2) ∧
        (Q : Set (Finset α)).PairwiseDisjoint id ∧
        Q.card = T.card / 2 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro T hT
    by_cases h2 : T.card < 2
    · refine ⟨∅, by simp, by simp, ?_⟩
      simp; omega
    · rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨x, hx⟩
      have her_pos : 0 < (T.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
      rcases Finset.card_pos.mp her_pos with ⟨y, hy⟩
      have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hyT : y ∈ T := (Finset.mem_erase.mp hy).2
      let T' := (T.erase x).erase y
      have hT'c : T'.card = m - 2 := by
        dsimp [T']
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hT]
        omega
      rcases ih T'.card (by omega) T' rfl with ⟨Q', hQ'sub, hQ'disj, hQ'card⟩
      let p : Finset α := {x, y}
      have hp_card : p.card = 2 := Finset.card_pair hxy
      have hp_not : p ∉ Q' := by
        intro hmem
        have hxT' : x ∈ T' := (hQ'sub p hmem).1 (Finset.mem_insert_self x {y})
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxT').2).1 rfl
      refine ⟨insert p Q', ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · refine ⟨?_, hp_card⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx
          · rw [Finset.mem_singleton.mp hz']; exact hyT
        · exact ⟨(hQ'sub q hq').1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),
            (hQ'sub q hq').2⟩
      · rw [Finset.coe_insert]
        refine Set.pairwiseDisjoint_insert.mpr ⟨hQ'disj, fun q hq' _ => ?_⟩
        rw [Finset.disjoint_left]
        intro z hzp hzq
        have hzT' : z ∈ T' := (hQ'sub q hq').1 hzq
        rcases Finset.mem_insert.mp hzp with rfl | hz'
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hzT').2).1 rfl
        · rw [Finset.mem_singleton.mp hz'] at hzT'
          exact (Finset.mem_erase.mp hzT').1 rfl
      · rw [Finset.card_insert_of_notMem hp_not, hQ'card, hT'c, hT]
        omega

/-- A subset `S` of `a` edges is block-bad if at least `a / 128` of its edges lie in blocks
of `ℬ` that contain at least 2 edges of `S`. -/
private def isBadEdgeSet {N : ℕ} (ℬ : Finset (Finset (Sym2 (Fin N)))) (a : ℕ)
    (S : Finset (Sym2 (Fin N))) : Prop :=
  (a : ℝ) / 128 ≤
    ((S.filter (fun e => ∃ b ∈ ℬ, e ∈ b ∧ 2 ≤ (S ∩ b).card)).card : ℝ)

/-- Counting bound (6.2)–(6.3): on a fixed available edge set `EW` of size `≤ M`, the number
of bad `a`-edge subsets is at most `5000^a * (M / a)^a * (a * ℓ^2 / M)^(a / 768)`. -/
private lemma card_bad_edge_subsets_le {N ℓ a M : ℕ}
    (ℬ : Finset (Finset (Sym2 (Fin N)))) [DecidablePred (isBadEdgeSet ℬ a)]
    (hℬ_disj : (ℬ : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id)
    (hℬ_card : ∀ b ∈ ℬ, b.card ≤ ℓ ^ 2)
    (EW : Finset (Sym2 (Fin N))) (hEW : EW.card ≤ M)
    (hℓ : 1 ≤ ℓ) (ha : 1536 ≤ a) (haM : a ≤ M) :
    ((EW.powersetCard a).filter (isBadEdgeSet ℬ a)).card ≤
      (5000 : ℝ) ^ a * ((M : ℝ) / (a : ℝ)) ^ a *
        ((a : ℝ) * (ℓ : ℝ) ^ 2 / (M : ℝ)) ^ (a / 768) := by
  classical
  let j : ℕ := a / 768
  have hj_ge2 : 2 ≤ j := by dsimp [j]; omega
  have h2j_lt : 2 * j ≤ a / 2 := by dsimp [j]; omega
  have ha_sub_pos : 0 < a - 2 * j := by omega
  let P_W : Finset (Finset (Sym2 (Fin N))) :=
    (EW.powersetCard 2).filter (fun p => ∃ b ∈ ℬ, p ⊆ b)
  -- Bound `P_W.card ≤ M * ℓ^2`
  have hPW_card : P_W.card ≤ M * ℓ ^ 2 := by
    let getBlock : Sym2 (Fin N) → Finset (Sym2 (Fin N)) := fun e =>
      if h : ∃ b ∈ ℬ, e ∈ b then h.choose else ∅
    have hgetBlock : ∀ e b, b ∈ ℬ → e ∈ b → getBlock e = b := by
      intro e b hb he
      have hex : ∃ b' ∈ ℬ, e ∈ b' := ⟨b, hb, he⟩
      simp only [getBlock, dite_eq_left hex]
      by_contra hne
      exact Finset.disjoint_left.mp (hℬ_disj hex.choose_spec.1 hb hne) hex.choose_spec.2 he
    let pairs := EW.sigma getBlock
    have hsub_pairs : P_W ⊆ pairs.image (fun x => ({x.1, x.2} : Finset (Sym2 (Fin N)))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpEW, b, hbℬ, hpb⟩
      rcases Finset.mem_powersetCard.mp hpEW with ⟨hpSub, hpCard⟩
      rcases Finset.card_eq_two.mp hpCard with ⟨e₁, e₂, _, rfl⟩
      have he₁EW : e₁ ∈ EW := hpSub (Finset.mem_insert_self e₁ {e₂})
      have he₁b : e₁ ∈ b := hpb (Finset.mem_insert_self e₁ {e₂})
      have he₂b : e₂ ∈ b := hpb (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
      refine Finset.mem_image.mpr ⟨⟨e₁, e₂⟩, Finset.mem_sigma.mpr ⟨he₁EW, ?_⟩, rfl⟩
      rwa [hgetBlock e₁ b hbℬ he₁b]
    have hpairs_card : pairs.card ≤ M * ℓ ^ 2 := by
      rw [Finset.card_sigma]
      calc ∑ e ∈ EW, (getBlock e).card
          ≤ ∑ _e ∈ EW, ℓ ^ 2 := Finset.sum_le_sum fun e _ => by
            dsimp [getBlock]
            split_ifs with hex
            · exact hℬ_card hex.choose hex.choose_spec.1
            · simp
        _ = EW.card * ℓ ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ M * ℓ ^ 2 := Nat.mul_le_mul_right _ hEW
    exact ((Finset.card_le_card hsub_pairs).trans Finset.card_image_le).trans hpairs_card
  -- Every bad `S ∈ EW.powersetCard a` is `Q.biUnion id ∪ R` for `Q ∈ P_W.powersetCard j`,
  -- `R ∈ EW.powersetCard (a - 2 * j)`.
  have hsub_bad : (EW.powersetCard a).filter (isBadEdgeSet ℬ a) ⊆
      (P_W.powersetCard j ×ˢ EW.powersetCard (a - 2 * j)).image
        (fun qr => qr.1.biUnion id ∪ qr.2) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hbad⟩
    rcases Finset.mem_powersetCard.mp hSp with ⟨hSEW, hScard⟩
    let ℬm := ℬ.filter (fun b => 2 ≤ (S ∩ b).card)
    have hfilt_eq : S.filter (fun e => ∃ b ∈ ℬ, e ∈ b ∧ 2 ≤ (S ∩ b).card) =
        ℬm.biUnion (fun b => S ∩ b) := by
      ext e
      simp only [ℬm, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inter]
      exact ⟨fun ⟨heS, b, hb, heb, h2⟩ => ⟨b, ⟨hb, h2⟩, heS, heb⟩,
        fun ⟨b, ⟨hb, h2⟩, heS, heb⟩ => ⟨heS, b, hb, heb, h2⟩⟩
    have hdisj_inter : (ℬm : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint (fun b => S ∩ b) := by
      intro b₁ hb₁ b₂ hb₂ hne
      exact (hℬ_disj (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hsum_ge : 3 * j ≤ ∑ b ∈ ℬm, (S ∩ b).card := by
      rw [← Finset.card_biUnion hdisj_inter, ← hfilt_eq]
      have hbad' : (a : ℝ) / 128 ≤
          ((S.filter (fun e => ∃ b ∈ ℬ, e ∈ b ∧ 2 ≤ (S ∩ b).card)).card : ℝ) := hbad
      have hnat : a ≤ 128 * (S.filter (fun e => ∃ b ∈ ℬ, e ∈ b ∧ 2 ≤ (S ∩ b).card)).card := by
        have : (a : ℝ) ≤ 128 *
            ((S.filter (fun e => ∃ b ∈ ℬ, e ∈ b ∧ 2 ≤ (S ∩ b).card)).card : ℝ) := by
          linarith only [hbad']
        exact_mod_cast this
      dsimp [j]; omega
    have hpair_ge : j ≤ ∑ b ∈ ℬm, (S ∩ b).card / 2 := by
      have h3 : ∑ b ∈ ℬm, (S ∩ b).card ≤ 3 * ∑ b ∈ ℬm, (S ∩ b).card / 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b hb => ?_
        have h2 : 2 ≤ (S ∩ b).card := (Finset.mem_filter.mp hb).2
        omega
      omega
    let Qb : Finset (Sym2 (Fin N)) → Finset (Finset (Sym2 (Fin N))) := fun b =>
      (exists_disjoint_pairs_subset (S ∩ b).card (S ∩ b) rfl).choose
    have hQb_spec : ∀ b, (∀ p ∈ Qb b, p ⊆ S ∩ b ∧ p.card = 2) ∧
        (Qb b : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id ∧
        (Qb b).card = (S ∩ b).card / 2 := fun b =>
      (exists_disjoint_pairs_subset (S ∩ b).card (S ∩ b) rfl).choose_spec
    have hQb_disj : (ℬm : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint Qb := by
      intro b₁ hb₁ b₂ hb₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hsub₁ := (hQb_spec b₁).1 p hp₁
      have hsub₂ := (hQb_spec b₂).1 p hp₂
      rcases Finset.card_pos.mp (by omega : 0 < p.card) with ⟨e, hep⟩
      exact Finset.disjoint_left.mp (hdisj_inter hb₁ hb₂ hne) (hsub₁.1 hep) (hsub₂.1 hep)
    let Qall := ℬm.biUnion Qb
    have hQall_card : j ≤ Qall.card := by
      rw [Finset.card_biUnion hQb_disj]
      refine hpair_ge.trans_eq (Finset.sum_congr rfl fun b _ => (hQb_spec b).2.2.symm)
    rcases Finset.exists_subset_card_eq hQall_card with ⟨Q, hQsub, hQcard⟩
    have hQ_PW : Q ⊆ P_W := by
      intro p hp
      rcases Finset.mem_biUnion.mp (hQsub hp) with ⟨b, hb, hpb⟩
      have hs := (hQb_spec b).1 p hpb
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hs.1.trans (Finset.inter_subset_left.trans hSEW), hs.2⟩,
        b, (Finset.mem_filter.mp hb).1, hs.1.trans Finset.inter_subset_right⟩
    have hQ_disj : (Q : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id := by
      intro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_biUnion.mp (hQsub hp₁) with ⟨b₁, hb₁, hp₁b⟩
      rcases Finset.mem_biUnion.mp (hQsub hp₂) with ⟨b₂, hb₂, hp₂b⟩
      by_cases hbeq : b₁ = b₂
      · subst hbeq; exact (hQb_spec b₁).2.1 hp₁b hp₂b hne
      · exact (hdisj_inter hb₁ hb₂ hbeq).mono ((hQb_spec b₁).1 p₁ hp₁b).1
          ((hQb_spec b₂).1 p₂ hp₂b).1
    have hQ_subS : Q.biUnion id ⊆ S := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨p, hp, hep⟩
      rcases Finset.mem_biUnion.mp (hQsub hp) with ⟨b, _, hpb⟩
      exact Finset.inter_subset_left (((hQb_spec b).1 p hpb).1 hep)
    have hQbi_card : (Q.biUnion id).card = 2 * j := by
      rw [Finset.card_biUnion hQ_disj]
      calc ∑ p ∈ Q, p.card = ∑ _p ∈ Q, 2 := Finset.sum_congr rfl fun p hp => by
            rcases Finset.mem_biUnion.mp (hQsub hp) with ⟨b, _, hpb⟩
            exact ((hQb_spec b).1 p hpb).2
        _ = 2 * j := by rw [Finset.sum_const, smul_eq_mul, hQcard, mul_comm]
    let R := S \ Q.biUnion id
    have hRcard : R.card = a - 2 * j := by
      have hadd := Finset.card_sdiff_add_card_eq_card hQ_subS
      dsimp [R]
      omega
    refine Finset.mem_image.mpr ⟨(Q, R), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hQ_PW, hQcard⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hSEW, hRcard⟩⟩, ?_⟩
    exact Finset.union_sdiff_of_subset hQ_subS
  -- Combine cardinalities and apply `choose_le_exp_pow`
  have hcard_choose : ((EW.powersetCard a).filter (isBadEdgeSet ℬ a)).card ≤
      (M * ℓ ^ 2).choose j * M.choose (a - 2 * j) := by
    calc ((EW.powersetCard a).filter (isBadEdgeSet ℬ a)).card
        ≤ (P_W.powersetCard j ×ˢ EW.powersetCard (a - 2 * j)).card :=
          (Finset.card_le_card hsub_bad).trans Finset.card_image_le
      _ = P_W.card.choose j * EW.card.choose (a - 2 * j) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
      _ ≤ (M * ℓ ^ 2).choose j * M.choose (a - 2 * j) :=
          Nat.mul_le_mul (Nat.choose_le_choose j hPW_card) (Nat.choose_le_choose _ hEW)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (((M * ℓ ^ 2).choose j : ℕ) : ℝ) ≤
      (Real.exp 1 * 1536 * ((M : ℝ) * (ℓ : ℝ) ^ 2 / (a : ℝ))) ^ j := by
    have hch := choose_le_exp_pow (M * ℓ ^ 2) j (by omega)
    have hja : (a : ℝ) / 1536 ≤ (j : ℝ) := by
      have hnat : a ≤ 1536 * j := by dsimp [j]; omega
      have hr : (a : ℝ) ≤ 1536 * (j : ℝ) := by exact_mod_cast hnat
      linarith only [hr]
    refine hch.trans (pow_le_pow_left₀ (by positivity) ?_ j)
    push_cast
    rw [div_le_iff₀ hj_pos]
    have hrew : Real.exp 1 * 1536 * ((M : ℝ) * (ℓ : ℝ) ^ 2 / (a : ℝ)) * (j : ℝ) =
        Real.exp 1 * ((M : ℝ) * (ℓ : ℝ) ^ 2) * (1536 * (j : ℝ) / (a : ℝ)) := by ring
    rw [hrew]
    have hge1 : (1 : ℝ) ≤ 1536 * (j : ℝ) / (a : ℝ) := by
      rw [one_le_div ha_pos]; linarith only [hja]
    have hmul := mul_le_mul_of_nonneg_left hge1
      (by positivity : 0 ≤ Real.exp 1 * ((M : ℝ) * (ℓ : ℝ) ^ 2))
    linarith only [hmul]
  have h2 : ((M.choose (a - 2 * j) : ℕ) : ℝ) ≤
      (Real.exp 1 * 2 * ((M : ℝ) / (a : ℝ))) ^ (a - 2 * j) := by
    have hch := choose_le_exp_pow M (a - 2 * j) ha_sub_pos
    have hsub_ge : (a : ℝ) / 2 ≤ ((a - 2 * j : ℕ) : ℝ) := by
      have hnat : a ≤ 2 * (a - 2 * j) := by omega
      have hr : (a : ℝ) ≤ 2 * ((a - 2 * j : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hr]
    have hsub_pos_r : (0 : ℝ) < ((a - 2 * j : ℕ) : ℝ) := Nat.cast_pos.mpr ha_sub_pos
    refine hch.trans (pow_le_pow_left₀ (by positivity) ?_ (a - 2 * j))
    rw [div_le_iff₀ hsub_pos_r]
    have hrew : Real.exp 1 * 2 * ((M : ℝ) / (a : ℝ)) * ((a - 2 * j : ℕ) : ℝ) =
        Real.exp 1 * (M : ℝ) * (2 * ((a - 2 * j : ℕ) : ℝ) / (a : ℝ)) := by ring
    rw [hrew]
    have hge1 : (1 : ℝ) ≤ 2 * ((a - 2 * j : ℕ) : ℝ) / (a : ℝ) := by
      rw [one_le_div ha_pos]; linarith only [hsub_ge]
    have hmul := mul_le_mul_of_nonneg_left hge1 (by positivity : 0 ≤ Real.exp 1 * (M : ℝ))
    linarith only [hmul]
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hc1 : Real.exp 1 * 1536 ≤ 5000 := by linarith only [he_lt3]
  have hc2 : Real.exp 1 * 2 ≤ 5000 := by linarith only [he_lt3]
  have hprod_eq :
      ((M : ℝ) * (ℓ : ℝ) ^ 2 / (a : ℝ)) ^ j * ((M : ℝ) / (a : ℝ)) ^ (a - 2 * j) =
        ((M : ℝ) / (a : ℝ)) ^ a * ((a : ℝ) * (ℓ : ℝ) ^ 2 / (M : ℝ)) ^ j := by
    have hstep1 : ((M : ℝ) * (ℓ : ℝ) ^ 2 / (a : ℝ)) ^ j =
        ((M : ℝ) / (a : ℝ)) ^ j * ((ℓ : ℝ) ^ 2) ^ j := by
      rw [← mul_pow]; congr 1; ring
    have hstep2 : ((a : ℝ) * (ℓ : ℝ) ^ 2 / (M : ℝ)) ^ j =
        ((a : ℝ) / (M : ℝ)) ^ j * ((ℓ : ℝ) ^ 2) ^ j := by
      rw [← mul_pow]; congr 1; ring
    rw [hstep1, hstep2]
    have hpow_split : ((M : ℝ) / (a : ℝ)) ^ a =
        ((M : ℝ) / (a : ℝ)) ^ (a - 2 * j) * ((M : ℝ) / (a : ℝ)) ^ j *
          ((M : ℝ) / (a : ℝ)) ^ j := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hpow_split]
    have hcancel : ((M : ℝ) / (a : ℝ)) ^ j * ((a : ℝ) / (M : ℝ)) ^ j = 1 := by
      rw [← mul_pow]
      have : (M : ℝ) / (a : ℝ) * ((a : ℝ) / (M : ℝ)) = 1 := by field_simp [ha_pos.ne', hM_pos.ne']
      rw [this, one_pow]
    calc ((M : ℝ) / (a : ℝ)) ^ j * ((ℓ : ℝ) ^ 2) ^ j * ((M : ℝ) / (a : ℝ)) ^ (a - 2 * j)
        = ((M : ℝ) / (a : ℝ)) ^ (a - 2 * j) * ((M : ℝ) / (a : ℝ)) ^ j *
            (((M : ℝ) / (a : ℝ)) ^ j * ((a : ℝ) / (M : ℝ)) ^ j) * ((ℓ : ℝ) ^ 2) ^ j := by
          rw [hcancel, mul_one]; ring
      _ = ((M : ℝ) / (a : ℝ)) ^ (a - 2 * j) * ((M : ℝ) / (a : ℝ)) ^ j *
            ((M : ℝ) / (a : ℝ)) ^ j * (((a : ℝ) / (M : ℝ)) ^ j * ((ℓ : ℝ) ^ 2) ^ j) := by ring
  calc (((EW.powersetCard a).filter (isBadEdgeSet ℬ a)).card : ℝ)
      ≤ (((M * ℓ ^ 2).choose j : ℕ) : ℝ) * ((M.choose (a - 2 * j) : ℕ) : ℝ) := by
        exact_mod_cast hcard_choose
    _ ≤ (Real.exp 1 * 1536 * ((M : ℝ) * (ℓ : ℝ) ^ 2 / (a : ℝ))) ^ j *
          (Real.exp 1 * 2 * ((M : ℝ) / (a : ℝ))) ^ (a - 2 * j) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((Real.exp 1 * 1536) ^ j * (Real.exp 1 * 2) ^ (a - 2 * j)) *
          (((M : ℝ) * (ℓ : ℝ) ^ 2 / (a : ℝ)) ^ j * ((M : ℝ) / (a : ℝ)) ^ (a - 2 * j)) := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ ((5000 : ℝ) ^ j * (5000 : ℝ) ^ (a - 2 * j)) *
          (((M : ℝ) * (ℓ : ℝ) ^ 2 / (a : ℝ)) ^ j * ((M : ℝ) / (a : ℝ)) ^ (a - 2 * j)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hc1 j)
          (pow_le_pow_left₀ (by positivity) hc2 (a - 2 * j)) (by positivity) (by positivity)
    _ = (5000 : ℝ) ^ (a - j) *
          (((M : ℝ) / (a : ℝ)) ^ a * ((a : ℝ) * (ℓ : ℝ) ^ 2 / (M : ℝ)) ^ j) := by
        rw [← pow_add, show j + (a - 2 * j) = a - j by omega, hprod_eq]
    _ ≤ (5000 : ℝ) ^ a * ((M : ℝ) / (a : ℝ)) ^ a * ((a : ℝ) * (ℓ : ℝ) ^ 2 / (M : ℝ)) ^ j := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le a j)

/-- Average over a high-diversity family `ℱ` of non-isomorphic connected `(k, a)`-components
to find a single component `C₀ ∈ ℱ` and a bad-copy edge support `BadEdges ⊆ J.edgeFinset` of size
bounded by the double-counting ratio, so that `J₁ = subEdgeGraph J (J.edgeFinset \ BadEdges)`
contains no block-bad copy of `inducedFin G C₀`. -/
private lemma exists_good_component_and_bad_pruning {n N k a D P ℓ : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (ℬ : Finset (Finset (Sym2 (Fin N))))
    (hℬ_disj : (ℬ : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id)
    (hℬ_card : ∀ b ∈ ℬ, b.card ≤ ℓ ^ 2)
    (hJ_deg : ∀ w, J.degree w ≤ D)
    (hJ_ind : ∀ W : Finset (Fin N), W.card = k → (inducedFin J W).edgeSet.ncard ≤ P * k)
    (ℱ : Finset (Finset (Fin n))) (hℱ_ne : ℱ.Nonempty)
    (hℱ_spec : ∀ C ∈ ℱ, (inducedFin G C).Connected ∧ C.card = k ∧
      (inducedFin G C).edgeSet.ncard = a ∧
      ∀ u : Fin C.card, ∃ v : Fin C.card, (inducedFin G C).Adj u v)
    (hℱ_noniso : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ → IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂))
    (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) (ha : 1536 ≤ a) (haPk : a ≤ P * k) :
    ∃ C₀ ∈ ℱ, ∃ BadEdges ⊆ J.edgeFinset,
      (BadEdges.card : ℝ) * (ℱ.card : ℝ) ≤
        (J.edgeFinset.card : ℝ) * ((4 * D) ^ (k - 1) : ℝ) *
          ((5000 : ℝ) ^ a * (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a *
            ((a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)) ^ (a / 768)) ∧
      ∀ φ : (inducedFin G C₀).Copy (subEdgeGraph J (J.edgeFinset \ BadEdges)),
        ¬isBadEdgeSet ℬ a (edgeImage φ) := by
  classical
  let BadOn : Finset (Fin n) → Sym2 (Fin N) → Prop := fun C e₀ =>
    ∃ φ : (inducedFin G C).Copy J, e₀ ∈ edgeImage φ ∧ isBadEdgeSet ℬ a (edgeImage φ)
  let BadEdgesOf : Finset (Fin n) → Finset (Sym2 (Fin N)) := fun C =>
    J.edgeFinset.filter (BadOn C)
  let B_W : ℝ := (5000 : ℝ) ^ a * (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a *
    ((a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)) ^ (a / 768)
  -- For each fixed edge `e₀ ∈ J.edgeFinset`, bound `#{C ∈ ℱ | BadOn C e₀}`
  have hper_edge : ∀ e₀ ∈ J.edgeFinset,
      ((ℱ.filter (fun C => BadOn C e₀)).card : ℝ) ≤ ((4 * D) ^ (k - 1) : ℝ) * B_W := by
    intro e₀ _
    let u₀ : Fin N := e₀.out.1
    have hu₀ : u₀ ∈ e₀ := by
      have h : s(e₀.out.1, e₀.out.2) = e₀ := Quot.out_eq e₀
      rw [← h]
      exact Sym2.mem_mk_left _ _
    let Wset : Finset (Finset (Fin N)) :=
      Finset.univ.filter (fun W => W.card = k ∧ u₀ ∈ W ∧ (inducedFin J W).Connected)
    let EW : Finset (Fin N) → Finset (Sym2 (Fin N)) := fun W =>
      J.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ W)
    let BadSets : Finset (Fin N) → Finset (Finset (Sym2 (Fin N))) := fun W =>
      ((EW W).powersetCard a).filter (isBadEdgeSet ℬ a)
    let AllBad : Finset (Finset (Sym2 (Fin N))) := Wset.biUnion BadSets
    have hinj_le : (ℱ.filter (fun C => BadOn C e₀)).card ≤ AllBad.card := by
      let mapC : Finset (Fin n) → Finset (Sym2 (Fin N)) := fun C =>
        if h : BadOn C e₀ then edgeImage h.choose else ∅
      refine Finset.card_le_card_of_injOn mapC ?_ ?_
      · intro C hC
        rcases Finset.mem_filter.mp hC with ⟨hCℱ, hbadC⟩
        have hspecC := hℱ_spec C hCℱ
        let φ := hbadC.choose
        have hφ_e₀ : e₀ ∈ edgeImage φ := hbadC.choose_spec.1
        have hφ_bad : isBadEdgeSet ℬ a (edgeImage φ) := hbadC.choose_spec.2
        have hmap_eq : mapC C = edgeImage φ := by simp only [mapC, dite_eq_left hbadC]; rfl
        rw [Finset.mem_coe, hmap_eq]
        let W : Finset (Fin N) := Finset.univ.image φ
        have hWcard : W.card = k := by
          dsimp [W]
          rw [Finset.card_image_of_injective _
            (show Function.Injective (φ : Fin C.card → Fin N) from φ.injective),
            Finset.card_univ, Fintype.card_fin, hspecC.2.1]
        have hu₀W : u₀ ∈ W := by
          rcases Finset.mem_image.mp hφ_e₀ with ⟨ef, _, heq⟩
          induction ef using Sym2.ind with
          | _ x y =>
            rw [← heq, Sym2.map_mk, Sym2.mem_iff] at hu₀
            rcases hu₀ with h | h
            · rw [h]; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
            · rw [h]; exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
        have hWconn : (inducedFin J W).Connected := by
          have hposW : 0 < W.card := by omega
          have : Nonempty (Fin W.card) := ⟨⟨0, hposW⟩⟩
          refine SimpleGraph.Connected.mk fun i j => ?_
          have hi : W.orderEmbOfFin rfl i ∈ W := Finset.orderEmbOfFin_mem W rfl i
          have hj : W.orderEmbOfFin rfl j ∈ W := Finset.orderEmbOfFin_mem W rfl j
          rcases Finset.mem_image.mp hi with ⟨x, _, hx⟩
          rcases Finset.mem_image.mp hj with ⟨y, _, hy⟩
          rcases hspecC.1 x y with ⟨p⟩
          suffices hwalk : ∀ {a' b' : Fin C.card} (q : (inducedFin G C).Walk a' b')
              (ia ib : Fin W.card), W.orderEmbOfFin rfl ia = φ a' →
              W.orderEmbOfFin rfl ib = φ b' → (inducedFin J W).Reachable ia ib by
            exact hwalk p i j hx.symm hy.symm
          intro a' b' q
          induction q with
          | nil =>
            intro ia ib ha' hb'
            have : ia = ib := (W.orderEmbOfFin rfl).injective (ha'.trans hb'.symm)
            subst this; exact SimpleGraph.Reachable.refl ia
          | @cons a' c' b' hac q' ih =>
            intro ia ib ha' hb'
            have hcW : φ c' ∈ Set.range (W.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]
              exact Finset.mem_image.mpr ⟨c', Finset.mem_univ _, rfl⟩
            rcases hcW with ⟨ic, hic⟩
            have hadj : (inducedFin J W).Adj ia ic := by
              rw [inducedFin_adj, ha', hic]
              exact φ.toHom.map_rel hac
            exact hadj.reachable.trans (ih ic ib hic hb')
        have hWmem : W ∈ Wset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWcard, hu₀W, hWconn⟩
        have himg_sub : edgeImage φ ⊆ EW W := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨ef, hef, rfl⟩
          rw [SimpleGraph.mem_edgeFinset] at hef
          induction ef using Sym2.ind with
          | _ x y =>
            refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (φ.toHom.map_rel hef), ?_⟩
            intro w hw
            rw [Sym2.map_mk, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
        have himg_card : (edgeImage φ).card = a := by
          rw [edgeImage, Finset.card_image_of_injective _
            (Sym2.map.injective
              (show Function.Injective (φ : Fin C.card → Fin N) from φ.injective)),
            SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
          exact hspecC.2.2.1
        exact Finset.mem_biUnion.mpr ⟨W, hWmem, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨himg_sub, himg_card⟩, hφ_bad⟩⟩
      · intro C₁ hC₁ C₂ hC₂ heq
        by_contra hne
        rcases Finset.mem_filter.mp hC₁ with ⟨hC₁ℱ, hbad₁⟩
        rcases Finset.mem_filter.mp hC₂ with ⟨hC₂ℱ, hbad₂⟩
        have heq' : edgeImage hbad₁.choose = edgeImage hbad₂.choose := by
          simpa only [mapC, dite_eq_left hbad₁, dite_eq_left hbad₂] using heq
        have hiso := iso_of_edgeImage_eq (inducedFin G C₁) (inducedFin G C₂) J
          (hℱ_spec C₁ hC₁ℱ).2.2.2 (hℱ_spec C₂ hC₂ℱ).2.2.2 hbad₁.choose hbad₂.choose heq'
        exact (hℱ_noniso C₁ hC₁ℱ C₂ hC₂ℱ hne).false hiso.some
    have hAllBad_le : (AllBad.card : ℝ) ≤ (Wset.card : ℝ) * B_W := by
      have h1 : (AllBad.card : ℝ) ≤ ∑ W ∈ Wset, ((BadSets W).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ W ∈ Wset, ((BadSets W).card : ℝ) ≤ ∑ _W ∈ Wset, B_W := by
        refine Finset.sum_le_sum fun W hW => ?_
        have hWc : W.card = k := (Finset.mem_filter.mp hW).2.1
        have hEWc : (EW W).card ≤ P * k := by
          rw [← inducedFin_edgeSet_ncard J W]
          exact hJ_ind W hWc
        exact card_bad_edge_subsets_le ℬ hℬ_disj hℬ_card (EW W) hEWc hℓ ha haPk
      calc (AllBad.card : ℝ) ≤ ∑ _W ∈ Wset, B_W := h1.trans h2
        _ = (Wset.card : ℝ) * B_W := by rw [Finset.sum_const, nsmul_eq_mul]
    have hWset_le : (Wset.card : ℝ) ≤ ((4 * D) ^ (k - 1) : ℝ) := by
      exact_mod_cast card_connected_finsets_containing_le J D hJ_deg u₀ k hk
    have hBW_nn : 0 ≤ B_W := by dsimp [B_W]; positivity
    exact (Nat.cast_le.mpr hinj_le).trans
      (hAllBad_le.trans (mul_le_mul_of_nonneg_right hWset_le hBW_nn))
  -- Double counting over `ℱ × J.edgeFinset`
  have hsum_eq : ∑ C ∈ ℱ, (BadEdgesOf C).card =
      ∑ e₀ ∈ J.edgeFinset, (ℱ.filter (fun C => BadOn C e₀)).card := by
    simp only [BadEdgesOf, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_le : (∑ C ∈ ℱ, ((BadEdgesOf C).card : ℝ)) ≤
      (J.edgeFinset.card : ℝ) * ((4 * D) ^ (k - 1) : ℝ) * B_W := by
    have hcast : (∑ C ∈ ℱ, ((BadEdgesOf C).card : ℝ)) =
        ∑ e₀ ∈ J.edgeFinset, ((ℱ.filter (fun C => BadOn C e₀)).card : ℝ) := by
      exact_mod_cast hsum_eq
    rw [hcast]
    calc ∑ e₀ ∈ J.edgeFinset, ((ℱ.filter (fun C => BadOn C e₀)).card : ℝ)
        ≤ ∑ _e₀ ∈ J.edgeFinset, ((4 * D) ^ (k - 1) : ℝ) * B_W :=
          Finset.sum_le_sum hper_edge
      _ = (J.edgeFinset.card : ℝ) * (((4 * D) ^ (k - 1) : ℝ) * B_W) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (J.edgeFinset.card : ℝ) * ((4 * D) ^ (k - 1) : ℝ) * B_W := by ring
  -- Pigeonhole: pick `C₀ ∈ ℱ` minimizing `(BadEdgesOf C).card`
  have hmin : ∃ C₀ ∈ ℱ, ((BadEdgesOf C₀).card : ℝ) * (ℱ.card : ℝ) ≤
      ∑ C ∈ ℱ, ((BadEdgesOf C).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hℱ_ne fun C hC => hall C hC
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have h1 : (ℱ.card : ℝ) * ∑ C ∈ ℱ, ((BadEdgesOf C).card : ℝ) <
        ∑ C ∈ ℱ, ((BadEdgesOf C).card : ℝ) * (ℱ.card : ℝ) := hlt
    rw [← Finset.sum_mul, mul_comm] at h1
    exact lt_irrefl _ h1
  rcases hmin with ⟨C₀, hC₀ℱ, hC₀min⟩
  refine ⟨C₀, hC₀ℱ, BadEdgesOf C₀, Finset.filter_subset _ _, hC₀min.trans hsum_le, ?_⟩
  intro φ hbadφ
  let J₁ := subEdgeGraph J (J.edgeFinset \ BadEdgesOf C₀)
  let φJ : (inducedFin G C₀).Copy J :=
    ⟨⟨φ, fun huv => (subEdgeGraph_le J _ (φ.toHom.map_rel huv))⟩, φ.injective⟩
  have hImg_eq : edgeImage φJ = edgeImage φ := rfl
  have hImg_card : (edgeImage φ).card = a := by
    rw [edgeImage, Finset.card_image_of_injective _
      (Sym2.map.injective (show Function.Injective (φ : Fin C₀.card → Fin N) from φ.injective)),
      SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
    exact (hℱ_spec C₀ hC₀ℱ).2.2.1
  rcases Finset.card_pos.mp (by omega : 0 < (edgeImage φ).card) with ⟨e₀, he₀⟩
  have he₀J₁ : e₀ ∈ J₁.edgeFinset := by
    rcases Finset.mem_image.mp he₀ with ⟨ef, hef, rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at hef ⊢
    induction ef using Sym2.ind with
    | _ u v => exact φ.toHom.map_rel hef
  rw [subEdgeGraph_edgeFinset_of_subset J Finset.sdiff_subset] at he₀J₁
  rcases Finset.mem_sdiff.mp he₀J₁ with ⟨he₀J, he₀notBad⟩
  exact he₀notBad (Finset.mem_filter.mpr ⟨he₀J, φJ, hImg_eq ▸ he₀, hImg_eq ▸ hbadφ⟩)

/- ### Part 6C: Block-Marking LLL for Copies Using Many Block Edges -/

/-- Stage C (Block LLL): given a connected component `F` whose copies in `J₁` are all good
with respect to pairwise-disjoint blocks `ℬ` (each of size `≤ ℓ^2`), there is a block marking
`ω_K : ℬ → Bool` that marks at least one block used by every block-heavy copy of `F` in `J₁`
(using `≥ a / 64` block edges) while marking at most `2 * p_K * |ℬ|` blocks in total. -/
private lemma stage_c_block_lll {k N d D ℓ : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₁ : SimpleGraph (Fin N)) [DecidableRel J₁.Adj]
    (ℬ : Finset (Finset (Sym2 (Fin N))))
    (hF_conn : F.Connected) (hd16 : 16 ≤ d) (hD16 : 16 ≤ D) (hdD : d ≤ D)
    (_hℓ1 : 1 ≤ ℓ) (hℓD : ℓ ≤ D)
    (hk_ge : d + 1 ≤ k) (ha_ge : d * k ≤ 2 * F.edgeSet.ncard)
    (hJ₁_deg : ∀ w, J₁.degree w ≤ D)
    (_hℬ_disj : (ℬ : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id)
    (hℬ_card : ∀ b ∈ ℬ, b.card ≤ ℓ ^ 2)
    (hgood : ∀ φ : F.Copy J₁, ¬isBadEdgeSet ℬ F.edgeSet.ncard (edgeImage φ))
    (hpK_le : 4096 * Real.log (D : ℝ) / (d : ℝ) ≤ 1 / 2) :
    let p_K : ℝ := 4096 * Real.log (D : ℝ) / (d : ℝ)
    ∃ ω_K : ℬ → Bool,
      (∀ φ : F.Copy J₁,
        (F.edgeSet.ncard : ℝ) / 64 ≤ ((edgeImage φ ∩ ℬ.biUnion id).card : ℝ) →
        ∃ b : ℬ, (edgeImage φ ∩ b.1).Nonempty ∧ ω_K b = true) ∧
      ((Finset.univ.filter (fun b : ℬ => ω_K b = true)).card : ℝ) ≤
        2 * p_K * (ℬ.card : ℝ) := by
  classical
  dsimp only
  let a := F.edgeSet.ncard
  let K_edges := ℬ.biUnion id
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogD_ge1 : 1 ≤ Real.log (D : ℝ) := by
    have : Real.exp 1 ≤ (D : ℝ) := by
      have h16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD16
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hD_pos).mpr this
  let p_K : ℝ := 4096 * Real.log (D : ℝ) / (d : ℝ)
  have hpK_pos : 0 < p_K := by dsimp [p_K]; positivity
  have : Finite (F.Copy J₁) :=
    Finite.of_injective (fun φ : F.Copy J₁ => (φ : Fin k → Fin N))
      (fun _ _ h => SimpleGraph.Copy.ext (congrFun h))
  let _ : Fintype (F.Copy J₁) := Fintype.ofFinite (F.Copy J₁)
  let Heavy := { φ : F.Copy J₁ // (a : ℝ) / 64 ≤ ((edgeImage φ ∩ K_edges).card : ℝ) }
  let S_K : Heavy → Finset ℬ := fun φ =>
    Finset.univ.filter (fun b : ℬ => (edgeImage φ.1 ∩ b.1).Nonempty)
  -- Goodness implies every heavy copy uses at least `a / 128` distinct blocks
  have hSK_card : ∀ φ : Heavy, (a : ℝ) / 128 ≤ ((S_K φ).card : ℝ) := by
    intro φ
    let E_K := edgeImage φ.1 ∩ K_edges
    let E_m := (edgeImage φ.1).filter (fun e => ∃ b ∈ ℬ, e ∈ b ∧ 2 ≤ (edgeImage φ.1 ∩ b).card)
    let E_s := E_K \ E_m
    have hEm_lt : (E_m.card : ℝ) < (a : ℝ) / 128 := by
      have hng := hgood φ.1
      unfold isBadEdgeSet at hng
      exact lt_of_not_ge hng
    have hEs_ge : (a : ℝ) / 128 ≤ (E_s.card : ℝ) := by
      have hsub : E_K.card ≤ E_s.card + E_m.card := by
        have h1 := Finset.card_sdiff_add_card_inter E_K E_m
        have h2 : (E_K ∩ E_m).card ≤ E_m.card := Finset.card_le_card Finset.inter_subset_right
        dsimp [E_s]; omega
      have hsub_r : (E_K.card : ℝ) ≤ (E_s.card : ℝ) + (E_m.card : ℝ) := by exact_mod_cast hsub
      linarith only [φ.2, hEm_lt, hsub_r]
    -- Map each `e ∈ E_s` to the unique `b ∈ S_K φ` containing `e`; injective since `|φ ∩ b| = 1`
    have hEs_le_SK : E_s.card ≤ (S_K φ).card := by
      have hmem_b : ∀ e ∈ E_s, ∃ b ∈ ℬ, e ∈ b := fun e he => by
        have heK := (Finset.mem_inter.mp (Finset.mem_sdiff.mp he).1).2
        exact Finset.mem_biUnion.mp heK
      have hbij : E_s.card ≤ (S_K φ).card := by
        let f : Sym2 (Fin N) → Option ℬ := fun e =>
          if h : ∃ b ∈ ℬ, e ∈ b then some ⟨h.choose, h.choose_spec.1⟩ else none
        have hle : E_s.card ≤ ((S_K φ).image some).card := by
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro e he
            have hex := hmem_b e he
            have heImg := (Finset.mem_inter.mp (Finset.mem_sdiff.mp he).1).1
            rw [Finset.mem_coe]
            simp only [f, dite_eq_left hex]
            refine Finset.mem_image.mpr ⟨⟨hex.choose, hex.choose_spec.1⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨e, Finset.mem_inter.mpr ⟨heImg, hex.choose_spec.2⟩⟩⟩
          · intro e₁ he₁ e₂ he₂ hfeq
            have hex₁ := hmem_b e₁ he₁
            have hex₂ := hmem_b e₂ he₂
            simp only [f, dite_eq_left hex₁, dite_eq_left hex₂, Option.some.injEq, Subtype.mk.injEq] at hfeq
            have he₁Img := (Finset.mem_inter.mp (Finset.mem_sdiff.mp he₁).1).1
            have he₂Img := (Finset.mem_inter.mp (Finset.mem_sdiff.mp he₂).1).1
            have he₁notm : e₁ ∉ E_m := (Finset.mem_sdiff.mp he₁).2
            have hlt2 : (edgeImage φ.1 ∩ hex₁.choose).card < 2 := by
              by_contra hge2
              push Not at hge2
              exact he₁notm (Finset.mem_filter.mpr
                ⟨he₁Img, hex₁.choose, hex₁.choose_spec.1, hex₁.choose_spec.2, hge2⟩)
            have hm1 : e₁ ∈ edgeImage φ.1 ∩ hex₁.choose :=
              Finset.mem_inter.mpr ⟨he₁Img, hex₁.choose_spec.2⟩
            have hm2 : e₂ ∈ edgeImage φ.1 ∩ hex₁.choose :=
              Finset.mem_inter.mpr ⟨he₂Img, hfeq.symm ▸ hex₂.choose_spec.2⟩
            by_contra hne
            have h2le : 2 ≤ (edgeImage φ.1 ∩ hex₁.choose).card := by
              rw [← Finset.card_pair hne]
              refine Finset.card_le_card fun z hz => ?_
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hm1
              · rw [Finset.mem_singleton.mp hz']; exact hm2
            omega
        exact hle.trans Finset.card_image_le
      exact hbij
    exact hEs_ge.trans (Nat.cast_le.mpr hEs_le_SK)
  -- Weights and LLL verification
  let x_K : ℝ := Real.exp (-(p_K * (a : ℝ) / 256))
  have hxK_pos : 0 < x_K := Real.exp_pos _
  have hpa_ge : 8 * (k : ℝ) * Real.log (D : ℝ) ≤ p_K * (a : ℝ) / 256 := by
    have har : (d : ℝ) * (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_ge
    dsimp [p_K]
    have h1 : 8 * Real.log (D : ℝ) * ((d : ℝ) * (k : ℝ)) ≤ 8 * Real.log (D : ℝ) * (2 * (a : ℝ)) :=
      mul_le_mul_of_nonneg_left har (by positivity)
    have h2 : 8 * (k : ℝ) * Real.log (D : ℝ) * (d : ℝ) ≤
        4096 * Real.log (D : ℝ) * (a : ℝ) / 256 := by linarith only [h1]
    have hdiv := (le_div_iff₀ hd_pos).mpr h2
    have hrew : 4096 * Real.log (D : ℝ) / (d : ℝ) * (a : ℝ) / 256 =
        4096 * Real.log (D : ℝ) * (a : ℝ) / 256 / (d : ℝ) := by ring
    linarith only [hdiv, hrew]
  have hxK_le : x_K ≤ ((D : ℝ) ^ (8 * k))⁻¹ := by
    have h1 : x_K ≤ Real.exp (-(8 * (k : ℝ) * Real.log (D : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith only [hpa_ge])
    have heq : Real.exp (-(8 * (k : ℝ) * Real.log (D : ℝ))) = ((D : ℝ) ^ (8 * k))⁻¹ := by
      rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hD_pos]
      congr 2; push_cast; ring
    rwa [heq] at h1
  have hxK_lt1 : x_K < 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < 8 * (k : ℝ) * Real.log (D : ℝ) := by positivity
    exact Real.exp_lt_one_iff.mpr (by linarith only [hpos, hpa_ge])
  let q_K : ℝ := ((D : ℝ) ^ 4)⁻¹
  have hqK_nn : 0 ≤ q_K := by dsimp [q_K]; positivity
  have hqK_half : q_K ≤ 1 / 2 := by
    dsimp [q_K]
    have h16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD16
    have hD4 : (2 : ℝ) ≤ (D : ℝ) ^ 4 :=
      le_trans (by linarith only [h16])
        (le_self_pow₀ (by linarith only [h16] : (1 : ℝ) ≤ (D : ℝ)) (by omega))
    rw [inv_le_comm₀ (pow_pos hD_pos 4) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hD4]
  have hvar : ∀ b : ℬ, ∑ _φ ∈ Finset.univ.filter (fun φ : Heavy => b ∈ S_K φ), x_K ≤ q_K := by
    intro b
    rw [Finset.sum_const, nsmul_eq_mul]
    -- Count heavy copies hitting block `b` by union over `e ∈ b.1`
    have hcnt : (Finset.univ.filter (fun φ : Heavy => b ∈ S_K φ)).card ≤
        ℓ ^ 2 * (k ^ 2 * D ^ (k - 2)) := by
      have hsub : (Finset.univ.filter (fun φ : Heavy => b ∈ S_K φ)).image Subtype.val ⊆
          b.1.biUnion (fun e => Finset.univ.filter (fun φ : F.Copy J₁ => e ∈ edgeImage φ)) := by
        intro φ hφ
        rcases Finset.mem_image.mp hφ with ⟨φh, hmem, rfl⟩
        have hbS := (Finset.mem_filter.mp hmem).2
        rcases (Finset.mem_filter.mp hbS).2 with ⟨e, he⟩
        rcases Finset.mem_inter.mp he with ⟨heImg, heb⟩
        exact Finset.mem_biUnion.mpr ⟨e, heb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heImg⟩⟩
      have hle1 : (Finset.univ.filter (fun φ : Heavy => b ∈ S_K φ)).card ≤
          ∑ e ∈ b.1, (Finset.univ.filter (fun φ : F.Copy J₁ => e ∈ edgeImage φ)).card := by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hle2 : ∑ e ∈ b.1, (Finset.univ.filter (fun φ : F.Copy J₁ => e ∈ edgeImage φ)).card ≤
          ∑ _e ∈ b.1, (k ^ 2 * D ^ (k - 2)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have heq : (Finset.univ.filter (fun φ : F.Copy J₁ => e ∈ edgeImage φ)).card =
            Nat.card { φ : F.Copy J₁ // e ∈ edgeImage φ } := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [heq]
        exact card_copy_containing_edge_le F J₁ hF_conn hJ₁_deg e
      calc _ ≤ b.1.card * (k ^ 2 * D ^ (k - 2)) := by
            simpa [Finset.sum_const, smul_eq_mul] using hle1.trans hle2
        _ ≤ ℓ ^ 2 * (k ^ 2 * D ^ (k - 2)) := Nat.mul_le_mul_right _ (hℬ_card b.1 b.2)
    have hcnt_D : ℓ ^ 2 * (k ^ 2 * D ^ (k - 2)) ≤ D ^ (4 * k) := by
      have hk_pow : k ≤ D ^ k :=
        (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega : 2 ≤ D) k)
      have h1 : ℓ ^ 2 ≤ D ^ k :=
        (Nat.pow_le_pow_left hℓD 2).trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ k))
      have h2 : k ^ 2 ≤ D ^ (2 * k) := by
        calc k ^ 2 ≤ (D ^ k) ^ 2 := Nat.pow_le_pow_left hk_pow 2
          _ = D ^ (2 * k) := by rw [← pow_mul, mul_comm]
      have h3 : D ^ (k - 2) ≤ D ^ k := Nat.pow_le_pow_right (by omega) (Nat.sub_le k 2)
      calc ℓ ^ 2 * (k ^ 2 * D ^ (k - 2)) ≤ D ^ k * (D ^ (2 * k) * D ^ k) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
        _ = D ^ (4 * k) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hcnt_r : ((Finset.univ.filter (fun φ : Heavy => b ∈ S_K φ)).card : ℝ) ≤
        (D : ℝ) ^ (4 * k) := by exact_mod_cast (hcnt.trans hcnt_D)
    calc ((Finset.univ.filter (fun φ : Heavy => b ∈ S_K φ)).card : ℝ) * x_K
        ≤ (D : ℝ) ^ (4 * k) * ((D : ℝ) ^ (8 * k))⁻¹ :=
          mul_le_mul hcnt_r hxK_le hxK_pos.le (pow_nonneg hD_pos.le _)
      _ = ((D : ℝ) ^ (4 * k))⁻¹ := by
          have hpow : (D : ℝ) ^ (8 * k) = (D : ℝ) ^ (4 * k) * (D : ℝ) ^ (4 * k) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD_pos.ne'), one_mul]
      _ ≤ ((D : ℝ) ^ 4)⁻¹ := by
          have hle : (D : ℝ) ^ 4 ≤ (D : ℝ) ^ (4 * k) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ D)) (by omega)
          exact (inv_le_inv₀ (pow_pos hD_pos _) (pow_pos hD_pos _)).mpr hle
  have h4q_le_p : 4 * q_K ≤ p_K := by
    dsimp [q_K, p_K]
    have hD_ge_d : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdD
    have hD4 : (d : ℝ) ≤ (D : ℝ) ^ 4 :=
      le_trans hD_ge_d (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ D)) (by omega : 4 ≠ 0))
    calc 4 * ((D : ℝ) ^ 4)⁻¹ = 4 / (D : ℝ) ^ 4 := by ring
      _ ≤ 4 / (d : ℝ) := div_le_div_of_nonneg_left (by norm_num) hd_pos hD4
      _ ≤ 4096 * Real.log (D : ℝ) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hlogD_ge1]) hd_pos.le
  have hprob_lll : ∀ φ : Heavy,
      (1 - p_K) ^ (S_K φ).card ≤ x_K * Real.exp (-(2 * q_K * ((S_K φ).card : ℝ))) := by
    intro φ
    have hcard := hSK_card φ
    calc (1 - p_K) ^ (S_K φ).card
        ≤ (Real.exp (-p_K)) ^ (S_K φ).card :=
          pow_le_pow_left₀ (by linarith only [hpK_le]) (one_sub_le_exp_neg p_K) _
      _ = Real.exp (-(p_K * ((S_K φ).card : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (-(p_K * ((S_K φ).card : ℝ) / 2)) *
            Real.exp (-(p_K * ((S_K φ).card : ℝ) / 2)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ x_K * Real.exp (-(2 * q_K * ((S_K φ).card : ℝ))) := by
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le hxK_pos.le
          · have h1 := mul_le_mul_of_nonneg_left hcard hpK_pos.le
            linarith only [h1]
          · have h2q : 2 * q_K ≤ p_K / 2 := by linarith only [h4q_le_p]
            have h2 := mul_le_mul_of_nonneg_right h2q (Nat.cast_nonneg (S_K φ).card)
            linarith only [h2]
  rcases exists_bernoulli_red_avoiding_le p_K hpK_pos.le (by linarith only [hpK_le]) S_K
      (fun _ => x_K) (fun _ => hxK_pos) (fun _ => hxK_lt1) q_K hqK_nn hqK_half hvar hprob_lll
      (Finset.univ : Finset ℬ) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun b => {b}) with
    ⟨ω_K, hAvoid, hMarkSum⟩
  refine ⟨ω_K, ?_, ?_⟩
  · intro φ hheavy
    rcases hAvoid ⟨φ, hheavy⟩ with ⟨b, hbS, hωb⟩
    exact ⟨b, (Finset.mem_filter.mp hbS).2, hωb⟩
  · have hfilt_eq : ((Finset.univ.filter (fun b : ℬ => ω_K b = true)).card : ℝ) =
        ∑ b : ℬ, (if ∀ x ∈ ({b} : Finset ℬ), ω_K x = true then (1 : ℝ) else 0) := by
      simp [Finset.sum_boole]
    have h2q_le : Real.exp (2 * q_K) ≤ 2 := by
      have h1 : 2 * q_K ≤ 1 / 2 := by
        dsimp [q_K]
        have h16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD16
        have hD4 : (4 : ℝ) ≤ (D : ℝ) ^ 4 :=
          le_trans (by linarith only [h16])
            (le_self_pow₀ (by linarith only [h16] : (1 : ℝ) ≤ (D : ℝ)) (by omega))
        have hinv : ((D : ℝ) ^ 4)⁻¹ ≤ 1 / 4 := by
          rw [inv_le_comm₀ (pow_pos hD_pos 4) (by norm_num : (0 : ℝ) < 1 / 4)]
          linarith only [hD4]
        linarith only [hinv]
      exact (Real.exp_le_exp.mpr h1).trans exp_half_le_two
    rw [hfilt_eq]
    calc _ ≤ ∑ _b : ℬ, (1 : ℝ) * p_K ^ 1 * Real.exp (2 * q_K * (1 : ℝ)) := by
            simpa using hMarkSum
      _ = (ℬ.card : ℝ) * (p_K * Real.exp (2 * q_K)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
              one_mul, pow_one, mul_one]
      _ ≤ (ℬ.card : ℝ) * (p_K * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2q_le hpK_pos.le)
              (Nat.cast_nonneg _)
      _ = 2 * p_K * (ℬ.card : ℝ) := by ring

/- ### Part 6D: Connected Dominating Seed, Candidate Lists, and Residual LLL -/

/-- Inverse of `T.orderEmbOfFin rfl` on elements of `T`. -/
private noncomputable def invEmb {k : ℕ} (T : Finset (Fin k)) (u : Fin k) (hu : u ∈ T) :
    Fin T.card :=
  ((Finset.range_orderEmbOfFin T rfl).symm ▸ hu : u ∈ Set.range (T.orderEmbOfFin rfl)).choose

private lemma orderEmbOfFin_invEmb {k : ℕ} (T : Finset (Fin k)) (u : Fin k) (hu : u ∈ T) :
    T.orderEmbOfFin rfl (invEmb T u hu) = u :=
  ((Finset.range_orderEmbOfFin T rfl).symm ▸ hu : u ∈ Set.range (T.orderEmbOfFin rfl)).choose_spec

/-- Helper for connecting a dominating set: if `T ⊆ T₁` covers all components of `T₁` and
two vertices in different components of `inducedFin F T` become connected in `inducedFin F T₁`,
then `inducedFin F T₁` has strictly fewer connected components than `inducedFin F T`. -/
private lemma graphComponents_card_lt_of_merge {k : ℕ} (F : SimpleGraph (Fin k))
    [DecidableRel F.Adj] {T T₁ : Finset (Fin k)} (hsub : T ⊆ T₁)
    (hreach_all : ∀ w : Fin T₁.card, ∃ i : Fin T.card,
      (inducedFin F T₁).Reachable w
        (invEmb T₁ (T.orderEmbOfFin rfl i) (hsub (Finset.orderEmbOfFin_mem T rfl i))))
    {i₁ i₂ : Fin T.card}
    (hnot : ¬(inducedFin F T).Reachable i₁ i₂)
    (hnow : (inducedFin F T₁).Reachable
      (invEmb T₁ (T.orderEmbOfFin rfl i₁) (hsub (Finset.orderEmbOfFin_mem T rfl i₁)))
      (invEmb T₁ (T.orderEmbOfFin rfl i₂) (hsub (Finset.orderEmbOfFin_mem T rfl i₂)))) :
    (graphComponents (inducedFin F T₁)).card < (graphComponents (inducedFin F T)).card := by
  classical
  let ι : Fin T.card → Fin T₁.card := fun i =>
    invEmb T₁ (T.orderEmbOfFin rfl i) (hsub (Finset.orderEmbOfFin_mem T rfl i))
  have hι_eq : ∀ i, T₁.orderEmbOfFin rfl (ι i) = T.orderEmbOfFin rfl i := fun i =>
    orderEmbOfFin_invEmb T₁ _ _
  have hι_adj : ∀ a b, (inducedFin F T).Adj a b → (inducedFin F T₁).Adj (ι a) (ι b) := by
    intro a b hab
    rw [inducedFin_adj, hι_eq a, hι_eq b]
    exact hab
  have hι_reach : ∀ a b, (inducedFin F T).Reachable a b →
      (inducedFin F T₁).Reachable (ι a) (ι b) := by
    intro a b ⟨p⟩
    exact ⟨p.map ⟨ι, fun h => hι_adj _ _ h⟩⟩
  let C₁ := compOf (inducedFin F T) i₁
  let C₂ := compOf (inducedFin F T) i₂
  have hC₁_mem : C₁ ∈ graphComponents (inducedFin F T) :=
    Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩
  have hC₂_mem : C₂ ∈ graphComponents (inducedFin F T) :=
    Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩
  have hC₁₂_ne : C₁ ≠ C₂ := by
    intro heq
    have hi₂ : i₂ ∈ C₁ := heq ▸ (mem_compOf (inducedFin F T)).mpr (SimpleGraph.Reachable.refl i₂)
    exact hnot ((mem_compOf (inducedFin F T)).mp hi₂)
  let f : Finset (Fin T.card) → Finset (Fin T₁.card) := fun C =>
    if h : C.Nonempty then compOf (inducedFin F T₁) (ι h.choose) else ∅
  have hf_eq : ∀ i : Fin T.card,
      f (compOf (inducedFin F T) i) = compOf (inducedFin F T₁) (ι i) := by
    intro i
    have hne : (compOf (inducedFin F T) i).Nonempty :=
      ⟨i, (mem_compOf (inducedFin F T)).mpr (SimpleGraph.Reachable.refl i)⟩
    simp only [f, dite_eq_left hne]
    have hr : (inducedFin F T).Reachable i hne.choose :=
      (mem_compOf (inducedFin F T)).mp hne.choose_spec
    exact (compOf_eq_of_mem (inducedFin F T₁)
      ((mem_compOf (inducedFin F T₁)).mpr (hι_reach i hne.choose hr)))
  have hsurj : graphComponents (inducedFin F T₁) ⊆
      ((graphComponents (inducedFin F T)).erase C₂).image f := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨w, _, rfl⟩
    rcases hreach_all w with ⟨i, hwi⟩
    have hDeq : compOf (inducedFin F T₁) w = compOf (inducedFin F T₁) (ι i) :=
      (compOf_eq_of_mem (inducedFin F T₁) ((mem_compOf (inducedFin F T₁)).mpr hwi)).symm
    let C := compOf (inducedFin F T) i
    by_cases hCC₂ : C = C₂
    · refine Finset.mem_image.mpr ⟨C₁, Finset.mem_erase.mpr ⟨hC₁₂_ne, hC₁_mem⟩, ?_⟩
      have hi_i₂ : (inducedFin F T).Reachable i₂ i := by
        have : i ∈ C₂ := hCC₂ ▸ (mem_compOf (inducedFin F T)).mpr (SimpleGraph.Reachable.refl i)
        exact (mem_compOf (inducedFin F T)).mp this
      have h12 : compOf (inducedFin F T₁) (ι i₁) = compOf (inducedFin F T₁) (ι i) := by
        exact (compOf_eq_of_mem (inducedFin F T₁)
          ((mem_compOf (inducedFin F T₁)).mpr (hnow.trans (hι_reach i₂ i hi_i₂)))).symm
      rw [hf_eq i₁, h12, ← hDeq]
    · refine Finset.mem_image.mpr ⟨C, Finset.mem_erase.mpr
        ⟨hCC₂, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, ?_⟩
      rw [hf_eq i, ← hDeq]
  calc (graphComponents (inducedFin F T₁)).card
      ≤ (((graphComponents (inducedFin F T)).erase C₂).image f).card :=
        Finset.card_le_card hsurj
    _ ≤ ((graphComponents (inducedFin F T)).erase C₂).card := Finset.card_image_le
    _ < (graphComponents (inducedFin F T)).card := Finset.card_erase_lt_of_mem hC₂_mem

/-- Any nonempty dominating set `U₀` of a connected graph `F` extends to a connected vertex set
`T ⊇ U₀` of size at most `3 * U₀.card`. -/
private lemma dominating_set_connector {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (hF_conn : F.Connected) (U₀ : Finset (Fin k)) (hU₀_ne : U₀.Nonempty)
    (hdom : ∀ v : Fin k, v ∈ U₀ ∨ ∃ u ∈ U₀, F.Adj u v) :
    ∃ T : Finset (Fin k), U₀ ⊆ T ∧ (inducedFin F T).Connected ∧ T.card ≤ 3 * U₀.card := by
  have hmain : ∀ c : ℕ, ∀ T : Finset (Fin k), T.Nonempty →
      (∀ v : Fin k, v ∈ T ∨ ∃ u ∈ T, F.Adj u v) →
      (graphComponents (inducedFin F T)).card = c →
      ∃ T' : Finset (Fin k), T ⊆ T' ∧ (inducedFin F T').Connected ∧
        T'.card ≤ T.card + 2 * (c - 1) := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro T hT_ne hT_dom hc
      classical
      have hc_pos : 0 < c :=
        hc ▸ (graphComponents_nonempty (inducedFin F T) hT_ne.card_pos).card_pos
      by_cases hc1 : c ≤ 1
      · refine ⟨T, Finset.Subset.refl T, ?_, by omega⟩
        have : Nonempty (Fin T.card) := ⟨⟨0, hT_ne.card_pos⟩⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        have hCa : compOf (inducedFin F T) a ∈ graphComponents (inducedFin F T) :=
          Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
        have hCb : compOf (inducedFin F T) b ∈ graphComponents (inducedFin F T) :=
          Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
        have heq : compOf (inducedFin F T) a = compOf (inducedFin F T) b :=
          Finset.card_le_one.mp (by omega : (graphComponents (inducedFin F T)).card ≤ 1)
            _ hCa _ hCb
        have hb : b ∈ compOf (inducedFin F T) a :=
          heq ▸ (mem_compOf (inducedFin F T)).mpr (SimpleGraph.Reachable.refl b)
        exact (mem_compOf (inducedFin F T)).mp hb
      · -- `c ≥ 2`: pick a component `C₁` and find a path of length ≤ 3 to `T \ A`
        let i₀ : Fin T.card := ⟨0, hT_ne.card_pos⟩
        let C₁ := compOf (inducedFin F T) i₀
        have hC₁_mem : C₁ ∈ graphComponents (inducedFin F T) :=
          Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
        have hother : ∃ C₂ ∈ graphComponents (inducedFin F T), C₂ ≠ C₁ := by
          by_contra hnone
          push Not at hnone
          have hsub : graphComponents (inducedFin F T) ⊆ {C₁} := fun C hC =>
            Finset.mem_singleton.mpr (hnone C hC)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_singleton, hc] at hle
          omega
        rcases hother with ⟨C₂, hC₂_mem, hC₂_ne⟩
        rcases Finset.mem_image.mp hC₂_mem with ⟨i₂, _, rfl⟩
        have hnot_reach : ¬(inducedFin F T).Reachable i₀ i₂ := by
          intro hr
          exact hC₂_ne (compOf_eq_of_mem (inducedFin F T) ((mem_compOf _).mpr hr))
        let emb := T.orderEmbOfFin rfl
        let A : Finset (Fin k) := C₁.image emb
        let P_A : Finset (Fin k) :=
          Finset.univ.filter (fun v : Fin k => v ∈ A ∨ ∃ a ∈ A, F.Adj v a)
        have ht₁_in : emb i₀ ∈ P_A := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl (Finset.mem_image.mpr
            ⟨i₀, (mem_compOf _).mpr (SimpleGraph.Reachable.refl i₀), rfl⟩)⟩
        have ht₂_out : emb i₂ ∉ P_A := by
          intro hmem
          rcases (Finset.mem_filter.mp hmem).2 with hin | ⟨a, haA, hadj⟩
          · rcases Finset.mem_image.mp hin with ⟨j, hjC₁, heq⟩
            have : j = i₂ := emb.injective heq
            subst this
            exact hnot_reach ((mem_compOf _).mp hjC₁)
          · rcases Finset.mem_image.mp haA with ⟨j, hjC₁, rfl⟩
            have hadjT : (inducedFin F T).Adj j i₂ := hadj.symm
            exact hnot_reach (((mem_compOf _).mp hjC₁).trans hadjT.reachable)
        rcases hF_conn (emb i₀) (emb i₂) with ⟨w⟩
        rcases exists_crossing_walk w ht₁_in ht₂_out with ⟨u, huPA, z, hzPA, huz⟩
        have hu_notA : u ∉ A := by
          intro huA
          exact hzPA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, huA, huz.symm⟩⟩)
        have hex_a : ∃ a ∈ A, F.Adj a u := by
          rcases (Finset.mem_filter.mp huPA).2 with huA | ⟨a, haA, hau⟩
          · exact absurd huA hu_notA
          · exact ⟨a, haA, hau.symm⟩
        rcases hex_a with ⟨a, haA, hau⟩
        rcases Finset.mem_image.mp haA with ⟨ia, hiaC₁, rfl⟩
        -- Since `T` dominates `F` and `z ∉ P_A`, either `z ∈ T \ A` or `∃ b ∈ T \ A, F.Adj b z`
        have hex_b : ∃ ib : Fin T.card, ib ∉ C₁ ∧ (emb ib = z ∨ F.Adj (emb ib) z) := by
          rcases hT_dom z with hzT | ⟨b, hbT, hbz⟩
          · rcases (Finset.range_orderEmbOfFin T rfl ▸ hzT : z ∈ Set.range emb) with ⟨ib, hib⟩
            refine ⟨ib, ?_, Or.inl hib⟩
            intro hibC₁
            exact hzPA (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Or.inl (Finset.mem_image.mpr ⟨ib, hibC₁, hib⟩)⟩)
          · rcases (Finset.range_orderEmbOfFin T rfl ▸ hbT : b ∈ Set.range emb) with ⟨ib, hib⟩
            refine ⟨ib, ?_, Or.inr (hib.symm ▸ hbz)⟩
            intro hibC₁
            exact hzPA (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Or.inr ⟨b, Finset.mem_image.mpr ⟨ib, hibC₁, hib⟩, hbz.symm⟩⟩)
        rcases hex_b with ⟨ib, hib_notC₁, hzb⟩
        let T₁ : Finset (Fin k) := T ∪ {u, z}
        have hsub : T ⊆ T₁ := Finset.subset_union_left
        have hT₁_card : T₁.card ≤ T.card + 2 := by
          calc T₁.card ≤ T.card + ({u, z} : Finset (Fin k)).card := Finset.card_union_le _ _
            _ ≤ T.card + 2 := Nat.add_le_add_left (Finset.card_le_two) _
        let emb₁ := T₁.orderEmbOfFin rfl
        let ι : Fin T.card → Fin T₁.card := fun i =>
          invEmb T₁ (emb i) (hsub (Finset.orderEmbOfFin_mem T rfl i))
        have hι_eq : ∀ i, emb₁ (ι i) = emb i := fun i => orderEmbOfFin_invEmb T₁ _ _
        have hu_mem : u ∈ T₁ := Finset.mem_union_right T (Finset.mem_insert_self u {z})
        have hz_mem : z ∈ T₁ :=
          Finset.mem_union_right T (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
        rcases (Finset.range_orderEmbOfFin T₁ rfl ▸ hu_mem : u ∈ Set.range emb₁) with ⟨iu, hiu⟩
        rcases (Finset.range_orderEmbOfFin T₁ rfl ▸ hz_mem : z ∈ Set.range emb₁) with ⟨iz, hiz⟩
        have hia_iu : (inducedFin F T₁).Adj (ι ia) iu := by
          rw [inducedFin_adj, hι_eq ia, hiu]; exact hau
        have hiu_iz : (inducedFin F T₁).Adj iu iz := by
          rw [inducedFin_adj, hiu, hiz]; exact huz
        have hiz_ib : (inducedFin F T₁).Reachable iz (ι ib) := by
          rcases hzb with heq | hadj
          · have : iz = ι ib := emb₁.injective (hiz.trans (heq.symm.trans (hι_eq ib).symm))
            subst this; exact SimpleGraph.Reachable.refl _
          · exact (show (inducedFin F T₁).Adj iz (ι ib) by
              rw [inducedFin_adj, hiz, hι_eq ib]; exact hadj.symm).reachable
        have hreach_all : ∀ w : Fin T₁.card, ∃ i : Fin T.card,
            (inducedFin F T₁).Reachable w (ι i) := by
          intro w
          have hw : emb₁ w ∈ T₁ := Finset.orderEmbOfFin_mem T₁ rfl w
          rcases Finset.mem_union.mp hw with hwT | hwuz
          · rcases (Finset.range_orderEmbOfFin T rfl ▸ hwT : emb₁ w ∈ Set.range emb) with ⟨i, hi⟩
            have hwi : w = ι i := emb₁.injective (hi.symm.trans (hι_eq i).symm)
            exact ⟨i, hwi ▸ SimpleGraph.Reachable.refl _⟩
          · rcases Finset.mem_insert.mp hwuz with hwu | hwz
            · have : w = iu := emb₁.injective (hwu.trans hiu.symm)
              subst this; exact ⟨ia, hia_iu.symm.reachable⟩
            · have : w = iz := emb₁.injective ((Finset.mem_singleton.mp hwz).trans hiz.symm)
              subst this; exact ⟨ia, hiu_iz.symm.reachable.trans hia_iu.symm.reachable⟩
        have hia_not_ib : ¬(inducedFin F T).Reachable ia ib := by
          intro hr
          exact hib_notC₁ ((mem_compOf _).mpr (((mem_compOf _).mp hiaC₁).trans hr))
        have hia_now_ib : (inducedFin F T₁).Reachable (ι ia) (ι ib) :=
          hia_iu.reachable.trans (hiu_iz.reachable.trans hiz_ib)
        have hc₁_lt : (graphComponents (inducedFin F T₁)).card < c := by
          rw [← hc]
          exact graphComponents_card_lt_of_merge F hsub hreach_all hia_not_ib hia_now_ib
        rcases ih (graphComponents (inducedFin F T₁)).card hc₁_lt T₁ (hT_ne.mono hsub)
            (fun v => match hT_dom v with
              | Or.inl hv => Or.inl (hsub hv)
              | Or.inr ⟨u', hu', hadj⟩ => Or.inr ⟨u', hsub hu', hadj⟩) rfl with
          ⟨T', hT₁T', hT'conn, hT'card⟩
        refine ⟨T', hsub.trans hT₁T', hT'conn, ?_⟩
        omega
  rcases hmain (graphComponents (inducedFin F U₀)).card U₀ hU₀_ne hdom rfl with
    ⟨T, hsub, hconn, hcard⟩
  have hc_le : (graphComponents (inducedFin F U₀)).card ≤ U₀.card := by
    calc (graphComponents (inducedFin F U₀)).card
        ≤ (Finset.univ : Finset (Fin U₀.card)).card := Finset.card_image_le
      _ = U₀.card := by simp
  exact ⟨T, hsub, hconn, by omega⟩

/-- Additive two-sided Chernoff bound for independent Bernoulli(`α`) indicators on `I ⊆ Fin k`
with `|I| ≤ M`: `P(|X - α|I|| ≥ α M / 64) ≤ 2 exp(-α M / 15000)`. -/
private lemma additive_chernoff_two_sided {k : ℕ} (α M : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 < M) (I : Finset (Fin k)) (hIM : (I.card : ℝ) ≤ M) :
    let P := bernoulliDist (fun _ : Fin k => α) (fun _ => hα0.le) (fun _ => hα1)
    prob P (fun ω => α * M / 64 ≤
        |((I.filter (fun u => ω u = true)).card : ℝ) - α * (I.card : ℝ)|) ≤
      2 * Real.exp (-(α * M / 15000)) := by
  dsimp only
  let P := bernoulliDist (fun _ : Fin k => α) (fun _ => hα0.le) (fun _ => hα1)
  let X : Fin k → (Fin k → Bool) → ℝ := fun u ω => if ω u = true then 1 else 0
  have hX0 : ∀ u ∈ I, ∀ ω, 0 ≤ X u ω := fun _ _ _ => by dsimp [X]; split_ifs <;> norm_num
  have hX1 : ∀ u ∈ I, ∀ ω, X u ω ≤ 1 := fun _ _ _ => by dsimp [X]; split_ifs <;> norm_num
  have hdep : ∀ u ∈ I, DependsOn ({u} : Finset (Fin k)) (X u) := fun u _ ω₁ ω₂ h => by
    dsimp [X]; rw [h u (Finset.mem_singleton_self u)]
  have hd : (I : Set (Fin k)).PairwiseDisjoint (fun u => ({u} : Finset (Fin k))) :=
    fun u _ v _ huv => by dsimp only [Function.onFun]; simpa using huv
  have hexp_u : ∀ u, expect P (X u) = α := fun u => by
    rw [expect_indicator_eq_prob, prob_bernoulli_single]
  have hμ_eq : ∑ u ∈ I, expect P (X u) = α * (I.card : ℝ) := by
    simp_rw [hexp_u, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_eq : ∀ ω, ∑ u ∈ I, X u ω = ((I.filter (fun u => ω u = true)).card : ℝ) := fun ω => by
    simp [X, Finset.sum_boole]
  let μ : ℝ := α * (I.card : ℝ)
  let t : ℝ := α * M / 64
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hμ_le : μ ≤ α * M := mul_le_mul_of_nonneg_left hIM hα0.le
  by_cases hI0 : I.card = 0
  · have hzero : prob P (fun ω => t ≤
        |((I.filter (fun u => ω u = true)).card : ℝ) - α * (I.card : ℝ)|) = 0 := by
      have hIeq : I = ∅ := Finset.card_eq_zero.mp hI0
      subst hIeq
      unfold prob
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with h
      · exfalso
        simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero,
          sub_zero, abs_zero] at h
        linarith only [ht_pos, h]
      · rfl
    rw [hzero]; positivity
  · have hμ_pos : 0 < μ := mul_pos hα0 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI0))
    have hlow : prob P (fun ω => ((I.filter (fun u => ω u = true)).card : ℝ) ≤ μ - t) ≤
        Real.exp (-(α * M / 15000)) := by
      by_cases htμ : μ < t
      · have h0 : prob P (fun ω => ((I.filter (fun u => ω u = true)).card : ℝ) ≤ μ - t) = 0 := by
          unfold prob
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exfalso
            have hnn : (0 : ℝ) ≤ ((I.filter (fun u => ω u = true)).card : ℝ) := Nat.cast_nonneg _
            linarith only [htμ, hnn, h]
          · rfl
        rw [h0]; positivity
      · push Not at htμ
        let δ := t / μ
        have hδ0 : 0 ≤ δ := div_nonneg ht_pos.le hμ_pos.le
        have hδ1 : δ ≤ 1 := (div_le_one hμ_pos).mpr htμ
        have hcl := chernoff_lower_tail P I (fun u => {u}) X hX0 hX1 hdep hd hδ0 hδ1
        rw [hμ_eq] at hcl
        have hmono : prob P (fun ω => ((I.filter (fun u => ω u = true)).card : ℝ) ≤ μ - t) ≤
            prob P (fun ω => ∑ u ∈ I, X u ω ≤ (1 - δ) * (α * (I.card : ℝ))) := by
          refine prob_mono P fun ω h => ?_
          rw [hsum_eq ω]
          have h1 : (1 - δ) * (α * (I.card : ℝ)) = μ - t := by
            dsimp [δ, μ]; field_simp [hμ_pos.ne']
          linarith only [h, h1]
        refine hmono.trans (hcl.trans (Real.exp_le_exp.mpr ?_))
        have hval : δ ^ 2 * (α * (I.card : ℝ)) / 2 = t ^ 2 / (2 * μ) := by
          dsimp [δ, μ]; field_simp [hμ_pos.ne']
        rw [hval]
        have hge : α * M / 15000 ≤ t ^ 2 / (2 * μ) := by
          rw [le_div_iff₀ (by positivity)]
          dsimp [t]
          have h1 : α * M / 15000 * (2 * μ) ≤ α * M / 15000 * (2 * (α * M)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hμ_le]) (by positivity)
          have h2 : α * M / 15000 * (2 * (α * M)) ≤ (α * M / 64) ^ 2 := by
            nlinarith [sq_nonneg (α * M)]
          linarith only [h1, h2]
        linarith only [hge]
    have hhigh : prob P (fun ω => μ + t ≤ ((I.filter (fun u => ω u = true)).card : ℝ)) ≤
        Real.exp (-(α * M / 15000)) := by
      let δ := t / μ
      have hδ0 : 0 ≤ δ := div_nonneg ht_pos.le hμ_pos.le
      have hcu := chernoff_upper_tail P I (fun u => {u}) X hX0 hX1 hdep hd hδ0
      rw [hμ_eq] at hcu
      have hmono : prob P (fun ω => μ + t ≤ ((I.filter (fun u => ω u = true)).card : ℝ)) ≤
          prob P (fun ω => (1 + δ) * (α * (I.card : ℝ)) ≤ ∑ u ∈ I, X u ω) := by
        refine prob_mono P fun ω h => ?_
        rw [hsum_eq ω]
        have h1 : (1 + δ) * (α * (I.card : ℝ)) = μ + t := by
          dsimp [δ, μ]; field_simp [hμ_pos.ne']
        linarith only [h, h1]
      refine hmono.trans (hcu.trans (Real.exp_le_exp.mpr ?_))
      have hval : δ ^ 2 * (α * (I.card : ℝ)) / (2 + δ) = t ^ 2 / (2 * μ + t) := by
        dsimp [δ, μ]
        have h2p : 2 * (α * (I.card : ℝ)) + t ≠ 0 := by positivity
        field_simp [hμ_pos.ne', h2p]
      rw [hval]
      have hge : α * M / 15000 ≤ t ^ 2 / (2 * μ + t) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp [t]
        have h1 : α * M / 15000 * (2 * μ + α * M / 64) ≤
            α * M / 15000 * (2 * (α * M) + α * M / 64) :=
          mul_le_mul_of_nonneg_left (by linarith only [hμ_le]) (by positivity)
        have h2 : α * M / 15000 * (2 * (α * M) + α * M / 64) ≤ (α * M / 64) ^ 2 := by
          nlinarith [sq_nonneg (α * M)]
        linarith only [h1, h2]
      linarith only [hge]
    have hor : ∀ ω : Fin k → Bool,
        t ≤ |((I.filter (fun u => ω u = true)).card : ℝ) - μ| →
        (((I.filter (fun u => ω u = true)).card : ℝ) ≤ μ - t) ∨
        (μ + t ≤ ((I.filter (fun u => ω u = true)).card : ℝ)) := by
      intro ω h
      rcases le_abs.mp h with h1 | h2
      · right; linarith only [h1]
      · left; linarith only [h2]
    calc prob P (fun ω => t ≤ |((I.filter (fun u => ω u = true)).card : ℝ) - μ|)
        ≤ prob P (fun ω => (((I.filter (fun u => ω u = true)).card : ℝ) ≤ μ - t) ∨
            (μ + t ≤ ((I.filter (fun u => ω u = true)).card : ℝ))) := prob_mono P hor
      _ ≤ prob P (fun ω => ((I.filter (fun u => ω u = true)).card : ℝ) ≤ μ - t) +
            prob P (fun ω => μ + t ≤ ((I.filter (fun u => ω u = true)).card : ℝ)) :=
          prob_or_le P _ _
      _ ≤ Real.exp (-(α * M / 15000)) + Real.exp (-(α * M / 15000)) := add_le_add hlow hhigh
      _ = 2 * Real.exp (-(α * M / 15000)) := by ring

/-- Seed existence (Lines 1148–1165): for any copy `φ : F.Copy J₁` and residual subgraph `J₀ ≤ J₁`,
there is a connected seed `T` of size `≤ 6 * α * k` (`α = 60000 * log(D + 1) / d`) and flagged
subset `S ⊆ T` such that every role `v ∉ T` has nonempty `S ∩ N_F(v)` and every host vertex `x`
has `J₀`-adjacency fraction into `φ(S ∩ N_F(v))` within `1/16` of its fraction into `φ(N_F(v))`. -/
private lemma exists_good_seed {k N d D : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₁ J₀ : SimpleGraph (Fin N)) [DecidableRel J₁.Adj] [DecidableRel J₀.Adj]
    (hF_conn : F.Connected) (hd16 : 16 ≤ d) (hdD : d ≤ D)
    (hk_pos : 0 < k) (hF_deg : ∀ v : Fin k, d ≤ F.degree v)
    (hJ₁_deg : ∀ w, J₁.degree w ≤ D) (hJ₀_deg : ∀ w, J₀.degree w ≤ D)
    (hα_le : 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ) ≤ 1 / 2)
    (φ : F.Copy J₁) :
    let α : ℝ := 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ)
    ∃ (T S : Finset (Fin k)), S ⊆ T ∧ T.Nonempty ∧ (inducedFin F T).Connected ∧
      (T.card : ℝ) ≤ 6 * α * (k : ℝ) ∧
      ∀ v : Fin k, v ∉ T →
        (S.filter (F.Adj v)).Nonempty ∧
        ∀ x : Fin N,
          |(((S.filter (F.Adj v)).filter (fun u => J₀.Adj x (φ u))).card : ℝ) /
              ((S.filter (F.Adj v)).card : ℝ) -
            (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ) /
              (F.degree v : ℝ)| ≤ 1 / 16 := by
  classical
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD1_ge : (17 : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast (by omega : 17 ≤ D + 1)
  have hlogD1_ge1 : 1 ≤ Real.log ((D : ℝ) + 1) := by
    have : Real.exp 1 ≤ (D : ℝ) + 1 := by linarith [Real.exp_one_lt_d9, hD1_ge]
    exact (Real.le_log_iff_exp_le (by linarith only [hD1_ge])).mpr this
  let α : ℝ := 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let P := bernoulliDist (fun _ : Fin k => α) (fun _ => hα_pos.le)
    (fun _ => by linarith only [hα_le])
  -- Candidate host vertices adjacent in `J₀` to some `φ u` (`u ∈ N_F(v)`)
  let Cand : Fin k → Finset (Fin N) := fun v =>
    (J₁.neighborFinset (φ v)).biUnion (fun w => J₀.neighborFinset w)
  have hCand_card : ∀ v : Fin k, (Cand v).card ≤ D ^ 2 := by
    intro v
    calc (Cand v).card ≤ ∑ w ∈ J₁.neighborFinset (φ v), (J₀.neighborFinset w).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ J₁.neighborFinset (φ v), D := Finset.sum_le_sum fun w _ => hJ₀_deg w
      _ = J₁.degree (φ v) * D := by rw [Finset.sum_const, smul_eq_mul]; rfl
      _ ≤ D * D := Nat.mul_le_mul_right D (hJ₁_deg (φ v))
      _ = D ^ 2 := (sq D).symm
  -- Bad event at role `v`
  let BadV : Fin k → (Fin k → Bool) → Prop := fun v ω =>
    (α * (F.degree v : ℝ) / 64 ≤
      |(((F.neighborFinset v).filter (fun u => ω u = true)).card : ℝ) -
        α * (F.degree v : ℝ)|) ∨
    ∃ x ∈ Cand v,
      α * (F.degree v : ℝ) / 64 ≤
        |((((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).filter
            (fun u => ω u = true)).card : ℝ) -
          α * (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ)|
  -- Bound `prob P (BadV v) ≤ 1 / d`
  have hBadV_prob : ∀ v : Fin k, prob P (BadV v) ≤ 1 / (d : ℝ) := by
    intro v
    have hdv_ge : (d : ℝ) ≤ (F.degree v : ℝ) := by exact_mod_cast hF_deg v
    have hdv_pos : (0 : ℝ) < (F.degree v : ℝ) := lt_of_lt_of_le hd_pos hdv_ge
    have hexp_le : Real.exp (-(α * (F.degree v : ℝ) / 15000)) ≤ (((D : ℝ) + 1) ^ 4)⁻¹ := by
      have hge4 : 4 * Real.log ((D : ℝ) + 1) ≤ α * (F.degree v : ℝ) / 15000 := by
        dsimp [α]
        have h1 : 4 * Real.log ((D : ℝ) + 1) * (d : ℝ) ≤
            4 * Real.log ((D : ℝ) + 1) * (F.degree v : ℝ) :=
          mul_le_mul_of_nonneg_left hdv_ge (by positivity)
        have h2 : 4 * Real.log ((D : ℝ) + 1) ≤
            (4 * Real.log ((D : ℝ) + 1) * (F.degree v : ℝ)) / (d : ℝ) :=
          (le_div_iff₀ hd_pos).mpr h1
        have hrew : 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ) * (F.degree v : ℝ) / 15000 =
            4 * Real.log ((D : ℝ) + 1) * (F.degree v : ℝ) / (d : ℝ) := by ring
        linarith only [h2, hrew]
      calc Real.exp (-(α * (F.degree v : ℝ) / 15000))
          ≤ Real.exp (-(4 * Real.log ((D : ℝ) + 1))) :=
            Real.exp_le_exp.mpr (by linarith only [hge4])
        _ = (((D : ℝ) + 1) ^ 4)⁻¹ := by
            rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith only [hD1_ge])]
            congr 2; push_cast; ring
    have h1 := additive_chernoff_two_sided α (F.degree v : ℝ) hα_pos (by linarith only [hα_le])
      hdv_pos (F.neighborFinset v) (le_refl _)
    have h2 : ∀ x ∈ Cand v,
        prob P (fun ω => α * (F.degree v : ℝ) / 64 ≤
          |((((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).filter
              (fun u => ω u = true)).card : ℝ) -
            α * (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ)|) ≤
        2 * Real.exp (-(α * (F.degree v : ℝ) / 15000)) := fun x _ =>
      additive_chernoff_two_sided α (F.degree v : ℝ) hα_pos (by linarith only [hα_le])
        hdv_pos ((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u)))
        (by exact_mod_cast Finset.card_filter_le (F.neighborFinset v) _)
    have hunion : prob P (BadV v) ≤
        prob P (fun ω => α * (F.degree v : ℝ) / 64 ≤
          |(((F.neighborFinset v).filter (fun u => ω u = true)).card : ℝ) -
            α * (F.degree v : ℝ)|) +
        ∑ x ∈ Cand v, prob P (fun ω => α * (F.degree v : ℝ) / 64 ≤
          |((((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).filter
              (fun u => ω u = true)).card : ℝ) -
            α * (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ)|) := by
      have h1' := prob_or_le P
        (fun ω => α * (F.degree v : ℝ) / 64 ≤
          |(((F.neighborFinset v).filter (fun u => ω u = true)).card : ℝ) -
            α * (F.degree v : ℝ)|)
        (fun ω => ∃ x ∈ Cand v, α * (F.degree v : ℝ) / 64 ≤
          |((((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).filter
              (fun u => ω u = true)).card : ℝ) -
            α * (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ)|)
      have h2' : prob P (fun ω => ∃ x ∈ Cand v, α * (F.degree v : ℝ) / 64 ≤
          |((((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).filter
              (fun u => ω u = true)).card : ℝ) -
            α * (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ)|) ≤
          ∑ x ∈ Cand v, prob P (fun ω => α * (F.degree v : ℝ) / 64 ≤
            |((((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).filter
                (fun u => ω u = true)).card : ℝ) -
              α * (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ)|) := by
        let Q : Fin N → (Fin k → Bool) → Prop := fun x ω => α * (F.degree v : ℝ) / 64 ≤
          |((((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).filter
              (fun u => ω u = true)).card : ℝ) -
            α * (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ)|
        change prob P (fun ω => ∃ x ∈ Cand v, Q x ω) ≤ ∑ x ∈ Cand v, prob P (Q x)
        induction Cand v using Finset.induction_on with
        | empty =>
          have h0 : prob P (fun ω => ∃ x ∈ (∅ : Finset (Fin N)), Q x ω) = 0 := by
            unfold prob; refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with h
            · rcases h with ⟨_, hx, _⟩; exact absurd hx (Finset.notMem_empty _)
            · rfl
          rw [Finset.sum_empty, h0]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have hm : prob P (fun ω => ∃ x ∈ insert a s, Q x ω) ≤
              prob P (fun ω => Q a ω ∨ ∃ x ∈ s, Q x ω) :=
            prob_mono P fun ω ⟨x, hx, hQx⟩ => by
              rcases Finset.mem_insert.mp hx with rfl | hxs
              · exact Or.inl hQx
              · exact Or.inr ⟨x, hxs, hQx⟩
          exact hm.trans ((prob_or_le P _ _).trans (add_le_add le_rfl ih))
      linarith only [h1', h2']
    have hsum_le : ∑ x ∈ Cand v, prob P (fun ω => α * (F.degree v : ℝ) / 64 ≤
        |((((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).filter
            (fun u => ω u = true)).card : ℝ) -
          α * (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ)|) ≤
        ((Cand v).card : ℝ) * (2 * Real.exp (-(α * (F.degree v : ℝ) / 15000))) := by
      calc _ ≤ ∑ _x ∈ Cand v, (2 * Real.exp (-(α * (F.degree v : ℝ) / 15000))) :=
            Finset.sum_le_sum h2
        _ = ((Cand v).card : ℝ) * (2 * Real.exp (-(α * (F.degree v : ℝ) / 15000))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h1Cand : (1 : ℝ) + ((Cand v).card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      have hcr : ((Cand v).card : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast hCand_card v
      nlinarith only [hcr, hD1_ge]
    calc prob P (BadV v)
        ≤ (1 + ((Cand v).card : ℝ)) * (2 * Real.exp (-(α * (F.degree v : ℝ) / 15000))) := by
          have h1' : prob P (fun ω => α * (F.degree v : ℝ) / 64 ≤
              |(((F.neighborFinset v).filter (fun u => ω u = true)).card : ℝ) -
                α * (F.degree v : ℝ)|) ≤ 2 * Real.exp (-(α * (F.degree v : ℝ) / 15000)) :=
            (prob_mono P fun ω h => by
              simpa [SimpleGraph.card_neighborFinset_eq_degree] using h).trans h1
          linarith only [hunion, h1', hsum_le]
      _ ≤ ((D : ℝ) + 1) ^ 2 * (2 * (((D : ℝ) + 1) ^ 4)⁻¹) :=
          mul_le_mul h1Cand (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
            (by positivity) (by positivity)
      _ = 2 / ((D : ℝ) + 1) ^ 2 := by
          have hne : (D : ℝ) + 1 ≠ 0 := by linarith only [hD1_ge]
          field_simp [hne]
      _ ≤ 1 / (d : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hd_pos]
          have hdD_r : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdD
          have hd16_r : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
          nlinarith only [hdD_r, hd16_r]
  -- Pick `ω` minimizing `|S_ω ∪ Failed_ω|`
  let U₀_of : (Fin k → Bool) → Finset (Fin k) := fun ω =>
    Finset.univ.filter (fun v : Fin k => ω v = true ∨ BadV v ω)
  have hexp_U₀ : expect P (fun ω => (U₀_of ω).card) ≤ 2 * α * (k : ℝ) := by
    have hrew : (fun ω : Fin k → Bool => ((U₀_of ω).card : ℝ)) =
        fun ω => ∑ v : Fin k, (if ω v = true ∨ BadV v ω then (1 : ℝ) else 0) := by
      funext ω
      simp only [U₀_of, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    rw [hrew, expect_sum]
    have hterm : ∀ v : Fin k,
        expect P (fun ω => if ω v = true ∨ BadV v ω then (1 : ℝ) else 0) ≤ 2 * α := by
      intro v
      rw [expect_indicator_eq_prob]
      have h1 := prob_or_le P (fun ω => ω v = true) (BadV v)
      rw [prob_bernoulli_single] at h1
      have hinv_le : 1 / (d : ℝ) ≤ α := by
        dsimp [α]
        exact div_le_div_of_nonneg_right (by linarith only [hlogD1_ge1]) hd_pos.le
      linarith only [h1, hBadV_prob v, hinv_le]
    calc ∑ v : Fin k, expect P (fun ω => if ω v = true ∨ BadV v ω then (1 : ℝ) else 0)
        ≤ ∑ _v : Fin k, (2 * α) := Finset.sum_le_sum fun v _ => hterm v
      _ = 2 * α * (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rcases exists_le_expect P (fun ω => ((U₀_of ω).card : ℝ)) with ⟨ω, hω_le⟩
  let S : Finset (Fin k) := Finset.univ.filter (fun u : Fin k => ω u = true)
  let U₀ : Finset (Fin k) := U₀_of ω
  have hSU₀ : S ⊆ U₀ := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hu).2⟩
  -- For any `v ∉ U₀`, `¬BadV v ω`, giving both nonemptiness of `S ∩ N_F(v)` and ratio error ≤ 1/16
  have hgood_v : ∀ v : Fin k, v ∉ U₀ →
      (S.filter (F.Adj v)).Nonempty ∧
      ∀ x : Fin N,
        |(((S.filter (F.Adj v)).filter (fun u => J₀.Adj x (φ u))).card : ℝ) /
            ((S.filter (F.Adj v)).card : ℝ) -
          (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ) /
            (F.degree v : ℝ)| ≤ 1 / 16 := by
    intro v hvU₀
    have hnotBad : ¬BadV v ω := fun hb =>
      hvU₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hb⟩)
    unfold BadV at hnotBad
    push Not at hnotBad
    rcases hnotBad with ⟨hdeg_dev, hcand_dev⟩
    have hSN_eq : S.filter (F.Adj v) = (F.neighborFinset v).filter (fun u => ω u = true) := by
      ext u
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      tauto
    have hdv_pos : (0 : ℝ) < (F.degree v : ℝ) := Nat.cast_pos.mpr (by have := hF_deg v; omega)
    let sv : ℝ := ((S.filter (F.Adj v)).card : ℝ)
    let dv : ℝ := (F.degree v : ℝ)
    have hsv_dev : |sv - α * dv| < α * dv / 64 := by dsimp only [sv, dv]; rwa [hSN_eq]
    have hsv_ge : 63 / 64 * (α * dv) < sv := by
      have h1 := (abs_lt.mp hsv_dev).1
      linarith only [h1]
    have hsv_pos : 0 < sv := by
      have : 0 < 63 / 64 * (α * dv) := by positivity
      linarith only [this, hsv_ge]
    refine ⟨Finset.card_pos.mp (by dsimp only [sv] at hsv_pos; exact_mod_cast hsv_pos), fun x => ?_⟩
    by_cases hxC : x ∈ Cand v
    · have hx_dev := hcand_dev x hxC
      have hcs_eq : (S.filter (F.Adj v)).filter (fun u => J₀.Adj x (φ u)) =
          ((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).filter (fun u => ω u = true) := by
        rw [hSN_eq]; ext u; simp only [Finset.mem_filter]; tauto
      let cs : ℝ := (((S.filter (F.Adj v)).filter (fun u => J₀.Adj x (φ u))).card : ℝ)
      let cx : ℝ := (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ)
      have hcs_dev : |cs - α * cx| < α * dv / 64 := by dsimp only [cs, cx, dv]; rwa [hcs_eq]
      have hcx_le : cx ≤ dv := by
        have h1 := Finset.card_filter_le (F.neighborFinset v) (fun u => J₀.Adj x (φ u))
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        dsimp only [cx, dv]; exact_mod_cast h1
      have hcx_nn : 0 ≤ cx := Nat.cast_nonneg _
      have hdiff : cs / sv - cx / dv = ((cs - α * cx) * dv - cx * (sv - α * dv)) / (sv * dv) := by
        have hne1 : sv ≠ 0 := hsv_pos.ne'
        have hne2 : dv ≠ 0 := hdv_pos.ne'
        field_simp; ring
      change |cs / sv - cx / dv| ≤ 1 / 16
      rw [hdiff, abs_div, abs_of_pos (mul_pos hsv_pos hdv_pos),
        div_le_iff₀ (mul_pos hsv_pos hdv_pos)]
      have htri : |(cs - α * cx) * dv - cx * (sv - α * dv)| ≤
          |cs - α * cx| * dv + cx * |sv - α * dv| := by
        calc |(cs - α * cx) * dv - cx * (sv - α * dv)|
            ≤ |(cs - α * cx) * dv| + |cx * (sv - α * dv)| := abs_sub _ _
          _ = |cs - α * cx| * dv + cx * |sv - α * dv| := by
              rw [abs_mul, abs_mul, abs_of_pos hdv_pos, abs_of_nonneg hcx_nn]
      have hnum : |cs - α * cx| * dv + cx * |sv - α * dv| ≤ 2 * (α * dv / 64) * dv := by
        have h1 : |cs - α * cx| * dv ≤ (α * dv / 64) * dv :=
          mul_le_mul_of_nonneg_right hcs_dev.le hdv_pos.le
        have h2 : cx * |sv - α * dv| ≤ dv * (α * dv / 64) :=
          mul_le_mul hcx_le hsv_dev.le (abs_nonneg _) hdv_pos.le
        linarith only [h1, h2]
      have hden : 2 * (α * dv / 64) * dv ≤ 1 / 16 * (sv * dv) := by
        have h1 : 1 / 16 * (63 / 64 * (α * dv) * dv) ≤ 1 / 16 * (sv * dv) := by
          nlinarith only [hsv_ge, hdv_pos]
        have hαdv2 : 0 ≤ α * dv * dv := mul_nonneg (mul_nonneg hα_pos.le hdv_pos.le) hdv_pos.le
        have h2 : 2 * (α * dv / 64) * dv ≤ 1 / 16 * (63 / 64 * (α * dv) * dv) := by
          linarith only [hαdv2]
        linarith only [h1, h2]
      linarith only [htri, hnum, hden]
    · -- `x ∉ Cand v`: no neighbor of `v` has `φ u` adjacent to `x` in `J₀`
      have hno : ∀ u ∈ F.neighborFinset v, ¬J₀.Adj x (φ u) := by
        intro u hu hadj
        apply hxC
        refine Finset.mem_biUnion.mpr ⟨φ u, ?_, ?_⟩
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (φ.toHom.map_rel ((SimpleGraph.mem_neighborFinset _ _ _).mp hu))
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      have h1 : (F.neighborFinset v).filter (fun u => J₀.Adj x (φ u)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr hno
      have h2 : (S.filter (F.Adj v)).filter (fun u => J₀.Adj x (φ u)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun u hu =>
          hno u ((SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hu).2)
      rw [h1, h2]
      simp
  -- `U₀` dominates `F` and is nonempty, so connect it via `dominating_set_connector`
  have hU₀_dom : ∀ v : Fin k, v ∈ U₀ ∨ ∃ u ∈ U₀, F.Adj u v := by
    intro v
    by_cases hv : v ∈ U₀
    · exact Or.inl hv
    · rcases (hgood_v v hv).1 with ⟨u, hu⟩
      rcases Finset.mem_filter.mp hu with ⟨huS, hvu⟩
      exact Or.inr ⟨u, hSU₀ huS, hvu.symm⟩
  have hU₀_ne : U₀.Nonempty := by
    rcases hU₀_dom ⟨0, hk_pos⟩ with h | ⟨u, hu, _⟩
    · exact ⟨⟨0, hk_pos⟩, h⟩
    · exact ⟨u, hu⟩
  rcases dominating_set_connector F hF_conn U₀ hU₀_ne hU₀_dom with ⟨T, hU₀T, hT_conn, hT_card⟩
  refine ⟨T, S, hSU₀.trans hU₀T, hU₀_ne.mono hU₀T, hT_conn, ?_, fun v hvT =>
    hgood_v v (fun hvU₀ => hvT (hU₀T hvU₀))⟩
  have h1 : (T.card : ℝ) ≤ 3 * (U₀.card : ℝ) := by exact_mod_cast hT_card
  have h2 : (U₀.card : ℝ) ≤ 2 * α * (k : ℝ) := hω_le.trans hexp_U₀
  linarith only [h1, h2]

/-- Candidate list for an off-seed role `v`: host vertices adjacent in `J₀` to at least `3/4`
of the flagged seed neighbors of `v`. -/
private def candList {k N : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (S : Finset (Fin k)) (ψ : Fin k → Fin N) (v : Fin k) : Finset (Fin N) :=
  Finset.univ.filter (fun x : Fin N =>
    3 * (S.filter (F.Adj v)).card ≤
      4 * ((S.filter (F.Adj v)).filter (fun u => J₀.Adj x (ψ u))).card)

private lemma candList_mem_of_ordinary {k N : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (S : Finset (Fin k)) (φ : Fin k → Fin N) (v : Fin k)
    (hdeg_pos : 0 < F.degree v)
    (hS_ne : (S.filter (F.Adj v)).Nonempty)
    (hseed : |(((S.filter (F.Adj v)).filter (fun u => J₀.Adj (φ v) (φ u))).card : ℝ) /
        ((S.filter (F.Adj v)).card : ℝ) -
      (((F.neighborFinset v).filter (fun u => J₀.Adj (φ v) (φ u))).card : ℝ) /
        (F.degree v : ℝ)| ≤ 1 / 16)
    (hord : 8 * ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card ≤ F.degree v) :
    φ v ∈ candList F J₀ S φ v := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := F.neighborFinset v)
    (fun u => J₀.Adj (φ v) (φ u))
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
  have hdv_pos : (0 : ℝ) < (F.degree v : ℝ) := Nat.cast_pos.mpr hdeg_pos
  have hsv_pos : (0 : ℝ) < ((S.filter (F.Adj v)).card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hgood_ge : 7 / 8 ≤ (((F.neighborFinset v).filter (fun u => J₀.Adj (φ v) (φ u))).card : ℝ) /
      (F.degree v : ℝ) := by
    rw [le_div_iff₀ hdv_pos]
    have hnat : 7 * F.degree v ≤
        8 * ((F.neighborFinset v).filter (fun u => J₀.Adj (φ v) (φ u))).card := by
      omega
    have hr : (7 : ℝ) * (F.degree v : ℝ) ≤
        8 * (((F.neighborFinset v).filter (fun u => J₀.Adj (φ v) (φ u))).card : ℝ) := by
      exact_mod_cast hnat
    linarith only [hr]
  have hcs_ge : 3 / 4 ≤ (((S.filter (F.Adj v)).filter (fun u => J₀.Adj (φ v) (φ u))).card : ℝ) /
      ((S.filter (F.Adj v)).card : ℝ) := by
    have h1 := (abs_le.mp hseed).1
    linarith only [h1, hgood_ge]
  have hmul := (le_div_iff₀ hsv_pos).mp hcs_ge
  have hr : (3 : ℝ) * ((S.filter (F.Adj v)).card : ℝ) ≤
      4 * (((S.filter (F.Adj v)).filter (fun u => J₀.Adj (φ v) (φ u))).card : ℝ) := by
    linarith only [hmul]
  exact_mod_cast hr

private lemma candList_card_lt {k N ℓ : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (S : Finset (Fin k)) (φ : Fin k → Fin N) (hφ_inj : Function.Injective φ) (v : Fin k)
    (hℓ : 1 ≤ ℓ) (h4ℓ : 4 * ℓ ≤ F.degree v)
    (hS_ne : (S.filter (F.Adj v)).Nonempty)
    (hseed : ∀ x : Fin N,
      |(((S.filter (F.Adj v)).filter (fun u => J₀.Adj x (φ u))).card : ℝ) /
          ((S.filter (F.Adj v)).card : ℝ) -
        (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ) /
          (F.degree v : ℝ)| ≤ 1 / 16)
    (hnodense : ∀ X Y : Finset (Fin N), X.card = ℓ → Y.card = ℓ → Disjoint X Y →
      ((∑ x ∈ X, (Y.filter (J₀.Adj x)).card : ℕ) : ℝ) < (ℓ : ℝ) ^ 2 / 4) :
    (candList F J₀ S φ v).card < ℓ := by
  by_contra hge
  push Not at hge
  rcases Finset.exists_subset_card_eq hge with ⟨X, hXsub, hXcard⟩
  let Nv : Finset (Fin N) := (F.neighborFinset v).image φ
  have hNv_card : Nv.card = F.degree v := by
    rw [Finset.card_image_of_injective _ hφ_inj, SimpleGraph.card_neighborFinset_eq_degree]
  let U : Finset (Fin N) := Nv \ X
  have hU_le : U.card ≤ F.degree v := (Finset.card_le_card Finset.sdiff_subset).trans_eq hNv_card
  have hU_ge : ℓ ≤ U.card := by
    have h1 := Finset.card_sdiff_add_card_inter Nv X
    have h2 : (Nv ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
    dsimp [U]; omega
  have hdv_pos : (0 : ℝ) < (F.degree v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsv_pos : (0 : ℝ) < ((S.filter (F.Adj v)).card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hx_deg : ∀ x ∈ X, (F.degree v : ℝ) / 4 < ((U.filter (fun u => J₀.Adj u x)).card : ℝ) := by
    intro x hx
    have hxC : 3 * (S.filter (F.Adj v)).card ≤
        4 * ((S.filter (F.Adj v)).filter (fun u => J₀.Adj x (φ u))).card :=
      (Finset.mem_filter.mp (hXsub hx)).2
    have hcs_ge : 3 / 4 ≤ (((S.filter (F.Adj v)).filter (fun u => J₀.Adj x (φ u))).card : ℝ) /
        ((S.filter (F.Adj v)).card : ℝ) := by
      rw [le_div_iff₀ hsv_pos]
      have hr : (3 : ℝ) * ((S.filter (F.Adj v)).card : ℝ) ≤
          4 * (((S.filter (F.Adj v)).filter (fun u => J₀.Adj x (φ u))).card : ℝ) := by
        exact_mod_cast hxC
      linarith only [hr]
    have hcx_ge : 11 / 16 ≤ (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ) /
        (F.degree v : ℝ) := by
      have h1 := (abs_le.mp (hseed x)).2
      linarith only [h1, hcs_ge]
    have hcx_r : 11 / 16 * (F.degree v : ℝ) ≤
        (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ) :=
      (le_div_iff₀ hdv_pos).mp hcx_ge
    have himg_eq : ((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card =
        (Nv.filter (fun u => J₀.Adj u x)).card := by
      refine Finset.card_bij (fun u _ => φ u) ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huN, hadj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, huN, rfl⟩, hadj.symm⟩
      · intro u₁ _ u₂ _ h; exact hφ_inj h
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwN, hadj⟩
        rcases Finset.mem_image.mp hwN with ⟨u, huN, rfl⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨huN, hadj.symm⟩, rfl⟩
    have hdiff_le : (Nv.filter (fun u => J₀.Adj u x)).card ≤
        (U.filter (fun u => J₀.Adj u x)).card + X.card := by
      have hsub : Nv.filter (fun u => J₀.Adj u x) ⊆ (U.filter (fun u => J₀.Adj u x)) ∪ X := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwN, hadj⟩
        by_cases hwX : w ∈ X
        · exact Finset.mem_union_right _ hwX
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwN, hwX⟩, hadj⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hdiff_r : (((F.neighborFinset v).filter (fun u => J₀.Adj x (φ u))).card : ℝ) ≤
        ((U.filter (fun u => J₀.Adj u x)).card : ℝ) + (ℓ : ℝ) := by
      rw [himg_eq, ← hXcard]
      exact_mod_cast hdiff_le
    have h4ℓ_r : 4 * (ℓ : ℝ) ≤ (F.degree v : ℝ) := by exact_mod_cast h4ℓ
    linarith only [hcx_r, hdiff_r, h4ℓ_r, hdv_pos]
  have hsum_gt : (U.card : ℝ) * ((ℓ : ℝ) ^ 2 / 4) <
      (ℓ : ℝ) * ∑ x ∈ X, ((U.filter (fun u => J₀.Adj u x)).card : ℝ) := by
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hsumX : (ℓ : ℝ) * ((F.degree v : ℝ) / 4) <
        ∑ x ∈ X, ((U.filter (fun u => J₀.Adj u x)).card : ℝ) := by
      calc (ℓ : ℝ) * ((F.degree v : ℝ) / 4)
          = ∑ _x ∈ X, ((F.degree v : ℝ) / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul, hXcard]
        _ < ∑ x ∈ X, ((U.filter (fun u => J₀.Adj u x)).card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hXne hx_deg
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    have hUr : (U.card : ℝ) ≤ (F.degree v : ℝ) := by exact_mod_cast hU_le
    have h1 := mul_lt_mul_of_pos_left hsumX hℓ_pos
    nlinarith only [h1, hUr, hℓ_pos]
  rcases exists_subset_card_sum_gt U X J₀.Adj hℓ hU_ge ((ℓ : ℝ) ^ 2 / 4) hsum_gt with
    ⟨Y, hYp, hYgt⟩
  rcases Finset.mem_powersetCard.mp hYp with ⟨hYU, hYcard⟩
  have hdisj : Disjoint X Y := (Finset.sdiff_disjoint (s := X) (t := Nv)).symm.mono_right hYU
  have hbad := hnodense X Y hXcard hYcard hdisj
  have hsym : ∑ x ∈ X, ((Y.filter (J₀.Adj x)).card : ℝ) =
      ∑ x ∈ X, ((Y.filter (fun u => J₀.Adj u x)).card : ℝ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2; ext u; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩,
      fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  rw [Nat.cast_sum, hsym] at hbad
  linarith only [hbad, hYgt]

/-- Ordinary `J₀`-edges determined by a copy `φ : F.Copy J₁`: those edges of `F` between
ordinary roles (`≤ 1/8` non-`J₀` incident edges) whose image lies in `J₀`. -/
private def ordJ0Edges {k N : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₁ J₀ : SimpleGraph (Fin N)) [DecidableRel J₁.Adj] [DecidableRel J₀.Adj]
    (φ : F.Copy J₁) : Finset J₀.edgeFinset :=
  let Exc := Finset.univ.filter (fun v : Fin k =>
    F.degree v < 8 * ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card)
  Finset.univ.filter (fun e : J₀.edgeFinset =>
    ∃ u : Fin k, u ∉ Exc ∧ ∃ v : Fin k, v ∉ Exc ∧ F.Adj u v ∧ s(φ u, φ v) = e.1)

private lemma ordJ0Edges_card_ge {k N : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₁ J₀ : SimpleGraph (Fin N)) [DecidableRel J₁.Adj] [DecidableRel J₀.Adj]
    (φ : F.Copy J₁)
    (hfew : ((edgeImage φ \ J₀.edgeFinset).card : ℝ) < (F.edgeSet.ncard : ℝ) / 64) :
    (F.edgeSet.ncard : ℝ) / 2 ≤ ((ordJ0Edges F J₁ J₀ φ).card : ℝ) := by
  classical
  let a := F.edgeSet.ncard
  let Exc := Finset.univ.filter (fun v : Fin k =>
    F.degree v < 8 * ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card)
  -- Handshake on non-`J₀` edges of `φ`
  have hhand : ∑ v : Fin k, ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card =
      2 * (edgeImage φ \ J₀.edgeFinset).card := by
    let Fbad : SimpleGraph (Fin k) :=
      { Adj := fun u v => F.Adj u v ∧ ¬J₀.Adj (φ u) (φ v)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ => F.loopless.irrefl u h⟩ }
    have hdeg_eq : ∀ v : Fin k,
        Fbad.degree v = ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card := by
      intro v; rw [SimpleGraph.degree]; congr 1; ext u
      simp only [Fbad, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    have hcard_eq : Fbad.edgeFinset.card = (edgeImage φ \ J₀.edgeFinset).card := by
      refine Finset.card_bij (fun e _ => Sym2.map φ e) ?_ ?_ ?_
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
            ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr he.1, rfl⟩, ?_⟩
          rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset]
          exact he.2
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective (show Function.Injective (φ : Fin k → Fin N) from φ.injective) h
      · intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heImg, heNotJ₀⟩
        rcases Finset.mem_image.mp heImg with ⟨ef, hefF, rfl⟩
        rw [SimpleGraph.mem_edgeFinset] at hefF
        induction ef using Sym2.ind with
        | _ u v =>
          rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset] at heNotJ₀
          exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr ⟨hefF, heNotJ₀⟩, rfl⟩
    simp_rw [← hdeg_eq, ← hcard_eq]
    exact SimpleGraph.sum_degrees_eq_twice_card_edges Fbad
  have hexc_deg : ∑ v ∈ Exc, F.degree v ≤ 16 * (edgeImage φ \ J₀.edgeFinset).card := by
    calc ∑ v ∈ Exc, F.degree v
        ≤ ∑ v ∈ Exc, 8 * ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card :=
          Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
      _ = 8 * ∑ v ∈ Exc, ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card := by
          rw [Finset.mul_sum]
      _ ≤ 8 * ∑ v : Fin k, ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card :=
          Nat.mul_le_mul_left 8 (Finset.sum_le_sum_of_subset (Finset.subset_univ Exc))
      _ = 16 * (edgeImage φ \ J₀.edgeFinset).card := by rw [hhand]; ring
  -- Partition `F.edgeFinset` into ordinary-`J₀`, non-`J₀`, and `Exc`-incident edges
  let E_good := F.edgeFinset.filter (fun ef =>
    Sym2.map φ ef ∈ J₀.edgeFinset ∧ ∀ u ∈ ef, u ∉ Exc)
  let E_exc := F.edgeFinset.filter (fun ef => ∃ u ∈ ef, u ∈ Exc)
  let E_non := F.edgeFinset.filter (fun ef => Sym2.map φ ef ∉ J₀.edgeFinset)
  have hEexc_le : E_exc.card ≤ ∑ v ∈ Exc, F.degree v := by
    have hsub : E_exc ⊆ Exc.biUnion (fun v => (F.neighborFinset v).image (fun u => s(v, u))) := by
      intro ef hef
      rcases Finset.mem_filter.mp hef with ⟨hefF, u, huef, huExc⟩
      rw [SimpleGraph.mem_edgeFinset] at hefF
      induction ef using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp huef with h | h
        · rw [h] at huExc
          exact Finset.mem_biUnion.mpr ⟨x, huExc, Finset.mem_image.mpr
            ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hefF, rfl⟩⟩
        · rw [h] at huExc
          exact Finset.mem_biUnion.mpr ⟨y, huExc, Finset.mem_image.mpr
            ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).mpr hefF.symm, Sym2.eq_swap⟩⟩
    calc E_exc.card ≤ ∑ v ∈ Exc, ((F.neighborFinset v).image (fun u => s(v, u))).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Exc, (F.neighborFinset v).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ v ∈ Exc, F.degree v := rfl
  have hEnon_eq : E_non.card = (edgeImage φ \ J₀.edgeFinset).card := by
    refine Finset.card_bij (fun ef _ => Sym2.map φ ef) ?_ ?_ ?_
    · intro ef hef
      rcases Finset.mem_filter.mp hef with ⟨hefF, hnot⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨ef, hefF, rfl⟩, hnot⟩
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective (show Function.Injective (φ : Fin k → Fin N) from φ.injective) h
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heImg, hnot⟩
      rcases Finset.mem_image.mp heImg with ⟨ef, hefF, rfl⟩
      exact ⟨ef, Finset.mem_filter.mpr ⟨hefF, hnot⟩, rfl⟩
  have hEgood_le : E_good.card ≤ (ordJ0Edges F J₁ J₀ φ).card := by
    have hsub : E_good.image (Sym2.map φ) ⊆ (ordJ0Edges F J₁ J₀ φ).image Subtype.val := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨ef, hef, rfl⟩
      rcases Finset.mem_filter.mp hef with ⟨hefF, hJ₀, hnotExc⟩
      rw [SimpleGraph.mem_edgeFinset] at hefF
      induction ef using Sym2.ind with
      | _ u v =>
        refine Finset.mem_image.mpr ⟨⟨s(φ u, φ v), hJ₀⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hnotExc u (Sym2.mem_mk_left u v),
          v, hnotExc v (Sym2.mem_mk_right u v), hefF, rfl⟩
    rw [← Finset.card_image_of_injective E_good
      (Sym2.map.injective (show Function.Injective (φ : Fin k → Fin N) from φ.injective))]
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hcover : F.edgeFinset ⊆ E_good ∪ (E_exc ∪ E_non) := by
    intro ef hef
    by_cases hJ₀ : Sym2.map φ ef ∈ J₀.edgeFinset
    · by_cases hEx : ∃ u ∈ ef, u ∈ Exc
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hef, hEx⟩))
      · push Not at hEx
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hef, hJ₀, hEx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hef, hJ₀⟩))
  have hFcard : F.edgeFinset.card = a := by
    rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
  have hnat : a ≤ (ordJ0Edges F J₁ J₀ φ).card + 17 * (edgeImage φ \ J₀.edgeFinset).card := by
    have h1 : a ≤ E_good.card + E_exc.card + E_non.card := by
      rw [← hFcard]
      calc F.edgeFinset.card ≤ (E_good ∪ (E_exc ∪ E_non)).card := Finset.card_le_card hcover
        _ ≤ E_good.card + (E_exc ∪ E_non).card := Finset.card_union_le _ _
        _ ≤ E_good.card + (E_exc.card + E_non.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = E_good.card + E_exc.card + E_non.card := by omega
    have h2 : E_exc.card ≤ 16 * (edgeImage φ \ J₀.edgeFinset).card := hEexc_le.trans hexc_deg
    omega
  have hr : (a : ℝ) ≤ ((ordJ0Edges F J₁ J₀ φ).card : ℝ) +
      17 * ((edgeImage φ \ J₀.edgeFinset).card : ℝ) := by exact_mod_cast hnat
  linarith only [hr, hfew]

/-- Anchored configuration count (Lines 1184–1194): through any fixed residual edge
`e₀ ∈ J₀.edgeFinset`, the number of distinct ordinary-`J₀` edge configurations `ordJ0Edges φ`
arising from copies `φ : F.Copy J₁` with `< a / 64` non-`J₀` edges is at most
`k * (D + 1) * (M_T * (4 * Δ)^M_T) * D^M_T * (4 * ℓ)^k`. -/
private lemma card_ordJ0Edges_through_edge_le {k N d D Δ ℓ : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₁ J₀ : SimpleGraph (Fin N)) [DecidableRel J₁.Adj] [DecidableRel J₀.Adj]
    (hF_conn : F.Connected) (hd16 : 16 ≤ d) (hdD : d ≤ D) (hℓ1 : 1 ≤ ℓ)
    (hk_pos : 0 < k) (h4ℓ : 4 * ℓ ≤ d)
    (hF_min : ∀ v : Fin k, d ≤ F.degree v) (hF_max : ∀ v : Fin k, F.degree v ≤ Δ)
    (hJ₁_deg : ∀ w, J₁.degree w ≤ D) (hJ₀_deg : ∀ w, J₀.degree w ≤ D)
    (hα_le : 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ) ≤ 1 / 2)
    (hnodense : ∀ X Y : Finset (Fin N), X.card = ℓ → Y.card = ℓ → Disjoint X Y →
      ((∑ x ∈ X, (Y.filter (J₀.Adj x)).card : ℕ) : ℝ) < (ℓ : ℝ) ^ 2 / 4)
    (e₀ : J₀.edgeFinset) :
    let α : ℝ := 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ)
    let M_T : ℕ := Nat.floor (6 * α * (k : ℝ))
    let Cfg : Finset (Finset J₀.edgeFinset) :=
      (Finset.univ.filter (fun φ : F.Copy J₁ =>
        ((edgeImage φ \ J₀.edgeFinset).card : ℝ) < (F.edgeSet.ncard : ℝ) / 64)).image
        (ordJ0Edges F J₁ J₀)
    (Cfg.filter (fun E => e₀ ∈ E)).card ≤
      k * (D + 1) * (M_T * (4 * Δ) ^ M_T) * D ^ M_T * (4 * ℓ) ^ k := by
  classical
  dsimp only
  let α : ℝ := 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ)
  let M_T : ℕ := Nat.floor (6 * α * (k : ℝ))
  let w_end : Fin N := e₀.1.out.1
  have hw_end : w_end ∈ e₀.1 := by
    have h : s(e₀.1.out.1, e₀.1.out.2) = e₀.1 := Quot.out_eq e₀.1
    rw [← h]; exact Sym2.mem_mk_left _ _
  let Anchor : Finset (Fin k × Fin N) :=
    (Finset.univ : Finset (Fin k)) ×ˢ insert w_end (J₀.neighborFinset w_end)
  let Tset : Fin k → Finset (Finset (Fin k)) := fun t₀ =>
    Finset.univ.filter (fun T : Finset (Fin k) =>
      1 ≤ T.card ∧ T.card ≤ M_T ∧ t₀ ∈ T ∧ (inducedFin F T).Connected)
  let reconstruct : ∀ (T : Finset (Fin k)), (inducedFin F T).Copy J₁ →
      Finset (Fin k) → Finset (Fin k) → (Fin k → Fin ℓ) → Finset J₀.edgeFinset :=
    fun T ψ S Exc idx =>
      let ψ_ext : Fin k → Fin N := fun u =>
        if h : u ∈ T then ψ (invEmb T u h) else w_end
      let val : Fin k → Fin N := fun v =>
        if v ∈ T then ψ_ext v
        else ((candList F J₀ S ψ_ext v).sort (· ≤ ·)).getD (idx v).1 w_end
      Finset.univ.filter (fun e : J₀.edgeFinset =>
        ∃ u : Fin k, u ∉ Exc ∧ ∃ v : Fin k, v ∉ Exc ∧ F.Adj u v ∧ s(val u, val v) = e.1)
  let Params : Finset (Finset (Fin k) × (Finset (Fin k) × (Fin k → Fin ℓ))) :=
    (Finset.univ : Finset (Finset (Fin k))) ×ˢ
      ((Finset.univ : Finset (Finset (Fin k))) ×ˢ (Finset.univ : Finset (Fin k → Fin ℓ)))
  let BigSet : Finset (Finset J₀.edgeFinset) :=
    Anchor.biUnion fun aw =>
      (Tset aw.1).biUnion fun T =>
        (Finset.univ.filter (fun ψ : (inducedFin F T).Copy J₁ =>
          ∀ i : Fin T.card, T.orderEmbOfFin rfl i = aw.1 → ψ i = aw.2)).biUnion fun ψ =>
          Params.image (fun p => reconstruct T ψ p.1 p.2.1 p.2.2)
  -- Every `E ∈ Cfg.filter (e₀ ∈ ·)` belongs to `BigSet`
  have hsub : ((Finset.univ.filter (fun φ : F.Copy J₁ =>
      ((edgeImage φ \ J₀.edgeFinset).card : ℝ) < (F.edgeSet.ncard : ℝ) / 64)).image
      (ordJ0Edges F J₁ J₀)).filter (fun E => e₀ ∈ E) ⊆ BigSet := by
    intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hECfg, he₀E⟩
    rcases Finset.mem_image.mp hECfg with ⟨φ, _, rfl⟩
    let Exc := Finset.univ.filter (fun v : Fin k =>
      F.degree v < 8 * ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card)
    rcases exists_good_seed F J₁ J₀ hF_conn hd16 hdD hk_pos hF_min hJ₁_deg hJ₀_deg hα_le φ with
      ⟨T, S, hST, hT_ne, hT_conn, hT_card_r, hseed⟩
    have hT_card_le : T.card ≤ M_T := Nat.le_floor hT_card_r
    -- Find an ordinary role `u_end ∉ Exc` with `φ u_end = w_end`
    rcases (Finset.mem_filter.mp he₀E).2 with ⟨u₁, hu₁, u₂, hu₂, _, hpair⟩
    have hex_uend : ∃ u_end : Fin k, u_end ∉ Exc ∧ φ u_end = w_end := by
      rw [← hpair, Sym2.mem_iff] at hw_end
      rcases hw_end with h | h
      · exact ⟨u₁, hu₁, h.symm⟩
      · exact ⟨u₂, hu₂, h.symm⟩
    rcases hex_uend with ⟨u_end, hu_end_ord, hu_end_eq⟩
    -- Find anchor `(t₀, w₀) ∈ Anchor` with `t₀ ∈ T` and `φ t₀ = w₀`
    have hex_anchor : ∃ t₀ : Fin k, t₀ ∈ T ∧ φ t₀ ∈ insert w_end (J₀.neighborFinset w_end) := by
      by_cases huT : u_end ∈ T
      · exact ⟨u_end, huT, hu_end_eq ▸ Finset.mem_insert_self _ _⟩
      · rcases hseed u_end huT with ⟨hS_ne, hseed_u⟩
        have hord_deg : 8 * ((F.neighborFinset u_end).filter
            (fun u => ¬J₀.Adj (φ u_end) (φ u))).card ≤ F.degree u_end := by
          by_contra hlt
          push Not at hlt
          exact hu_end_ord (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have hmem_cand : φ u_end ∈ candList F J₀ S φ u_end :=
          candList_mem_of_ordinary F J₀ S φ u_end (by have := hF_min u_end; omega) hS_ne
            (hseed_u (φ u_end)) hord_deg
        have h34 : 3 * (S.filter (F.Adj u_end)).card ≤
            4 * ((S.filter (F.Adj u_end)).filter (fun u => J₀.Adj (φ u_end) (φ u))).card :=
          (Finset.mem_filter.mp hmem_cand).2
        have hpos : 0 <
            ((S.filter (F.Adj u_end)).filter (fun u => J₀.Adj (φ u_end) (φ u))).card := by
          have := hS_ne.card_pos; omega
        rcases Finset.card_pos.mp hpos with ⟨t₀, ht₀⟩
        rcases Finset.mem_filter.mp ht₀ with ⟨ht₀S, hadj⟩
        refine ⟨t₀, hST (Finset.mem_filter.mp ht₀S).1, Finset.mem_insert_of_mem ?_⟩
        rw [SimpleGraph.mem_neighborFinset, ← hu_end_eq]
        exact hadj
    rcases hex_anchor with ⟨t₀, ht₀T, hφt₀⟩
    -- Build restricted copy `ψ : (inducedFin F T).Copy J₁`
    let ψ : (inducedFin F T).Copy J₁ :=
      ⟨⟨fun i => φ (T.orderEmbOfFin rfl i), fun huv => φ.toHom.map_rel huv⟩,
        φ.injective.comp (T.orderEmbOfFin rfl).injective⟩
    let ψ_ext : Fin k → Fin N := fun u =>
      if h : u ∈ T then ψ (invEmb T u h) else w_end
    have hψ_ext_eq : ∀ u ∈ T, ψ_ext u = φ u := by
      intro u hu
      simp only [ψ_ext, dite_eq_left hu, ψ]
      change φ (T.orderEmbOfFin rfl (invEmb T u hu)) = φ u
      rw [orderEmbOfFin_invEmb]
    have hcand_eq : ∀ v : Fin k, candList F J₀ S ψ_ext v = candList F J₀ S φ v := by
      intro v
      unfold candList
      refine Finset.filter_congr fun x _ => ?_
      have hfeq : (S.filter (F.Adj v)).filter (fun u => J₀.Adj x (ψ_ext u)) =
          (S.filter (F.Adj v)).filter (fun u => J₀.Adj x (φ u)) :=
        Finset.filter_congr fun u hu => by rw [hψ_ext_eq u (hST (Finset.mem_filter.mp hu).1)]
      rw [hfeq]
    -- Build `idx : Fin k → Fin ℓ` for ordinary off-seed vertices
    let idx : Fin k → Fin ℓ := fun v =>
      let i := ((candList F J₀ S ψ_ext v).sort (· ≤ ·)).idxOf (φ v)
      if h : i < ℓ then ⟨i, h⟩ else ⟨0, hℓ1⟩
    have hrecon : reconstruct T ψ S Exc idx = ordJ0Edges F J₁ J₀ φ := by
      have hval_eq : ∀ v : Fin k, v ∉ Exc →
          (if v ∈ T then ψ_ext v
            else ((candList F J₀ S ψ_ext v).sort (· ≤ ·)).getD (idx v).1 w_end) = φ v := by
        intro v hv_ord
        by_cases hvT : v ∈ T
        · rw [ite_eq_left hvT]; exact hψ_ext_eq v hvT
        · rw [ite_eq_right hvT]
          rcases hseed v hvT with ⟨hS_ne, hseed_v⟩
          have hord_deg : 8 * ((F.neighborFinset v).filter
              (fun u => ¬J₀.Adj (φ v) (φ u))).card ≤ F.degree v := by
            by_contra hlt; push Not at hlt
            exact hv_ord (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hmem : φ v ∈ candList F J₀ S ψ_ext v := by
            rw [hcand_eq v]
            exact candList_mem_of_ordinary F J₀ S φ v (by have := hF_min v; omega) hS_ne
              (hseed_v (φ v)) hord_deg
          have hltℓ : (candList F J₀ S ψ_ext v).card < ℓ := by
            rw [hcand_eq v]
            exact candList_card_lt F J₀ S φ φ.injective v hℓ1 (h4ℓ.trans (hF_min v))
              hS_ne hseed_v hnodense
          have hmem_sort : φ v ∈ (candList F J₀ S ψ_ext v).sort (· ≤ ·) :=
            (Finset.mem_sort _).mpr hmem
          have hidx_lt_len : ((candList F J₀ S ψ_ext v).sort (· ≤ ·)).idxOf (φ v) <
              ((candList F J₀ S ψ_ext v).sort (· ≤ ·)).length :=
            List.idxOf_lt_length_of_mem hmem_sort
          have hidx_ltℓ : ((candList F J₀ S ψ_ext v).sort (· ≤ ·)).idxOf (φ v) < ℓ := by
            rw [Finset.length_sort] at hidx_lt_len; omega
          have hidx_val : (idx v).1 = ((candList F J₀ S ψ_ext v).sort (· ≤ ·)).idxOf (φ v) := by
            simp only [idx, dite_eq_left hidx_ltℓ]
          rw [hidx_val, List.getD_eq_getElem _ _ hidx_lt_len, List.getElem_idxOf]
      have hExc_iff : ∀ u : Fin k, u ∉ Exc ↔
          ¬F.degree u < 8 * ((F.neighborFinset u).filter (fun w => ¬J₀.Adj (φ u) (φ w))).card := by
        intro u; simp [Exc]
      ext e
      simp only [reconstruct, ordJ0Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, v, hv, huv, heq⟩
        exact ⟨u, (hExc_iff u).mp hu, v, (hExc_iff v).mp hv, huv,
          by rwa [hval_eq u hu, hval_eq v hv] at heq⟩
      · rintro ⟨u, hu, v, hv, huv, heq⟩
        have hu' : u ∉ Exc := (hExc_iff u).mpr hu
        have hv' : v ∉ Exc := (hExc_iff v).mpr hv
        exact ⟨u, hu', v, hv', huv, by rwa [hval_eq u hu', hval_eq v hv']⟩
    refine Finset.mem_biUnion.mpr ⟨(t₀, φ t₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hφt₀⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hT_ne.card_pos, hT_card_le, ht₀T, hT_conn⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
    · change φ (T.orderEmbOfFin rfl i) = φ t₀; rw [hi]
    · exact Finset.mem_image.mpr ⟨(S, (Exc, idx)), Finset.mem_univ _, hrecon⟩
  -- Bound `BigSet.card` layer by layer
  have hAnchor_card : Anchor.card ≤ k * (D + 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    refine Nat.mul_le_mul_left k ?_
    calc (insert w_end (J₀.neighborFinset w_end)).card
        ≤ (J₀.neighborFinset w_end).card + 1 := Finset.card_insert_le _ _
      _ = J₀.degree w_end + 1 := rfl
      _ ≤ D + 1 := Nat.add_le_add_right (hJ₀_deg w_end) 1
  have hTset_card : ∀ t₀ : Fin k, (Tset t₀).card ≤ M_T * (4 * Δ) ^ M_T := by
    intro t₀
    have hsubT : Tset t₀ ⊆ (Finset.Icc 1 M_T).biUnion (fun u =>
        Finset.univ.filter (fun T : Finset (Fin k) =>
          T.card = u ∧ t₀ ∈ T ∧ (inducedFin F T).Connected)) := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨_, h1, h2, h3, h4⟩
      exact Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_Icc.mpr ⟨h1, h2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h3, h4⟩⟩
    calc (Tset t₀).card
        ≤ ∑ u ∈ Finset.Icc 1 M_T, (Finset.univ.filter (fun T : Finset (Fin k) =>
            T.card = u ∧ t₀ ∈ T ∧ (inducedFin F T).Connected)).card :=
          (Finset.card_le_card hsubT).trans Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Finset.Icc 1 M_T, (4 * Δ) ^ (u - 1) := Finset.sum_le_sum fun u hu =>
          card_connected_finsets_containing_le F Δ hF_max t₀ u (Finset.mem_Icc.mp hu).1
      _ ≤ ∑ _u ∈ Finset.Icc 1 M_T, (4 * Δ) ^ M_T := Finset.sum_le_sum fun u hu => by
          have hΔ1 : 1 ≤ 4 * Δ := by
            have := hF_min ⟨0, hk_pos⟩; have := hF_max ⟨0, hk_pos⟩; omega
          exact Nat.pow_le_pow_right hΔ1 (by have := (Finset.mem_Icc.mp hu).2; omega)
      _ = M_T * (4 * Δ) ^ M_T := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
  have hParams_card : Params.card = (4 * ℓ) ^ k := by
    dsimp only [Params]
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc 2 ^ k * (2 ^ k * ℓ ^ k) = (2 * 2 * ℓ) ^ k := by rw [mul_pow, mul_pow]; ring
      _ = (4 * ℓ) ^ k := by norm_num
  have hinner_card : ∀ (aw : Fin k × Fin N), ∀ T ∈ Tset aw.1,
      ((Finset.univ.filter (fun ψ : (inducedFin F T).Copy J₁ =>
          ∀ i : Fin T.card, T.orderEmbOfFin rfl i = aw.1 → ψ i = aw.2)).biUnion fun ψ =>
        Params.image (fun p => reconstruct T ψ p.1 p.2.1 p.2.2)).card ≤ D ^ M_T * (4 * ℓ) ^ k := by
    intro aw T hT
    rcases Finset.mem_filter.mp hT with ⟨_, hT1, hTM, ht₀T, hTconn⟩
    let Ψset := Finset.univ.filter (fun ψ : (inducedFin F T).Copy J₁ =>
      ∀ i : Fin T.card, T.orderEmbOfFin rfl i = aw.1 → ψ i = aw.2)
    have hΨ_card : Ψset.card ≤ D ^ M_T := by
      rcases (Finset.range_orderEmbOfFin T rfl ▸ ht₀T : aw.1 ∈ Set.range (T.orderEmbOfFin rfl)) with
        ⟨i₀, hi₀⟩
      have hle : Ψset.card ≤ Nat.card { ψ : (inducedFin F T).Copy J₁ // ψ i₀ = aw.2 } := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_le_card fun ψ hψ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hψ).2 i₀ hi₀
      have hfix := card_copy_fixing_vertex_le (inducedFin F T) J₁ hTconn D hJ₁_deg i₀ aw.2
      exact (hle.trans hfix).trans (Nat.pow_le_pow_right (by omega : 1 ≤ D) (by omega))
    calc _ ≤ ∑ _ψ ∈ Ψset, (Params.image _).card := Finset.card_biUnion_le
      _ ≤ ∑ _ψ ∈ Ψset, (4 * ℓ) ^ k := Finset.sum_le_sum fun _ _ =>
          Finset.card_image_le.trans_eq hParams_card
      _ = Ψset.card * (4 * ℓ) ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D ^ M_T * (4 * ℓ) ^ k := Nat.mul_le_mul_right _ hΨ_card
  have hBig_le : BigSet.card ≤ k * (D + 1) * (M_T * (4 * Δ) ^ M_T) * D ^ M_T * (4 * ℓ) ^ k := by
    calc BigSet.card
        ≤ ∑ aw ∈ Anchor, ((Tset aw.1).biUnion fun T => _).card := Finset.card_biUnion_le
      _ ≤ ∑ aw ∈ Anchor, ∑ T ∈ Tset aw.1, (D ^ M_T * (4 * ℓ) ^ k) :=
          Finset.sum_le_sum fun aw _ => Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun T hT => hinner_card aw T hT)
      _ ≤ ∑ _aw ∈ Anchor, (M_T * (4 * Δ) ^ M_T) * (D ^ M_T * (4 * ℓ) ^ k) := by
          refine Finset.sum_le_sum fun aw _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hTset_card aw.1)
      _ = Anchor.card * ((M_T * (4 * Δ) ^ M_T) * (D ^ M_T * (4 * ℓ) ^ k)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (k * (D + 1)) * ((M_T * (4 * Δ) ^ M_T) * (D ^ M_T * (4 * ℓ) ^ k)) :=
          Nat.mul_le_mul_right _ hAnchor_card
      _ = k * (D + 1) * (M_T * (4 * Δ) ^ M_T) * D ^ M_T * (4 * ℓ) ^ k := by ring
  exact (Finset.card_le_card hsub).trans hBig_le

/-- Stage D (Residual LLL): under the anchored count bound `≤ exp(10 * k * log log d)`,
marking edges of `J₀` independently with `p₀ = 100 * log log d / d` yields a coloring `ω₀`
avoiding every residual configuration `ordJ0Edges φ` of few-block copies `φ : F.Copy J₁`,
while giving the conditional LLL upper bound on any target family `(R, T_ev)`. -/
private lemma stage_d_residual_lll {k N d D Δ ℓ : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₁ J₀ : SimpleGraph (Fin N)) [DecidableRel J₁.Adj] [DecidableRel J₀.Adj]
    (hF_conn : F.Connected) (hd16 : 16 ≤ d) (hdD : d ≤ D) (hℓ1 : 1 ≤ ℓ)
    (hk_ge : d + 1 ≤ k) (ha_ge : d * k ≤ 2 * F.edgeSet.ncard) (h4ℓ : 4 * ℓ ≤ d)
    (hF_min : ∀ v : Fin k, d ≤ F.degree v) (hF_max : ∀ v : Fin k, F.degree v ≤ Δ)
    (hJ₁_deg : ∀ w, J₁.degree w ≤ D) (hJ₀_deg : ∀ w, J₀.degree w ≤ D)
    (hloglogd : 2 ≤ Real.log (Real.log (d : ℝ)))
    (hα_le : 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ) ≤ 1 / 2)
    (hp0_le : 100 * Real.log (Real.log (d : ℝ)) / (d : ℝ) ≤ 1 / 2)
    (hcnt_exp :
      let α : ℝ := 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ)
      let M_T : ℕ := Nat.floor (6 * α * (k : ℝ))
      ((k * (D + 1) * (M_T * (4 * Δ) ^ M_T) * D ^ M_T * (4 * ℓ) ^ k : ℕ) : ℝ) ≤
        Real.exp (10 * (k : ℝ) * Real.log (Real.log (d : ℝ))))
    (hnodense : ∀ X Y : Finset (Fin N), X.card = ℓ → Y.card = ℓ → Disjoint X Y →
      ((∑ x ∈ X, (Y.filter (J₀.Adj x)).card : ℕ) : ℝ) < (ℓ : ℝ) ^ 2 / 4)
    {β : Type*} [DecidableEq β] (R : Finset β) (T_ev : β → Finset J₀.edgeFinset) :
    let p₀ : ℝ := 100 * Real.log (Real.log (d : ℝ)) / (d : ℝ)
    let q₀ : ℝ := Real.exp (-((k : ℝ) * Real.log (Real.log (d : ℝ))))
    ∃ ω₀ : J₀.edgeFinset → Bool,
      (∀ φ : F.Copy J₁,
        ((edgeImage φ \ J₀.edgeFinset).card : ℝ) < (F.edgeSet.ncard : ℝ) / 64 →
        ∃ e : J₀.edgeFinset, e.1 ∈ edgeImage φ ∧ ω₀ e = true) ∧
      ∑ r ∈ R, (if ∀ e ∈ T_ev r, ω₀ e = true then (1 : ℝ) else 0) ≤
        ∑ r ∈ R, (1 : ℝ) * p₀ ^ (T_ev r).card * Real.exp (2 * q₀ * ((T_ev r).card : ℝ)) := by
  classical
  dsimp only
  let a := F.edgeSet.ncard
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : 0 < k := by omega
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hloglogd_pos : 0 < Real.log (Real.log (d : ℝ)) := by linarith only [hloglogd]
  let p₀ : ℝ := 100 * Real.log (Real.log (d : ℝ)) / (d : ℝ)
  have hp0_pos : 0 < p₀ := by dsimp [p₀]; positivity
  let q₀ : ℝ := Real.exp (-((k : ℝ) * Real.log (Real.log (d : ℝ))))
  have hq0_nn : 0 ≤ q₀ := (Real.exp_pos _).le
  have hq0_half : q₀ ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ (k : ℝ) * Real.log (Real.log (d : ℝ)) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith only [hk1, hloglogd]
    calc q₀ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith only [h1])
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 2)]
          have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [hsq]; nlinarith only [h2]
  let Cfg : Finset (Finset J₀.edgeFinset) :=
    (Finset.univ.filter (fun φ : F.Copy J₁ =>
      ((edgeImage φ \ J₀.edgeFinset).card : ℝ) < (a : ℝ) / 64)).image
      (ordJ0Edges F J₁ J₀)
  let S_ev : Cfg → Finset J₀.edgeFinset := fun E => E.1
  have hS_ge : ∀ E : Cfg, (a : ℝ) / 2 ≤ ((S_ev E).card : ℝ) := by
    intro E
    rcases Finset.mem_image.mp E.2 with ⟨φ, hφ, hEeq⟩
    dsimp only [S_ev]
    rw [← hEeq]
    exact ordJ0Edges_card_ge F J₁ J₀ φ (Finset.mem_filter.mp hφ).2
  let x₀ : ℝ := Real.exp (-(p₀ * (a : ℝ) / 4))
  have hx0_pos : 0 < x₀ := Real.exp_pos _
  have hpa_ge : 11 * (k : ℝ) * Real.log (Real.log (d : ℝ)) ≤ p₀ * (a : ℝ) / 4 := by
    have har : (d : ℝ) * (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_ge
    dsimp [p₀]
    have h1 : 11 * Real.log (Real.log (d : ℝ)) * ((d : ℝ) * (k : ℝ)) ≤
        11 * Real.log (Real.log (d : ℝ)) * (2 * (a : ℝ)) :=
      mul_le_mul_of_nonneg_left har (by positivity)
    have hla : 0 ≤ Real.log (Real.log (d : ℝ)) * (a : ℝ) := by positivity
    have h2 : 11 * (k : ℝ) * Real.log (Real.log (d : ℝ)) * (d : ℝ) ≤
        100 * Real.log (Real.log (d : ℝ)) * (a : ℝ) / 4 := by linarith only [h1, hla]
    have hdiv := (le_div_iff₀ hd_pos).mpr h2
    have hrew : 100 * Real.log (Real.log (d : ℝ)) / (d : ℝ) * (a : ℝ) / 4 =
        100 * Real.log (Real.log (d : ℝ)) * (a : ℝ) / 4 / (d : ℝ) := by ring
    linarith only [hdiv, hrew]
  have hx0_le : x₀ ≤ Real.exp (-(11 * (k : ℝ) * Real.log (Real.log (d : ℝ)))) :=
    Real.exp_le_exp.mpr (by linarith only [hpa_ge])
  have hx0_lt1 : x₀ < 1 := by
    have hpos : 0 < 11 * (k : ℝ) * Real.log (Real.log (d : ℝ)) := by positivity
    exact Real.exp_lt_one_iff.mpr (by linarith only [hpos, hpa_ge])
  have hvar : ∀ e₀ : J₀.edgeFinset,
      ∑ _E ∈ Finset.univ.filter (fun E : Cfg => e₀ ∈ S_ev E), x₀ ≤ q₀ := by
    intro e₀
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : (Finset.univ.filter (fun E : Cfg => e₀ ∈ S_ev E)).card =
        (Cfg.filter (fun E => e₀ ∈ E)).card := by
      refine Finset.card_bij (fun E _ => E.1) ?_ ?_ ?_
      · intro E hE; exact Finset.mem_filter.mpr ⟨E.2, (Finset.mem_filter.mp hE).2⟩
      · intro E₁ _ E₂ _ h; exact Subtype.ext h
      · intro E hE
        rcases Finset.mem_filter.mp hE with ⟨hEC, he₀⟩
        exact ⟨⟨E, hEC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩, rfl⟩
    have hcnt := card_ordJ0Edges_through_edge_le F J₁ J₀ hF_conn hd16 hdD hℓ1 hk_pos h4ℓ
      hF_min hF_max hJ₁_deg hJ₀_deg hα_le hnodense e₀
    have hcnt_r : ((Finset.univ.filter (fun E : Cfg => e₀ ∈ S_ev E)).card : ℝ) ≤
        Real.exp (10 * (k : ℝ) * Real.log (Real.log (d : ℝ))) := by
      rw [hcard_eq]
      exact (Nat.cast_le.mpr hcnt).trans hcnt_exp
    calc ((Finset.univ.filter (fun E : Cfg => e₀ ∈ S_ev E)).card : ℝ) * x₀
        ≤ Real.exp (10 * (k : ℝ) * Real.log (Real.log (d : ℝ))) *
            Real.exp (-(11 * (k : ℝ) * Real.log (Real.log (d : ℝ)))) :=
          mul_le_mul hcnt_r hx0_le hx0_pos.le (Real.exp_pos _).le
      _ = q₀ := by dsimp [q₀]; rw [← Real.exp_add]; congr 1; ring
  have h4q_le_p : 4 * q₀ ≤ p₀ := by
    have hkd : (d : ℝ) ≤ (k : ℝ) * Real.log (Real.log (d : ℝ)) := by
      have hk_ge_d : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : d ≤ k)
      nlinarith only [hk_ge_d, hloglogd]
    have hq_inv : q₀ ≤ (d : ℝ)⁻¹ := by
      calc q₀ ≤ Real.exp (-(d : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hkd])
        _ = (Real.exp (d : ℝ))⁻¹ := Real.exp_neg (d : ℝ)
        _ ≤ (d : ℝ)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) hd_pos).mpr
            (by linarith only [Real.add_one_le_exp (d : ℝ)])
    dsimp [p₀]
    rw [le_div_iff₀ hd_pos]
    have hmul : 4 * q₀ * (d : ℝ) ≤ 4 := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq_inv (by norm_num : (0 : ℝ) ≤ 4))
        hd_pos.le
      have h2 : 4 * (d : ℝ)⁻¹ * (d : ℝ) = 4 := by field_simp [hd_pos.ne']
      linarith only [h1, h2]
    linarith only [hmul, hloglogd]
  have hprob_lll : ∀ E : Cfg,
      (1 - p₀) ^ (S_ev E).card ≤ x₀ * Real.exp (-(2 * q₀ * ((S_ev E).card : ℝ))) := by
    intro E
    have hge := hS_ge E
    calc (1 - p₀) ^ (S_ev E).card
        ≤ (Real.exp (-p₀)) ^ (S_ev E).card :=
          pow_le_pow_left₀ (by linarith only [hp0_le]) (one_sub_le_exp_neg p₀) _
      _ = Real.exp (-(p₀ * ((S_ev E).card : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (-(p₀ * ((S_ev E).card : ℝ) / 2)) *
            Real.exp (-(p₀ * ((S_ev E).card : ℝ) / 2)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ x₀ * Real.exp (-(2 * q₀ * ((S_ev E).card : ℝ))) := by
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le hx0_pos.le
          · have h1 := mul_le_mul_of_nonneg_left hge hp0_pos.le
            linarith only [h1]
          · have h2q : 2 * q₀ ≤ p₀ / 2 := by linarith only [h4q_le_p]
            have h2 := mul_le_mul_of_nonneg_right h2q (Nat.cast_nonneg (S_ev E).card)
            linarith only [h2]
  rcases exists_bernoulli_red_avoiding_le p₀ hp0_pos.le (by linarith only [hp0_le]) S_ev
      (fun _ => x₀) (fun _ => hx0_pos) (fun _ => hx0_lt1) q₀ hq0_nn hq0_half hvar hprob_lll
      R (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) T_ev with ⟨ω₀, hAvoid, hBlue⟩
  refine ⟨ω₀, ?_, hBlue⟩
  intro φ hfew
  have hmemCfg : ordJ0Edges F J₁ J₀ φ ∈ Cfg :=
    Finset.mem_image.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfew⟩, rfl⟩
  rcases hAvoid ⟨ordJ0Edges F J₁ J₀ φ, hmemCfg⟩ with ⟨e, heS, hωe⟩
  rcases (Finset.mem_filter.mp heS).2 with ⟨u, _, v, _, huv, heq⟩
  refine ⟨e, ?_, hωe⟩
  exact Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, heq⟩

/- ### Part 6E: Section 6 Assembly (Propositions 6.1 & 6.2 and Refined Class Diversity) -/

/-- Lost-edge bound for `pruneHighHighGraph H₁ P` with respect to a copy `φ : G.Copy H`
where `H₁ ≤ H`: every edge of `φ` present in `H₁` but dropped by `pruneHighHighGraph H₁ P`
has both endpoints of `H₁`-degree `> P`. -/
private lemma pruneHighHighGraph_lost_edges_of_copy_le {n N P : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H H₁ : SimpleGraph (Fin N)) [DecidableRel H.Adj] [DecidableRel H₁.Adj]
    [DecidableRel (pruneHighHighGraph H₁ P).Adj]
    (hH₁H : H₁ ≤ H) (s : ℝ) (hs : 0 ≤ s)
    (hdens : ∀ U : Finset (Fin n), ((inducedFin G U).edgeSet.ncard : ℝ) ≤ s * (U.card : ℝ))
    (hP : 0 < P) (φ : G.Copy H) :
    ((G.edgeFinset.filter (fun e =>
        Sym2.map φ e ∈ H₁.edgeFinset ∧
        Sym2.map φ e ∉ (pruneHighHighGraph H₁ P).edgeFinset)).card : ℝ) ≤
      s * (2 * (H.edgeSet.ncard : ℝ) / (P : ℝ)) := by
  classical
  let Vhi : Finset (Fin N) := Finset.univ.filter (fun w => P < H₁.degree w)
  have hH₁_edge_le : H₁.edgeSet.ncard ≤ H.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet, SimpleGraph.edgeSet]
    exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hH₁H) (Set.toFinite _)
  have hVhi : P * Vhi.card ≤ 2 * H.edgeSet.ncard := by
    have h1 : P * Vhi.card ≤ 2 * H₁.edgeSet.ncard := by
      rw [two_mul_edgeSet_ncard_eq_sum_degree H₁]
      calc P * Vhi.card = ∑ _w ∈ Vhi, P := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ Vhi, H₁.degree w :=
            Finset.sum_le_sum fun w hw => Nat.le_of_lt (Finset.mem_filter.mp hw).2
        _ ≤ ∑ w : Fin N, H₁.degree w :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  let Uhi : Finset (Fin n) := Finset.univ.filter (fun v => φ v ∈ Vhi)
  have hUhi_le : Uhi.card ≤ Vhi.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact φ.injective h
  let Lost := G.edgeFinset.filter (fun e =>
    Sym2.map φ e ∈ H₁.edgeFinset ∧ Sym2.map φ e ∉ (pruneHighHighGraph H₁ P).edgeFinset)
  have hLost_le : Lost.card ≤ (inducedFin G Uhi).edgeSet.ncard := by
    rw [inducedFin_edgeSet_ncard G Uhi]
    refine Finset.card_le_card fun e he => ?_
    rcases Finset.mem_filter.mp he with ⟨heG, heH₁, hnot⟩
    refine Finset.mem_filter.mpr ⟨heG, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      intro x hx
      rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset] at heH₁
      have hboth : P < H₁.degree (φ u) ∧ P < H₁.degree (φ v) := by
        by_contra h
        rw [not_and_or, not_lt, not_lt] at h
        apply hnot
        rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        exact ⟨heH₁, h⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩⟩
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hVhi_r : (Vhi.card : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (P : ℝ) := by
    rw [le_div_iff₀ hPpos]
    have hnat : Vhi.card * P ≤ 2 * H.edgeSet.ncard := by rwa [mul_comm]
    exact_mod_cast hnat
  calc (Lost.card : ℝ)
      ≤ ((inducedFin G Uhi).edgeSet.ncard : ℝ) := by exact_mod_cast hLost_le
    _ ≤ s * (Uhi.card : ℝ) := hdens Uhi
    _ ≤ s * (Vhi.card : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hUhi_le) hs
    _ ≤ s * (2 * (H.edgeSet.ncard : ℝ) / (P : ℝ)) := mul_le_mul_of_nonneg_left hVhi_r hs

/-- Common coloring constructor for Propositions 6.1 and 6.2: color an edge of `J₁` red iff it
lies in no marked block (`ω_K b = true`) and is not marked blue in the residual graph `J₀`
(`ω₀ e = true`). -/
private lemma exists_block_residual_coloring {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H J₁ J₀ : SimpleGraph (Fin N)) [DecidableRel H.Adj] [DecidableRel J₁.Adj] [DecidableRel J₀.Adj]
    (ℬ : Finset (Finset (Sym2 (Fin N))))
    (hℬ_disj : (ℬ : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id)
    (hJ₁H : J₁ ≤ H) (hJ₀_eq : J₀.edgeFinset = J₁.edgeFinset \ ℬ.biUnion id)
    (C₀ : Finset (Fin n)) (ω_K : ℬ → Bool) (ω₀ : J₀.edgeFinset → Bool)
    (hBlockHit : ∀ φ : (inducedFin G C₀).Copy J₁,
      ((inducedFin G C₀).edgeSet.ncard : ℝ) / 64 ≤ ((edgeImage φ ∩ ℬ.biUnion id).card : ℝ) →
      ∃ b : ℬ, (edgeImage φ ∩ b.1).Nonempty ∧ ω_K b = true)
    (hResHit : ∀ φ : (inducedFin G C₀).Copy J₁,
      ((edgeImage φ \ J₀.edgeFinset).card : ℝ) < ((inducedFin G C₀).edgeSet.ncard : ℝ) / 64 →
      ∃ e : J₀.edgeFinset, e.1 ∈ edgeImage φ ∧ ω₀ e = true)
    (hNoBlue : ∀ φ : G.Copy H,
      (∀ e ∈ edgeImage φ,
        e ∉ J₁.edgeFinset ∨
        (∃ b : ℬ, e ∈ b.1 ∧ ω_K b = true) ∨
        (∃ h : e ∈ J₀.edgeFinset, ω₀ ⟨e, h⟩ = true)) → False) :
    ∃ R : SimpleGraph (Fin N), R ≤ H ∧ ¬(G ⊑ R) ∧ ¬(G ⊑ H \ R) := by
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v =>
        s(u, v) ∈ J₁.edgeFinset ∧
        (∀ b : ℬ, s(u, v) ∈ b.1 → ω_K b = false) ∧
        (∀ h : s(u, v) ∈ J₀.edgeFinset, ω₀ ⟨s(u, v), h⟩ = false)
      symm := ⟨fun u v ⟨h1, h2, h3⟩ =>
        ⟨by rwa [Sym2.eq_swap],
         fun b hb => h2 b (by rwa [Sym2.eq_swap] at hb),
         fun h => by
           have h' : s(u, v) ∈ J₀.edgeFinset := by rwa [Sym2.eq_swap] at h
           convert h3 h' using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
      loopless := ⟨fun u ⟨h, _, _⟩ => J₁.loopless.irrefl u (SimpleGraph.mem_edgeFinset.mp h)⟩ }
  have hRJ₁ : R ≤ J₁ := fun u v ⟨h, _, _⟩ => SimpleGraph.mem_edgeFinset.mp h
  have hRH : R ≤ H := hRJ₁.trans hJ₁H
  refine ⟨R, hRH, ?_, ?_⟩
  · -- No red copy `G ⊑ R`
    rintro ⟨φ⟩
    let φJ₁ : G.Copy J₁ := ⟨⟨φ, fun huv => hRJ₁ (φ.toHom.map_rel huv)⟩, φ.injective⟩
    let φF : (inducedFin G C₀).Copy J₁ := φJ₁.comp (inducedFin_isContained G C₀).some
    have hR_img : ∀ e ∈ edgeImage φF,
        e ∈ J₁.edgeFinset ∧
        (∀ b : ℬ, e ∈ b.1 → ω_K b = false) ∧
        (∀ h : e ∈ J₀.edgeFinset, ω₀ ⟨e, h⟩ = false) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨ef, hefF, rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at hefF
      induction ef using Sym2.ind with
      | _ u v =>
        have huv : G.Adj ((inducedFin_isContained G C₀).some u)
            ((inducedFin_isContained G C₀).some v) :=
          (inducedFin_isContained G C₀).some.toHom.map_rel hefF
        exact φ.toHom.map_rel huv
    by_cases hheavy :
        ((inducedFin G C₀).edgeSet.ncard : ℝ) / 64 ≤ ((edgeImage φF ∩ ℬ.biUnion id).card : ℝ)
    · rcases hBlockHit φF hheavy with ⟨b, ⟨e, he⟩, hωb⟩
      rcases Finset.mem_inter.mp he with ⟨heImg, heb⟩
      have hf := (hR_img e heImg).2.1 b heb
      rw [hωb] at hf; exact Bool.noConfusion hf
    · push Not at hheavy
      have hsub : edgeImage φF \ J₀.edgeFinset ⊆ edgeImage φF ∩ ℬ.biUnion id := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heImg, heNotJ₀⟩
        refine Finset.mem_inter.mpr ⟨heImg, ?_⟩
        by_contra hnotB
        exact heNotJ₀ (hJ₀_eq ▸ Finset.mem_sdiff.mpr ⟨(hR_img e heImg).1, hnotB⟩)
      have hfew : ((edgeImage φF \ J₀.edgeFinset).card : ℝ) <
          ((inducedFin G C₀).edgeSet.ncard : ℝ) / 64 :=
        lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub)) hheavy
      rcases hResHit φF hfew with ⟨e, heImg, hωe⟩
      have hf := (hR_img e.1 heImg).2.2 e.2
      rw [hωe] at hf; exact Bool.noConfusion hf
  · -- No blue copy `G ⊑ H \ R`
    rintro ⟨φ⟩
    let φH : G.Copy H := ⟨⟨φ, fun huv => (φ.toHom.map_rel huv).1⟩, φ.injective⟩
    refine hNoBlue φH fun e he => ?_
    rcases Finset.mem_image.mp he with ⟨eg, heg, rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at heg
    induction eg using Sym2.ind with
    | _ u v =>
      have hnotR : ¬R.Adj (φ u) (φ v) := (φ.toHom.map_rel heg).2
      change s(φ u, φ v) ∉ J₁.edgeFinset ∨
        (∃ b : ℬ, s(φ u, φ v) ∈ b.1 ∧ ω_K b = true) ∨
        (∃ h : s(φ u, φ v) ∈ J₀.edgeFinset, ω₀ ⟨s(φ u, φ v), h⟩ = true)
      by_cases hJ₁ : s(φ u, φ v) ∈ J₁.edgeFinset
      · by_cases hB : ∃ b : ℬ, s(φ u, φ v) ∈ b.1
        · rcases hB with ⟨b, hb⟩
          cases hω : ω_K b
          · exfalso
            apply hnotR
            refine ⟨hJ₁, fun b' hb' => ?_, fun hJ₀ => ?_⟩
            · by_cases hbb' : b' = b
              · rwa [hbb']
              · have hdisj := hℬ_disj b.2 b'.2 (fun h => hbb' (Subtype.ext h.symm))
                exact absurd hb' (Finset.disjoint_left.mp hdisj hb)
            · rw [hJ₀_eq] at hJ₀
              exact False.elim
                ((Finset.mem_sdiff.mp hJ₀).2 (Finset.mem_biUnion.mpr ⟨b.1, b.2, hb⟩))
          · exact Or.inr (Or.inl ⟨b, hb, hω⟩)
        · have hJ₀ : s(φ u, φ v) ∈ J₀.edgeFinset := by
            rw [hJ₀_eq]
            refine Finset.mem_sdiff.mpr ⟨hJ₁, fun hmem => ?_⟩
            rcases Finset.mem_biUnion.mp hmem with ⟨b, hbℬ, hb⟩
            exact hB ⟨⟨b, hbℬ⟩, hb⟩
          cases hω : ω₀ ⟨s(φ u, φ v), hJ₀⟩
          · exfalso
            apply hnotR
            refine ⟨hJ₁, fun b hb => absurd ⟨b, hb⟩ hB, fun h' => ?_⟩
            simpa using hω
          · exact Or.inr (Or.inr ⟨hJ₀, hω⟩)
      · exact Or.inl hJ₁

/-- Analytic Stage B ratio inequality: bounds the bad-copy double-counting factor so that
`BadEdges.card ≤ η * e`. -/
private lemma stage_b_ratio_le_eta {d k a D P ℓ m e : ℕ} {A M K₀ Λ η s_G Fcard : ℝ}
    (hA : 1 ≤ A) (_hM : 1 ≤ M) (hK₀ : 0 ≤ K₀) (hd16 : 16 ≤ d)
    (hk_ge : d + 1 ≤ k) (ha_ge : d * k ≤ 2 * a) (ha1536 : 1536 ≤ a)
    (he_pos : 0 < e) (hm_le : (m : ℝ) ≤ Λ * (e : ℝ))
    (hΛ_lo : (1 / 10000 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ)) ≤ Λ)
    (hΛ_hi : Λ ≤ M * (d : ℝ)) (hη_lo : (Real.log (d : ℝ)) ^ (-2 : ℝ) ≤ η) (hη_hi : η ≤ 1 / 16)
    (_hℓ1 : 1 ≤ ℓ) (hℓ_hi : (ℓ : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 6)
    (hD_pos : 0 < D) (h4D_le : (4 * (D : ℝ)) ≤ (d : ℝ) ^ (A + 3))
    (hsG_pos : 0 < s_G) (hsG_hi : s_G ≤ 10000 * M * (A + 1) * (d : ℝ) * Real.log (d : ℝ))
    (ha_sG : (a : ℝ) ≤ s_G * (k : ℝ))
    (hP_lo : 2 * Λ * s_G / η ≤ (P : ℝ)) (hP_hi : (P : ℝ) ≤ 3 * Λ * s_G / η)
    (hF_lo : Real.exp ((a : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - K₀)) ≤ Fcard)
    (hlogd_ge4 : 4 ≤ Real.log (d : ℝ))
    (hloglogd_ge2 : 2 ≤ Real.log (Real.log (d : ℝ)))
    (hMlog2_le : M * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) ^ (2 : ℕ))
    (hA3log_le : 2 * (A + 3) * Real.log (d : ℝ) ≤ (d : ℝ))
    (h2000log13_le : 2000 * (Real.log (d : ℝ)) ^ 13 ≤ (d : ℝ))
    (hlogd_big : 8000 * Real.log (Real.log (d : ℝ)) +
      2000 * (12 + Real.log (60000 * M ^ 2 * (A + 1)) + K₀) ≤ Real.log (d : ℝ)) :
    (m : ℝ) * ((4 * D) ^ (k - 1) : ℝ) *
      ((5000 : ℝ) ^ a * (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a *
        ((a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)) ^ (a / 768)) ≤
      η * (e : ℝ) * Fcard := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith only [hlogd_ge4]
  have hloglogd_pos : 0 < Real.log (Real.log (d : ℝ)) := by linarith only [hloglogd_ge2]
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogd_pos _) hη_lo
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ_lo
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (by positivity) hP_lo
  have hka_le : (k : ℝ) / (a : ℝ) ≤ 2 / (d : ℝ) := by
    rw [div_le_div_iff₀ ha_r hd_pos]
    have har : (d : ℝ) * (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_ge
    linarith only [har]
  -- Factor 1: `Λ / η ≤ exp(a)`
  have hfac1 : Λ / η ≤ Real.exp (a : ℝ) := by
    have hη_inv : η⁻¹ ≤ (Real.log (d : ℝ)) ^ (2 : ℕ) := by
      have h1 : ((Real.log (d : ℝ)) ^ (2 : ℕ))⁻¹ = (Real.log (d : ℝ)) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hlogd_pos.le, Real.rpow_two]
      rw [← inv_inv ((Real.log (d : ℝ)) ^ (2 : ℕ)), h1]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlogd_pos _) hη_lo
    have hΛη : Λ / η ≤ (d : ℝ) ^ (3 : ℕ) := by
      rw [div_eq_mul_inv]
      calc Λ * η⁻¹ ≤ (M * (d : ℝ)) * (Real.log (d : ℝ)) ^ (2 : ℕ) :=
            mul_le_mul hΛ_hi hη_inv (inv_nonneg.mpr hη_pos.le) (by positivity)
        _ = (d : ℝ) * (M * (Real.log (d : ℝ)) ^ (2 : ℕ)) := by ring
        _ ≤ (d : ℝ) * (d : ℝ) ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hMlog2_le hd_pos.le
        _ = (d : ℝ) ^ (3 : ℕ) := by ring
    have h3log : 3 * Real.log (d : ℝ) ≤ (a : ℝ) := by
      have h3le : 3 * Real.log (d : ℝ) ≤ (d : ℝ) := by nlinarith only [hA, hA3log_le, hlogd_pos]
      have hd_a : (d : ℝ) ≤ (a : ℝ) := by
        have har : (d : ℝ) * (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_ge
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        nlinarith only [har, hk2, hd_pos]
      linarith only [h3le, hd_a]
    calc Λ / η ≤ (d : ℝ) ^ (3 : ℕ) := hΛη
      _ = Real.exp (3 * Real.log (d : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd_pos]; congr 1; push_cast; ring
      _ ≤ Real.exp (a : ℝ) := Real.exp_le_exp.mpr h3log
  -- Factor 2: `(4 * D)^(k - 1) ≤ exp(a)`
  have hfac2 : ((4 * D) ^ (k - 1) : ℝ) ≤ Real.exp (a : ℝ) := by
    have h4D1 : (1 : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * D)
    have hpow : ((4 * D) ^ (k - 1) : ℝ) ≤ ((d : ℝ) ^ (A + 3)) ^ k := by
      calc ((4 * D) ^ (k - 1) : ℝ)
          ≤ (4 * (D : ℝ)) ^ k := pow_le_pow_right₀ h4D1 (Nat.sub_le k 1)
        _ ≤ ((d : ℝ) ^ (A + 3)) ^ k := pow_le_pow_left₀ (by positivity) h4D_le k
    have hexp_k : ((d : ℝ) ^ (A + 3)) ^ k = Real.exp ((k : ℝ) * ((A + 3) * Real.log (d : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, Real.rpow_def_of_pos hd_pos]
      congr 1; ring
    have hle_a : (k : ℝ) * ((A + 3) * Real.log (d : ℝ)) ≤ (a : ℝ) := by
      have har : (d : ℝ) * (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_ge
      have h1 : (k : ℝ) * (2 * (A + 3) * Real.log (d : ℝ)) ≤ (k : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hA3log_le hk_r.le
      linarith only [h1, har]
    exact hpow.trans (hexp_k ▸ Real.exp_le_exp.mpr hle_a)
  -- Factor 3: `5000^a ≤ exp(9 * a)`
  have hfac3 : (5000 : ℝ) ^ a ≤ Real.exp (9 * (a : ℝ)) := by
    have h5000 : (5000 : ℝ) ≤ Real.exp 9 := by
      have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h9]
      calc (5000 : ℝ) ≤ (2.7 : ℝ) ^ 9 := by norm_num
        _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) he1 9
    calc (5000 : ℝ) ^ a ≤ (Real.exp 9) ^ a := pow_le_pow_left₀ (by norm_num) h5000 a
      _ = Real.exp (9 * (a : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  -- Factor 4: `((P * k) / a)^a ≤ exp(a * (log C_P + log d + 3 * log log d))`
  let C_P : ℝ := 60000 * M ^ 2 * (A + 1)
  have hCP_pos : 0 < C_P := by dsimp [C_P]; positivity
  have hfac4 : (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a ≤
      Real.exp ((a : ℝ) * (Real.log C_P + Real.log (d : ℝ) +
        3 * Real.log (Real.log (d : ℝ)))) := by
    have hη_inv : η⁻¹ ≤ (Real.log (d : ℝ)) ^ (2 : ℕ) := by
      have h1 : ((Real.log (d : ℝ)) ^ (2 : ℕ))⁻¹ = (Real.log (d : ℝ)) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hlogd_pos.le, Real.rpow_two]
      rw [← inv_inv ((Real.log (d : ℝ)) ^ (2 : ℕ)), h1]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlogd_pos _) hη_lo
    have hP_ub : (P : ℝ) ≤ 30000 * M ^ 2 * (A + 1) * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ 3 := by
      calc (P : ℝ) ≤ 3 * Λ * s_G / η := hP_hi
        _ = 3 * Λ * s_G * η⁻¹ := div_eq_mul_inv _ _
        _ ≤ 3 * (M * (d : ℝ)) * (10000 * M * (A + 1) * (d : ℝ) * Real.log (d : ℝ)) *
              (Real.log (d : ℝ)) ^ (2 : ℕ) := by
            refine mul_le_mul ?_ hη_inv (inv_nonneg.mpr hη_pos.le) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hΛ_hi (by norm_num)) hsG_hi
              hsG_pos.le (by positivity)
        _ = 30000 * M ^ 2 * (A + 1) * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ 3 := by ring
    have hPka_ub : (((P * k : ℕ) : ℝ) / (a : ℝ)) ≤ C_P * (d : ℝ) * (Real.log (d : ℝ)) ^ 3 := by
      rw [Nat.cast_mul, mul_div_assoc]
      calc (P : ℝ) * ((k : ℝ) / (a : ℝ))
          ≤ (30000 * M ^ 2 * (A + 1) * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ 3) * (2 / (d : ℝ)) :=
            mul_le_mul hP_ub hka_le (by positivity) (by positivity)
        _ = C_P * (d : ℝ) * (Real.log (d : ℝ)) ^ 3 := by
            dsimp [C_P]; field_simp [hd_pos.ne']; ring
    have hlog_ub : Real.log (C_P * (d : ℝ) * (Real.log (d : ℝ)) ^ 3) =
        Real.log C_P + Real.log (d : ℝ) + 3 * Real.log (Real.log (d : ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul hCP_pos.ne' hd_pos.ne', Real.log_pow]
      push_cast; ring
    calc (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a
        ≤ (C_P * (d : ℝ) * (Real.log (d : ℝ)) ^ 3) ^ a :=
          pow_le_pow_left₀ (by positivity) hPka_ub a
      _ = Real.exp ((a : ℝ) * Real.log (C_P * (d : ℝ) * (Real.log (d : ℝ)) ^ 3)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; ring_nf
      _ = Real.exp ((a : ℝ) * (Real.log C_P + Real.log (d : ℝ) +
            3 * Real.log (Real.log (d : ℝ)))) := by rw [hlog_ub]
  -- Factor 5: `(a * ℓ^2 / (P * k))^(a / 768) ≤ exp(a / 1536 * (log 2000 + 13 log log d - log d))`
  have hfac5 : ((a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)) ^ (a / 768) ≤
      Real.exp (((a : ℝ) / 1536) * (Real.log 2000 + 13 * Real.log (Real.log (d : ℝ)) -
        Real.log (d : ℝ))) := by
    have hPka_lo : (1 / 500 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ)) ≤
        ((P * k : ℕ) : ℝ) / (a : ℝ) := by
      rw [Nat.cast_mul, le_div_iff₀ ha_r]
      have h1 : 32 * Λ * s_G ≤ (P : ℝ) := by
        have hηinv : (16 : ℝ) ≤ η⁻¹ := by
          rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 16) hη_pos]; linarith only [hη_hi]
        calc 32 * Λ * s_G = 2 * Λ * s_G * 16 := by ring
          _ ≤ 2 * Λ * s_G * η⁻¹ := mul_le_mul_of_nonneg_left hηinv (by positivity)
          _ = 2 * Λ * s_G / η := (div_eq_mul_inv _ _).symm
          _ ≤ (P : ℝ) := hP_lo
      have h2 : (1 / 500 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ)) * s_G ≤ (P : ℝ) := by
        have h32 : (1 / 500 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ)) ≤ 32 * Λ := by
          have hmul := mul_le_mul_of_nonneg_left hΛ_lo (by norm_num : (0 : ℝ) ≤ 32)
          have hnn : 0 ≤ (d : ℝ) / Real.log (Real.log (d : ℝ)) := by positivity
          have hr1 : 32 * ((1 / 10000 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ))) =
              (32 / 10000 : ℝ) * ((d : ℝ) / Real.log (Real.log (d : ℝ))) := by ring
          have hr2 : (1 / 500 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ)) =
              (1 / 500 : ℝ) * ((d : ℝ) / Real.log (Real.log (d : ℝ))) := by ring
          linarith only [hmul, hr1, hr2, hnn]
        exact (mul_le_mul_of_nonneg_right h32 hsG_pos.le).trans h1
      calc (1 / 500 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ)) * (a : ℝ)
          ≤ (1 / 500 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ)) * (s_G * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left ha_sG (by positivity)
        _ = ((1 / 500 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ)) * s_G) * (k : ℝ) := by ring
        _ ≤ (P : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right h2 hk_r.le
    have hbase_le : (a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ) ≤
        2000 * (Real.log (d : ℝ)) ^ 13 / (d : ℝ) := by
      have hℓ2 : (ℓ : ℝ) ^ 2 ≤ 4 * (Real.log (d : ℝ)) ^ 12 := by
        calc (ℓ : ℝ) ^ 2 ≤ (2 * (Real.log (d : ℝ)) ^ 6) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_hi 2
          _ = 4 * (Real.log (d : ℝ)) ^ 12 := by ring
      have hloglog_le : Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos hlogd_pos]
      have hPk_pos : (0 : ℝ) < ((P * k : ℕ) : ℝ) := by rw [Nat.cast_mul]; positivity
      have hinv_le : (a : ℝ) / ((P * k : ℕ) : ℝ) ≤
          500 * Real.log (Real.log (d : ℝ)) / (d : ℝ) := by
        rw [div_le_div_iff₀ hPk_pos hd_pos]
        have hmul := (le_div_iff₀ ha_r).mp hPka_lo
        rw [div_mul_eq_mul_div] at hmul
        have hmul' := (div_le_iff₀ hloglogd_pos).mp hmul
        linarith only [hmul']
      calc (a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)
          = ((a : ℝ) / ((P * k : ℕ) : ℝ)) * (ℓ : ℝ) ^ 2 := by ring
        _ ≤ (500 * Real.log (Real.log (d : ℝ)) / (d : ℝ)) * (4 * (Real.log (d : ℝ)) ^ 12) :=
            mul_le_mul hinv_le hℓ2 (by positivity) (by positivity)
        _ = 2000 * (Real.log (d : ℝ)) ^ 12 * Real.log (Real.log (d : ℝ)) / (d : ℝ) := by ring
        _ ≤ 2000 * (Real.log (d : ℝ)) ^ 12 * Real.log (d : ℝ) / (d : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hd_pos.le
            exact mul_le_mul_of_nonneg_left hloglog_le (by positivity)
        _ = 2000 * (Real.log (d : ℝ)) ^ 13 / (d : ℝ) := by ring
    have hlog_neg : Real.log (2000 * (Real.log (d : ℝ)) ^ 13 / (d : ℝ)) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one hd_pos).mpr h2000log13_le)
    have hlog_eq : Real.log (2000 * (Real.log (d : ℝ)) ^ 13 / (d : ℝ)) =
        Real.log 2000 + 13 * Real.log (Real.log (d : ℝ)) - Real.log (d : ℝ) := by
      rw [Real.log_div (by positivity) hd_pos.ne',
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hdiv_ge : (a : ℝ) / 1536 ≤ ((a / 768 : ℕ) : ℝ) := by
      have hnat : a ≤ 1536 * (a / 768) := by omega
      have hr : (a : ℝ) ≤ 1536 * ((a / 768 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hr]
    calc ((a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)) ^ (a / 768)
        ≤ (2000 * (Real.log (d : ℝ)) ^ 13 / (d : ℝ)) ^ (a / 768) :=
          pow_le_pow_left₀ (by positivity) hbase_le _
      _ = Real.exp (((a / 768 : ℕ) : ℝ) *
            Real.log (2000 * (Real.log (d : ℝ)) ^ 13 / (d : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; ring_nf
      _ ≤ Real.exp (((a : ℝ) / 1536) *
            Real.log (2000 * (Real.log (d : ℝ)) ^ 13 / (d : ℝ))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hdiv_ge hlog_neg)
      _ = Real.exp (((a : ℝ) / 1536) *
            (Real.log 2000 + 13 * Real.log (Real.log (d : ℝ)) - Real.log (d : ℝ))) := by
          rw [hlog_eq]
  -- Combine all five exponential factors
  have hlog2000 : Real.log (2000 : ℝ) ≤ 8 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    calc (2000 : ℝ) ≤ (2.7 : ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he1 8
  have hprod_le_F :
      (Λ / η) * ((4 * D) ^ (k - 1) : ℝ) *
        ((5000 : ℝ) ^ a * (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a *
          ((a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)) ^ (a / 768)) ≤ Fcard := by
    have h12 : (Λ / η) * ((4 * D) ^ (k - 1) : ℝ) ≤ Real.exp (a : ℝ) * Real.exp (a : ℝ) :=
      mul_le_mul hfac1 hfac2 (by positivity) (Real.exp_pos _).le
    have h34 : (5000 : ℝ) ^ a * (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a ≤
        Real.exp (9 * (a : ℝ)) * Real.exp ((a : ℝ) *
          (Real.log C_P + Real.log (d : ℝ) + 3 * Real.log (Real.log (d : ℝ)))) :=
      mul_le_mul hfac3 hfac4 (by positivity) (Real.exp_pos _).le
    have h345 : (5000 : ℝ) ^ a * (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a *
        ((a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)) ^ (a / 768) ≤
        Real.exp (9 * (a : ℝ)) * Real.exp ((a : ℝ) *
          (Real.log C_P + Real.log (d : ℝ) + 3 * Real.log (Real.log (d : ℝ)))) *
        Real.exp (((a : ℝ) / 1536) *
          (Real.log 2000 + 13 * Real.log (Real.log (d : ℝ)) - Real.log (d : ℝ))) :=
      mul_le_mul h34 hfac5 (by positivity) (by positivity)
    have hall := mul_le_mul h12 h345 (by positivity) (by positivity)
    refine hall.trans (le_trans ?_ hF_lo)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hper : 11 + Real.log C_P + Real.log (d : ℝ) + 3 * Real.log (Real.log (d : ℝ)) +
        (Real.log 2000 + 13 * Real.log (Real.log (d : ℝ)) - Real.log (d : ℝ)) / 1536 ≤
        Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - K₀ := by
      have hCP_ge1 : 1 ≤ C_P := by
        dsimp [C_P]; have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ _hM; nlinarith only [hA, hM2]
      have hlogCP_nn : 0 ≤ Real.log C_P := Real.log_nonneg hCP_ge1
      have hCP_eq : C_P = 60000 * M ^ 2 * (A + 1) := rfl
      rw [hCP_eq] at hlogCP_nn ⊢
      linarith only [hlog2000, hlogd_big, hloglogd_pos, hK₀, hlogCP_nn]
    have hmul := mul_le_mul_of_nonneg_left hper ha_r.le
    linarith only [hmul]
  have hm_div : (m : ℝ) ≤ (η * (e : ℝ)) * (Λ / η) := by
    have heq : (η * (e : ℝ)) * (Λ / η) = Λ * (e : ℝ) := by field_simp [hη_pos.ne']
    linarith only [hm_le, heq]
  calc (m : ℝ) * ((4 * D) ^ (k - 1) : ℝ) *
        ((5000 : ℝ) ^ a * (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a *
          ((a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)) ^ (a / 768))
      ≤ ((η * (e : ℝ)) * (Λ / η)) * ((4 * D) ^ (k - 1) : ℝ) *
          ((5000 : ℝ) ^ a * (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a *
            ((a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)) ^ (a / 768)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hm_div (by positivity)
    _ = (η * (e : ℝ)) * ((Λ / η) * ((4 * D) ^ (k - 1) : ℝ) *
          ((5000 : ℝ) ^ a * (((P * k : ℕ) : ℝ) / (a : ℝ)) ^ a *
            ((a : ℝ) * (ℓ : ℝ) ^ 2 / ((P * k : ℕ) : ℝ)) ^ (a / 768))) := by ring
    _ ≤ (η * (e : ℝ)) * Fcard := mul_le_mul_of_nonneg_left hprod_le_F (by positivity)

/-- Anchored configuration count upper bound `hcnt_exp` for Stage D (`stage_d_residual_lll`). -/
private lemma stage_d_hcnt_exp_le {k d D Δ ℓ : ℕ} {A : ℝ}
    (_hA : 1 ≤ A) (hd16 : 16 ≤ d) (hk_ge : d + 1 ≤ k) (_hD_pos : 0 < D) (_hΔ_pos : 0 < Δ)
    (_hℓ1 : 1 ≤ ℓ) (hlogd_ge8 : 8 ≤ Real.log (d : ℝ))
    (hloglogd_ge2 : 2 ≤ Real.log (Real.log (d : ℝ)))
    (hD1_le : (D : ℝ) + 1 ≤ (d : ℝ) ^ (A + 3))
    (h4ΔD_le : 4 * (Δ : ℝ) * (D : ℝ) ≤ (d : ℝ) ^ (2 * A + 4))
    (hℓ_hi : (ℓ : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 6)
    (hα_le : 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ) ≤ 1 / 2)
    (hA3_le_d : (A + 3) * Real.log (d : ℝ) ≤ (d : ℝ))
    (hMT_log : 360000 * (A + 3) * (2 * A + 4) * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ)) :
    let α : ℝ := 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ)
    let M_T : ℕ := Nat.floor (6 * α * (k : ℝ))
    ((k * (D + 1) * (M_T * (4 * Δ) ^ M_T) * D ^ M_T * (4 * ℓ) ^ k : ℕ) : ℝ) ≤
      Real.exp (10 * (k : ℝ) * Real.log (Real.log (d : ℝ))) := by
  dsimp only
  let α : ℝ := 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ)
  let M_T : ℕ := Nat.floor (6 * α * (k : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 16 ≤ k)
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith only [hlogd_ge8]
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    rw [h4, Real.log_pow]; push_cast; linarith only [hlog2]
  have hk_exp : (k : ℝ) ≤ Real.exp ((k : ℝ) / 2) := by
    rw [← Real.log_le_iff_le_exp hk_r]
    have h1 : (k : ℝ) = 4 * ((k : ℝ) / 4) := by ring
    rw [h1, Real.log_mul (by norm_num) (by positivity)]
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / 4 by positivity)
    linarith only [hlog4, hsub, hk16]
  have hα_nn : 0 ≤ α := by
    dsimp [α]
    have hlogD1_nn : 0 ≤ Real.log ((D : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact div_nonneg (mul_nonneg (by norm_num) hlogD1_nn) hd_pos.le
  have hMT_le_3k : (M_T : ℝ) ≤ 3 * (k : ℝ) := by
    have h1 : (M_T : ℝ) ≤ 6 * α * (k : ℝ) := Nat.floor_le (by positivity)
    have h2 : 6 * α * (k : ℝ) ≤ 3 * (k : ℝ) := by nlinarith only [hα_le, hk_r]
    linarith only [h1, h2]
  have hMT_exp : (M_T : ℝ) ≤ Real.exp (k : ℝ) := by
    have h3 : (3 : ℝ) ≤ Real.exp ((k : ℝ) / 2) := by
      calc (3 : ℝ) ≤ (k : ℝ) / 2 + 1 := by linarith only [hk16]
        _ ≤ Real.exp ((k : ℝ) / 2) := by linarith only [Real.add_one_le_exp ((k : ℝ) / 2)]
    calc (M_T : ℝ) ≤ 3 * (k : ℝ) := hMT_le_3k
      _ ≤ Real.exp ((k : ℝ) / 2) * Real.exp ((k : ℝ) / 2) :=
          mul_le_mul h3 hk_exp hk_r.le (Real.exp_pos _).le
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_add]; congr 1; ring
  have hD1_exp : (D : ℝ) + 1 ≤ Real.exp (k : ℝ) := by
    have hd_k : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : d ≤ k)
    calc (D : ℝ) + 1 ≤ (d : ℝ) ^ (A + 3) := hD1_le
      _ = Real.exp ((A + 3) * Real.log (d : ℝ)) := by
          rw [Real.rpow_def_of_pos hd_pos]; ring_nf
      _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr (by linarith only [hA3_le_d, hd_k])
  have hpow_MT : ((4 * (Δ : ℝ)) ^ M_T) * ((D : ℝ) ^ M_T) ≤ Real.exp (k : ℝ) := by
    rw [← mul_pow]
    have hMT_r : (M_T : ℝ) ≤ 360000 * (A + 3) * Real.log (d : ℝ) / (d : ℝ) * (k : ℝ) := by
      have h1 : (M_T : ℝ) ≤ 6 * α * (k : ℝ) := Nat.floor_le (by positivity)
      have hlogD1 : Real.log ((D : ℝ) + 1) ≤ (A + 3) * Real.log (d : ℝ) := by
        calc Real.log ((D : ℝ) + 1) ≤ Real.log ((d : ℝ) ^ (A + 3)) :=
              Real.log_le_log (by positivity) hD1_le
          _ = (A + 3) * Real.log (d : ℝ) := Real.log_rpow hd_pos _
      have h2 : 6 * α ≤ 360000 * (A + 3) * Real.log (d : ℝ) / (d : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_left hlogD1 (by norm_num : (0 : ℝ) ≤ 360000)
        have h4 := div_le_div_of_nonneg_right h3 hd_pos.le
        calc 6 * α = 360000 * Real.log ((D : ℝ) + 1) / (d : ℝ) := by dsimp [α]; ring
          _ ≤ 360000 * ((A + 3) * Real.log (d : ℝ)) / (d : ℝ) := h4
          _ = 360000 * (A + 3) * Real.log (d : ℝ) / (d : ℝ) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hk_r.le)
    have hexp_le : (M_T : ℝ) * ((2 * A + 4) * Real.log (d : ℝ)) ≤ (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hMT_r
        (by positivity : 0 ≤ (2 * A + 4) * Real.log (d : ℝ))
      have hrew : 360000 * (A + 3) * Real.log (d : ℝ) / (d : ℝ) * (k : ℝ) *
          ((2 * A + 4) * Real.log (d : ℝ)) =
          (360000 * (A + 3) * (2 * A + 4) * (Real.log (d : ℝ)) ^ 2 / (d : ℝ)) * (k : ℝ) := by ring
      have hdiv1 : 360000 * (A + 3) * (2 * A + 4) * (Real.log (d : ℝ)) ^ 2 / (d : ℝ) ≤ 1 :=
        (div_le_one hd_pos).mpr hMT_log
      have h2 := mul_le_mul_of_nonneg_right hdiv1 hk_r.le
      linarith only [h1, hrew, h2]
    calc (4 * (Δ : ℝ) * (D : ℝ)) ^ M_T
        ≤ ((d : ℝ) ^ (2 * A + 4)) ^ M_T := pow_le_pow_left₀ (by positivity) h4ΔD_le M_T
      _ = Real.exp ((M_T : ℝ) * ((2 * A + 4) * Real.log (d : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, Real.rpow_def_of_pos hd_pos]
          congr 1; ring
      _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr hexp_le
  have h4ℓ_exp : (4 * (ℓ : ℝ)) ^ k ≤ Real.exp (7 * (k : ℝ) * Real.log (Real.log (d : ℝ))) := by
    have h4ℓ_le : 4 * (ℓ : ℝ) ≤ (Real.log (d : ℝ)) ^ (7 : ℕ) := by
      have h1 : 4 * (ℓ : ℝ) ≤ 8 * (Real.log (d : ℝ)) ^ 6 := by linarith only [hℓ_hi]
      have h2 : 8 * (Real.log (d : ℝ)) ^ 6 ≤ Real.log (d : ℝ) * (Real.log (d : ℝ)) ^ 6 :=
        mul_le_mul_of_nonneg_right hlogd_ge8 (by positivity)
      calc 4 * (ℓ : ℝ) ≤ Real.log (d : ℝ) * (Real.log (d : ℝ)) ^ 6 := h1.trans h2
        _ = (Real.log (d : ℝ)) ^ (7 : ℕ) := by ring
    calc (4 * (ℓ : ℝ)) ^ k ≤ ((Real.log (d : ℝ)) ^ (7 : ℕ)) ^ k :=
          pow_le_pow_left₀ (by positivity) h4ℓ_le k
      _ = Real.exp (7 * (k : ℝ) * Real.log (Real.log (d : ℝ))) := by
          rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hlogd_pos]
          congr 1; push_cast; ring
  have hcast : ((k * (D + 1) * (M_T * (4 * Δ) ^ M_T) * D ^ M_T * (4 * ℓ) ^ k : ℕ) : ℝ) =
      (k : ℝ) * ((D : ℝ) + 1) * (M_T : ℝ) *
        (((4 * (Δ : ℝ)) ^ M_T) * ((D : ℝ) ^ M_T)) * (4 * (ℓ : ℝ)) ^ k := by
    push_cast; ring
  rw [hcast]
  have h1 : (k : ℝ) * ((D : ℝ) + 1) * (M_T : ℝ) ≤
      Real.exp ((k : ℝ) / 2) * Real.exp (k : ℝ) * Real.exp (k : ℝ) :=
    mul_le_mul (mul_le_mul hk_exp hD1_exp (by positivity) (Real.exp_pos _).le)
      hMT_exp (Nat.cast_nonneg _) (by positivity)
  have h2 : (k : ℝ) * ((D : ℝ) + 1) * (M_T : ℝ) *
      (((4 * (Δ : ℝ)) ^ M_T) * ((D : ℝ) ^ M_T)) * (4 * (ℓ : ℝ)) ^ k ≤
      (Real.exp ((k : ℝ) / 2) * Real.exp (k : ℝ) * Real.exp (k : ℝ)) *
        Real.exp (k : ℝ) * Real.exp (7 * (k : ℝ) * Real.log (Real.log (d : ℝ))) :=
    mul_le_mul (mul_le_mul h1 hpow_MT (by positivity) (by positivity))
      h4ℓ_exp (by positivity) (by positivity)
  refine h2.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith only [hk_r, hloglogd_ge2]

/-- Common Stages A–C setup for Propositions 6.1 and 6.2: prunes `H → H₁ → J`, extracts dense
blocks `ℬ`, chooses a good connected component `C₀` and bad-edge pruning `BadEdges` (`J₁`, `J₀`),
runs Stage C block-marking LLL (`ω_K`), and returns all bounds needed for Stage D and coloring. -/
private lemma dense_block_stages_a_to_c {d n N ℓ : ℕ} {A M B K₀ Λ η : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hA : 1 ≤ A) (hM : 1 ≤ M) (_hB : 1 ≤ B) (hK₀ : 0 ≤ K₀) (hd64 : 64 ≤ d) (hn : 0 < n)
    (hδ : ∀ v : Fin n, d ≤ G.degree v)
    (hΔ : ∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ A)
    (hloc : ∀ U : Finset (Fin n), U.card ≤ 2 * ℓ →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ))
    (hIsRam : IsRamseyFor G G H)
    (hm_le : (H.edgeSet.ncard : ℝ) ≤ Λ * (G.edgeSet.ncard : ℝ))
    (hΛ_lo : (1 / 10000 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ)) ≤ Λ)
    (hΛ_ge1 : 1 ≤ Λ) (hΛ_hi : Λ ≤ M * (d : ℝ))
    (hη_lo : (Real.log (d : ℝ)) ^ (-2 : ℝ) ≤ η) (hη_hi : η ≤ 1 / 16)
    (hℓ1 : 1 ≤ ℓ) (hℓ_hi : (ℓ : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 6)
    (hcap_η : 65536 * B * M * (A + 3) * (Real.log (d : ℝ)) ^ 2 / (ℓ : ℝ) ≤ η)
    (hdiv : ∃ (k a : ℕ) (𝒞 : Finset (Finset (Fin n))),
      (∀ C ∈ 𝒞, C.Nonempty ∧ (inducedFin G C).Connected ∧
        (∀ u ∈ C, ∀ v : Fin n, G.Adj u v → v ∈ C) ∧
        C.card = k ∧ (inducedFin G C).edgeSet.ncard = a) ∧
      (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂)) ∧
      Real.exp ((a : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - K₀)) ≤ (𝒞.card : ℝ))
    (hlogd_ge8 : 8 ≤ Real.log (d : ℝ))
    (hloglogd_ge2 : 2 ≤ Real.log (Real.log (d : ℝ)))
    (h16Mlog2 : 16 * M * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) ^ (2 : ℕ))
    (hMT_log : 360000 * (A + 3) * (2 * A + 4) * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ))
    (h2000log13 : 2000 * (Real.log (d : ℝ)) ^ 13 ≤ (d : ℝ))
    (hlogd_big : 8000 * Real.log (Real.log (d : ℝ)) +
      2000 * (12 + Real.log (60000 * M ^ 2 * (A + 1)) + K₀) ≤ Real.log (d : ℝ)) :
    ∃ (k a D Δ : ℕ) (C₀ : Finset (Fin n)) (ℬ : Finset (Finset (Sym2 (Fin N))))
      (J₁ J₀ : SimpleGraph (Fin N)) (_ : DecidableRel J₁.Adj) (_ : DecidableRel J₀.Adj)
      (ω_K : ℬ → Bool),
      C₀.card = k ∧ (inducedFin G C₀).edgeSet.ncard = a ∧
      (inducedFin G C₀).Connected ∧
      d + 1 ≤ k ∧ d * k ≤ 2 * a ∧ d ≤ D ∧ 4 * ℓ ≤ d ∧
      (∀ v : Fin C₀.card, d ≤ (inducedFin G C₀).degree v) ∧
      (∀ v : Fin C₀.card, (inducedFin G C₀).degree v ≤ Δ) ∧
      (∀ w, J₁.degree w ≤ D) ∧ (∀ w, J₀.degree w ≤ D) ∧
      J₁ ≤ H ∧ J₀ ≤ H ∧ J₀.edgeFinset = J₁.edgeFinset \ ℬ.biUnion id ∧
      (ℬ : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id ∧
      60000 * Real.log ((D : ℝ) + 1) / (d : ℝ) ≤ 1 / 2 ∧
      100 * Real.log (Real.log (d : ℝ)) / (d : ℝ) ≤ 1 / 2 ∧
      (let α : ℝ := 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ)
       let M_T : ℕ := Nat.floor (6 * α * (k : ℝ))
       ((k * (D + 1) * (M_T * (4 * Δ) ^ M_T) * D ^ M_T * (4 * ℓ) ^ k : ℕ) : ℝ) ≤
         Real.exp (10 * (k : ℝ) * Real.log (Real.log (d : ℝ)))) ∧
      (∀ X Y : Finset (Fin N), X.card = ℓ → Y.card = ℓ → Disjoint X Y →
        ((∑ x ∈ X, (Y.filter (J₀.Adj x)).card : ℕ) : ℝ) < (ℓ : ℝ) ^ 2 / 4) ∧
      (∀ φ : (inducedFin G C₀).Copy J₁,
        (a : ℝ) / 64 ≤ ((edgeImage φ ∩ ℬ.biUnion id).card : ℝ) →
        ∃ b : ℬ, (edgeImage φ ∩ b.1).Nonempty ∧ ω_K b = true) ∧
      (∀ φ : G.Copy H,
        ((edgeImage φ \ J₁.edgeFinset).card : ℝ) ≤ 3 * η * (G.edgeSet.ncard : ℝ)) ∧
      (∀ φ : G.Copy H,
        (((Finset.univ.filter (fun b : ℬ => ω_K b = true)).biUnion
          (fun b => edgeImage φ ∩ b.1)).card : ℝ) ≤ η * (G.edgeSet.ncard : ℝ)) := by
  classical
  let e := G.edgeSet.ncard
  let m := H.edgeSet.ncard
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith only [hlogd_ge8]
  have hloglogd_pos : 0 < Real.log (Real.log (d : ℝ)) := by linarith only [hloglogd_ge2]
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogd_pos _) hη_lo
  have hΛ_pos : 0 < Λ := by linarith only [hΛ_ge1]
  have he_ge_dn : d * n ≤ 2 * e := minDeg_mul_card_le_two_mul_edges G hδ
  have he_pos : 0 < e := by have := Nat.mul_pos (by omega : 0 < d) hn; omega
  have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  have hsr_le_m : (sizeRamsey G G : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast sizeRamsey_le_of_isRamseyFor hIsRam
  -- Max degree `Δ` and dense-witness global density bound `s_G` (Lemma 5.4)
  let Δ : ℕ := Nat.floor ((d : ℝ) ^ A)
  have hΔ_deg : ∀ v : Fin n, G.degree v ≤ Δ := fun v => Nat.le_floor (hΔ v)
  have hΔ_le : (Δ : ℝ) ≤ (d : ℝ) ^ A := Nat.floor_le (by positivity)
  have hΔ_ge_d : d ≤ Δ := (hδ ⟨0, hn⟩).trans (hΔ_deg ⟨0, hn⟩)
  have hΔ_pos : 0 < Δ := by omega
  let s_G : ℝ := 10000 * Λ * Real.log ((Δ : ℝ) + 1)
  have hlogΔ1_ge1 : 1 ≤ Real.log ((Δ : ℝ) + 1) := by
    have : Real.exp 1 ≤ (Δ : ℝ) + 1 := by
      have : (64 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 64 ≤ Δ)
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hsG_ge : (10000 : ℝ) ≤ s_G := by
    dsimp [s_G]; nlinarith only [hΛ_ge1, hlogΔ1_ge1]
  have hsG_pos : 0 < s_G := by linarith only [hsG_ge]
  have hsG_hi : s_G ≤ 10000 * M * (A + 1) * (d : ℝ) * Real.log (d : ℝ) := by
    have hΔ1_le : (Δ : ℝ) + 1 ≤ (d : ℝ) ^ (A + 1) := by
      have h1 : (Δ : ℝ) + 1 ≤ 2 * (d : ℝ) ^ A := by
        have hda1 : (1 : ℝ) ≤ (d : ℝ) ^ A := Real.one_le_rpow hd1 (by linarith only [hA])
        linarith only [hΔ_le, hda1]
      have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      calc (Δ : ℝ) + 1 ≤ 2 * (d : ℝ) ^ A := h1
        _ ≤ (d : ℝ) * (d : ℝ) ^ A := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (d : ℝ) ^ (A + 1) := by rw [Real.rpow_add hd_pos, Real.rpow_one, mul_comm]
    have hlogΔ1 : Real.log ((Δ : ℝ) + 1) ≤ (A + 1) * Real.log (d : ℝ) := by
      calc Real.log ((Δ : ℝ) + 1) ≤ Real.log ((d : ℝ) ^ (A + 1)) :=
            Real.log_le_log (by positivity) hΔ1_le
        _ = (A + 1) * Real.log (d : ℝ) := Real.log_rpow hd_pos _
    dsimp [s_G]
    calc 10000 * Λ * Real.log ((Δ : ℝ) + 1)
        ≤ 10000 * (M * (d : ℝ)) * ((A + 1) * Real.log (d : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΛ_hi (by norm_num)) hlogΔ1
            (by linarith only [hlogΔ1_ge1]) (by positivity)
      _ = 10000 * M * (A + 1) * (d : ℝ) * Real.log (d : ℝ) := by ring
  have hG_dens : ∀ U : Finset (Fin n),
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ s_G * (U.card : ℝ) := by
    intro U
    by_cases hU : U.Nonempty
    · have hdw := dense_witness_sizeRamsey_bound G he_pos hΔ_deg U hU
      have hlt : ((1 : ℝ) / 10000) * (((inducedFin G U).edgeSet.ncard : ℝ) / (U.card : ℝ)) /
          Real.log ((Δ : ℝ) + 1) * (e : ℝ) < Λ * (e : ℝ) :=
        lt_of_lt_of_le hdw (hsr_le_m.trans hm_le)
      have hlt' : ((1 : ℝ) / 10000) * (((inducedFin G U).edgeSet.ncard : ℝ) / (U.card : ℝ)) /
          Real.log ((Δ : ℝ) + 1) < Λ := lt_of_mul_lt_mul_right hlt he_r.le
      have hlogΔ_pos : 0 < Real.log ((Δ : ℝ) + 1) := by linarith only [hlogΔ1_ge1]
      have h1 := (div_lt_iff₀ hlogΔ_pos).mp hlt'
      have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
      have h2 : ((inducedFin G U).edgeSet.ncard : ℝ) / (U.card : ℝ) ≤ s_G := by
        dsimp [s_G]; linarith only [h1]
      exact (div_le_iff₀ hUpos).mp h2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
      have hemp : (inducedFin G ∅).edgeSet.ncard = 0 := by
        rw [inducedFin_edgeSet_ncard]
        have hf : G.edgeFinset.filter (fun eg => ∀ v ∈ eg, v ∈ (∅ : Finset (Fin n))) = ∅ := by
          ext eg
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hall
          induction eg using Sym2.ind with
          | _ u v => exact hall u (Sym2.mem_mk_left u v)
        rw [hf, Finset.card_empty]
      rw [hemp]; simp
  -- Pruning: `H₁ = pruneDegGraph H D`, `J = pruneHighHighGraph H₁ P`
  let D : ℕ := Nat.ceil (2 * Λ * (Δ : ℝ) / η)
  let P : ℕ := Nat.ceil (2 * Λ * s_G / η)
  have hD_lo : 2 * Λ * (Δ : ℝ) / η ≤ (D : ℝ) := Nat.le_ceil _
  have hP_lo : 2 * Λ * s_G / η ≤ (P : ℝ) := Nat.le_ceil _
  have hD_ge_d : d ≤ D := by
    have hηinv : (16 : ℝ) ≤ η⁻¹ := by
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 16) hη_pos]; linarith only [hη_hi]
    have h1 : (d : ℝ) ≤ (D : ℝ) := by
      have hdΔ : (d : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge_d
      calc (d : ℝ) ≤ (Δ : ℝ) := hdΔ
        _ ≤ 2 * Λ * (Δ : ℝ) * 16 := by nlinarith only [hΛ_ge1, hdΔ, hd_pos]
        _ ≤ 2 * Λ * (Δ : ℝ) * η⁻¹ := mul_le_mul_of_nonneg_left hηinv (by positivity)
        _ = 2 * Λ * (Δ : ℝ) / η := (div_eq_mul_inv _ _).symm
        _ ≤ (D : ℝ) := hD_lo
    exact_mod_cast h1
  have hD_pos : 0 < D := by omega
  have hP_pos : 0 < P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by
      have hηinv : (16 : ℝ) ≤ η⁻¹ := by
        rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 16) hη_pos]; linarith only [hη_hi]
      calc (1 : ℝ) ≤ 2 * Λ * s_G * 16 := by nlinarith only [hΛ_ge1, hsG_ge]
        _ ≤ 2 * Λ * s_G * η⁻¹ := mul_le_mul_of_nonneg_left hηinv (by positivity)
        _ = 2 * Λ * s_G / η := (div_eq_mul_inv _ _).symm
        _ ≤ (P : ℝ) := hP_lo
    exact_mod_cast (by linarith only [this] : (0 : ℝ) < (P : ℝ))
  have hP_hi : (P : ℝ) ≤ 3 * Λ * s_G / η := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * Λ * s_G / η by positivity)
    have hge1 : (1 : ℝ) ≤ Λ * s_G / η := by
      rw [le_div_iff₀ hη_pos]; nlinarith only [hΛ_ge1, hsG_ge, hη_hi]
    have hadd : 2 * Λ * s_G / η + Λ * s_G / η = 3 * Λ * s_G / η := by ring
    linarith only [hlt, hge1, hadd]
  have hη_inv : η⁻¹ ≤ (Real.log (d : ℝ)) ^ (2 : ℕ) := by
    have h1 : ((Real.log (d : ℝ)) ^ (2 : ℕ))⁻¹ = (Real.log (d : ℝ)) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hlogd_pos.le, Real.rpow_two]
    rw [← inv_inv ((Real.log (d : ℝ)) ^ (2 : ℕ)), h1]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlogd_pos _) hη_lo
  have h4D_le : 4 * (D : ℝ) ≤ (d : ℝ) ^ (A + 3) := by
    have hD_lt := Nat.ceil_lt_add_one (show 0 ≤ 2 * Λ * (Δ : ℝ) / η by positivity)
    have h1 : 2 * Λ * (Δ : ℝ) / η ≤ 2 * M * (Real.log (d : ℝ)) ^ 2 * (d : ℝ) ^ (A + 1) := by
      rw [div_eq_mul_inv]
      calc 2 * Λ * (Δ : ℝ) * η⁻¹
          ≤ 2 * (M * (d : ℝ)) * (d : ℝ) ^ A * (Real.log (d : ℝ)) ^ (2 : ℕ) := by
            refine mul_le_mul ?_ hη_inv (inv_nonneg.mpr hη_pos.le) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hΛ_hi (by norm_num)) hΔ_le
              (Nat.cast_nonneg _) (by positivity)
        _ = 2 * M * (Real.log (d : ℝ)) ^ 2 * ((d : ℝ) ^ A * (d : ℝ)) := by ring
        _ = 2 * M * (Real.log (d : ℝ)) ^ 2 * (d : ℝ) ^ (A + 1) := by
            rw [Real.rpow_add hd_pos, Real.rpow_one]
    have hda1 : (1 : ℝ) ≤ (d : ℝ) ^ (A + 1) := Real.one_le_rpow hd1 (by linarith only [hA])
    have h2 : 4 * (D : ℝ) ≤ 16 * M * (Real.log (d : ℝ)) ^ 2 * (d : ℝ) ^ (A + 1) := by
      have hMlog : (1 : ℝ) ≤ M * (Real.log (d : ℝ)) ^ 2 := by
        have : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := by nlinarith only [hlogd_ge8]
        nlinarith only [hM, this]
      have h4le : (4 : ℝ) ≤ 8 * M * (Real.log (d : ℝ)) ^ 2 * (d : ℝ) ^ (A + 1) := by
        nlinarith only [hMlog, hda1]
      linarith only [hD_lt, h1, h4le]
    calc 4 * (D : ℝ) ≤ 16 * M * (Real.log (d : ℝ)) ^ 2 * (d : ℝ) ^ (A + 1) := h2
      _ ≤ (d : ℝ) ^ (2 : ℕ) * (d : ℝ) ^ (A + 1) :=
          mul_le_mul_of_nonneg_right h16Mlog2 (by positivity)
      _ = (d : ℝ) ^ (A + 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hd_pos]; congr 1; push_cast; ring
  have hD1_le : (D : ℝ) + 1 ≤ (d : ℝ) ^ (A + 3) := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    linarith only [this, h4D_le]
  have h4ΔD_le : 4 * (Δ : ℝ) * (D : ℝ) ≤ (d : ℝ) ^ (2 * A + 4) := by
    have h1 : 4 * (Δ : ℝ) * (D : ℝ) = (Δ : ℝ) * (4 * (D : ℝ)) := by ring
    rw [h1]
    calc (Δ : ℝ) * (4 * (D : ℝ)) ≤ (d : ℝ) ^ A * (d : ℝ) ^ (A + 3) :=
          mul_le_mul hΔ_le h4D_le (by positivity) (by positivity)
      _ = (d : ℝ) ^ (2 * A + 3) := by rw [← Real.rpow_add hd_pos]; congr 1; ring
      _ ≤ (d : ℝ) ^ (2 * A + 4) := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  let H₁ := pruneDegGraph H D
  let J := pruneHighHighGraph H₁ P
  have hH₁H : H₁ ≤ H := pruneDegGraph_le H D
  have hJH₁ : J ≤ H₁ := pruneHighHighGraph_le H₁ P
  have hJH : J ≤ H := hJH₁.trans hH₁H
  have hJ_deg : ∀ w, J.degree w ≤ D := fun w =>
    (SimpleGraph.degree_le_of_le hJH₁).trans (pruneDegGraph_degree_le H D w)
  have hJ_ind : ∀ W : Finset (Fin N), (inducedFin J W).edgeSet.ncard ≤ P * W.card :=
    fun W => pruneHighHighGraph_induced_edges_le H₁ J P le_rfl W
  have hJ_edge_le_m : J.edgeFinset.card ≤ m := by
    rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card' (s := J.edgeSet)]
    exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hJH) (Set.toFinite _)
  -- Extract dense blocks `ℬ` from `J`
  rcases extract_dense_blocks J ℓ hℓ1 J.edgeFinset.card J.edgeFinset rfl Finset.Subset.rfl with
    ⟨ℬ, hℬ_spec, hℬ_disj, hℬ_card_bound, hnodense_J⟩
  -- Unpack high-diversity class `ℱ` and run Stage B bad-edge pruning
  rcases hdiv with ⟨k, a, ℱ, hℱ_full, hℱ_noniso, hℱ_card⟩
  have hℱ_ne : ℱ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero] at hℱ_card
    linarith only [hℱ_card, Real.exp_pos ((a : ℝ) * (Real.log (d : ℝ) -
      Real.log (Real.log (d : ℝ)) - K₀))]
  have hC_bounds : ∀ C ∈ ℱ, d + 1 ≤ k ∧ d * k ≤ 2 * a ∧
      (∀ v : Fin C.card, d ≤ (inducedFin G C).degree v) ∧
      (∀ v : Fin C.card, (inducedFin G C).degree v ≤ Δ) := by
    intro C hC
    rcases hℱ_full C hC with ⟨hCne, hCconn, hCclosed, hCk, hCa⟩
    have hdeg_eq : ∀ v : Fin C.card,
        (inducedFin G C).degree v = G.degree (C.orderEmbOfFin rfl v) := by
      intro v
      rw [inducedFin_degree_eq G C v]
      congr 1; ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
      exact fun huv => hCclosed _ (Finset.orderEmbOfFin_mem C rfl v) w huv
    have hminC : ∀ v : Fin C.card, d ≤ (inducedFin G C).degree v := fun v =>
      (hdeg_eq v).symm ▸ hδ _
    have hmaxC : ∀ v : Fin C.card, (inducedFin G C).degree v ≤ Δ := fun v =>
      (hdeg_eq v).symm ▸ hΔ_deg _
    have hdk : d * k ≤ 2 * a := by
      have h2 := two_mul_edgeSet_ncard_eq_sum_degree (inducedFin G C)
      rw [hCa] at h2
      have hsum : d * C.card ≤ ∑ v : Fin C.card, (inducedFin G C).degree v := by
        calc d * C.card = ∑ _v : Fin C.card, d := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          _ ≤ ∑ v : Fin C.card, (inducedFin G C).degree v := Finset.sum_le_sum fun v _ => hminC v
      have hdk_eq : d * k = d * C.card := by rw [hCk]
      omega
    have hk_ge : d + 1 ≤ k := by
      have hpos : 0 < C.card := hCne.card_pos
      have hlt := (inducedFin G C).degree_lt_card_verts ⟨0, hpos⟩
      have hge := hminC ⟨0, hpos⟩
      rw [Fintype.card_fin] at hlt
      omega
    exact ⟨hk_ge, hdk, hminC, hmaxC⟩
  rcases hℱ_ne with ⟨C_any, hC_any⟩
  rcases hC_bounds C_any hC_any with ⟨hk_ge, ha_ge, _, _⟩
  have ha1536 : 1536 ≤ a := by
    have : 64 * 65 ≤ d * k := Nat.mul_le_mul hd64 (by omega)
    omega
  have ha_sG : (a : ℝ) ≤ s_G * (k : ℝ) := by
    have h1 := hG_dens C_any
    have hk_eq : (C_any.card : ℝ) = (k : ℝ) := by exact_mod_cast (hℱ_full C_any hC_any).2.2.2.1
    rw [(hℱ_full C_any hC_any).2.2.2.2, hk_eq] at h1
    exact h1
  have haPk : a ≤ P * k := by
    have hsG_le_P : s_G ≤ (P : ℝ) := by
      have h1 : 2 * Λ * s_G / η ≥ s_G := by
        rw [ge_iff_le, le_div_iff₀ hη_pos]; nlinarith only [hΛ_ge1, hsG_pos, hη_hi]
      linarith only [h1, hP_lo]
    have hr : (a : ℝ) ≤ (P : ℝ) * (k : ℝ) :=
      ha_sG.trans (mul_le_mul_of_nonneg_right hsG_le_P (Nat.cast_nonneg _))
    exact_mod_cast hr
  have hℱ_spec' : ∀ C ∈ ℱ, (inducedFin G C).Connected ∧ C.card = k ∧
      (inducedFin G C).edgeSet.ncard = a ∧
      ∀ u : Fin C.card, ∃ v : Fin C.card, (inducedFin G C).Adj u v := by
    intro C hC
    have hsp := hℱ_full C hC
    have hminC := (hC_bounds C hC).2.2.1
    refine ⟨hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2, fun u => ?_⟩
    have hpos : 0 < ((inducedFin G C).neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hminC u; omega
    rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
    exact ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mp hv⟩
  rcases exists_good_component_and_bad_pruning G J ℬ hℬ_disj (fun b hb => (hℬ_spec b hb).2.2.1)
      hJ_deg (fun W hW => hW ▸ hJ_ind W) ℱ ⟨C_any, hC_any⟩ hℱ_spec' hℱ_noniso hℓ1 (by omega)
      ha1536 haPk with ⟨C₀, hC₀ℱ, BadEdges, hBadSub, hBadBound, hGoodC₀⟩
  -- Linear consequence of `hMT_log`: `2160000 * (A + 3) * log d ≤ d`
  have hMT_lin : 2160000 * (A + 3) * Real.log (d : ℝ) ≤ (d : ℝ) := by
    have hlog2 : Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := by nlinarith only [hlogd_ge8]
    have hprod : 6 * (A + 3) ≤ (A + 3) * (2 * A + 4) := by nlinarith only [hA]
    have h1 := mul_le_mul_of_nonneg_left hlog2
      (by positivity : 0 ≤ 360000 * (A + 3) * (2 * A + 4))
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 360000)) hlogd_pos.le
    linarith only [h1, h2, hMT_log]
  -- Bound `BadEdges.card ≤ η * e` via `stage_b_ratio_le_eta`
  have hBad_le : (BadEdges.card : ℝ) ≤ η * (e : ℝ) := by
    have hF_pos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨C₀, hC₀ℱ⟩)
    have hMlog2 : M * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) ^ (2 : ℕ) := by
      have : 0 ≤ M * (Real.log (d : ℝ)) ^ 2 := by positivity
      linarith only [h16Mlog2, this]
    have hA3log : 2 * (A + 3) * Real.log (d : ℝ) ≤ (d : ℝ) := by
      have hnn : 0 ≤ (A + 3) * Real.log (d : ℝ) := by positivity
      linarith only [hMT_lin, hnn]
    have hratio := stage_b_ratio_le_eta hA hM hK₀ (by omega : 16 ≤ d) hk_ge ha_ge ha1536 he_pos
      hm_le hΛ_lo hΛ_hi hη_lo hη_hi hℓ1 hℓ_hi hD_pos h4D_le hsG_pos hsG_hi ha_sG hP_lo hP_hi
      hℱ_card (by linarith only [hlogd_ge8]) hloglogd_ge2 hMlog2 hA3log h2000log13 hlogd_big
    have hJ_le_m_r : (J.edgeFinset.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hJ_edge_le_m
    have hmul : (BadEdges.card : ℝ) * (ℱ.card : ℝ) ≤ η * (e : ℝ) * (ℱ.card : ℝ) := by
      refine hBadBound.trans (le_trans ?_ hratio)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right hJ_le_m_r (by positivity)
    exact le_of_mul_le_mul_right hmul hF_pos
  -- Build `J₁` and `J₀` and run Stage C block-marking LLL
  let J₁ := subEdgeGraph J (J.edgeFinset \ BadEdges)
  let J₀ := subEdgeGraph J₁ (J₁.edgeFinset \ ℬ.biUnion id)
  have hJ₁J : J₁ ≤ J := subEdgeGraph_le J _
  have hJ₀J₁ : J₀ ≤ J₁ := subEdgeGraph_le J₁ _
  have hJ₁_deg : ∀ w, J₁.degree w ≤ D := fun w =>
    (SimpleGraph.degree_le_of_le hJ₁J).trans (hJ_deg w)
  have hJ₀_deg : ∀ w, J₀.degree w ≤ D := fun w =>
    (SimpleGraph.degree_le_of_le hJ₀J₁).trans (hJ₁_deg w)
  have hJ₁_ef : J₁.edgeFinset = J.edgeFinset \ BadEdges :=
    subEdgeGraph_edgeFinset_of_subset J Finset.sdiff_subset
  have hJ₀_ef : J₀.edgeFinset = J₁.edgeFinset \ ℬ.biUnion id :=
    subEdgeGraph_edgeFinset_of_subset J₁ Finset.sdiff_subset
  have h4ℓ_le_d : 4 * ℓ ≤ d := by
    have h1 : 4 * (ℓ : ℝ) ≤ 8 * (Real.log (d : ℝ)) ^ 6 := by linarith only [hℓ_hi]
    have h2 : (Real.log (d : ℝ)) ^ 6 ≤ (Real.log (d : ℝ)) ^ 13 :=
      pow_le_pow_right₀ (by linarith only [hlogd_ge8]) (by omega)
    have h3 : 4 * (ℓ : ℝ) ≤ (d : ℝ) := by linarith only [h1, h2, h2000log13]
    exact_mod_cast h3
  have hα_le : 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ) ≤ 1 / 2 := by
    have hlogD1 : Real.log ((D : ℝ) + 1) ≤ (A + 3) * Real.log (d : ℝ) := by
      calc Real.log ((D : ℝ) + 1) ≤ Real.log ((d : ℝ) ^ (A + 3)) :=
            Real.log_le_log (by positivity) hD1_le
        _ = (A + 3) * Real.log (d : ℝ) := Real.log_rpow hd_pos _
    rw [div_le_iff₀ hd_pos]
    have hnn : 0 ≤ (A + 3) * Real.log (d : ℝ) := by positivity
    linarith only [hlogD1, hMT_lin, hnn]
  have hpK_le : 4096 * Real.log (D : ℝ) / (d : ℝ) ≤ 1 / 2 := by
    have hlog_le : Real.log (D : ℝ) ≤ Real.log ((D : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have h1 : 4096 * Real.log (D : ℝ) / (d : ℝ) ≤ 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hd_pos.le
      have hnn : 0 ≤ Real.log ((D : ℝ) + 1) := Real.log_nonneg (by linarith only [hD_pos])
      linarith only [hlog_le, hnn]
    linarith only [h1, hα_le]
  have hp0_le : 100 * Real.log (Real.log (d : ℝ)) / (d : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hd_pos]
    have hll_le : Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos hlogd_pos]
    have hA3 : 4 * Real.log (d : ℝ) ≤ (A + 3) * Real.log (d : ℝ) := by
      nlinarith only [hA, hlogd_pos]
    linarith only [hll_le, hA3, hMT_lin, hlogd_pos]
  rcases hℱ_full C₀ hC₀ℱ with ⟨_, hC₀_conn, _, hC₀_k, hC₀_a⟩
  rcases hC_bounds C₀ hC₀ℱ with ⟨_, _, hC₀_min, hC₀_max⟩
  have hC₀_dk : d * C₀.card ≤ 2 * (inducedFin G C₀).edgeSet.ncard := by
    have : d * C₀.card = d * k := by rw [hC₀_k]
    omega
  rcases stage_c_block_lll (inducedFin G C₀) J₁ ℬ hC₀_conn (by omega) (by omega) hD_ge_d hℓ1
      (by omega) (hC₀_k ▸ hk_ge) hC₀_dk hJ₁_deg hℬ_disj
      (fun b hb => (hℬ_spec b hb).2.2.1) (by simpa [hC₀_a] using hGoodC₀) hpK_le with
    ⟨ω_K, hBlockHit, hMarkCard⟩
  -- Verify `hcnt_exp` via `stage_d_hcnt_exp_le`
  have hcnt_exp :
      let α : ℝ := 60000 * Real.log ((D : ℝ) + 1) / (d : ℝ)
      let M_T : ℕ := Nat.floor (6 * α * (k : ℝ))
      ((k * (D + 1) * (M_T * (4 * Δ) ^ M_T) * D ^ M_T * (4 * ℓ) ^ k : ℕ) : ℝ) ≤
        Real.exp (10 * (k : ℝ) * Real.log (Real.log (d : ℝ))) := by
    have hA3_le_d : (A + 3) * Real.log (d : ℝ) ≤ (d : ℝ) := by
      have hnn : 0 ≤ (A + 3) * Real.log (d : ℝ) := by positivity
      linarith only [hMT_lin, hnn]
    exact stage_d_hcnt_exp_le hA (by omega) hk_ge hD_pos hΔ_pos hℓ1 hlogd_ge8
      hloglogd_ge2 hD1_le h4ΔD_le hℓ_hi hα_le hA3_le_d hMT_log
  -- Residual dense-block-freeness of `J₀` (`J₀ ≤ subEdgeGraph J (J.edgeFinset \ ℬ.biUnion id)`)
  have hnodense_J₀ : ∀ X Y : Finset (Fin N), X.card = ℓ → Y.card = ℓ → Disjoint X Y →
      ((∑ x ∈ X, (Y.filter (J₀.Adj x)).card : ℕ) : ℝ) < (ℓ : ℝ) ^ 2 / 4 := by
    intro X Y hX hY hdisj
    have hle : ∑ x ∈ X, (Y.filter (J₀.Adj x)).card ≤
        ∑ x ∈ X, (Y.filter ((subEdgeGraph J (J.edgeFinset \ ℬ.biUnion id)).Adj x)).card := by
      refine Finset.sum_le_sum fun x _ => Finset.card_le_card fun y hy => ?_
      rcases Finset.mem_filter.mp hy with ⟨hyY, hadj⟩
      have hmem : s(x, y) ∈ J₀.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      rw [hJ₀_ef, hJ₁_ef] at hmem
      rcases Finset.mem_sdiff.mp hmem with ⟨h1, hnotB⟩
      rcases Finset.mem_sdiff.mp h1 with ⟨hJ, _⟩
      exact Finset.mem_filter.mpr ⟨hyY, SimpleGraph.mem_edgeFinset.mp hJ,
        Finset.mem_sdiff.mpr ⟨hJ, hnotB⟩⟩
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (hnodense_J X Y hX hY hdisj)
  -- Bound `|edgeImage φ \ J₁.edgeFinset| ≤ 3 * η * e` for any `φ : G.Copy H`
  have hLost_J₁ : ∀ φ : G.Copy H,
      ((edgeImage φ \ J₁.edgeFinset).card : ℝ) ≤ 3 * η * (e : ℝ) := by
    intro φ
    let L1 := G.edgeFinset.filter (fun eg => Sym2.map φ eg ∉ H₁.edgeFinset)
    let L2 := G.edgeFinset.filter (fun eg =>
      Sym2.map φ eg ∈ H₁.edgeFinset ∧ Sym2.map φ eg ∉ J.edgeFinset)
    have hsub : edgeImage φ \ J₁.edgeFinset ⊆
        (L1.image (Sym2.map φ)) ∪ ((L2.image (Sym2.map φ)) ∪ BadEdges) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxImg, hxNotJ₁⟩
      rcases Finset.mem_image.mp hxImg with ⟨eg, heg, rfl⟩
      by_cases h1 : Sym2.map φ eg ∈ H₁.edgeFinset
      · by_cases h2 : Sym2.map φ eg ∈ J.edgeFinset
        · rw [hJ₁_ef] at hxNotJ₁
          have hbad : Sym2.map φ eg ∈ BadEdges := by
            by_contra hnb; exact hxNotJ₁ (Finset.mem_sdiff.mpr ⟨h2, hnb⟩)
          exact Finset.mem_union_right _ (Finset.mem_union_right _ hbad)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨eg, Finset.mem_filter.mpr ⟨heg, h1, h2⟩, rfl⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨eg, Finset.mem_filter.mpr ⟨heg, h1⟩, rfl⟩)
    have hcard_nat : (edgeImage φ \ J₁.edgeFinset).card ≤ L1.card + L2.card + BadEdges.card := by
      calc (edgeImage φ \ J₁.edgeFinset).card
          ≤ ((L1.image (Sym2.map φ)) ∪ ((L2.image (Sym2.map φ)) ∪ BadEdges)).card :=
            Finset.card_le_card hsub
        _ ≤ (L1.image (Sym2.map φ)).card + ((L2.image (Sym2.map φ)) ∪ BadEdges).card :=
            Finset.card_union_le _ _
        _ ≤ L1.card + (L2.card + BadEdges.card) :=
            Nat.add_le_add Finset.card_image_le
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
        _ = L1.card + L2.card + BadEdges.card := by omega
    have hL1 : (L1.card : ℝ) ≤ η * (e : ℝ) := by
      have h1 := pruneDegGraph_lost_edges_le G H hΔ_deg hD_pos φ
      have h2 : 2 * (m : ℝ) * (Δ : ℝ) / (D : ℝ) ≤ η * (e : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hD_pos)]
        have hm' : 2 * (m : ℝ) * (Δ : ℝ) ≤ 2 * (Λ * (e : ℝ)) * (Δ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by norm_num))
            (Nat.cast_nonneg _)
        have hD' : 2 * Λ * (Δ : ℝ) ≤ η * (D : ℝ) := by
          linarith only [(div_le_iff₀ hη_pos).mp hD_lo]
        have hmul := mul_le_mul_of_nonneg_right hD' he_r.le
        linarith only [hm', hmul]
      exact h1.trans h2
    have hL2 : (L2.card : ℝ) ≤ η * (e : ℝ) := by
      have h1 := pruneHighHighGraph_lost_edges_of_copy_le G H H₁ hH₁H s_G hsG_pos.le hG_dens
        hP_pos φ
      have h2 : s_G * (2 * (m : ℝ) / (P : ℝ)) ≤ η * (e : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hP_pos)]
        have hm' : s_G * (2 * (m : ℝ)) ≤ s_G * (2 * (Λ * (e : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hsG_pos.le
        have hP' : 2 * Λ * s_G ≤ η * (P : ℝ) := by
          linarith only [(div_le_iff₀ hη_pos).mp hP_lo]
        have hmul := mul_le_mul_of_nonneg_right hP' he_r.le
        linarith only [hm', hmul]
      exact h1.trans h2
    have hcast : ((edgeImage φ \ J₁.edgeFinset).card : ℝ) ≤
        (L1.card : ℝ) + (L2.card : ℝ) + (BadEdges.card : ℝ) := by exact_mod_cast hcard_nat
    linarith only [hcast, hL1, hL2, hBad_le]
  -- Bound marked-block target edges `≤ η * e` for any `φ : G.Copy H`
  have hMark_cap : ∀ φ : G.Copy H,
      (((Finset.univ.filter (fun b : ℬ => ω_K b = true)).biUnion
        (fun b => edgeImage φ ∩ b.1)).card : ℝ) ≤ η * (e : ℝ) := by
    intro φ
    let σ : ℝ := B * Real.log (d : ℝ)
    have hσ_nn : 0 ≤ σ := by dsimp [σ]; positivity
    have hper : ∀ b : ℬ, ((edgeImage φ ∩ b.1).card : ℝ) ≤ 2 * σ * (ℓ : ℝ) := by
      intro b
      rcases (hℬ_spec b.1 b.2).2.2.2 with ⟨W, hWcard, hbW⟩
      exact block_target_capacity_le G H hσ_nn hloc b.1 W hWcard hbW φ
    have hsum_le : (((Finset.univ.filter (fun b : ℬ => ω_K b = true)).biUnion
        (fun b => edgeImage φ ∩ b.1)).card : ℝ) ≤
        ((Finset.univ.filter (fun b : ℬ => ω_K b = true)).card : ℝ) * (2 * σ * (ℓ : ℝ)) := by
      have h1 : (((Finset.univ.filter (fun b : ℬ => ω_K b = true)).biUnion
          (fun b => edgeImage φ ∩ b.1)).card : ℝ) ≤
          ∑ b ∈ Finset.univ.filter (fun b : ℬ => ω_K b = true),
            ((edgeImage φ ∩ b.1).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc _ ≤ ∑ _b ∈ Finset.univ.filter (fun b : ℬ => ω_K b = true), (2 * σ * (ℓ : ℝ)) :=
            h1.trans (Finset.sum_le_sum fun b _ => hper b)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hℬ_ub : (ℬ.card : ℝ) ≤ 4 * (m : ℝ) / (ℓ : ℝ) ^ 2 := by
      have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hℓ2_pos]
      have hJ_r : (J.edgeFinset.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hJ_edge_le_m
      linarith only [hℬ_card_bound, hJ_r]
    have hlogD_le : Real.log (D : ℝ) ≤ (A + 3) * Real.log (d : ℝ) := by
      calc Real.log (D : ℝ) ≤ Real.log ((d : ℝ) ^ (A + 3)) :=
            Real.log_le_log (Nat.cast_pos.mpr hD_pos) (by linarith only [hD1_le])
        _ = (A + 3) * Real.log (d : ℝ) := Real.log_rpow hd_pos _
    have hpK_ub : 4096 * Real.log (D : ℝ) / (d : ℝ) ≤
        4096 * (A + 3) * Real.log (d : ℝ) / (d : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hd_pos.le
      linarith only [hlogD_le]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
    calc (((Finset.univ.filter (fun b : ℬ => ω_K b = true)).biUnion
          (fun b => edgeImage φ ∩ b.1)).card : ℝ)
        ≤ (2 * (4096 * Real.log (D : ℝ) / (d : ℝ)) * (ℬ.card : ℝ)) * (2 * σ * (ℓ : ℝ)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_right hMarkCard (by positivity))
      _ ≤ (2 * (4096 * (A + 3) * Real.log (d : ℝ) / (d : ℝ)) * (4 * (m : ℝ) / (ℓ : ℝ) ^ 2)) *
            (2 * σ * (ℓ : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpK_ub (by norm_num)) hℬ_ub
            (Nat.cast_nonneg _) (by positivity)
      _ ≤ (2 * (4096 * (A + 3) * Real.log (d : ℝ) / (d : ℝ)) *
            (4 * (M * (d : ℝ) * (e : ℝ)) / (ℓ : ℝ) ^ 2)) * (2 * σ * (ℓ : ℝ)) := by
          have hm_ub : (m : ℝ) ≤ M * (d : ℝ) * (e : ℝ) :=
            hm_le.trans (mul_le_mul_of_nonneg_right hΛ_hi he_r.le)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_ub (by norm_num))
            (by positivity)
      _ = (65536 * B * M * (A + 3) * (Real.log (d : ℝ)) ^ 2 / (ℓ : ℝ)) * (e : ℝ) := by
          dsimp [σ]; field_simp [hd_pos.ne', hℓ_pos.ne']; ring
      _ ≤ η * (e : ℝ) := mul_le_mul_of_nonneg_right hcap_η he_r.le
  exact ⟨k, a, D, Δ, C₀, ℬ, J₁, J₀, inferInstance, inferInstance, ω_K,
    hC₀_k, hC₀_a, hC₀_conn, hk_ge, ha_ge, hD_ge_d, h4ℓ_le_d, hC₀_min, hC₀_max,
    hJ₁_deg, hJ₀_deg, hJ₁J.trans hJH, (hJ₀J₁.trans hJ₁J).trans hJH, hJ₀_ef, hℬ_disj,
    hα_le, hp0_le, hcnt_exp, hnodense_J₀, by simpa [hC₀_a] using hBlockHit, hLost_J₁, hMark_cap⟩

/-- Shared blue-copy accounting helper for Propositions 6.1 and 6.2. -/
private lemma blue_copy_residual_accounting {n N : ℕ} {η : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H J₁ J₀ : SimpleGraph (Fin N)) [DecidableRel H.Adj] [DecidableRel J₁.Adj] [DecidableRel J₀.Adj]
    (ℬ : Finset (Finset (Sym2 (Fin N)))) (ω_K : ℬ → Bool) (ω₀ : J₀.edgeFinset → Bool)
    (hJ₀_ef : J₀.edgeFinset = J₁.edgeFinset \ ℬ.biUnion id)
    (φ : G.Copy H)
    (hLost_J₁ : ((edgeImage φ \ J₁.edgeFinset).card : ℝ) ≤ 3 * η * (G.edgeSet.ncard : ℝ))
    (hMark_cap : (((Finset.univ.filter (fun b : ℬ => ω_K b = true)).biUnion
      (fun b => edgeImage φ ∩ b.1)).card : ℝ) ≤ η * (G.edgeSet.ncard : ℝ))
    (hBlue : ∀ e ∈ edgeImage φ,
      e ∉ J₁.edgeFinset ∨
      (∃ b : ℬ, e ∈ b.1 ∧ ω_K b = true) ∨
      (∃ h : e ∈ J₀.edgeFinset, ω₀ ⟨e, h⟩ = true)) :
    ((edgeImage φ \ J₀.edgeFinset).card : ℝ) ≤ 4 * η * (G.edgeSet.ncard : ℝ) ∧
    (∀ e : J₀.edgeFinset, e.1 ∈ edgeImage φ → ω₀ e = true) ∧
    (Finset.univ.filter (fun e : J₀.edgeFinset => e.1 ∈ edgeImage φ)).card +
      (edgeImage φ \ J₀.edgeFinset).card = G.edgeSet.ncard := by
  have hsub : edgeImage φ \ J₀.edgeFinset ⊆
      (edgeImage φ \ J₁.edgeFinset) ∪
      (Finset.univ.filter (fun b : ℬ => ω_K b = true)).biUnion
        (fun b => edgeImage φ ∩ b.1) := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heImg, heNotJ₀⟩
    rcases hBlue e heImg with hnotJ₁ | ⟨b, heb, hωb⟩ | ⟨hJ₀, _⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heImg, hnotJ₁⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωb⟩, Finset.mem_inter.mpr ⟨heImg, heb⟩⟩)
    · exact absurd hJ₀ heNotJ₀
  have hcard_le : (edgeImage φ \ J₀.edgeFinset).card ≤
      (edgeImage φ \ J₁.edgeFinset).card +
      ((Finset.univ.filter (fun b : ℬ => ω_K b = true)).biUnion
        (fun b => edgeImage φ ∩ b.1)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hlost_J₀ : ((edgeImage φ \ J₀.edgeFinset).card : ℝ) ≤ 4 * η * (G.edgeSet.ncard : ℝ) := by
    have hcast : ((edgeImage φ \ J₀.edgeFinset).card : ℝ) ≤
        ((edgeImage φ \ J₁.edgeFinset).card : ℝ) +
        (((Finset.univ.filter (fun b : ℬ => ω_K b = true)).biUnion
          (fun b => edgeImage φ ∩ b.1)).card : ℝ) := by exact_mod_cast hcard_le
    linarith only [hcast, hLost_J₁, hMark_cap]
  have hall_blue : ∀ e : J₀.edgeFinset, e.1 ∈ edgeImage φ → ω₀ e = true := by
    intro e heImg
    have heJ₀ : e.1 ∈ J₁.edgeFinset \ ℬ.biUnion id := hJ₀_ef ▸ e.2
    rcases Finset.mem_sdiff.mp heJ₀ with ⟨heJ₁, heNotB⟩
    rcases hBlue e.1 heImg with hnotJ₁ | ⟨b, heb, _⟩ | ⟨_, hω⟩
    · exact absurd heJ₁ hnotJ₁
    · exact absurd (Finset.mem_biUnion.mpr ⟨b.1, b.2, heb⟩) heNotB
    · exact hω
  have hbij : (Finset.univ.filter (fun e : J₀.edgeFinset => e.1 ∈ edgeImage φ)).card =
      (edgeImage φ ∩ J₀.edgeFinset).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, e.2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      rcases Finset.mem_inter.mp he with ⟨heImg, heJ₀⟩
      exact ⟨⟨e, heJ₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heImg⟩, rfl⟩
  have hsum : (Finset.univ.filter (fun e : J₀.edgeFinset => e.1 ∈ edgeImage φ)).card +
      (edgeImage φ \ J₀.edgeFinset).card = G.edgeSet.ncard := by
    rw [hbij, Finset.card_inter_add_card_sdiff, edgeImage,
      Finset.card_image_of_injective _
        (Sym2.map.injective (show Function.Injective (φ : Fin n → Fin N) from φ.injective)),
      SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
  exact ⟨hlost_J₀, hall_blue, hsum⟩

/-- Shared asymptotic threshold bundling `exists_high_diversity_class_of_sizeRamsey_le` with
all large-`d` inequalities needed by `dense_block_stages_a_to_c` and Propositions 6.1–6.2. -/
private lemma dense_block_asymptotic_threshold (A M B : ℝ) (hA : 1 ≤ A) (_hM : 1 ≤ M)
    (_hB : 1 ≤ B) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ d₀ : ℕ, 64 ≤ d₀ ∧
      (∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ A) →
        (sizeRamsey G G : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) * (G.edgeSet.ncard : ℝ) →
        ∃ (k a : ℕ) (𝒞 : Finset (Finset (Fin n))),
          (∀ C ∈ 𝒞, C.Nonempty ∧ (inducedFin G C).Connected ∧
            (∀ u ∈ C, ∀ v : Fin n, G.Adj u v → v ∈ C) ∧
            C.card = k ∧ (inducedFin G C).edgeSet.ncard = a) ∧
          (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ →
            IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂)) ∧
          Real.exp ((a : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - K₀)) ≤
            (𝒞.card : ℝ)) ∧
      (∀ d : ℕ, d₀ ≤ d →
        8 ≤ Real.log (d : ℝ) ∧
        2 ≤ Real.log (Real.log (d : ℝ)) ∧
        M ≤ (d : ℝ) ∧
        16 * M * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) ^ (2 : ℕ) ∧
        360000 * (A + 3) * (2 * A + 4) * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) ∧
        2000 * (Real.log (d : ℝ)) ^ 13 ≤ (d : ℝ) ∧
        8000 * Real.log (Real.log (d : ℝ)) +
          2000 * (12 + Real.log (60000 * M ^ 2 * (A + 1)) + K₀) ≤ Real.log (d : ℝ) ∧
        1048576 * B * M * (A + 3) ≤ (Real.log (d : ℝ)) ^ 2) := by
  rcases exists_high_diversity_class_of_sizeRamsey_le A hA with ⟨K₀, hK₀, d_div, _, hdiv⟩
  let C_big : ℝ := 2000 * (12 + Real.log (60000 * M ^ 2 * (A + 1)) + K₀)
  let C_log : ℝ := max (max 8 (1048576 * B * M * (A + 3)))
    (2 * (8000 * Real.log 16000 + C_big))
  have hev1 := eventually_log_ge C_log
  have hev2 := eventually_log_log_ge 2
  have hev3 : ∀ᶠ d : ℕ in Filter.atTop, M ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop M)
  have hev4 := eventually_const_mul_log_pow_le_rpow (16 * M) 2 (ε := 2) (by norm_num)
  have hev5 := eventually_const_mul_log_pow_le_rpow
    (360000 * (A + 3) * (2 * A + 4)) 2 (ε := 1) (by norm_num)
  have hev6 := eventually_const_mul_log_pow_le_rpow 2000 13 (ε := 1) (by norm_num)
  have hev := (((hev1.and hev2).and (hev3.and hev4)).and (hev5.and hev6))
  rcases Filter.eventually_atTop.mp hev with ⟨d₁, hd₁⟩
  let d₀ : ℕ := max (max 64 d_div) d₁
  refine ⟨K₀, hK₀, d₀, le_trans (le_max_left 64 d_div) (le_max_left _ _), ?_, ?_⟩
  · intro d n G _ hd hn hδ hΔ hsr
    have hd_div : d_div ≤ d := le_trans (le_trans (le_max_right 64 d_div) (le_max_left _ _)) hd
    exact hdiv d n G hd_div hn hδ hΔ hsr
  · intro d hd
    rcases hd₁ d (le_trans (le_max_right _ _) hd) with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩
    have hlog8 : 8 ≤ Real.log (d : ℝ) :=
      le_trans (le_trans (le_max_left 8 _) (le_max_left _ _)) h1
    have hlog_pos : 0 < Real.log (d : ℝ) := by linarith only [hlog8]
    have h16M : 16 * M * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) ^ (2 : ℕ) := by
      simpa [Real.rpow_two] using h4
    have hMT : 360000 * (A + 3) * (2 * A + 4) * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) := by
      simpa [Real.rpow_one] using h5
    have h2000 : 2000 * (Real.log (d : ℝ)) ^ 13 ≤ (d : ℝ) := by
      simpa [Real.rpow_one] using h6
    have hbig : 8000 * Real.log (Real.log (d : ℝ)) + C_big ≤ Real.log (d : ℝ) := by
      have hlog_ge : 2 * (8000 * Real.log 16000 + C_big) ≤ Real.log (d : ℝ) :=
        le_trans (le_max_right _ _) h1
      have hdecomp : Real.log (Real.log (d : ℝ)) =
          Real.log 16000 + Real.log (Real.log (d : ℝ) / 16000) := by
        have heq : Real.log (d : ℝ) = (16000 : ℝ) * (Real.log (d : ℝ) / 16000) := by ring
        conv_lhs => rw [heq]
        exact Real.log_mul (by norm_num) (by positivity)
      have hsub := Real.log_le_sub_one_of_pos (show 0 < Real.log (d : ℝ) / 16000 by positivity)
      linarith only [hdecomp, hsub, hlog_ge]
    have hcap : 1048576 * B * M * (A + 3) ≤ (Real.log (d : ℝ)) ^ 2 := by
      have hcap1 : 1048576 * B * M * (A + 3) ≤ Real.log (d : ℝ) :=
        le_trans (le_trans (le_max_right 8 _) (le_max_left _ _)) h1
      nlinarith only [hcap1, hlog8]
    exact ⟨hlog8, h2, h3, h16M, hMT, h2000, hbig, hcap⟩

/-- Proposition 6.1 (Dense-block extraction): if `G` has minimum degree `≥ d`, maximum degree
`≤ d^A`, and every vertex subset `U` of size `≤ 2 ⌈(log d)^4⌉` has at most `B log d · |U|`
induced edges, then `sizeRamsey G G > (1 / 10000) * (d / log log d) * e(G)`. -/
theorem dense_block_sizeRamsey_bound (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 16 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ A) →
        (∀ U : Finset (Fin n),
          (U.card : ℝ) ≤ 2 * (Nat.ceil ((Real.log (d : ℝ)) ^ 4) : ℝ) →
          ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ)) →
        c * ((d : ℝ) / Real.log (Real.log (d : ℝ))) * (G.edgeSet.ncard : ℝ) <
          (sizeRamsey G G : ℝ) := by
  classical
  rcases dense_block_asymptotic_threshold A 1 B hA le_rfl hB with
    ⟨K₀, hK₀, d₀, hd₀64, hdiv_thm, hasymp⟩
  refine ⟨1 / 10000, by norm_num, d₀, by omega, ?_⟩
  intro d n G _ hd hn hδ hΔ hloc_r
  rcases hasymp d hd with
    ⟨hlog8, hloglog2, _, h16M, hMT, h2000, hbig, hcap⟩
  have hd64 : 64 ≤ d := le_trans hd₀64 hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith only [hlog8]
  have hloglog_pos : 0 < Real.log (Real.log (d : ℝ)) := by linarith only [hloglog2]
  let e := G.edgeSet.ncard
  have he_pos : 0 < e := by
    have := minDeg_mul_card_le_two_mul_edges G hδ
    have : 0 < d * n := Nat.mul_pos (by omega) hn
    omega
  have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  let Λ : ℝ := (1 / 10000 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ))
  let η : ℝ := 1 / 16
  let ℓ : ℕ := Nat.ceil ((Real.log (d : ℝ)) ^ 4)
  by_contra hle
  push Not at hle
  have hsr_le_Λ : (sizeRamsey G G : ℝ) ≤ Λ * (e : ℝ) := by
    have hrew : (1 / 10000 : ℝ) * ((d : ℝ) / Real.log (Real.log (d : ℝ))) * (e : ℝ) =
        Λ * (e : ℝ) := by dsimp [Λ]; ring
    dsimp [e] at hrew ⊢; linarith only [hle, hrew]
  have hΛ_hi : Λ ≤ 1 * (d : ℝ) := by
    dsimp [Λ]
    rw [div_le_iff₀ hloglog_pos]
    nlinarith only [hd_pos, hloglog2]
  have hΛ_ge1 : 1 ≤ Λ := by
    dsimp [Λ]
    rw [le_div_iff₀ hloglog_pos]
    have hll_le : Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos hlogd_pos]
    have hlog2 : Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := by nlinarith only [hlog8]
    have hprod : (24 : ℝ) ≤ (A + 3) * (2 * A + 4) := by nlinarith only [hA]
    have h1 := mul_le_mul_of_nonneg_left hlog2
      (by positivity : 0 ≤ 360000 * (A + 3) * (2 * A + 4))
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 360000)) hlogd_pos.le
    linarith only [hll_le, h1, h2, hMT, hlogd_pos]
  have hsr_le_d2 : (sizeRamsey G G : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) * (e : ℝ) := by
    have h1 : Λ ≤ (d : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      nlinarith only [hΛ_hi, hd1]
    exact hsr_le_Λ.trans (mul_le_mul_of_nonneg_right h1 he_r.le)
  have hdiv := hdiv_thm d n G hd hn hδ hΔ hsr_le_d2
  have hη_lo : (Real.log (d : ℝ)) ^ (-2 : ℝ) ≤ η := by
    dsimp [η]
    rw [Real.rpow_neg hlogd_pos.le, Real.rpow_two,
      inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 16)]
    nlinarith only [hlog8]
  have hℓ_lo : (Real.log (d : ℝ)) ^ 4 ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by
      have : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 4 := by
        exact one_le_pow₀ (by linarith only [hlog8])
      linarith only [this, hℓ_lo]
    exact_mod_cast this
  have hℓ_hi : (ℓ : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 6 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (Real.log (d : ℝ)) ^ 4 by positivity)
    have hpow4 : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 4 := one_le_pow₀ (by linarith only [hlog8])
    have hpow46 : (Real.log (d : ℝ)) ^ 4 ≤ (Real.log (d : ℝ)) ^ 6 :=
      pow_le_pow_right₀ (by linarith only [hlog8]) (by omega)
    linarith only [hlt, hpow4, hpow46]
  have hcap_η : 65536 * B * 1 * (A + 3) * (Real.log (d : ℝ)) ^ 2 / (ℓ : ℝ) ≤ η := by
    dsimp [η]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hℓ1)]
    have h1 : 1048576 * B * 1 * (A + 3) * (Real.log (d : ℝ)) ^ 2 ≤ (Real.log (d : ℝ)) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hcap (sq_nonneg (Real.log (d : ℝ)))
      have hrew : (Real.log (d : ℝ)) ^ 2 * (Real.log (d : ℝ)) ^ 2 = (Real.log (d : ℝ)) ^ 4 := by
        ring
      linarith only [hmul, hrew]
    linarith only [h1, hℓ_lo]
  have hloc : ∀ U : Finset (Fin n), U.card ≤ 2 * ℓ →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ) := by
    intro U hU
    apply hloc_r U
    have hcast : (U.card : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast hU
    simpa [ℓ] using hcast
  rcases exists_min_sizeRamsey_host G with ⟨N, H, hH_edges, hIsRam⟩
  have hm_le : (H.edgeSet.ncard : ℝ) ≤ Λ * (e : ℝ) := by rw [hH_edges]; exact hsr_le_Λ
  rcases dense_block_stages_a_to_c G H hA le_rfl hB hK₀ hd64 hn hδ hΔ hloc hIsRam hm_le
      le_rfl hΛ_ge1 hΛ_hi hη_lo le_rfl hℓ1 hℓ_hi hcap_η hdiv hlog8 hloglog2 h16M hMT h2000 hbig
    with ⟨k, a, D, Δ, C₀, ℬ, J₁, J₀, _, _, ω_K,
      hC₀_k, hC₀_a, hC₀_conn, hk_ge, ha_ge, hD_ge_d, h4ℓ_le_d, hC₀_min, hC₀_max,
      hJ₁_deg, hJ₀_deg, hJ₁H, hJ₀H, hJ₀_ef, hℬ_disj,
      hα_le, hp0_le, hcnt_exp, hnodense_J₀, hBlockHit, hLost_J₁, hMark_cap⟩
  have hC₀_dk : d * C₀.card ≤ 2 * (inducedFin G C₀).edgeSet.ncard := by
    have : d * C₀.card = d * k := by rw [hC₀_k]
    omega
  rcases stage_d_residual_lll (inducedFin G C₀) J₁ J₀ hC₀_conn (by omega) hD_ge_d hℓ1
      (hC₀_k ▸ hk_ge) hC₀_dk h4ℓ_le_d hC₀_min hC₀_max
      hJ₁_deg hJ₀_deg hloglog2 hα_le hp0_le (by simpa [hC₀_k] using hcnt_exp) hnodense_J₀
      (Finset.univ : Finset J₀.edgeFinset) (fun e₀ => {e₀}) with ⟨ω₀, hResHit, hBlueCount⟩
  -- Bound the total number of blue edges in `J₀` by `e / 8`
  let p₀ : ℝ := 100 * Real.log (Real.log (d : ℝ)) / (d : ℝ)
  let q₀ : ℝ := Real.exp (-((C₀.card : ℝ) * Real.log (Real.log (d : ℝ))))
  have h2q0_le : Real.exp (2 * q₀) ≤ 2 := by
    have hk_r : (64 : ℝ) ≤ (C₀.card : ℝ) := by exact_mod_cast (by omega : 64 ≤ C₀.card)
    have hq_le : q₀ ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by nlinarith only [hk_r, hloglog2])
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith only [h2]
    have hq_quarter : q₀ ≤ 1 / 4 := by
      calc q₀ ≤ Real.exp (-2) := hq_le
        _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
        _ ≤ 1 / 4 := by
            rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 4)]; linarith only [he2]
    exact (Real.exp_le_exp.mpr (by linarith only [hq_quarter])).trans exp_half_le_two
  have hblue_J₀ : ((Finset.univ.filter (fun e₀ : J₀.edgeFinset => ω₀ e₀ = true)).card : ℝ) ≤
      (e : ℝ) / 8 := by
    have hlhs : (∑ e₀ : J₀.edgeFinset, if ∀ i ∈ ({e₀} : Finset J₀.edgeFinset), ω₀ i = true
        then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun e₀ : J₀.edgeFinset => ω₀ e₀ = true)).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [hlhs] at hBlueCount
    have hJ₀_le_m : (J₀.edgeFinset.card : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
      have hnat : J₀.edgeFinset.card ≤ H.edgeSet.ncard := by
        rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card' (s := J₀.edgeSet)]
        exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hJ₀H) (Set.toFinite _)
      exact_mod_cast hnat
    have hp0_pos : 0 < p₀ := by dsimp [p₀]; positivity
    have hrhs : (∑ e₀ : J₀.edgeFinset, (1 : ℝ) * p₀ ^ ({e₀} : Finset J₀.edgeFinset).card *
        Real.exp (2 * q₀ * (({e₀} : Finset J₀.edgeFinset).card : ℝ))) ≤ (e : ℝ) / 8 := by
      simp only [Finset.card_singleton, pow_one, Nat.cast_one, mul_one, one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hp2 : p₀ * Real.exp (2 * q₀) ≤ 2 * p₀ := by
        have := mul_le_mul_of_nonneg_left h2q0_le hp0_pos.le
        linarith only [this]
      calc (J₀.edgeFinset.card : ℝ) * (p₀ * Real.exp (2 * q₀))
          ≤ (H.edgeSet.ncard : ℝ) * (2 * p₀) :=
            mul_le_mul hJ₀_le_m hp2 (mul_nonneg hp0_pos.le (Real.exp_pos _).le) (Nat.cast_nonneg _)
        _ ≤ (Λ * (e : ℝ)) * (2 * p₀) :=
            mul_le_mul_of_nonneg_right hm_le (mul_nonneg (by norm_num) hp0_pos.le)
        _ = (1 / 50 : ℝ) * (e : ℝ) := by
            dsimp [Λ, p₀]; field_simp [hd_pos.ne', hloglog_pos.ne']; ring
        _ ≤ (e : ℝ) / 8 := by linarith only [he_r]
    exact hBlueCount.trans hrhs
  have hNoBlue : ∀ φ : G.Copy H,
      (∀ eg ∈ edgeImage φ,
        eg ∉ J₁.edgeFinset ∨
        (∃ b : ℬ, eg ∈ b.1 ∧ ω_K b = true) ∨
        (∃ h : eg ∈ J₀.edgeFinset, ω₀ ⟨eg, h⟩ = true)) → False := by
    intro φ hBφ
    rcases blue_copy_residual_accounting G H J₁ J₀ ℬ ω_K ω₀ hJ₀_ef φ
      (hLost_J₁ φ) (hMark_cap φ) hBφ with ⟨hlost_J₀, hall_blue, hsum⟩
    have hkept_le : (Finset.univ.filter (fun e₀ : J₀.edgeFinset => e₀.1 ∈ edgeImage φ)).card ≤
        (Finset.univ.filter (fun e₀ : J₀.edgeFinset => ω₀ e₀ = true)).card :=
      Finset.card_le_card fun e₀ he₀ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_blue e₀ (Finset.mem_filter.mp he₀).2⟩
    have hkept_r : ((Finset.univ.filter
        (fun e₀ : J₀.edgeFinset => e₀.1 ∈ edgeImage φ)).card : ℝ) ≤ (e : ℝ) / 8 :=
      (Nat.cast_le.mpr hkept_le).trans hblue_J₀
    have hsum_r : ((Finset.univ.filter
        (fun e₀ : J₀.edgeFinset => e₀.1 ∈ edgeImage φ)).card : ℝ) +
        ((edgeImage φ \ J₀.edgeFinset).card : ℝ) = (e : ℝ) := by exact_mod_cast hsum
    dsimp [η] at hlost_J₀
    linarith only [hsum_r, hkept_r, hlost_J₀, he_r]
  rcases exists_block_residual_coloring G H J₁ J₀ ℬ hℬ_disj hJ₁H hJ₀_ef C₀ ω_K ω₀
      (by simpa [hC₀_a] using hBlockHit) hResHit hNoBlue with ⟨R, hRH, hnoR, hnoB⟩
  rcases hIsRam R hRH with hR | hB'
  · exact hnoR hR
  · exact hnoB hB'

/-- Helper for Proposition 6.2: if the Stage-D residual coloring satisfies the expected blue-copy
bound `hBlueSum` over `Img_good`, then under the entropy hypothesis no edge-image set in `Img_good`
can be completely blue on its residual edges. -/
private lemma refined_entropy_no_good_blue
    {n N d c : ℕ} {A η : ℝ} {α : Type*}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin N))
    (Img_good : Finset (Finset (Sym2 (Fin N))))
    (T_img : Finset (Sym2 (Fin N)) → Finset α)
    (ω₀ : α → Bool)
    (hA : 1 ≤ A) (hd64 : 64 ≤ d) (hn : 0 < n) (hc64 : 64 ≤ c)
    (hδ : ∀ v : Fin n, d ≤ G.degree v)
    (hΔ : ∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ A)
    (hm_pos : 0 < H.edgeSet.ncard)
    (hm_d2 : (H.edgeSet.ncard : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) * (G.edgeSet.ncard : ℝ))
    (hlog8 : 8 ≤ Real.log (d : ℝ)) (hloglog2 : 2 ≤ Real.log (Real.log (d : ℝ)))
    (hMT : 360000 * (A + 3) * (2 * A + 4) * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ))
    (hp0_le : 100 * Real.log (Real.log (d : ℝ)) / (d : ℝ) ≤ 1 / 2)
    (hη_eq : η = (Real.log (d : ℝ)) ^ (-2 : ℝ)) (hη_hi : η ≤ 1 / 16)
    (hent : compEntropySum G ≤ (G.edgeSet.ncard : ℝ) *
      (Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - (Real.log 100 + 8)))
    (hImg_sub : ∀ E ∈ Img_good, ∃ φ : G.Copy H, edgeImage φ = E)
    (hImg_size : ∀ E ∈ Img_good, (1 - 4 * η) * (G.edgeSet.ncard : ℝ) ≤ ((T_img E).card : ℝ))
    (hBlueSum :
      let p₀ : ℝ := 100 * Real.log (Real.log (d : ℝ)) / (d : ℝ)
      let q₀ : ℝ := Real.exp (-((c : ℝ) * Real.log (Real.log (d : ℝ))))
      ∑ E ∈ Img_good, (if ∀ e₀ ∈ T_img E, ω₀ e₀ = true then (1 : ℝ) else 0) ≤
        ∑ E ∈ Img_good, (1 : ℝ) * p₀ ^ (T_img E).card *
          Real.exp (2 * q₀ * ((T_img E).card : ℝ))) :
    ∀ E ∈ Img_good, ¬(∀ e₀ ∈ T_img E, ω₀ e₀ = true) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith only [hlog8]
  have hloglog_pos : 0 < Real.log (Real.log (d : ℝ)) := by linarith only [hloglog2]
  let e := G.edgeSet.ncard
  have he_pos : 0 < e := by
    have := minDeg_mul_card_le_two_mul_edges G hδ
    have : 0 < d * n := Nat.mul_pos (by omega) hn
    omega
  have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  let p₀ : ℝ := 100 * Real.log (Real.log (d : ℝ)) / (d : ℝ)
  let q₀ : ℝ := Real.exp (-((c : ℝ) * Real.log (Real.log (d : ℝ))))
  have hp0_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hq0_quarter : q₀ ≤ 1 / 4 := by
    have hc_r : (64 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc64
    have hq_le : q₀ ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by nlinarith only [hc_r, hloglog2])
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith only [h2]
    calc q₀ ≤ Real.exp (-2) := hq_le
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ 1 / 4 := by
          rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 4)]; linarith only [he2]
  have hpeq_le1 : p₀ * Real.exp (2 * q₀) ≤ 1 := by
    have h2q : Real.exp (2 * q₀) ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith only [hq0_quarter])).trans exp_half_le_two
    have hmul := mul_le_mul_of_nonneg_left h2q hp0_pos.le
    linarith only [hmul, hp0_le]
  have hImg_exp : (Img_good.card : ℝ) ≤ Real.exp (compEntropySum G + (e : ℝ)) := by
    have hsub : Img_good ⊆ (Finset.univ : Finset (G.Copy H)).image edgeImage := by
      intro E hE
      rcases hImg_sub E hE with ⟨φ, rfl⟩
      exact Finset.mem_image.mpr ⟨φ, Finset.mem_univ _, rfl⟩
    have hsub_card : (Img_good.card : ℝ) ≤
        (((Finset.univ : Finset (G.Copy H)).image edgeImage).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have h3 : 4 * (2 * (2 : ℝ) + A + 4) * Real.log (d : ℝ) ≤ (d : ℝ) := by
      have hlog2 : Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := by nlinarith only [hlog8]
      have hprod : 6 * (A + 3) ≤ (A + 3) * (2 * A + 4) := by nlinarith only [hA]
      have h1 := mul_le_mul_of_nonneg_left hlog2
        (by positivity : 0 ≤ 360000 * (A + 3) * (2 * A + 4))
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 360000)) hlogd_pos.le
      have hA8 : 4 * (2 * (2 : ℝ) + A + 4) * Real.log (d : ℝ) ≤
          12 * (A + 3) * Real.log (d : ℝ) := by nlinarith only [hA, hlogd_pos]
      have hnn : 0 ≤ (A + 3) * Real.log (d : ℝ) := by positivity
      linarith only [hA8, h1, h2, hMT, hnn]
    exact hsub_card.trans (edgeImageSets_card_le_exp_entropy_add_e G H (by norm_num) hA
      (by omega) hn hm_pos hδ hΔ hm_d2 (by linarith only [hlog8]) h3)
  have hexp_neg : compEntropySum G + (e : ℝ) +
      (1 - 4 * η) * (e : ℝ) * Real.log (p₀ * Real.exp (2 * q₀)) < 0 := by
    have hlog_peq : Real.log (p₀ * Real.exp (2 * q₀)) ≤
        -(Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - (Real.log 100 + 1)) := by
      rw [Real.log_mul hp0_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hp0_log : Real.log p₀ =
          Real.log 100 + Real.log (Real.log (Real.log (d : ℝ))) - Real.log (d : ℝ) := by
        dsimp [p₀]
        rw [Real.log_div (mul_pos (by norm_num) hloglog_pos).ne' hd_pos.ne',
          Real.log_mul (by norm_num) hloglog_pos.ne']
      linarith only [hp0_log, hq0_quarter]
    have h1m4η_nn : 0 ≤ 1 - 4 * η := by linarith only [hη_hi]
    have hmid : (1 - 4 * η) * (e : ℝ) * Real.log (p₀ * Real.exp (2 * q₀)) ≤
        -(1 - 4 * η) * (e : ℝ) *
          (Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - (Real.log 100 + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_peq (mul_nonneg h1m4η_nn he_r.le)
      linarith only [hmul]
    have h4η_mul : 4 * η *
        (Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - (Real.log 100 + 1)) ≤ 1 := by
      have hlll_nn : 0 ≤ Real.log (Real.log (Real.log (d : ℝ))) :=
        Real.log_nonneg (by linarith only [hloglog2])
      have h100_nn : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
      have hle_logd : Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) -
          (Real.log 100 + 1) ≤ Real.log (d : ℝ) := by linarith only [hlll_nn, h100_nn]
      have hη_nn : 0 ≤ η := by rw [hη_eq]; positivity
      calc 4 * η * (Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) -
              (Real.log 100 + 1))
          ≤ 4 * η * Real.log (d : ℝ) :=
            mul_le_mul_of_nonneg_left hle_logd (by linarith only [hη_nn])
        _ = 4 / Real.log (d : ℝ) := by
            rw [hη_eq, Real.rpow_neg hlogd_pos.le, Real.rpow_two]
            field_simp [hlogd_pos.ne']
        _ ≤ 1 := (div_le_one hlogd_pos).mpr (by linarith only [hlog8])
    have h4η_e := mul_le_mul_of_nonneg_right h4η_mul he_r.le
    nlinarith only [hmid, h4η_e, hent, he_r]
  let ind : Finset (Sym2 (Fin N)) → ℝ := fun E' =>
    if ∀ e₀ ∈ T_img E', ω₀ e₀ = true then (1 : ℝ) else 0
  have hsum_lt1 : ∑ E ∈ Img_good, ind E < 1 :=
    lt_of_le_of_lt hBlueSum (sum_blue_image_lt_one Img_good T_img p₀ q₀ (compEntropySum G)
      (e : ℝ) (4 * η) hp0_pos hpeq_le1 hImg_exp hImg_size hexp_neg)
  intro E hE hall
  have hge1 : (1 : ℝ) ≤ ∑ E' ∈ Img_good, ind E' := by
    calc (1 : ℝ) = ind E := (ite_eq_left hall).symm
      _ ≤ ∑ E' ∈ Img_good, ind E' :=
          Finset.single_le_sum (f := ind) (fun E' _ => by dsimp [ind]; split_ifs <;> norm_num) hE
  linarith only [hge1, hsum_lt1]

/-- Proposition 6.2 (Refined entropy threshold): if `G` has minimum degree `≥ d`, maximum degree
`≤ d^A`, every vertex subset `U` of size `≤ 2 ⌈(log d)^6⌉` has at most `B log d · |U|` induced
edges, and `compEntropySum G ≤ e(G) (log d - log log log d - K)`, then
`sizeRamsey G G > M * d * e(G)`. -/
theorem refined_entropy_threshold (A M B : ℝ) (hA : 1 ≤ A) (hM : 1 ≤ M) (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 16 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ A) →
        (∀ U : Finset (Fin n),
          (U.card : ℝ) ≤ 2 * (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ) →
          ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ)) →
        compEntropySum G ≤ (G.edgeSet.ncard : ℝ) *
          (Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - K) →
        M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
  classical
  rcases dense_block_asymptotic_threshold A M B hA hM hB with
    ⟨K₀, hK₀, d₀, hd₀64, hdiv_thm, hasymp⟩
  let K : ℝ := Real.log 100 + 8
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
    linarith only [this]
  refine ⟨K, hK0, d₀, by omega, ?_⟩
  intro d n G _ hd hn hδ hΔ hloc_r hent
  rcases hasymp d hd with
    ⟨hlog8, hloglog2, hM_le_d, h16M, hMT, h2000, hbig, hcap⟩
  have hd64 : 64 ≤ d := le_trans hd₀64 hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith only [hlog8]
  have hloglog_pos : 0 < Real.log (Real.log (d : ℝ)) := by linarith only [hloglog2]
  let e := G.edgeSet.ncard
  have he_pos : 0 < e := by
    have := minDeg_mul_card_le_two_mul_edges G hδ
    have : 0 < d * n := Nat.mul_pos (by omega) hn
    omega
  have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  let Λ : ℝ := M * (d : ℝ)
  let η : ℝ := (Real.log (d : ℝ)) ^ (-2 : ℝ)
  let ℓ : ℕ := Nat.ceil ((Real.log (d : ℝ)) ^ 6)
  by_contra hle
  push Not at hle
  have hsr_le_Λ : (sizeRamsey G G : ℝ) ≤ Λ * (e : ℝ) := hle
  have hΛ_lo : (1 / 10000 : ℝ) * (d : ℝ) / Real.log (Real.log (d : ℝ)) ≤ Λ := by
    dsimp [Λ]
    rw [div_le_iff₀ hloglog_pos]
    have hMd : (d : ℝ) ≤ M * (d : ℝ) := by nlinarith only [hM, hd_pos]
    nlinarith only [hMd, hloglog2, hd_pos]
  have hΛ_ge1 : 1 ≤ Λ := by
    dsimp [Λ]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith only [hM, hd1]
  have hsr_le_d2 : (sizeRamsey G G : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) * (e : ℝ) := by
    have h1 : Λ ≤ (d : ℝ) ^ (2 : ℝ) := by
      dsimp [Λ]; rw [Real.rpow_two]; nlinarith only [hM_le_d, hd_pos]
    exact hsr_le_Λ.trans (mul_le_mul_of_nonneg_right h1 he_r.le)
  have hdiv := hdiv_thm d n G hd hn hδ hΔ hsr_le_d2
  have hη_hi : η ≤ 1 / 16 := by
    dsimp [η]
    rw [Real.rpow_neg hlogd_pos.le, Real.rpow_two,
      inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 16)]
    nlinarith only [hlog8]
  have hℓ_lo : (Real.log (d : ℝ)) ^ 6 ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by
      have : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 6 := one_le_pow₀ (by linarith only [hlog8])
      linarith only [this, hℓ_lo]
    exact_mod_cast this
  have hℓ_hi : (ℓ : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 6 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (Real.log (d : ℝ)) ^ 6 by positivity)
    have hpow6 : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 6 := one_le_pow₀ (by linarith only [hlog8])
    linarith only [hlt, hpow6]
  have hcap_η : 65536 * B * M * (A + 3) * (Real.log (d : ℝ)) ^ 2 / (ℓ : ℝ) ≤ η := by
    dsimp [η]
    rw [Real.rpow_neg hlogd_pos.le, Real.rpow_two, div_le_iff₀ (Nat.cast_pos.mpr hℓ1)]
    have h1 : 65536 * B * M * (A + 3) * (Real.log (d : ℝ)) ^ 2 ≤ (Real.log (d : ℝ)) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hcap (sq_nonneg (Real.log (d : ℝ)))
      have hrew : (Real.log (d : ℝ)) ^ 2 * (Real.log (d : ℝ)) ^ 2 = (Real.log (d : ℝ)) ^ 4 := by
        ring
      have hnn : 0 ≤ B * M * (A + 3) * (Real.log (d : ℝ)) ^ 2 := by positivity
      linarith only [hmul, hrew, hnn]
    have h2 : (Real.log (d : ℝ)) ^ 4 ≤ ((Real.log (d : ℝ)) ^ 2)⁻¹ * (ℓ : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left hℓ_lo (inv_nonneg.mpr (sq_nonneg (Real.log (d : ℝ))))
      have hrew : ((Real.log (d : ℝ)) ^ 2)⁻¹ * (Real.log (d : ℝ)) ^ 6 =
          (Real.log (d : ℝ)) ^ 4 := by
        field_simp [hlogd_pos.ne']
      linarith only [h3, hrew]
    linarith only [h1, h2]
  have hloc : ∀ U : Finset (Fin n), U.card ≤ 2 * ℓ →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ) := by
    intro U hU
    apply hloc_r U
    have hcast : (U.card : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast hU
    simpa [ℓ] using hcast
  rcases exists_min_sizeRamsey_host G with ⟨N, H, hH_edges, hIsRam⟩
  have hm_le : (H.edgeSet.ncard : ℝ) ≤ Λ * (e : ℝ) := by rw [hH_edges]; exact hsr_le_Λ
  have hm_pos : 0 < H.edgeSet.ncard := by
    rcases hIsRam ⊥ bot_le with hR | hB'
    · have hle0 := edgeSet_ncard_le_of_isContained hR
      have hbot : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
      omega
    · have hleH := edgeSet_ncard_le_of_isContained
        (isContained_trans hB' (isContained_of_le (sdiff_le : H \ ⊥ ≤ H)))
      omega
  rcases dense_block_stages_a_to_c G H hA hM hB hK₀ hd64 hn hδ hΔ hloc hIsRam hm_le
      hΛ_lo hΛ_ge1 le_rfl le_rfl hη_hi hℓ1 hℓ_hi hcap_η hdiv hlog8 hloglog2 h16M hMT h2000 hbig
    with ⟨k, a, D, Δ, C₀, ℬ, J₁, J₀, _, _, ω_K,
      hC₀_k, hC₀_a, hC₀_conn, hk_ge, ha_ge, hD_ge_d, h4ℓ_le_d, hC₀_min, hC₀_max,
      hJ₁_deg, hJ₀_deg, hJ₁H, _, hJ₀_ef, hℬ_disj,
      hα_le, hp0_le, hcnt_exp, hnodense_J₀, hBlockHit, hLost_J₁, hMark_cap⟩
  -- Apply Stage D LLL to good edge-image sets `Img_good` of `G` in `H`
  let Img : Finset (Finset (Sym2 (Fin N))) := (Finset.univ : Finset (G.Copy H)).image edgeImage
  let T_img : Finset (Sym2 (Fin N)) → Finset J₀.edgeFinset := fun E =>
    Finset.univ.filter (fun e₀ : J₀.edgeFinset => e₀.1 ∈ E)
  let Img_good : Finset (Finset (Sym2 (Fin N))) :=
    Img.filter (fun E => (1 - 4 * η) * (e : ℝ) ≤ ((T_img E).card : ℝ))
  have hC₀_dk : d * C₀.card ≤ 2 * (inducedFin G C₀).edgeSet.ncard := by
    have : d * C₀.card = d * k := by rw [hC₀_k]
    omega
  rcases stage_d_residual_lll (inducedFin G C₀) J₁ J₀ hC₀_conn (by omega) hD_ge_d hℓ1
      (hC₀_k ▸ hk_ge) hC₀_dk h4ℓ_le_d hC₀_min hC₀_max
      hJ₁_deg hJ₀_deg hloglog2 hα_le hp0_le (by simpa [hC₀_k] using hcnt_exp) hnodense_J₀
      Img_good T_img with ⟨ω₀, hResHit, hBlueSum⟩
  have hNoGoodBlue : ∀ E ∈ Img_good, ¬(∀ e₀ ∈ T_img E, ω₀ e₀ = true) := by
    apply refined_entropy_no_good_blue (c := C₀.card) G H Img_good T_img ω₀ hA hd64 hn (by omega)
      hδ hΔ hm_pos (by rw [hH_edges]; exact hsr_le_d2) hlog8 hloglog2 hMT hp0_le rfl hη_hi hent
    · intro E hE
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hE).1 with ⟨φ, _, hφ⟩
      exact ⟨φ, hφ⟩
    · intro E hE
      exact (Finset.mem_filter.mp hE).2
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun E _ => ?_)) hBlueSum
      by_cases h : ∀ e₀ ∈ T_img E, ω₀ e₀ = true
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
  have hNoBlue : ∀ φ : G.Copy H,
      (∀ eg ∈ edgeImage φ,
        eg ∉ J₁.edgeFinset ∨
        (∃ b : ℬ, eg ∈ b.1 ∧ ω_K b = true) ∨
        (∃ h : eg ∈ J₀.edgeFinset, ω₀ ⟨eg, h⟩ = true)) → False := by
    intro φ hBφ
    rcases blue_copy_residual_accounting G H J₁ J₀ ℬ ω_K ω₀ hJ₀_ef φ
      (hLost_J₁ φ) (hMark_cap φ) hBφ with ⟨hlost_J₀, hall_blue, hsum⟩
    have hsum_r : ((T_img (edgeImage φ)).card : ℝ) +
        ((edgeImage φ \ J₀.edgeFinset).card : ℝ) = (e : ℝ) := by exact_mod_cast hsum
    have hgood : edgeImage φ ∈ Img_good := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨φ, Finset.mem_univ _, rfl⟩, by linarith only [hsum_r, hlost_J₀]⟩
    exact hNoGoodBlue (edgeImage φ) hgood fun e₀ he₀ =>
      hall_blue e₀ (Finset.mem_filter.mp he₀).2
  rcases exists_block_residual_coloring G H J₁ J₀ ℬ hℬ_disj hJ₁H hJ₀_ef C₀ ω_K ω₀
      (by simpa [hC₀_a] using hBlockHit) hResHit hNoBlue with ⟨R, hRH, hnoR, hnoB⟩
  rcases hIsRam R hRH with hR | hB'
  · exact hnoR hR
  · exact hnoB hB'

/-- Class-diversity consequence of Proposition 6.2: under the degree, local-density, and linear
size-Ramsey hypotheses, some `(k, a)` class contains at least
`exp(a * (log d - log log log d - K))` pairwise non-isomorphic connected components. -/
theorem refined_class_diversity_exists :
    ∀ A M B : ℝ, 1 ≤ A → 1 ≤ M → 1 ≤ B →
      ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 16 ≤ d₀ ∧
        ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          d₀ ≤ d → 0 < n →
          (∀ v : Fin n, d ≤ G.degree v) →
          (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ A) →
          (∀ U : Finset (Fin n),
            (U.card : ℝ) ≤ 2 * (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ) →
            ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ)) →
          (sizeRamsey G G : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ) →
          ∃ (k a : ℕ) (𝒞 : Finset (Finset (Fin n))),
            (∀ C ∈ 𝒞, C.Nonempty ∧ (inducedFin G C).Connected ∧
              (∀ u ∈ C, ∀ v : Fin n, G.Adj u v → v ∈ C) ∧
              C.card = k ∧ (inducedFin G C).edgeSet.ncard = a) ∧
            (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ →
              IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂)) ∧
            Real.exp ((a : ℝ) * (Real.log (d : ℝ) -
              Real.log (Real.log (Real.log (d : ℝ))) - K)) ≤ (𝒞.card : ℝ) := by
  intro A M B hA hM hB
  rcases refined_entropy_threshold A M B hA hM hB with ⟨K', hK'0, d₀, hd₀16, hprop⟩
  refine ⟨K' + 1, by linarith only [hK'0], d₀, hd₀16, ?_⟩
  intro d n G _ hd hn hδ hΔ hloc hsr
  have hent : (G.edgeSet.ncard : ℝ) *
      ((Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - (K' + 1)) + 1) <
      compEntropySum G := by
    by_contra hle
    push Not at hle
    have hle' : compEntropySum G ≤ (G.edgeSet.ncard : ℝ) *
        (Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - K') := by
      have : Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - (K' + 1) + 1 =
          Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - K' := by ring
      rwa [this] at hle
    linarith only [hprop d n G hd hn hδ hΔ hloc hle', hsr]
  exact exists_diverse_class_of_entropy_gt G hn (le_trans hd₀16 hd) hδ _ hent

end Erdos911Ws44


