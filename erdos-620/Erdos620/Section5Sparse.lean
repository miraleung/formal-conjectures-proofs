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

public import Erdos620.Defs
public import Erdos620.GraphConst
public import Erdos620.Section5Base

/-!
# Section 5 Sparse & Asymmetric Intersection Bounds and Deterministic Deduction (Erdős 620)

This module formalizes the second half of Section 5 for the upper bound in Erdős Problem 620:
- `boolSets` and `bipEdges`: set family and bipartite intersection-graph edge counts from a
  Boolean incidence matrix `M : Fin m → Fin N → Bool`.
- `sum_boolMatWeight_disjoint_cols_le`: joint column-degree upper tail for disjoint set families.
- `prob_sparse_inter_bad_le` (Lemma 5.4): sparse intersection probability bound.
- `prob_asym_inter_bad_le` (Lemma 5.5): asymmetric intersection probability bound.
- `card_closedOffDiag_le_of_good` (Lemma 5.1): deterministic upper bound on `closedOffDiag`
  from Properties 5.0, 5.2, 5.4, 5.5, and 5.6.
-/

@[expose] public section

namespace Erdos620.Upper

/-! ### 1. Matrix-induced set family and bipartite intersection edges -/

/-- Decidability of adjacency in the intersection graph of a finite set family. -/
instance instDecidableRelInterGraphAdj {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (sets : ι → Finset V) : DecidableRel (interGraph sets).Adj := fun i j =>
  decidable_of_iff (i ≠ j ∧ sets i ∩ sets j ≠ ∅) (by
    rw [interGraph_adj, Finset.nonempty_iff_ne_empty])

/-- The set family on `Fin N` defined by the rows of a Boolean matrix `M`. -/
def boolSets {m N : ℕ} (M : Fin m → Fin N → Bool) (i : Fin m) : Finset (Fin N) :=
  Finset.univ.filter (fun u => M i u = true)

/-- The number of ordered pairs `(y, z) ∈ Y × Z` that are adjacent in `interGraph (boolSets M)`. -/
def bipEdges {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) : ℕ :=
  ((Y.product Z).filter (fun e => (interGraph (boolSets M)).Adj e.1 e.2)).card

private lemma mem_boolSets {m N : ℕ} {M : Fin m → Fin N → Bool} {i : Fin m} {u : Fin N} :
    u ∈ boolSets M i ↔ M i u = true := by
  simp [boolSets]

private lemma bipEdges_comm {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) :
    bipEdges M Y Z = bipEdges M Z Y := by
  unfold bipEdges
  refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, (interGraph (boolSets M)).symm.symm _ _ he.2⟩
  · intro e1 _ e2 _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro e he
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at he
    refine ⟨(e.2, e.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    exact ⟨⟨he.1.2, he.1.1⟩, (interGraph (boolSets M)).symm.symm _ _ he.2⟩

private lemma bipEdges_le_card_mul {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) :
    bipEdges M Y Z ≤ Y.card * Z.card := by
  calc
    bipEdges M Y Z ≤ (Y.product Z).card := Finset.card_filter_le _ _
    _ = Y.card * Z.card := Finset.card_product Y Z

private lemma bipEdges_le_sum_degIn {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) :
    bipEdges M Y Z ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u),
        degIn M Y u * degIn M Z u := by
  set D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
  have hsub :
      (Y.product Z).filter (fun e => (interGraph (boolSets M)).Adj e.1 e.2) ⊆
        D.biUnion fun u =>
          (Y.filter (fun i => M i u = true)) ×ˢ (Z.filter (fun i => M i u = true)) := by
    intro e he
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, interGraph_adj] at he
    rcases he.2.2 with ⟨u, hu⟩
    rw [Finset.mem_inter, mem_boolSets, mem_boolSets] at hu
    have hy : e.1 ∈ Y.filter (fun i => M i u = true) := Finset.mem_filter.mpr ⟨he.1.1, hu.1⟩
    have hz : e.2 ∈ Z.filter (fun i => M i u = true) := Finset.mem_filter.mpr ⟨he.1.2, hu.2⟩
    have huD : u ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        Finset.card_pos.mpr ⟨e.1, hy⟩, Finset.card_pos.mpr ⟨e.2, hz⟩⟩
    exact Finset.mem_biUnion.mpr ⟨u, huD, Finset.mem_product.mpr ⟨hy, hz⟩⟩
  calc
    bipEdges M Y Z
      ≤ (D.biUnion fun u =>
          (Y.filter (fun i => M i u = true)) ×ˢ (Z.filter (fun i => M i u = true))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ D,
          ((Y.filter (fun i => M i u = true)) ×ˢ (Z.filter (fun i => M i u = true))).card :=
        Finset.card_biUnion_le
    _ = ∑ u ∈ D, degIn M Y u * degIn M Z u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_product, degIn, degIn]

private lemma degIn_mono {m N : ℕ} (M : Fin m → Fin N → Bool) {Y1 Y2 : Finset (Fin m)}
    (hsub : Y1 ⊆ Y2) (u : Fin N) : degIn M Y1 u ≤ degIn M Y2 u :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-! ### 2. Elementary analytic and combinatorial helpers -/

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_nat (t a) (s.biUnion t) f).trans (Nat.add_le_add_left ih _)

private lemma choose_le_pow_real (n k : ℕ) : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  have hnat : n.choose k ≤ n ^ k := by
    have h1 : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
    exact le_trans (Nat.le_mul_of_pos_left _ hfac) h1
  exact_mod_cast hnat

private lemma pow_le_rpow_inv_pow {x : ℝ} (hx : 1 ≤ x) {K u A : ℕ} (hK : 1 ≤ K)
    (hKuA : K * u ≤ A) :
    x ^ u ≤ (x ^ ((1 : ℝ) / (K : ℝ))) ^ A := by
  have hx0 : 0 ≤ x := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (u : ℝ) ≤ (A : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    have hKuA' : ((K * u : ℕ) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hKuA
    push_cast at hKuA'
    linarith
  calc
    x ^ u = x ^ (u : ℝ) := (Real.rpow_natCast x u).symm
    _ ≤ x ^ ((A : ℝ) / (K : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx hle
    _ = x ^ (((1 : ℝ) / (K : ℝ)) * (A : ℝ)) := by ring_nf
    _ = (x ^ ((1 : ℝ) / (K : ℝ))) ^ (A : ℝ) := Real.rpow_mul hx0 _ _
    _ = (x ^ ((1 : ℝ) / (K : ℝ))) ^ A := Real.rpow_natCast _ A

private lemma sum_Icc_pow_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ 2 * r := by
  have hgeom : ∀ k : ℕ, (1 - r) * (∑ j ∈ Finset.range k, r ^ j) = 1 - r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hrange : ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
    have h1 := hgeom n
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
    have hs0 : 0 ≤ ∑ j ∈ Finset.range n, r ^ j :=
      Finset.sum_nonneg fun j _ => pow_nonneg hr0 j
    nlinarith
  have hshift : ∑ k ∈ Finset.Icc 1 n, r ^ k = r * ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k1 hk1 k2 hk2 h
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk']
      rw [pow_succ']
  rw [hshift]
  nlinarith

private lemma sum_range_pow_two (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℝ) ^ j = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_pow_two_le_two_mul_of_le (S : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ y ∈ S, (2 : ℝ) ^ y ≤ B) :
    ∑ y ∈ S, (2 : ℝ) ^ y ≤ 2 * B := by
  by_cases hne : S.Nonempty
  · set ym := S.max' hne
    have hsub : S ⊆ Finset.range (ym + 1) := by
      intro y hy
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' S y hy)
    have hym_mem : ym ∈ S := Finset.max'_mem S hne
    calc
      ∑ y ∈ S, (2 : ℝ) ^ y
        ≤ ∑ y ∈ Finset.range (ym + 1), (2 : ℝ) ^ y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (by norm_num) _
      _ = (2 : ℝ) ^ (ym + 1) - 1 := sum_range_pow_two (ym + 1)
      _ ≤ 2 * (2 : ℝ) ^ ym := by rw [pow_succ]; linarith
      _ ≤ 2 * B := by linarith [hS ym hym_mem]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith

private lemma sum_Icc_pow_two_le_four_mul {Mmax : ℕ} (hMmax : 1 ≤ Mmax) :
    ∑ y ∈ Finset.Icc 1 (Nat.log 2 Mmax + 1), (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ) := by
  set L := Nat.log 2 Mmax + 1
  have hlog : 2 ^ Nat.log 2 Mmax ≤ Mmax := Nat.pow_log_le_self 2 (by omega)
  have h2L : (2 : ℝ) ^ L ≤ 2 * (Mmax : ℝ) := by
    have hnat : 2 ^ L ≤ 2 * Mmax := by
      calc
        2 ^ L = 2 ^ Nat.log 2 Mmax * 2 := pow_succ 2 (Nat.log 2 Mmax)
        _ ≤ Mmax * 2 := Nat.mul_le_mul_right 2 hlog
        _ = 2 * Mmax := mul_comm _ _
    exact_mod_cast hnat
  have hsub : Finset.Icc 1 L ⊆ Finset.range (L + 1) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    rw [Finset.mem_range]
    omega
  calc
    ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y
      ≤ ∑ y ∈ Finset.range (L + 1), (2 : ℝ) ^ y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (by norm_num) _
    _ = (2 : ℝ) ^ (L + 1) - 1 := sum_range_pow_two (L + 1)
    _ ≤ 2 * (2 : ℝ) ^ L := by rw [pow_succ]; linarith
    _ ≤ 4 * (Mmax : ℝ) := by linarith

/-! ### 3. Joint disjoint-set column-degree upper tail -/

/-- Joint upper tail bound for column degrees in two disjoint row subsets `Y` and `Z`. -/
theorem sum_boolMatWeight_disjoint_cols_le
    {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Y Z : Finset (Fin m)} (hdisj : Disjoint Y Z)
    (D : Finset (Fin N)) (a b : Fin N → ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if (∀ u ∈ D, a u ≤ degIn M Y u ∧ b u ≤ degIn M Z u)
        then boolMatWeight p M else 0) ≤
      ∏ u ∈ D, ((Y.card.choose (a u) : ℝ) * (Z.card.choose (b u) : ℝ) * p ^ (a u + b u)) := by
  classical
  let FamA : Finset (Fin N → Finset (Fin m)) :=
    Fintype.piFinset fun u => if u ∈ D then Y.powersetCard (a u) else {∅}
  let FamB : Finset (Fin N → Finset (Fin m)) :=
    Fintype.piFinset fun u => if u ∈ D then Z.powersetCard (b u) else {∅}
  let Fam : Finset ((Fin N → Finset (Fin m)) × (Fin N → Finset (Fin m))) := FamA ×ˢ FamB
  let mkE : (Fin N → Finset (Fin m)) × (Fin N → Finset (Fin m)) → Finset (Fin m × Fin N) :=
    fun AB => D.biUnion fun u =>
      (AB.1 u).image (fun i => (i, u)) ∪ (AB.2 u).image (fun i => (i, u))
  have hcov : ∀ M : Fin m → Fin N → Bool,
      (∀ u ∈ D, a u ≤ degIn M Y u ∧ b u ≤ degIn M Z u) →
      ∃ AB ∈ Fam, ∀ e ∈ mkE AB, M e.1 e.2 = true := by
    intro M hM
    have hchA : ∀ u : Fin N, ∃ s : Finset (Fin m),
        (u ∈ D → s ⊆ Y.filter (fun i => M i u = true) ∧ s.card = a u) ∧
        (u ∉ D → s = ∅) := by
      intro u
      by_cases hu : u ∈ D
      · rcases Finset.exists_subset_card_eq (hM u hu).1 with ⟨s, hs1, hs2⟩
        exact ⟨s, fun _ => ⟨hs1, hs2⟩, fun h => absurd hu h⟩
      · exact ⟨∅, fun h => absurd h hu, fun _ => rfl⟩
    have hchB : ∀ u : Fin N, ∃ s : Finset (Fin m),
        (u ∈ D → s ⊆ Z.filter (fun i => M i u = true) ∧ s.card = b u) ∧
        (u ∉ D → s = ∅) := by
      intro u
      by_cases hu : u ∈ D
      · rcases Finset.exists_subset_card_eq (hM u hu).2 with ⟨s, hs1, hs2⟩
        exact ⟨s, fun _ => ⟨hs1, hs2⟩, fun h => absurd hu h⟩
      · exact ⟨∅, fun h => absurd h hu, fun _ => rfl⟩
    choose A hA1 hA2 using hchA
    choose B hB1 hB2 using hchB
    refine ⟨(A, B), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [FamA, Fintype.mem_piFinset]
      intro u
      by_cases hu : u ∈ D
      · rw [ite_eq_left hu, Finset.mem_powersetCard]
        exact ⟨(hA1 u hu).1.trans (Finset.filter_subset _ _), (hA1 u hu).2⟩
      · rw [ite_eq_right hu, Finset.mem_singleton]
        exact hA2 u hu
    · simp only [FamB, Fintype.mem_piFinset]
      intro u
      by_cases hu : u ∈ D
      · rw [ite_eq_left hu, Finset.mem_powersetCard]
        exact ⟨(hB1 u hu).1.trans (Finset.filter_subset _ _), (hB1 u hu).2⟩
      · rw [ite_eq_right hu, Finset.mem_singleton]
        exact hB2 u hu
    · intro e he
      simp only [mkE, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at he
      rcases he with ⟨u, hu, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩
      · exact (Finset.mem_filter.mp ((hA1 u hu).1 hi)).2
      · exact (Finset.mem_filter.mp ((hB1 u hu).1 hi)).2
  have hcardE : ∀ AB ∈ Fam, (mkE AB).card = ∑ u ∈ D, (a u + b u) := by
    intro ⟨A, B⟩ hAB
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    simp only [FamA, FamB, Fintype.mem_piFinset] at hA hB
    have hdisjCols : Set.PairwiseDisjoint (↑D : Set (Fin N))
        (fun u => (A u).image (fun i => (i, u)) ∪ (B u).image (fun i => (i, u))) := by
      intro u1 _ u2 _ hu12
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_union, Finset.mem_image] at he1 he2
      have h1 : e.2 = u1 := by
        rcases he1 with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rfl
      have h2 : e.2 = u2 := by
        rcases he2 with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rfl
      exact hu12 (h1.symm.trans h2)
    rw [Finset.card_biUnion hdisjCols]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hAu := hA u
    have hBu := hB u
    rw [ite_eq_left hu, Finset.mem_powersetCard] at hAu hBu
    have hdisjAB : Disjoint ((A u).image (fun i => (i, u))) ((B u).image (fun i => (i, u))) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨i1, hi1, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨i2, hi2, hEq⟩
      have hi12 : i2 = i1 := (Prod.mk.inj hEq).1
      rw [hi12] at hi2
      exact Finset.disjoint_left.mp hdisj (hAu.1 hi1) (hBu.1 hi2)
    rw [Finset.card_union_of_disjoint hdisjAB,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      hAu.2, hBu.2]
  have hcardFamA : FamA.card = ∏ u ∈ D, Y.card.choose (a u) := by
    rw [Fintype.card_piFinset]
    have hite : ∀ u : Fin N,
        (if u ∈ D then Y.powersetCard (a u) else {∅}).card =
        if u ∈ D then Y.card.choose (a u) else 1 := by
      intro u
      by_cases hu : u ∈ D
      · rw [ite_eq_left hu, ite_eq_left hu, Finset.card_powersetCard]
      · rw [ite_eq_right hu, ite_eq_right hu, Finset.card_singleton]
    simp_rw [hite]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext u; simp
  have hcardFamB : FamB.card = ∏ u ∈ D, Z.card.choose (b u) := by
    rw [Fintype.card_piFinset]
    have hite : ∀ u : Fin N,
        (if u ∈ D then Z.powersetCard (b u) else {∅}).card =
        if u ∈ D then Z.card.choose (b u) else 1 := by
      intro u
      by_cases hu : u ∈ D
      · rw [ite_eq_left hu, ite_eq_left hu, Finset.card_powersetCard]
      · rw [ite_eq_right hu, ite_eq_right hu, Finset.card_singleton]
    simp_rw [hite]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext u; simp
  have hcardFam : (Fam.card : ℝ) =
      (∏ u ∈ D, (Y.card.choose (a u) : ℝ)) * (∏ u ∈ D, (Z.card.choose (b u) : ℝ)) := by
    rw [Finset.card_product, hcardFamA, hcardFamB, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if (∀ u ∈ D, a u ≤ degIn M Y u ∧ b u ≤ degIn M Z u)
          then boolMatWeight p M else 0)
      ≤ ∑ AB ∈ Fam, ∑ M : Fin m → Fin N → Bool,
          (if ∀ e ∈ mkE AB, M e.1 e.2 = true then boolMatWeight p M else 0) :=
        sum_boolMatWeight_le_sum_of_exists hp0 hp1 Fam _ _ hcov
    _ = ∑ AB ∈ Fam, p ^ (∑ u ∈ D, (a u + b u)) := by
        refine Finset.sum_congr rfl fun AB hAB => ?_
        rw [sum_boolMatWeight_true_on, hcardE AB hAB]
    _ = (Fam.card : ℝ) * p ^ (∑ u ∈ D, (a u + b u)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∏ u ∈ D, (Y.card.choose (a u) : ℝ)) * (∏ u ∈ D, (Z.card.choose (b u) : ℝ)) *
          (∏ u ∈ D, p ^ (a u + b u)) := by
        rw [hcardFam, Finset.prod_pow_eq_pow_sum]
    _ = ∏ u ∈ D, ((Y.card.choose (a u) : ℝ) * (Z.card.choose (b u) : ℝ) * p ^ (a u + b u)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-! ### 4. Shared union-bound helper for fixed degree profiles `(α, β)` -/

private lemma sum_boolMatWeight_union {m N : ℕ} {α : Type*} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) (Q : (Fin m → Fin N → Bool) → Prop) [DecidablePred Q]
    (P : α → (Fin m → Fin N → Bool) → Prop) [∀ x, DecidablePred (P x)]
    (hcov : ∀ M, Q M → ∃ x ∈ S, P x M) :
    ∑ M : Fin m → Fin N → Bool, (if Q M then boolMatWeight p M else 0) ≤
      ∑ x ∈ S, ∑ M : Fin m → Fin N → Bool, (if P x M then boolMatWeight p M else 0) :=
  sum_boolMatWeight_le_sum_of_exists hp0 hp1 S Q P hcov

/-- For fixed sizes `(y, z, d)` and column degree profiles `α, β : Fin d → ℕ`, bound the
probability that there exist disjoint `Y, Z` of sizes `y, z` and `D` of size `d` whose
ordered column degrees dominate `(α, β)`. -/
private lemma sum_boolMatWeight_fixed_profile_le
    {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y z d : ℕ) (α β : Fin d → ℕ) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ Y ∈ (Finset.univ : Finset (Fin m)).powersetCard y,
          ∃ Z ∈ (Finset.univ : Finset (Fin m)).powersetCard z,
            Disjoint Y Z ∧
            ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
                α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
                β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
        then boolMatWeight p M else 0) ≤
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ (∑ k : Fin d, α k) * (z : ℝ) ^ (∑ k : Fin d, β k) *
        p ^ ((∑ k : Fin d, α k) + (∑ k : Fin d, β k)) := by
  classical
  set A := ∑ k : Fin d, α k
  set B := ∑ k : Fin d, β k
  set PY := (Finset.univ : Finset (Fin m)).powersetCard y
  set PZ := (Finset.univ : Finset (Fin m)).powersetCard z
  set PD := (Finset.univ : Finset (Fin N)).powersetCard d
  have hstep1 :
      ∑ M : Fin m → Fin N → Bool,
        (if ∃ Y ∈ PY, ∃ Z ∈ PZ, Disjoint Y Z ∧ ∃ D ∈ PD,
            ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
              α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
              β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
          then boolMatWeight p M else 0) ≤
      ∑ Y ∈ PY, ∑ Z ∈ PZ, ∑ D ∈ PD,
        ∑ M : Fin m → Fin N → Bool,
          (if Disjoint Y Z ∧
              ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
                α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
                β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
            then boolMatWeight p M else 0) := by
    refine (sum_boolMatWeight_union hp0 hp1 PY _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun Y _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 PZ _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun Z _ => ?_
    refine sum_boolMatWeight_union hp0 hp1 PD _ _ ?_
    rintro M ⟨hdisj, D, hDmem, hdeg⟩
    exact ⟨D, hDmem, hdisj, hdeg⟩
  refine hstep1.trans ?_
  have hinner : ∀ Y ∈ PY, ∀ Z ∈ PZ, ∀ D ∈ PD,
      ∑ M : Fin m → Fin N → Bool,
        (if Disjoint Y Z ∧
            ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
              α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
              β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
          then boolMatWeight p M else 0) ≤
      (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by
    intro Y hY Z hZ D hD
    have hYcard : Y.card = y := (Finset.mem_powersetCard.mp hY).2
    have hZcard : Z.card = z := (Finset.mem_powersetCard.mp hZ).2
    have hDcard : D.card = d := (Finset.mem_powersetCard.mp hD).2
    by_cases hdisj : Disjoint Y Z
    · let eD : D ≃ Fin d := D.equivFinOfCardEq hDcard
      let aD : Fin N → ℕ := fun u => if hu : u ∈ D then α (eD ⟨u, hu⟩) else 0
      let bD : Fin N → ℕ := fun u => if hu : u ∈ D then β (eD ⟨u, hu⟩) else 0
      have hle_disj :
          ∑ M : Fin m → Fin N → Bool,
            (if Disjoint Y Z ∧
                ∀ hD' : D.card = d, ∀ u (hu : u ∈ D),
                  α ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Y u ∧
                  β ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Z u
              then boolMatWeight p M else 0) ≤
          ∑ M : Fin m → Fin N → Bool,
            (if ∀ u ∈ D, aD u ≤ degIn M Y u ∧ bD u ≤ degIn M Z u
              then boolMatWeight p M else 0) := by
        refine Finset.sum_le_sum fun M _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          intro u hu
          simpa [aD, bD, eD, hu] using h1.2 hDcard u hu
        · exact boolMatWeight_nonneg hp0 hp1 M
        · exact le_rfl
      have hsumA : ∑ u ∈ D, aD u = A := by
        calc
          ∑ u ∈ D, aD u = ∑ x : D, aD x.1 := (Finset.sum_coe_sort D aD).symm
          _ = ∑ x : D, α (eD x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [aD, x.2]
          _ = ∑ k : Fin d, α k := Fintype.sum_equiv eD _ _ (fun _ => rfl)
      have hsumB : ∑ u ∈ D, bD u = B := by
        calc
          ∑ u ∈ D, bD u = ∑ x : D, bD x.1 := (Finset.sum_coe_sort D bD).symm
          _ = ∑ x : D, β (eD x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [bD, x.2]
          _ = ∑ k : Fin d, β k := Fintype.sum_equiv eD _ _ (fun _ => rfl)
      refine hle_disj.trans ((sum_boolMatWeight_disjoint_cols_le hp0 hp1 hdisj D aD bD).trans ?_)
      rw [hYcard, hZcard]
      calc
        ∏ u ∈ D, ((y.choose (aD u) : ℝ) * (z.choose (bD u) : ℝ) * p ^ (aD u + bD u))
          ≤ ∏ u ∈ D, ((y : ℝ) ^ (aD u) * (z : ℝ) ^ (bD u) * p ^ (aD u + bD u)) := by
            refine Finset.prod_le_prod₀
              (fun u _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (pow_nonneg hp0 _)) ?_
            intro u _
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 _)
            exact mul_le_mul (choose_le_pow_real y (aD u)) (choose_le_pow_real z (bD u))
              (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg y) _)
        _ = (∏ u ∈ D, (y : ℝ) ^ (aD u)) * (∏ u ∈ D, (z : ℝ) ^ (bD u)) *
              (∏ u ∈ D, p ^ (aD u + bD u)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = (y : ℝ) ^ (∑ u ∈ D, aD u) * (z : ℝ) ^ (∑ u ∈ D, bD u) *
              p ^ (∑ u ∈ D, (aD u + bD u)) := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
        _ = (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by
            rw [Finset.sum_add_distrib, hsumA, hsumB]
    · have hzero :
          ∑ M : Fin m → Fin N → Bool,
            (if Disjoint Y Z ∧
                ∀ hD' : D.card = d, ∀ u (hu : u ∈ D),
                  α ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Y u ∧
                  β ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Z u
              then boolMatWeight p M else 0) = 0 := by
        refine Finset.sum_eq_zero fun M _ => ?_
        simp [hdisj]
      rw [hzero]
      exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg y) A)
        (pow_nonneg (Nat.cast_nonneg z) B)) (pow_nonneg hp0 _)
  calc
    ∑ Y ∈ PY, ∑ Z ∈ PZ, ∑ D ∈ PD,
        ∑ M : Fin m → Fin N → Bool,
          (if Disjoint Y Z ∧
              ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
                α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
                β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
            then boolMatWeight p M else 0)
      ≤ ∑ _Y ∈ PY, ∑ _Z ∈ PZ, ∑ _D ∈ PD, ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
        Finset.sum_le_sum fun Y hY => Finset.sum_le_sum fun Z hZ =>
          Finset.sum_le_sum fun D hD => hinner Y hY Z hZ D hD
    _ = (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
          (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by
        simp only [PY, PZ, PD, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### 5. Lemma 5.4: Sparse Intersection Probability Bound -/

private lemma sparse_prof_bound
    {m N Δ0 Msum Kint y z d A B : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hKint : 1 ≤ Kint)
    (hy1 : 1 ≤ y) (hyM : y ≤ Msum) (hz1 : 1 ≤ z) (hzM : z ≤ Msum) (hd1 : 1 ≤ d)
    (hdA : d ≤ A) (hAB : A ≤ B) (hKint_le_A : Kint * (y + z) ≤ A)
    {p δ η : ℝ} (hp0 : 0 ≤ p) (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ_le_ΔB : δ * (y : ℝ) * (z : ℝ) ≤ (Δ0 : ℝ) * (B : ℝ))
    (hcase1_a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hcase1_b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hbase_ge : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hcase2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η) :
    (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
      (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) ≤
    η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
  have hdB : d ≤ B := le_trans hdA hAB
  have hAB_ge : d + Kint * (y + z) ≤ A + B := by omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm_bound : (m.choose y : ℝ) * (m.choose z : ℝ) ≤
      ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A := by
    calc
      (m.choose y : ℝ) * (m.choose z : ℝ)
        ≤ (m : ℝ) ^ y * (m : ℝ) ^ z :=
          mul_le_mul (choose_le_pow_real m y) (choose_le_pow_real m z)
            (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg m) y)
      _ = (m : ℝ) ^ (y + z) := (pow_add _ _ _).symm
      _ ≤ ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A :=
          pow_le_rpow_inv_pow hm1 hKint hKint_le_A
  have hη_AB :
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) ≤ η ^ (A + B) := by
    by_cases hcase : Kint * d ≤ B
    · have hN_bound : (N.choose d : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ B :=
        (choose_le_pow_real N d).trans (pow_le_rpow_inv_pow hN1 hKint hcase)
      have h1 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (y : ℝ) * p ≤ η := by
        have hyM' : (y : ℝ) ≤ (Msum : ℝ) := Nat.cast_le.mpr hyM
        have h0 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg m) _
        have hmle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyM' h0) hp0
        exact hmle.trans hcase1_a
      have h2 : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (z : ℝ) * p ≤ η := by
        have hzM' : (z : ℝ) ≤ (Msum : ℝ) := Nat.cast_le.mpr hzM
        have h0 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
        have hnle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzM' h0) hp0
        exact hnle.trans hcase1_b
      have hprod1 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
          ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A * ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ B :=
        mul_le_mul hm_bound hN_bound (Nat.cast_nonneg _)
          (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) A)
      have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
      calc
        (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
            (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
          = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
        _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A *
              ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ B) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
            mul_le_mul_of_nonneg_right hprod1 hyzp_nonneg
        _ = ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (y : ℝ) * p) ^ A *
              ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (z : ℝ) * p) ^ B := by
            rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring
        _ ≤ η ^ A * η ^ B :=
            mul_le_mul
              (pow_le_pow_left₀ (by positivity) h1 A)
              (pow_le_pow_left₀ (by positivity) h2 B)
              (by positivity) (pow_nonneg hη0.le A)
        _ = η ^ (A + B) := (pow_add η A B).symm
    · set S := Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ))
      have hrad_nonneg : 0 ≤ Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ) := by positivity
      have hSsq : S ^ 2 = Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ) :=
        Real.sq_sqrt hrad_nonneg
      have hypos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hzpos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hS_ge_y : (y : ℝ) ≤ S := le_trans (Nat.cast_le.mpr hyM) hbase_ge
      have hS_ge_z : (z : ℝ) ≤ S := le_trans (Nat.cast_le.mpr hzM) hbase_ge
      have hSy_ge1 : 1 ≤ S / (y : ℝ) := (one_le_div hypos).mpr hS_ge_y
      have hSz_ge1 : 1 ≤ S / (z : ℝ) := (one_le_div hzpos).mpr hS_ge_z
      have hB_le : (B : ℝ) ≤ (Kint : ℝ) * (d : ℝ) := by
        have hnat : B ≤ Kint * d := by omega
        exact_mod_cast hnat
      have hyz_bound : (y : ℝ) * (z : ℝ) ≤ ((Δ0 : ℝ) * (Kint : ℝ) / δ) * (d : ℝ) := by
        have h1 : δ * ((y : ℝ) * (z : ℝ)) ≤ (Δ0 : ℝ) * (Kint : ℝ) * (d : ℝ) := by
          have hΔ0 : (0 : ℝ) ≤ (Δ0 : ℝ) := Nat.cast_nonneg Δ0
          calc
            δ * ((y : ℝ) * (z : ℝ)) = δ * (y : ℝ) * (z : ℝ) := by ring
            _ ≤ (Δ0 : ℝ) * (B : ℝ) := hδ_le_ΔB
            _ ≤ (Δ0 : ℝ) * ((Kint : ℝ) * (d : ℝ)) := mul_le_mul_of_nonneg_left hB_le hΔ0
            _ = (Δ0 : ℝ) * (Kint : ℝ) * (d : ℝ) := by ring
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      have hexp_le : Real.exp 1 * (N : ℝ) / (d : ℝ) ≤ (S / (y : ℝ)) * (S / (z : ℝ)) := by
        have h1 : Real.exp 1 * (N : ℝ) * ((y : ℝ) * (z : ℝ)) ≤
            Real.exp 1 * (N : ℝ) * (((Δ0 : ℝ) * (Kint : ℝ) / δ) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hyz_bound (by positivity)
        have h2 : Real.exp 1 * (N : ℝ) * ((y : ℝ) * (z : ℝ)) ≤ S ^ 2 * (d : ℝ) := by
          rw [hSsq]; linarith
        rw [div_mul_div_comm, div_le_div_iff₀ hdpos (mul_pos hypos hzpos)]
        linarith
      have hN_bound : (N.choose d : ℝ) ≤ (S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B := by
        calc
          (N.choose d : ℝ)
            ≤ (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := choose_le_exp_mul_div_pow N hd1
          _ ≤ ((S / (y : ℝ)) * (S / (z : ℝ))) ^ d :=
              pow_le_pow_left₀ (by positivity) hexp_le d
          _ = (S / (y : ℝ)) ^ d * (S / (z : ℝ)) ^ d := mul_pow _ _ d
          _ ≤ (S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B :=
              mul_le_mul (pow_le_pow_right₀ hSy_ge1 hdA) (pow_le_pow_right₀ hSz_ge1 hdB)
                (by positivity) (by positivity)
      have hprod2 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
          ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A * ((S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B) :=
        mul_le_mul hm_bound hN_bound (Nat.cast_nonneg _)
          (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) A)
      have hSp_le : S * p ≤ η := by
        have hm_rpow : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) :=
          Real.one_le_rpow hm1 (by positivity)
        have hSp0 : 0 ≤ S * p := mul_nonneg (Real.sqrt_nonneg _) hp0
        have h1 : S * p ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (S * p) :=
          le_mul_of_one_le_left hSp0 hm_rpow
        calc S * p ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (S * p) := h1
          _ = (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * S * p := by ring
          _ ≤ η := hcase2
      have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
      have hcancel :
          (((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A * ((S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B)) *
            ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) =
          ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * S * p) ^ A * (S * p) ^ B := by
        rw [pow_add, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
        have hyA : (y : ℝ) ^ A ≠ 0 := pow_ne_zero A hypos.ne'
        have hzB : (z : ℝ) ^ B ≠ 0 := pow_ne_zero B hzpos.ne'
        field_simp
      calc
        (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
            (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
          = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
        _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A *
              ((S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
            mul_le_mul_of_nonneg_right hprod2 hyzp_nonneg
        _ = ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * S * p) ^ A * (S * p) ^ B := hcancel
        _ ≤ η ^ A * η ^ B :=
            mul_le_mul
              (pow_le_pow_left₀ (by positivity) hcase2 A)
              (pow_le_pow_left₀ (by positivity) hSp_le B)
              (by positivity) (pow_nonneg hη0.le A)
        _ = η ^ (A + B) := (pow_add η A B).symm
  calc
    (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
      ≤ η ^ (A + B) := hη_AB
    _ ≤ η ^ (d + Kint * (y + z)) := pow_le_pow_of_le_one hη0.le hη1.le hAB_ge
    _ = η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
        rw [pow_add, mul_add, pow_add, pow_mul, pow_mul, mul_assoc]

/-- Lemma 5.4: upper bound on the probability that `M` has max column degree `≤ Δ0` yet admits
disjoint families `Y, Z` with `|Y| + |Z| ≤ Msum` and more than `δ |Y| |Z| + K1 (|Y| + |Z|)`
intersection-graph edges between `Y` and `Z`. -/
theorem prob_sparse_inter_bad_le
    {m N Δ0 Msum Kint : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hΔ : 1 ≤ Δ0) (hKint : 1 ≤ Kint)
    {p δ K1 η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hK1 : 0 ≤ K1) (hη0 : 0 < η) (hη1 : η < 1)
    (hK1_ge : (Kint : ℝ) * (Δ0 : ℝ) ≤ K1)
    (hcase1_a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hcase1_b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hbase_ge : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hcase2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
          ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
            δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
        then boolMatWeight p M else 0)
    ≤ 16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
  classical
  let Prof : (d : ℕ) → Finset (Fin d → ℕ) := fun d =>
    Fintype.piFinset fun _ : Fin d => Finset.Icc 1 Δ0
  let GoodProf (y z d : ℕ) (α β : Fin d → ℕ) : Prop :=
    let A := ∑ k : Fin d, α k
    let B := ∑ k : Fin d, β k
    Kint * (y + z) ≤ A ∧ A ≤ B ∧ δ * (y : ℝ) * (z : ℝ) ≤ (Δ0 : ℝ) * (B : ℝ)
  let HasWit (y z d : ℕ) (α β : Fin d → ℕ) (M : Fin m → Fin N → Bool) : Prop :=
    ∃ Y ∈ (Finset.univ : Finset (Fin m)).powersetCard y,
      ∃ Z ∈ (Finset.univ : Finset (Fin m)).powersetCard z,
        Disjoint Y Z ∧
        ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
            α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
            β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
  -- Deterministic witness extraction (with WLOG A ≤ B by symmetry of (Y, Z))
  have hcov_y : ∀ M : Fin m → Fin N → Bool,
      ((∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
        ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
          δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)) →
      ∃ y ∈ Finset.Icc 1 Msum, ∃ z ∈ Finset.Icc 1 Msum, ∃ d ∈ Finset.Icc 1 N,
        ∃ α ∈ Prof d, ∃ β ∈ Prof d, GoodProf y z d α β ∧ HasWit y z d α β M := by
    rintro M ⟨hdeg, Y0, Z0, hdisj0, hsum0, hlt0⟩
    set D0 := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y0 u ∧ 1 ≤ degIn M Z0 u)
    -- Swap (Y0, Z0) if necessary so ∑_{u ∈ D} degIn M Y u ≤ ∑_{u ∈ D} degIn M Z u
    have hsym : ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
        δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ) ∧
        let D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
        ∑ u ∈ D, degIn M Y u ≤ ∑ u ∈ D, degIn M Z u := by
      by_cases hle : ∑ u ∈ D0, degIn M Y0 u ≤ ∑ u ∈ D0, degIn M Z0 u
      · exact ⟨Y0, Z0, hdisj0, hsum0, hlt0, hle⟩
      · refine ⟨Z0, Y0, hdisj0.symm, by omega, ?_, ?_⟩
        · rw [bipEdges_comm]
          linarith
        · have hDeq : Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Z0 u ∧ 1 ≤ degIn M Y0 u) = D0 := by
            ext u; simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
          rw [hDeq]
          omega
    rcases hsym with ⟨Y, Z, hdisj, hsum, hlt, hAB⟩
    set D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
    set y := Y.card
    set z := Z.card
    set d := D.card
    have hbip_pos : 0 < bipEdges M Y Z := by
      have h0 : 0 ≤ δ * (y : ℝ) * (z : ℝ) + K1 * ((y : ℝ) + (z : ℝ)) := by positivity
      have h1 : (0 : ℝ) < (bipEdges M Y Z : ℝ) := lt_of_le_of_lt h0 hlt
      exact_mod_cast h1
    have hy1 : 1 ≤ y := by
      by_contra hy0
      have hYe : Y = ∅ := Finset.card_eq_zero.mp (by omega)
      have hle : bipEdges M Y Z ≤ 0 := by
        calc bipEdges M Y Z ≤ Y.card * Z.card := bipEdges_le_card_mul M Y Z
          _ = 0 := by simp [hYe]
      omega
    have hz1 : 1 ≤ z := by
      by_contra hz0
      have hZe : Z = ∅ := Finset.card_eq_zero.mp (by omega)
      have hle : bipEdges M Y Z ≤ 0 := by
        calc bipEdges M Y Z ≤ Y.card * Z.card := bipEdges_le_card_mul M Y Z
          _ = 0 := by simp [hZe]
      omega
    have hbip_sum := bipEdges_le_sum_degIn M Y Z
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hDe : D = ∅ := Finset.card_eq_zero.mp (by omega)
      change bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u at hbip_sum
      rw [hDe, Finset.sum_empty] at hbip_sum
      omega
    have hdN : d ≤ N := by
      calc d ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := by simp
    let eD : D ≃ Fin d := D.equivFinOfCardEq rfl
    let α : Fin d → ℕ := fun k => degIn M Y (eD.symm k).1
    let β : Fin d → ℕ := fun k => degIn M Z (eD.symm k).1
    have hα_mem : α ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.1, le_trans (degIn_mono M (Finset.subset_univ Y) _) (hdeg _)⟩
    have hβ_mem : β ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.2, le_trans (degIn_mono M (Finset.subset_univ Z) _) (hdeg _)⟩
    have hsumα : ∑ k : Fin d, α k = ∑ u ∈ D, degIn M Y u := by
      calc
        ∑ k : Fin d, α k = ∑ x : D, degIn M Y x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Y u := Finset.sum_coe_sort D _
    have hsumβ : ∑ k : Fin d, β k = ∑ u ∈ D, degIn M Z u := by
      calc
        ∑ k : Fin d, β k = ∑ x : D, degIn M Z x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Z u := Finset.sum_coe_sort D _
    have hbip_le_ΔA : bipEdges M Y Z ≤ Δ0 * ∑ u ∈ D, degIn M Y u := by
      calc
        bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u := hbip_sum
        _ ≤ ∑ u ∈ D, degIn M Y u * Δ0 := by
          refine Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ ?_
          exact le_trans (degIn_mono M (Finset.subset_univ Z) u) (hdeg u)
        _ = (∑ u ∈ D, degIn M Y u) * Δ0 := (Finset.sum_mul _ _ _).symm
        _ = Δ0 * ∑ u ∈ D, degIn M Y u := mul_comm _ _
    have hbip_real : (bipEdges M Y Z : ℝ) ≤ (Δ0 : ℝ) * (∑ u ∈ D, degIn M Y u : ℕ) := by
      exact_mod_cast hbip_le_ΔA
    have hKint_le_A : Kint * (y + z) ≤ ∑ k : Fin d, α k := by
      rw [hsumα]
      have hΔpos : (0 : ℝ) < (Δ0 : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (Kint : ℝ) * (Δ0 : ℝ) * ((y : ℝ) + (z : ℝ)) <
          (Δ0 : ℝ) * ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) := by
        have hδyz : 0 ≤ δ * (y : ℝ) * (z : ℝ) := by positivity
        have h2 : (Kint : ℝ) * (Δ0 : ℝ) * ((y : ℝ) + (z : ℝ)) ≤ K1 * ((y : ℝ) + (z : ℝ)) :=
          mul_le_mul_of_nonneg_right hK1_ge (by positivity)
        linarith
      have h2 : (Kint : ℝ) * ((y : ℝ) + (z : ℝ)) < ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) := by
        nlinarith
      have h3 : ((Kint * (y + z) : ℕ) : ℝ) < ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add]
        exact h2
      exact Nat.le_of_lt (Nat.cast_lt.mp h3)
    have hδ_le_ΔB : δ * (y : ℝ) * (z : ℝ) ≤ (Δ0 : ℝ) * ((∑ k : Fin d, β k : ℕ) : ℝ) := by
      rw [hsumβ]
      have hK1yz : 0 ≤ K1 * ((y : ℝ) + (z : ℝ)) := by positivity
      have hAB' : ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) ≤ ((∑ u ∈ D, degIn M Z u : ℕ) : ℝ) :=
        Nat.cast_le.mpr hAB
      have hΔ0 : (0 : ℝ) ≤ (Δ0 : ℝ) := Nat.cast_nonneg Δ0
      nlinarith
    refine ⟨y, Finset.mem_Icc.mpr ⟨hy1, by omega⟩,
      z, Finset.mem_Icc.mpr ⟨hz1, by omega⟩,
      d, Finset.mem_Icc.mpr ⟨hd1, hdN⟩,
      α, hα_mem, β, hβ_mem, ⟨hKint_le_A, by rw [hsumα, hsumβ]; exact hAB, hδ_le_ΔB⟩, ?_⟩
    refine ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hdisj,
      D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    intro _ u hu
    simp [α, β, eD]
  -- Core per-profile analytic bound: each valid `(y, z, d, α, β)` contributes `≤ η^d * (η^Kint)^(y+z)`
  have hprof_bound : ∀ y ∈ Finset.Icc 1 Msum, ∀ z ∈ Finset.Icc 1 Msum, ∀ d ∈ Finset.Icc 1 N,
      ∀ α ∈ Prof d, ∀ β ∈ Prof d, GoodProf y z d α β →
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ (∑ k : Fin d, α k) * (z : ℝ) ^ (∑ k : Fin d, β k) *
        p ^ ((∑ k : Fin d, α k) + (∑ k : Fin d, β k)) ≤
      η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
    intro y hy z hz d hd α hα β hβ hgood
    rw [Finset.mem_Icc] at hy hz hd
    simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc] at hα hβ
    have hdA : d ≤ ∑ k : Fin d, α k := by
      calc d = ∑ _k : Fin d, 1 := by simp
        _ ≤ ∑ k : Fin d, α k := Finset.sum_le_sum fun k _ => (hα k).1
    exact sparse_prof_bound hm hN hKint hy.1 hy.2 hz.1 hz.2 hd.1 hdA hgood.2.1 hgood.1
      hp0 hδ hη0 hη1 hgood.2.2 hcase1_a hcase1_b hbase_ge hcase2
  -- Assemble the union bound over `(y, z, d, α, β)`
  have hunion :
      ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
              δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
          then boolMatWeight p M else 0) ≤
      ∑ y ∈ Finset.Icc 1 Msum, ∑ z ∈ Finset.Icc 1 Msum, ∑ d ∈ Finset.Icc 1 N,
        ∑ α ∈ Prof d, ∑ β ∈ Prof d,
          ∑ M : Fin m → Fin N → Bool,
            (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) := by
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Msum) _ _ hcov_y).trans ?_
    refine Finset.sum_le_sum fun y _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Msum) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun z _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 N) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun d _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun α _ => ?_
    exact sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)
  have hcardProf : ∀ d : ℕ, ((Prof d).card : ℝ) = (Δ0 : ℝ) ^ d := by
    intro d
    have hnat : (Prof d).card = Δ0 ^ d := by
      simp [Prof, Fintype.card_piFinset, Nat.card_Icc]
    exact_mod_cast hnat
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
              δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
          then boolMatWeight p M else 0)
      ≤ ∑ y ∈ Finset.Icc 1 Msum, ∑ z ∈ Finset.Icc 1 Msum, ∑ d ∈ Finset.Icc 1 N,
          ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) := by
        refine hunion.trans (Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz =>
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => ?_)
        by_cases hgood : GoodProf y z d α β
        · have hle_wit :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) =
              ∑ M : Fin m → Fin N → Bool,
                (if HasWit y z d α β M then boolMatWeight p M else 0) := by
            refine Finset.sum_congr rfl fun M _ => by simp [hgood]
          rw [hle_wit]
          exact (sum_boolMatWeight_fixed_profile_le hp0 hp1 y z d α β).trans
            (hprof_bound y hy z hz d hd α hα β hβ hgood)
        · have hzero :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) = 0 := by
            refine Finset.sum_eq_zero fun M _ => by simp [hgood]
          rw [hzero]
          positivity
    _ = (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) *
        (∑ y ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ y) *
        (∑ z ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ z) := by
        have hinner : ∀ y z d : ℕ,
            ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) =
              ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z d
          simp only [Finset.sum_const, nsmul_eq_mul, hcardProf]
          rw [mul_pow, ← pow_mul]
          ring
        simp_rw [hinner]
        have hsum1 : ∀ y z : ℕ,
            ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z
          rw [Finset.sum_mul, Finset.sum_mul]
        have hsum2 : ∀ y : ℕ,
            ∑ z ∈ Finset.Icc 1 Msum,
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y *
                (∑ z ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ z) := by
          intro y
          rw [← Finset.mul_sum]
        simp_rw [hsum1, hsum2, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (2 * ((Δ0 : ℝ) ^ 2 * η)) * (2 * η ^ Kint) * (2 * η ^ Kint) := by
        have hs1 := sum_Icc_pow_le_two_mul (by positivity : 0 ≤ (Δ0 : ℝ) ^ 2 * η) hgeom N
        have hs2 := sum_Icc_pow_le_two_mul (pow_nonneg hη0.le Kint) hgeom2 Msum
        have hpos1 : 0 ≤ ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hpos2 : 0 ≤ ∑ y ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ y :=
          Finset.sum_nonneg fun _ _ => by positivity
        refine mul_le_mul (mul_le_mul hs1 hs2 hpos2 (by positivity)) hs2 hpos2 (by positivity)
    _ ≤ 16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
        have hnonneg : 0 ≤ (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by positivity
        linarith

/-! ### 6. Lemma 5.5: Asymmetric Intersection Probability Bound -/

/-- Lemma 5.5: upper bound on the probability that `M` has max column degree `≤ Δ0` and
Property 5.3 for sets of size `≤ Ymax`, yet admits disjoint families `Y, Z` with `1 ≤ |Y| ≤ Ymax`,
`Zmin_mult * |Y| ≤ |Z| ≤ Zmax`, and more than `C_asym * |Z|` intersection-graph edges. -/
theorem prob_asym_inter_bad_le
    {m N Δ0 Ymax Zmin_mult Zmax C_asym Kint : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hΔ : 1 ≤ Δ0) (hKint : 1 ≤ Kint)
    {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hZmin1 : Δ0 * Δ0 ≤ Zmin_mult)
    (hZmin2 : 2 * Kint * Δ0 ≤ Zmin_mult)
    (hCasym : 1 + 14 * Kint ≤ C_asym)
    (hcase1_a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hcase1_b : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Zmax : ℝ) * p ≤ η)
    (hbase_ge : (Zmax : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ)))
    (hcase2_a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hcase2_b : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
          (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
            (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
          ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
            Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
            C_asym * Z.card < bipEdges M Y Z
        then boolMatWeight p M else 0)
    ≤ 8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
  classical
  let Prof : (d : ℕ) → Finset (Fin d → ℕ) := fun d =>
    Fintype.piFinset fun _ : Fin d => Finset.Icc 1 Δ0
  let GoodProf (y z d : ℕ) (α β : Fin d → ℕ) : Prop :=
    2 * Kint * y ≤ (∑ k : Fin d, α k) ∧ 2 * Kint * z ≤ (∑ k : Fin d, β k)
  let HasWit (y z d : ℕ) (α β : Fin d → ℕ) (M : Fin m → Fin N → Bool) : Prop :=
    ∃ Y ∈ (Finset.univ : Finset (Fin m)).powersetCard y,
      ∃ Z ∈ (Finset.univ : Finset (Fin m)).powersetCard z,
        Disjoint Y Z ∧
        ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
            α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
            β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
  -- Witness extraction
  have hcov_y : ∀ M : Fin m → Fin N → Bool,
      ((∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
        (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
          (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
        ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
          Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
          C_asym * Z.card < bipEdges M Y Z) →
      ∃ y ∈ Finset.Icc 1 Ymax, ∃ z ∈ Finset.Icc 1 Zmax, ∃ d ∈ Finset.Icc 1 N,
        ∃ α ∈ Prof d, ∃ β ∈ Prof d, GoodProf y z d α β ∧ HasWit y z d α β M := by
    rintro M ⟨hdeg, hP53, Y, Z, hdisj, hy1, hyMax, hZmin, hzMax, hlt⟩
    set D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
    set y := Y.card
    set z := Z.card
    set d := D.card
    have hz1 : 1 ≤ z := by
      have hZm1 : 1 ≤ Zmin_mult := le_trans (Nat.mul_pos (by omega) (by omega)) hZmin1
      have : 1 * 1 ≤ Zmin_mult * y := Nat.mul_le_mul hZm1 hy1
      omega
    have hbip_sum := bipEdges_le_sum_degIn M Y Z
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hDe : D = ∅ := Finset.card_eq_zero.mp (by omega)
      change bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u at hbip_sum
      rw [hDe, Finset.sum_empty] at hbip_sum
      omega
    have hdN : d ≤ N := by
      calc d ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := by simp
    let eD : D ≃ Fin d := D.equivFinOfCardEq rfl
    let α : Fin d → ℕ := fun k => degIn M Y (eD.symm k).1
    let β : Fin d → ℕ := fun k => degIn M Z (eD.symm k).1
    have hα_mem : α ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.1, le_trans (degIn_mono M (Finset.subset_univ Y) _) (hdeg _)⟩
    have hβ_mem : β ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.2, le_trans (degIn_mono M (Finset.subset_univ Z) _) (hdeg _)⟩
    have hsumα : ∑ k : Fin d, α k = ∑ u ∈ D, degIn M Y u := by
      calc
        ∑ k : Fin d, α k = ∑ x : D, degIn M Y x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Y u := Finset.sum_coe_sort D _
    have hsumβ : ∑ k : Fin d, β k = ∑ u ∈ D, degIn M Z u := by
      calc
        ∑ k : Fin d, β k = ∑ x : D, degIn M Z x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Z u := Finset.sum_coe_sort D _
    -- Bound `2 * Kint * y ≤ A`
    have hA_ge : 2 * Kint * y ≤ ∑ k : Fin d, α k := by
      rw [hsumα]
      have hbip_le_ΔA : bipEdges M Y Z ≤ Δ0 * ∑ u ∈ D, degIn M Y u := by
        calc
          bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u := hbip_sum
          _ ≤ ∑ u ∈ D, degIn M Y u * Δ0 := by
            refine Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ ?_
            exact le_trans (degIn_mono M (Finset.subset_univ Z) u) (hdeg u)
          _ = (∑ u ∈ D, degIn M Y u) * Δ0 := (Finset.sum_mul _ _ _).symm
          _ = Δ0 * ∑ u ∈ D, degIn M Y u := mul_comm _ _
      have h1 : Δ0 * (2 * Kint * y) ≤ Δ0 * ∑ u ∈ D, degIn M Y u := by
        calc
          Δ0 * (2 * Kint * y) = (2 * Kint * Δ0) * y := by ring
          _ ≤ Zmin_mult * y := Nat.mul_le_mul_right y hZmin2
          _ ≤ z := hZmin
          _ ≤ C_asym * z := Nat.le_mul_of_pos_left z (by omega)
          _ ≤ bipEdges M Y Z := Nat.le_of_lt hlt
          _ ≤ Δ0 * ∑ u ∈ D, degIn M Y u := hbip_le_ΔA
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    -- Bound `2 * Kint * z ≤ B` via Property 5.3 split of `D` into `degIn M Y u ≥ 8` vs `≤ 7`
    have hB_ge : 2 * Kint * z ≤ ∑ k : Fin d, β k := by
      rw [hsumβ]
      set Dhi := D.filter (fun u => 8 ≤ degIn M Y u)
      set Dlo := D.filter (fun u => ¬ (8 ≤ degIn M Y u))
      have hsplit : ∑ u ∈ D, degIn M Y u * degIn M Z u =
          (∑ u ∈ Dhi, degIn M Y u * degIn M Z u) + (∑ u ∈ Dlo, degIn M Y u * degIn M Z u) :=
        (Finset.sum_filter_add_sum_filter_not D (fun u => 8 ≤ degIn M Y u) _).symm
      have hhi : ∑ u ∈ Dhi, degIn M Y u * degIn M Z u ≤ z := by
        have hDhi_le : Dhi.card ≤ y := by
          have hsub : Dhi ⊆ Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Y u) := by
            intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
          exact le_trans (Finset.card_le_card hsub) (hP53 Y hyMax)
        calc
          ∑ u ∈ Dhi, degIn M Y u * degIn M Z u
            ≤ ∑ _u ∈ Dhi, (Δ0 * Δ0) := by
              refine Finset.sum_le_sum fun u _ => Nat.mul_le_mul
                (le_trans (degIn_mono M (Finset.subset_univ Y) u) (hdeg u))
                (le_trans (degIn_mono M (Finset.subset_univ Z) u) (hdeg u))
          _ = Dhi.card * (Δ0 * Δ0) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ y * (Δ0 * Δ0) := Nat.mul_le_mul_right _ hDhi_le
          _ = (Δ0 * Δ0) * y := mul_comm _ _
          _ ≤ Zmin_mult * y := Nat.mul_le_mul_right y hZmin1
          _ ≤ z := hZmin
      have hlo : ∑ u ∈ Dlo, degIn M Y u * degIn M Z u ≤ 7 * ∑ u ∈ D, degIn M Z u := by
        calc
          ∑ u ∈ Dlo, degIn M Y u * degIn M Z u
            ≤ ∑ u ∈ Dlo, 7 * degIn M Z u := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hlt8 := (Finset.mem_filter.mp hu).2
              exact Nat.mul_le_mul_right _ (by omega)
          _ = 7 * ∑ u ∈ Dlo, degIn M Z u := (Finset.mul_sum _ _ _).symm
          _ ≤ 7 * ∑ u ∈ D, degIn M Z u :=
              Nat.mul_le_mul_left 7 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have hbip_le : bipEdges M Y Z ≤ z + 7 * ∑ u ∈ D, degIn M Z u := by
        change bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u at hbip_sum
        omega
      have hCasym_z : (1 + 14 * Kint) * z ≤ C_asym * z := Nat.mul_le_mul_right z hCasym
      have h14 : 14 * Kint * z < 7 * ∑ u ∈ D, degIn M Z u := by
        have : z + 14 * Kint * z = (1 + 14 * Kint) * z := by ring
        omega
      have h7 : 7 * (2 * Kint * z) = 14 * Kint * z := by ring
      omega
    refine ⟨y, Finset.mem_Icc.mpr ⟨hy1, hyMax⟩,
      z, Finset.mem_Icc.mpr ⟨hz1, hzMax⟩,
      d, Finset.mem_Icc.mpr ⟨hd1, hdN⟩,
      α, hα_mem, β, hβ_mem, ⟨hA_ge, hB_ge⟩, ?_⟩
    refine ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hdisj,
      D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    intro _ u hu
    simp [α, β, eD]
  -- Core per-profile analytic bound
  have hprof_bound : ∀ y ∈ Finset.Icc 1 Ymax, ∀ z ∈ Finset.Icc 1 Zmax, ∀ d ∈ Finset.Icc 1 N,
      ∀ α ∈ Prof d, ∀ β ∈ Prof d, GoodProf y z d α β →
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ (∑ k : Fin d, α k) * (z : ℝ) ^ (∑ k : Fin d, β k) *
        p ^ ((∑ k : Fin d, α k) + (∑ k : Fin d, β k)) ≤
      η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
    intro y hy z hz d hd α hα β hβ hgood
    rw [Finset.mem_Icc] at hy hz hd
    simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc] at hα hβ
    set A := ∑ k : Fin d, α k
    set B := ∑ k : Fin d, β k
    have hdA : d ≤ A := by
      calc d = ∑ _k : Fin d, 1 := by simp
        _ ≤ ∑ k : Fin d, α k := Finset.sum_le_sum fun k _ => (hα k).1
    have hdB : d ≤ B := by
      calc d = ∑ _k : Fin d, 1 := by simp
        _ ≤ ∑ k : Fin d, β k := Finset.sum_le_sum fun k _ => (hβ k).1
    have hAB_ge : d + Kint * (y + z) ≤ A + B := by
      have h1 : 2 * Kint * y ≤ A := hgood.1
      have h2 : 2 * Kint * z ≤ B := hgood.2
      have h3 : 2 * (d + Kint * (y + z)) ≤ 2 * (A + B) := by
        calc
          2 * (d + Kint * (y + z)) = d + d + (2 * Kint * y + 2 * Kint * z) := by ring
          _ ≤ A + B + (A + B) := by omega
          _ = 2 * (A + B) := by ring
      omega
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2K : 1 ≤ 2 * Kint := by omega
    have hcast2K : ((2 * Kint : ℕ) : ℝ) = (2 * Kint : ℝ) := by push_cast; rfl
    have hm_y : (m.choose y : ℝ) ≤ ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A := by
      rw [← hcast2K]
      exact (choose_le_pow_real m y).trans (pow_le_rpow_inv_pow hm1 h2K hgood.1)
    have hm_z : (m.choose z : ℝ) ≤ ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
      rw [← hcast2K]
      exact (choose_le_pow_real m z).trans (pow_le_rpow_inv_pow hm1 h2K hgood.2)
    have hη_AB :
        (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
          (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) ≤ η ^ (A + B) := by
      by_cases hcase : 2 * Kint * d ≤ B
      · -- Case 1: `2 * Kint * d ≤ B`
        have hN_d : (N.choose d : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
          rw [← hcast2K]
          exact (choose_le_pow_real N d).trans (pow_le_rpow_inv_pow hN1 h2K hcase)
        have h1 : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (y : ℝ) * p ≤ η := by
          have hyM : (y : ℝ) ≤ (Ymax : ℝ) := Nat.cast_le.mpr hy.2
          have h0 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) :=
            Real.rpow_nonneg (Nat.cast_nonneg m) _
          nlinarith [mul_le_mul_of_nonneg_left hyM h0]
        have h2 : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (z : ℝ) * p ≤ η := by
          have hzM : (z : ℝ) ≤ (Zmax : ℝ) := Nat.cast_le.mpr hz.2
          have h0 : 0 ≤ ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) :=
            Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) _
          nlinarith [mul_le_mul_of_nonneg_left hzM h0]
        have hmN_rpow :
            (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) =
            ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) :=
          (Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg N)).symm
        have hprod1 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
            (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
          calc
            (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)
              ≤ (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                  ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B) *
                  ((N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B :=
                mul_le_mul (mul_le_mul hm_y hm_z (Nat.cast_nonneg _) (by positivity)) hN_d
                  (Nat.cast_nonneg _) (by positivity)
            _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                  ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) *
                    (N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
                rw [mul_pow]; ring
            _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                  (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
                rw [hmN_rpow]
        have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
        calc
          (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
              (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
            = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
          _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
              mul_le_mul_of_nonneg_right hprod1 hyzp_nonneg
          _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (y : ℝ) * p) ^ A *
                (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (z : ℝ) * p) ^ B := by
              rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring
          _ ≤ η ^ A * η ^ B :=
              mul_le_mul
                (pow_le_pow_left₀ (by positivity) h1 A)
                (pow_le_pow_left₀ (by positivity) h2 B)
                (by positivity) (pow_nonneg hη0.le A)
          _ = η ^ (A + B) := (pow_add η A B).symm
      · -- Case 2: `B < 2 * Kint * d` ⇒ `z < d`
        set S := Real.sqrt (Real.exp 1 * (N : ℝ))
        have hSsq : S ^ 2 = Real.exp 1 * (N : ℝ) := Real.sq_sqrt (by positivity)
        have hz_lt_d : z < d := by
          have h1 : 2 * Kint * z < 2 * Kint * d := lt_of_le_of_lt hgood.2 (by omega)
          exact Nat.lt_of_mul_lt_mul_left h1
        have hzpos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hzd : (z : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hz_lt_d)
        have hS_ge_z : (z : ℝ) ≤ S := le_trans (Nat.cast_le.mpr hz.2) hbase_ge
        have hS_ge1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast hz.1) hS_ge_z
        have hSz_ge1 : 1 ≤ S / (z : ℝ) := (one_le_div hzpos).mpr hS_ge_z
        have hexp_le : Real.exp 1 * (N : ℝ) / (d : ℝ) ≤ S * (S / (z : ℝ)) := by
          rw [← hSsq, mul_div_assoc', sq]
          exact div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            hzpos hzd
        have hN_d : (N.choose d : ℝ) ≤ S ^ A * (S / (z : ℝ)) ^ B := by
          calc
            (N.choose d : ℝ)
              ≤ (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := choose_le_exp_mul_div_pow N hd.1
            _ ≤ (S * (S / (z : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hexp_le d
            _ = S ^ d * (S / (z : ℝ)) ^ d := mul_pow _ _ d
            _ ≤ S ^ A * (S / (z : ℝ)) ^ B :=
                mul_le_mul (pow_le_pow_right₀ hS_ge1 hdA) (pow_le_pow_right₀ hSz_ge1 hdB)
                  (by positivity) (by positivity)
        have h1 : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * (y : ℝ) * p ≤ η := by
          have hyM : (y : ℝ) ≤ (Ymax : ℝ) := Nat.cast_le.mpr hy.2
          have h0 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S :=
            mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.sqrt_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left hyM h0, hcase2_a]
        have hprod2 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B *
            (S ^ A * (S / (z : ℝ)) ^ B) :=
          mul_le_mul (mul_le_mul hm_y hm_z (Nat.cast_nonneg _) (by positivity)) hN_d
            (Nat.cast_nonneg _) (by positivity)
        have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
        have hcancel :
            (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
              ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B *
              (S ^ A * (S / (z : ℝ)) ^ B)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) =
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * (y : ℝ) * p) ^ A *
              ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * p) ^ B := by
          rw [pow_add, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
          have hzB : (z : ℝ) ^ B ≠ 0 := pow_ne_zero B hzpos.ne'
          field_simp
        calc
          (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
              (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
            = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
          _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B *
                (S ^ A * (S / (z : ℝ)) ^ B)) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
              mul_le_mul_of_nonneg_right hprod2 hyzp_nonneg
          _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * (y : ℝ) * p) ^ A *
                ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * p) ^ B := hcancel
          _ ≤ η ^ A * η ^ B :=
              mul_le_mul
                (pow_le_pow_left₀ (by positivity) h1 A)
                (pow_le_pow_left₀ (by positivity) hcase2_b B)
                (by positivity) (pow_nonneg hη0.le A)
          _ = η ^ (A + B) := (pow_add η A B).symm
    calc
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
          (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
        ≤ η ^ (A + B) := hη_AB
      _ ≤ η ^ (d + Kint * (y + z)) := pow_le_pow_of_le_one hη0.le hη1.le hAB_ge
      _ = η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          rw [pow_add, mul_add, pow_add, pow_mul, pow_mul, mul_assoc]
  -- Assemble union bound
  have hunion :
      ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
              (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
              Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
              C_asym * Z.card < bipEdges M Y Z
          then boolMatWeight p M else 0) ≤
      ∑ y ∈ Finset.Icc 1 Ymax, ∑ z ∈ Finset.Icc 1 Zmax, ∑ d ∈ Finset.Icc 1 N,
        ∑ α ∈ Prof d, ∑ β ∈ Prof d,
          ∑ M : Fin m → Fin N → Bool,
            (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) := by
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Ymax) _ _ hcov_y).trans ?_
    refine Finset.sum_le_sum fun y _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Zmax) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun z _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 N) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun d _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun α _ => ?_
    exact sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)
  have hcardProf : ∀ d : ℕ, ((Prof d).card : ℝ) = (Δ0 : ℝ) ^ d := by
    intro d
    have hnat : (Prof d).card = Δ0 ^ d := by
      simp [Prof, Fintype.card_piFinset, Nat.card_Icc]
    exact_mod_cast hnat
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
              (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
              Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
              C_asym * Z.card < bipEdges M Y Z
          then boolMatWeight p M else 0)
      ≤ ∑ y ∈ Finset.Icc 1 Ymax, ∑ z ∈ Finset.Icc 1 Zmax, ∑ d ∈ Finset.Icc 1 N,
          ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) := by
        refine hunion.trans (Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz =>
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => ?_)
        by_cases hgood : GoodProf y z d α β
        · have hle_wit :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) =
              ∑ M : Fin m → Fin N → Bool,
                (if HasWit y z d α β M then boolMatWeight p M else 0) := by
            refine Finset.sum_congr rfl fun M _ => by simp [hgood]
          rw [hle_wit]
          exact (sum_boolMatWeight_fixed_profile_le hp0 hp1 y z d α β).trans
            (hprof_bound y hy z hz d hd α hα β hβ hgood)
        · have hzero :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) = 0 := by
            refine Finset.sum_eq_zero fun M _ => by simp [hgood]
          rw [hzero]
          positivity
    _ = (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) *
        (∑ y ∈ Finset.Icc 1 Ymax, (η ^ Kint) ^ y) *
        (∑ z ∈ Finset.Icc 1 Zmax, (η ^ Kint) ^ z) := by
        have hinner : ∀ y z d : ℕ,
            ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) =
              ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z d
          simp only [Finset.sum_const, nsmul_eq_mul, hcardProf]
          rw [mul_pow, ← pow_mul]
          ring
        simp_rw [hinner]
        have hsum1 : ∀ y z : ℕ,
            ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z
          rw [Finset.sum_mul, Finset.sum_mul]
        have hsum2 : ∀ y : ℕ,
            ∑ z ∈ Finset.Icc 1 Zmax,
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y *
                (∑ z ∈ Finset.Icc 1 Zmax, (η ^ Kint) ^ z) := by
          intro y
          rw [← Finset.mul_sum]
        simp_rw [hsum1, hsum2, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (2 * ((Δ0 : ℝ) ^ 2 * η)) * (2 * η ^ Kint) * (2 * η ^ Kint) := by
        have hs1 := sum_Icc_pow_le_two_mul (by positivity : 0 ≤ (Δ0 : ℝ) ^ 2 * η) hgeom N
        have hs2 := sum_Icc_pow_le_two_mul (pow_nonneg hη0.le Kint) hgeom2 Ymax
        have hs3 := sum_Icc_pow_le_two_mul (pow_nonneg hη0.le Kint) hgeom2 Zmax
        have hpos1 : 0 ≤ ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hpos2 : 0 ≤ ∑ y ∈ Finset.Icc 1 Ymax, (η ^ Kint) ^ y :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hpos3 : 0 ≤ ∑ z ∈ Finset.Icc 1 Zmax, (η ^ Kint) ^ z :=
          Finset.sum_nonneg fun _ _ => by positivity
        refine mul_le_mul (mul_le_mul hs1 hs2 hpos2 (by positivity)) hs3 hpos3 (by positivity)
    _ = 8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by ring

/-! ### 7. Lemma 5.1: Deterministic Deduction of the `closedOffDiag` Upper Bound -/

private lemma closedOffDiag_partC_le
    {m N Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum t L : ℕ}
    (hYmax : 1 ≤ Ymax) {δ K1 : ℝ} (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1)
    (M : Fin m → Fin N → Bool) (a : Fin m → ℕ)
    (D0 Dbig : Finset (Fin m)) (Dx : ℕ → Finset (Fin m))
    (hD0_def : ∀ i ∈ D0, a i < C_big)
    (hDx_sub : ∀ x, ∀ i ∈ Dx x, i ∈ Dbig ∧ 2 ^ (x - 1) ≤ a i ∧ a i < 2 ^ x)
    (hDbig_eq : Dbig = (Finset.Icc 1 L).biUnion Dx)
    (hdisj_D0_Dx : ∀ x, Disjoint D0 (Dx x))
    (hD0_card : D0.card ≤ Δ0 * t) (hDx_card : ∀ x, (Dx x).card ≤ Δ0 * t)
    (hMsum : Δ0 * t + Δ0 * t ≤ Msum)
    (hP2 : ∑ i ∈ Dbig, a i ≤ C_big * t)
    (hsum_dyadic : ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) ≤
      2 * (C_big : ℝ) * (t : ℝ))
    (hsum_pow2 : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ))
    (hP3 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
      (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)))
    (hP4 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
      Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
      (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ)) :
    2 * ((∑ p ∈ (D0 ×ˢ Dbig).filter (fun p => (interGraph (boolSets M)).Adj p.1 p.2),
            a p.1 * a p.2 : ℕ) : ℝ) ≤
      2 * (C_big : ℝ) * (4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
        δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
        K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ))) := by
  classical
  set H := interGraph (boolSets M)
  set E0B := (D0 ×ˢ Dbig).filter (fun p => H.Adj p.1 p.2)
  have hdecomp : ∑ p ∈ E0B, a p.1 * a p.2 ≤
      C_big * ∑ y ∈ Finset.Icc 1 L, 2 ^ y * bipEdges M D0 (Dx y) := by
    have hsub : E0B ⊆ (Finset.Icc 1 L).biUnion fun y =>
        (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2) := by
      intro p hp
      simp only [E0B, Finset.mem_filter, Finset.mem_product] at hp
      rw [hDbig_eq, Finset.mem_biUnion] at hp
      rcases hp.1.2 with ⟨y, hy, hp2⟩
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp.1.1, hp2⟩, hp.2⟩⟩
    calc
      ∑ p ∈ E0B, a p.1 * a p.2
        ≤ ∑ p ∈ (Finset.Icc 1 L).biUnion (fun y =>
            (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2)), a p.1 * a p.2 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ y ∈ Finset.Icc 1 L,
            ∑ p ∈ (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2), a p.1 * a p.2 :=
          sum_biUnion_le_nat _ _ _
      _ ≤ ∑ y ∈ Finset.Icc 1 L,
            ∑ _p ∈ (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2), (C_big * 2 ^ y) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
          exact Nat.mul_le_mul (Nat.le_of_lt (hD0_def p.1 hp.1.1))
            (Nat.le_of_lt (hDx_sub y p.2 hp.1.2).2.2)
      _ = ∑ y ∈ Finset.Icc 1 L, (C_big * 2 ^ y) * bipEdges M D0 (Dx y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_const, smul_eq_mul, mul_comm, bipEdges]
      _ = C_big * ∑ y ∈ Finset.Icc 1 L, 2 ^ y * bipEdges M D0 (Dx y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
  set Ssmall := (Finset.Icc 1 L).filter (fun y => (Dx y).card ≤ Ymax)
  set Slarge := (Finset.Icc 1 L).filter (fun y => ¬ (Dx y).card ≤ Ymax)
  have hsplit_S :
      ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) =
      (∑ y ∈ Ssmall, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)) +
      (∑ y ∈ Slarge, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall :
      ∑ y ∈ Ssmall, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) ≤
      4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) := by
    have hterm : ∀ y ∈ Ssmall,
        (bipEdges M D0 (Dx y) : ℝ) ≤
          (C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2 := by
      intro y hy
      have hyLe : (Dx y).card ≤ Ymax := (Finset.mem_filter.mp hy).2
      by_cases h0 : (Dx y).card = 0
      · have hEmpty : Dx y = ∅ := Finset.card_eq_zero.mp h0
        have hbip0 : bipEdges M D0 (Dx y) = 0 := by
          rw [hEmpty]
          have hle := bipEdges_le_card_mul M D0 ∅
          simp at hle
          exact hle
        rw [hbip0, Nat.cast_zero]
        positivity
      · by_cases hZ : Zmin_mult * (Dx y).card ≤ D0.card
        · rw [bipEdges_comm]
          have h1 := hP4 (Dx y) D0 (hdisj_D0_Dx y).symm (by omega) hyLe hZ (by omega)
          have hD0r : (D0.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast hD0_card
          have h2 : (C_asym : ℝ) * (D0.card : ℝ) ≤ (C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) := by
            have : (0 : ℝ) ≤ (C_asym : ℝ) := Nat.cast_nonneg _
            nlinarith
          have h3 : 0 ≤ (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2 := by positivity
          linarith
        · have hnat : bipEdges M D0 (Dx y) ≤ Zmin_mult * Ymax ^ 2 := by
            calc
              bipEdges M D0 (Dx y) ≤ D0.card * (Dx y).card := bipEdges_le_card_mul M D0 (Dx y)
              _ ≤ (Zmin_mult * (Dx y).card) * (Dx y).card := Nat.mul_le_mul_right _ (by omega)
              _ ≤ (Zmin_mult * Ymax) * Ymax :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hyLe) hyLe
              _ = Zmin_mult * Ymax ^ 2 := by ring
          have hr : (bipEdges M D0 (Dx y) : ℝ) ≤ (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2 := by
            exact_mod_cast hnat
          have h3 : 0 ≤ (C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) := by positivity
          linarith
    calc
      ∑ y ∈ Ssmall, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)
        ≤ ∑ y ∈ Ssmall, (2 : ℝ) ^ y *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hterm y hy) (by positivity)
      _ = (∑ y ∈ Ssmall, (2 : ℝ) ^ y) *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y) *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            (by positivity)
      _ ≤ 4 * (Mmax : ℝ) *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_pow2 (by positivity)
  have hlarge :
      ∑ y ∈ Slarge, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) ≤
      δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
      K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ)) := by
    have hYpos : (0 : ℝ) < (Ymax : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2y_le : ∀ y ∈ Slarge, (2 : ℝ) ^ y ≤ 2 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ) := by
      intro y hy
      have hyIcc := (Finset.mem_filter.mp hy).1
      have hyGt := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_Icc] at hyIcc
      have hnat : 2 ^ y * Ymax ≤ 2 * (C_big * t) := by
        have hpow : 2 ^ y = 2 * 2 ^ (y - 1) := by
          have hy' : y = (y - 1) + 1 := by omega
          conv_lhs => rw [hy', pow_succ']
        calc
          2 ^ y * Ymax = 2 * (2 ^ (y - 1) * Ymax) := by rw [hpow]; ring
          _ ≤ 2 * (2 ^ (y - 1) * (Dx y).card) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
          _ = 2 * ∑ _i ∈ Dx y, 2 ^ (y - 1) := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ 2 * ∑ i ∈ Dx y, a i :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i hi => (hDx_sub y i hi).2.1)
          _ ≤ 2 * ∑ i ∈ Dbig, a i :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset fun i hi => (hDx_sub y i hi).1)
          _ ≤ 2 * (C_big * t) := Nat.mul_le_mul_left 2 hP2
      rw [le_div_iff₀ hYpos]
      have hr : ((2 ^ y * Ymax : ℕ) : ℝ) ≤ ((2 * (C_big * t) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hr
      linarith
    have hB0 : 0 ≤ 2 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        hYpos.le
    have hsum_Slarge : ∑ y ∈ Slarge, (2 : ℝ) ^ y ≤ 4 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ) :=
      (sum_pow_two_le_two_mul_of_le Slarge hB0 h2y_le).trans_eq (by ring)
    have hdyad_Slarge :
        ∑ y ∈ Slarge, (2 : ℝ) ^ y * ((Dx y).card : ℝ) ≤ 2 * (C_big : ℝ) * (t : ℝ) :=
      le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
        hsum_dyadic
    have hD0r : (D0.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast hD0_card
    calc
      ∑ y ∈ Slarge, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)
        ≤ ∑ y ∈ Slarge, (2 : ℝ) ^ y *
            (δ * (D0.card : ℝ) * ((Dx y).card : ℝ) + K1 * ((D0.card : ℝ) + ((Dx y).card : ℝ))) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
          exact hP3 D0 (Dx y) (hdisj_D0_Dx y) (by have := hDx_card y; omega)
      _ = δ * (D0.card : ℝ) * (∑ y ∈ Slarge, (2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
          K1 * ((D0.card : ℝ) * (∑ y ∈ Slarge, (2 : ℝ) ^ y) +
            (∑ y ∈ Slarge, (2 : ℝ) ^ y * ((Dx y).card : ℝ))) := by
          have h1 : ∀ y : ℕ,
              (2 : ℝ) ^ y * (δ * (D0.card : ℝ) * ((Dx y).card : ℝ) +
                K1 * ((D0.card : ℝ) + ((Dx y).card : ℝ))) =
              (δ * (D0.card : ℝ)) * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
              (K1 * (D0.card : ℝ)) * (2 : ℝ) ^ y +
              K1 * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) := fun y => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
          K1 * (((Δ0 : ℝ) * (t : ℝ)) * (4 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ)) +
            2 * (C_big : ℝ) * (t : ℝ)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hD0r hδ) hdyad_Slarge
              (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
              (mul_nonneg hδ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          · refine mul_le_mul_of_nonneg_left (add_le_add ?_ hdyad_Slarge) hK1
            exact mul_le_mul hD0r hsum_Slarge
              (Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _)
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
          K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) +
            2 * (C_big : ℝ) * (t : ℝ)) := by ring
  have hdecomp_r : ((∑ p ∈ E0B, a p.1 * a p.2 : ℕ) : ℝ) ≤
      (C_big : ℝ) * ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) := by
    calc
      ((∑ p ∈ E0B, a p.1 * a p.2 : ℕ) : ℝ)
        ≤ ((C_big * ∑ y ∈ Finset.Icc 1 L, 2 ^ y * bipEdges M D0 (Dx y) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hdecomp
      _ = (C_big : ℝ) * ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) := by
          push_cast; rfl
  have hcomb : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) ≤
      4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
      δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
      K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ)) := by
    rw [hsplit_S]
    linarith
  have hC0 : (0 : ℝ) ≤ (C_big : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma closedOffDiag_partD_le
    {m N Mmax Δ0 C_big Msum t L : ℕ}
    {δ K1 : ℝ} (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1)
    (M : Fin m → Fin N → Bool) (a : Fin m → ℕ)
    (Dbig : Finset (Fin m)) (Dx : ℕ → Finset (Fin m))
    (hDx_lt : ∀ x, ∀ i ∈ Dx x, a i < 2 ^ x)
    (hDbig_eq : Dbig = (Finset.Icc 1 L).biUnion Dx)
    (hdisj_Dx : Pairwise (fun x y => Disjoint (Dx x) (Dx y)))
    (hDx_card : ∀ x, (Dx x).card ≤ Δ0 * t)
    (hMsum : Δ0 * t + Δ0 * t ≤ Msum)
    (hsum_dyadic : ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) ≤
      2 * (C_big : ℝ) * (t : ℝ))
    (hsum_pow2 : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ))
    (hP3 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
      (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ))) :
    ((∑ p ∈ Dbig.offDiag.filter (fun p => (interGraph (boolSets M)).Adj p.1 p.2),
        a p.1 * a p.2 : ℕ) : ℝ) ≤
      16 * δ * (C_big : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) := by
  classical
  set H := interGraph (boolSets M)
  set EBB := Dbig.offDiag.filter (fun p => H.Adj p.1 p.2)
  let Exy : ℕ × ℕ → Finset (Fin m × Fin m) := fun xy =>
    if xy.1 = xy.2 then (Dx xy.1).offDiag.filter (fun p => H.Adj p.1 p.2)
    else ((Dx xy.1).product (Dx xy.2)).filter (fun p => H.Adj p.1 p.2)
  have hsub : EBB ⊆ ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).biUnion Exy := by
    intro p hp
    simp only [EBB, Finset.mem_filter, Finset.mem_offDiag] at hp
    rcases hp with ⟨⟨hp1, hp2, hne⟩, hadj⟩
    rw [hDbig_eq, Finset.mem_biUnion] at hp1 hp2
    rcases hp1 with ⟨x, hx, hpx⟩
    rcases hp2 with ⟨y, hy, hpy⟩
    refine Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
    simp only [Exy]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl]
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hpx, hpy, hne⟩, hadj⟩
    · rw [ite_eq_right hxy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpx, hpy⟩, hadj⟩
  have hEBB_nat : ∑ p ∈ EBB, a p.1 * a p.2 ≤
      ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), 2 ^ xy.1 * 2 ^ xy.2 * (Exy xy).card := by
    calc
      ∑ p ∈ EBB, a p.1 * a p.2
        ≤ ∑ p ∈ ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).biUnion Exy, a p.1 * a p.2 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), ∑ p ∈ Exy xy, a p.1 * a p.2 :=
          sum_biUnion_le_nat _ _ _
      _ ≤ ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L),
            ∑ _p ∈ Exy xy, (2 ^ xy.1 * 2 ^ xy.2) := by
          refine Finset.sum_le_sum fun xy _ => Finset.sum_le_sum fun p hp => ?_
          simp only [Exy] at hp
          split_ifs at hp with hxy
          · have hmem := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
            rw [← hxy]
            exact Nat.mul_le_mul (Nat.le_of_lt (hDx_lt xy.1 p.1 hmem.1))
              (Nat.le_of_lt (hDx_lt xy.1 p.2 hmem.2.1))
          · have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact Nat.mul_le_mul (Nat.le_of_lt (hDx_lt xy.1 p.1 hmem.1))
              (Nat.le_of_lt (hDx_lt xy.2 p.2 hmem.2))
      _ = ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), 2 ^ xy.1 * 2 ^ xy.2 * (Exy xy).card := by
          refine Finset.sum_congr rfl fun xy _ => by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hExy_bound : ∀ x ∈ Finset.Icc 1 L, ∀ y ∈ Finset.Icc 1 L,
      ((Exy (x, y)).card : ℝ) ≤
        4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
          K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ))) := by
    intro x _ y _
    simp only [Exy]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl]
      rcases exists_bipartition_edges_ge H (Dx x) with ⟨Y1, Y2, hdisj12, hunion12, hcut⟩
      have hYsum : Y1.card + Y2.card = (Dx x).card := by
        rw [← Finset.card_union_of_disjoint hdisj12, hunion12]
      have hP3_12 := hP3 Y1 Y2 hdisj12 (by have := hDx_card x; omega)
      have hcut_r : (((Dx x).offDiag.filter (fun p => H.Adj p.1 p.2)).card : ℝ) ≤
          4 * (bipEdges M Y1 Y2 : ℝ) := by
        change _ ≤ 4 * (((Y1.product Y2).filter (fun e => H.Adj e.1 e.2)).card : ℝ)
        exact_mod_cast hcut
      have hY1 : (Y1.card : ℝ) ≤ ((Dx x).card : ℝ) := by exact_mod_cast (by omega : Y1.card ≤ (Dx x).card)
      have hY2 : (Y2.card : ℝ) ≤ ((Dx x).card : ℝ) := by exact_mod_cast (by omega : Y2.card ≤ (Dx x).card)
      have hmul : (Y1.card : ℝ) * (Y2.card : ℝ) ≤ ((Dx x).card : ℝ) * ((Dx x).card : ℝ) :=
        mul_le_mul hY1 hY2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith
    · rw [ite_eq_right hxy]
      have h1 := hP3 (Dx x) (Dx y) (hdisj_Dx hxy)
        (by have := hDx_card x; have := hDx_card y; omega)
      have h0 : 0 ≤ δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
          K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)) := by positivity
      change (bipEdges M (Dx x) (Dx y) : ℝ) ≤ _
      linarith
  have hEBB_r : ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ) ≤
      ∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
        (2 : ℝ) ^ x * (2 : ℝ) ^ y * ((Exy (x, y)).card : ℝ) := by
    calc
      ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ)
        ≤ ((∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), 2 ^ xy.1 * 2 ^ xy.2 * (Exy xy).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hEBB_nat
      _ = ((∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
            2 ^ x * 2 ^ y * (Exy (x, y)).card : ℕ) : ℝ) := by
          rw [Finset.sum_product]
      _ = ∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
            (2 : ℝ) ^ x * (2 : ℝ) ^ y * ((Exy (x, y)).card : ℝ) := by
          push_cast; rfl
  calc
    ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ)
      ≤ ∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
          (2 : ℝ) ^ x * (2 : ℝ) ^ y *
            (4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
              K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)))) :=
        hEBB_r.trans (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (hExy_bound x hx y hy)
            (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)))
    _ = 4 * δ * (∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ)) *
          (∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
        8 * K1 * (∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ)) *
          (∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y) := by
        set U := ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ)
        set V := ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y
        have hinner : ∀ x ∈ Finset.Icc 1 L,
            ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * (2 : ℝ) ^ y *
              (4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
                K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)))) =
            4 * δ * ((2 : ℝ) ^ x * ((Dx x).card : ℝ)) * U +
            4 * K1 * ((2 : ℝ) ^ x * ((Dx x).card : ℝ)) * V +
            4 * K1 * (2 : ℝ) ^ x * U := by
          intro x _
          have hrewrite : ∀ y : ℕ,
              (2 : ℝ) ^ x * (2 : ℝ) ^ y *
                (4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
                  K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)))) =
              (4 * δ * ((2 : ℝ) ^ x * ((Dx x).card : ℝ))) * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
              (4 * K1 * ((2 : ℝ) ^ x * ((Dx x).card : ℝ))) * (2 : ℝ) ^ y +
              (4 * K1 * (2 : ℝ) ^ x) * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) := fun y => by ring
          simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
        rw [Finset.sum_congr rfl hinner]
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ ≤ 4 * δ * (2 * (C_big : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
        8 * K1 * (2 * (C_big : ℝ) * (t : ℝ)) * (4 * (Mmax : ℝ)) := by
        have hU0 : 0 ≤ ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
        have hV0 : 0 ≤ ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y :=
          Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_dyadic (by positivity))
            hsum_dyadic hU0 (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_dyadic (by positivity))
            hsum_pow2 hV0 (by positivity)
    _ = 16 * δ * (C_big : ℝ) ^ 2 * (t : ℝ) ^ 2 +
        64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) := by ring

/-- Lemma 5.1: deterministic upper bound on `(closedOffDiag (boolSets M) T).card` given
Properties 5.0 (max set size), 5.2 (max vertex degree), 5.6 (heavy-set intersection sum),
5.4 (sparse intersection edges), and 5.5 (asymmetric intersection edges). -/
theorem card_closedOffDiag_le_of_good
    {m N Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum : ℕ}
    (hMmax : 1 ≤ Mmax) (hCbig : 1 ≤ C_big) (hYmax : 1 ≤ Ymax)
    {δ K1 : ℝ} (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1)
    (M : Fin m → Fin N → Bool) (T : Finset (Fin N))
    (hP0 : ∀ i : Fin m, (boolSets M i).card ≤ Mmax)
    (hP1 : ∀ u : Fin N, degIn M Finset.univ u ≤ Δ0)
    (hP2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => C_big ≤ (boolSets M i ∩ T).card),
            (boolSets M i ∩ T).card ≤ C_big * T.card)
    (hP3 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
            (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)))
    (hP4 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
            Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
            (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ))
    (hMsum : 2 * Δ0 * T.card ≤ Msum) :
    ((closedOffDiag (boolSets M) T).card : ℝ) ≤
      (C_big : ℝ) * (Mmax : ℝ) * (T.card : ℝ) + (C_big : ℝ) * (Δ0 : ℝ) * (T.card : ℝ) +
      (C_big : ℝ) ^ 2 * (4 * δ * ((Δ0 : ℝ) * (T.card : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (T.card : ℝ)) +
      2 * (C_big : ℝ) * (4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (T.card : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
        δ * ((Δ0 : ℝ) * (T.card : ℝ)) * (2 * (C_big : ℝ) * (T.card : ℝ)) +
        K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (T.card : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (T.card : ℝ))) +
      16 * δ * (C_big : ℝ) ^ 2 * (T.card : ℝ) ^ 2 +
      64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (T.card : ℝ) := by
  classical
  set a : Fin m → ℕ := fun i => (boolSets M i ∩ T).card
  set H := interGraph (boolSets M)
  set t := T.card
  set L := Nat.log 2 Mmax + 1
  set D0 := Finset.univ.filter (fun i : Fin m => 1 ≤ a i ∧ a i < C_big)
  set Dbig := Finset.univ.filter (fun i : Fin m => C_big ≤ a i)
  let Dx : ℕ → Finset (Fin m) := fun x =>
    Finset.univ.filter (fun i : Fin m => C_big ≤ a i ∧ 2 ^ (x - 1) ≤ a i ∧ a i < 2 ^ x)
  have h2Δ : Δ0 * t + Δ0 * t ≤ Msum := by
    have hEq : Δ0 * t + Δ0 * t = 2 * Δ0 * t := by ring
    omega
  have ha_le : ∀ i : Fin m, a i ≤ Mmax := fun i =>
    le_trans (Finset.card_le_card Finset.inter_subset_left) (hP0 i)
  have hsum_a : ∑ i : Fin m, a i ≤ Δ0 * t := by
    have hEq : ∑ i : Fin m, a i = ∑ u ∈ T, degIn M Finset.univ u := by
      calc
        ∑ i : Fin m, a i
          = ∑ i : Fin m, ∑ u ∈ T, (if M i u = true then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hfilt : boolSets M i ∩ T = T.filter (fun u => M i u = true) := by
              ext u; simp [boolSets, and_comm]
            rw [show a i = (boolSets M i ∩ T).card from rfl, hfilt, Finset.card_filter]
        _ = ∑ u ∈ T, ∑ i : Fin m, (if M i u = true then 1 else 0) := Finset.sum_comm
        _ = ∑ u ∈ T, degIn M Finset.univ u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [degIn, Finset.card_filter]
    rw [hEq]
    calc
      ∑ u ∈ T, degIn M Finset.univ u ≤ ∑ _u ∈ T, Δ0 := Finset.sum_le_sum fun u _ => hP1 u
      _ = t * Δ0 := by rw [Finset.sum_const, smul_eq_mul]
      _ = Δ0 * t := mul_comm _ _
  have hD0_card : D0.card ≤ Δ0 * t := by
    calc
      D0.card = ∑ _i ∈ D0, 1 := by simp
      _ ≤ ∑ i ∈ D0, a i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.1
      _ ≤ ∑ i : Fin m, a i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ Δ0 * t := hsum_a
  have hDx_card : ∀ x, (Dx x).card ≤ Δ0 * t := by
    intro x
    calc
      (Dx x).card = ∑ _i ∈ Dx x, 1 := by simp
      _ ≤ ∑ i ∈ Dx x, a i := Finset.sum_le_sum fun i hi => le_trans hCbig (Finset.mem_filter.mp hi).2.1
      _ ≤ ∑ i : Fin m, a i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ Δ0 * t := hsum_a
  have hdisj_D0_Dx : ∀ x, Disjoint D0 (Dx x) := by
    intro x
    rw [Finset.disjoint_left]
    intro i hi0 hix
    have h1 := (Finset.mem_filter.mp hi0).2.2
    have h2 := (Finset.mem_filter.mp hix).2.1
    omega
  have hdisj_Dx : Pairwise (fun x y => Disjoint (Dx x) (Dx y)) := by
    intro x y hxy
    rw [Finset.disjoint_left]
    intro i hix hiy
    have hx := (Finset.mem_filter.mp hix).2.2
    have hy := (Finset.mem_filter.mp hiy).2.2
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hpow : 2 ^ x ≤ 2 ^ (y - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hpow : 2 ^ y ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hDbig_eq : Dbig = (Finset.Icc 1 L).biUnion Dx := by
    ext i
    simp only [Dbig, Dx, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hCi
      have hai_pos : 1 ≤ a i := le_trans hCbig hCi
      set x := Nat.log 2 (a i) + 1
      refine ⟨x, ⟨by omega, ?_⟩, hCi, ?_, ?_⟩
      · have hlog := Nat.log_mono_right (ha_le i) (b := 2)
        omega
      · simpa [x] using Nat.pow_log_le_self 2 (by omega : a i ≠ 0)
      · exact Nat.lt_pow_succ_log_self (by norm_num) (a i)
    · rintro ⟨_, _, hCi, _, _⟩
      exact hCi
  have hsum_dyadic_nat : ∑ x ∈ Finset.Icc 1 L, 2 ^ x * (Dx x).card ≤ 2 * (C_big * t) := by
    calc
      ∑ x ∈ Finset.Icc 1 L, 2 ^ x * (Dx x).card
        = ∑ x ∈ Finset.Icc 1 L, ∑ _i ∈ Dx x, 2 ^ x := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Finset.Icc 1 L, ∑ i ∈ Dx x, (2 * a i) := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Icc] at hx
          have hlo := (Finset.mem_filter.mp hi).2.2.1
          have hpow : 2 ^ x = 2 * 2 ^ (x - 1) := by
            have hx' : x = (x - 1) + 1 := by omega
            conv_lhs => rw [hx', pow_succ']
          omega
      _ = 2 * ∑ x ∈ Finset.Icc 1 L, ∑ i ∈ Dx x, a i := by
          simp_rw [← Finset.mul_sum]
      _ = 2 * ∑ i ∈ Dbig, a i := by
          rw [hDbig_eq, Finset.sum_biUnion (fun x _ y _ hxy => hdisj_Dx hxy)]
      _ ≤ 2 * (C_big * t) := Nat.mul_le_mul_left 2 hP2
  have hsum_dyadic : ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) ≤
      2 * (C_big : ℝ) * (t : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum_dyadic_nat
    push_cast at h
    linarith
  have hsum_pow2 : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ) :=
    sum_Icc_pow_two_le_four_mul hMmax
  -- Part A: diagonal sum `∑ i, a i * (a i - 1)`
  have hPartA : ((∑ i : Fin m, a i * (a i - 1) : ℕ) : ℝ) ≤
      (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) + (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) := by
    have hnat : ∑ i : Fin m, a i * (a i - 1) ≤ C_big * Mmax * t + C_big * Δ0 * t := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => C_big ≤ a i)]
      refine Nat.add_le_add ?_ ?_
      · calc
          ∑ i ∈ Dbig, a i * (a i - 1)
            ≤ ∑ i ∈ Dbig, a i * Mmax :=
              Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ 1) (ha_le i))
          _ = (∑ i ∈ Dbig, a i) * Mmax := (Finset.sum_mul _ _ _).symm
          _ ≤ (C_big * t) * Mmax := Nat.mul_le_mul_right Mmax hP2
          _ = C_big * Mmax * t := by ring
      · calc
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ C_big ≤ a i), a i * (a i - 1)
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ C_big ≤ a i), a i * C_big := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hlt := (Finset.mem_filter.mp hi).2
              exact Nat.mul_le_mul_left _ (by omega)
          _ = (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ C_big ≤ a i), a i) * C_big :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ i : Fin m, a i) * C_big :=
              Nat.mul_le_mul_right C_big (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
          _ ≤ (Δ0 * t) * C_big := Nat.mul_le_mul_right C_big hsum_a
          _ = C_big * Δ0 * t := by ring
    exact_mod_cast hnat
  -- Split off-diagonal sum into `(D0, D0)`, `(D0, Dbig)`, `(Dbig, D0)`, `(Dbig, Dbig)`
  set Eall := Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set E00 := D0.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set E0B := (D0 ×ˢ Dbig).filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set EB0 := (Dbig ×ˢ D0).filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set EBB := Dbig.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  have hsplit_offDiag :
      ∑ p ∈ Eall, a p.1 * a p.2 ≤
        (∑ p ∈ E00, a p.1 * a p.2) +
        2 * (∑ p ∈ E0B, a p.1 * a p.2) +
        (∑ p ∈ EBB, a p.1 * a p.2) := by
    have hsym_0B : ∑ p ∈ EB0, a p.1 * a p.2 = ∑ p ∈ E0B, a p.1 * a p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [EB0, E0B, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, H.symm.symm _ _ hp.2⟩
      · intro p1 _ p2 _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp
        simp only [E0B, Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [EB0, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp.1.2, hp.1.1⟩, H.symm.symm _ _ hp.2⟩
      · intro p _; exact mul_comm _ _
    have hsub : Eall.filter (fun p => 1 ≤ a p.1 ∧ 1 ≤ a p.2) ⊆ ((E00 ∪ E0B) ∪ EB0) ∪ EBB := by
      intro p hp
      simp only [Eall, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨hne, hadj⟩, ha1, ha2⟩
      have h1 : p.1 ∈ D0 ∨ p.1 ∈ Dbig := by
        by_cases h : C_big ≤ a p.1
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, by omega⟩
      have h2 : p.2 ∈ D0 ∨ p.2 ∈ Dbig := by
        by_cases h : C_big ≤ a p.2
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, by omega⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1, h2, hne⟩, hadj⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hadj⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hadj⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1, h2, hne⟩, hadj⟩)
    have hfilter_eq : ∑ p ∈ Eall, a p.1 * a p.2 =
        ∑ p ∈ Eall.filter (fun p => 1 ≤ a p.1 ∧ 1 ≤ a p.2), a p.1 * a p.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      simp only [Finset.mem_filter] at hnot
      push Not at hnot
      have hzero : a p.1 = 0 ∨ a p.2 = 0 := by
        have := hnot hp
        by_cases h1 : 1 ≤ a p.1
        · right; have := this h1; omega
        · left; omega
      rcases hzero with h | h <;> simp [h]
    rw [hfilter_eq]
    calc
      ∑ p ∈ Eall.filter (fun p => 1 ≤ a p.1 ∧ 1 ≤ a p.2), a p.1 * a p.2
        ≤ ∑ p ∈ ((E00 ∪ E0B) ∪ EB0) ∪ EBB, a p.1 * a p.2 := Finset.sum_le_sum_of_subset hsub
      _ ≤ (∑ p ∈ (E00 ∪ E0B) ∪ EB0, a p.1 * a p.2) + ∑ p ∈ EBB, a p.1 * a p.2 :=
          sum_union_le_nat _ _ _
      _ ≤ (∑ p ∈ E00 ∪ E0B, a p.1 * a p.2) + (∑ p ∈ EB0, a p.1 * a p.2) +
            ∑ p ∈ EBB, a p.1 * a p.2 :=
          Nat.add_le_add_right (sum_union_le_nat _ _ _) _
      _ ≤ (∑ p ∈ E00, a p.1 * a p.2) + (∑ p ∈ E0B, a p.1 * a p.2) +
            (∑ p ∈ EB0, a p.1 * a p.2) + ∑ p ∈ EBB, a p.1 * a p.2 :=
          Nat.add_le_add_right (Nat.add_le_add_right (sum_union_le_nat _ _ _) _) _
      _ = (∑ p ∈ E00, a p.1 * a p.2) + 2 * (∑ p ∈ E0B, a p.1 * a p.2) +
            ∑ p ∈ EBB, a p.1 * a p.2 := by rw [hsym_0B]; ring
  -- Part B: `(D0, D0)`
  have hPartB : ((∑ p ∈ E00, a p.1 * a p.2 : ℕ) : ℝ) ≤
      (C_big : ℝ) ^ 2 * (4 * δ * ((Δ0 : ℝ) * (t : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (t : ℝ)) := by
    have h1 : ∑ p ∈ E00, a p.1 * a p.2 ≤ C_big ^ 2 * E00.card := by
      calc
        ∑ p ∈ E00, a p.1 * a p.2 ≤ ∑ _p ∈ E00, C_big ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmem := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
          have h1 := (Finset.mem_filter.mp hmem.1).2.2
          have h2 := (Finset.mem_filter.mp hmem.2.1).2.2
          rw [sq]
          exact Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt h2)
        _ = E00.card * C_big ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = C_big ^ 2 * E00.card := mul_comm _ _
    rcases exists_bipartition_edges_ge H D0 with ⟨Y1, Y2, hdisj12, hunion12, hcut⟩
    have hYsum : Y1.card + Y2.card = D0.card := by
      rw [← Finset.card_union_of_disjoint hdisj12, hunion12]
    have hYle : Y1.card + Y2.card ≤ Msum := by omega
    have hY1_le : (Y1.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast (by omega : Y1.card ≤ Δ0 * t)
    have hY2_le : (Y2.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast (by omega : Y2.card ≤ Δ0 * t)
    have hYsum_le : (Y1.card : ℝ) + (Y2.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by
      exact_mod_cast (by omega : Y1.card + Y2.card ≤ Δ0 * t)
    have hcut_real : (E00.card : ℝ) ≤ 4 * (bipEdges M Y1 Y2 : ℝ) := by
      change (E00.card : ℝ) ≤ 4 * (((Y1.product Y2).filter (fun e => H.Adj e.1 e.2)).card : ℝ)
      exact_mod_cast hcut
    have hP3_12 := hP3 Y1 Y2 hdisj12 hYle
    have hE00 : (E00.card : ℝ) ≤
        4 * δ * ((Δ0 : ℝ) * (t : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (t : ℝ) := by
      have hmul : (Y1.card : ℝ) * (Y2.card : ℝ) ≤ ((Δ0 : ℝ) * (t : ℝ)) ^ 2 := by
        rw [sq]
        exact mul_le_mul hY1_le hY2_le (Nat.cast_nonneg _) (by positivity)
      nlinarith
    have h1r : ((∑ p ∈ E00, a p.1 * a p.2 : ℕ) : ℝ) ≤ (C_big : ℝ) ^ 2 * (E00.card : ℝ) := by
      exact_mod_cast h1
    exact h1r.trans (mul_le_mul_of_nonneg_left hE00 (sq_nonneg _))
  -- Part C: `2 * (D0, Dbig)`
  have hPartC := closedOffDiag_partC_le hYmax hδ hK1 M a D0 Dbig Dx
    (fun i hi => (Finset.mem_filter.mp hi).2.2)
    (fun x i hi =>
      let h := (Finset.mem_filter.mp hi).2
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.1⟩, h.2.1, h.2.2⟩)
    hDbig_eq hdisj_D0_Dx hD0_card hDx_card h2Δ hP2 hsum_dyadic hsum_pow2 hP3 hP4
  -- Part D: `(Dbig, Dbig)`
  have hPartD := closedOffDiag_partD_le (Mmax := Mmax) (C_big := C_big) hδ hK1 M a Dbig Dx
    (fun x i hi => (Finset.mem_filter.mp hi).2.2.2)
    hDbig_eq hdisj_Dx hDx_card h2Δ hsum_dyadic hsum_pow2 hP3
  -- Combine with `GraphConst.card_closedOffDiag_le`
  have hmain : ((closedOffDiag (boolSets M) T).card : ℝ) ≤
      ((∑ i : Fin m, a i * (a i - 1) : ℕ) : ℝ) +
      ((∑ p ∈ E00, a p.1 * a p.2 : ℕ) : ℝ) +
      2 * ((∑ p ∈ E0B, a p.1 * a p.2 : ℕ) : ℝ) +
      ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ) := by
    have hnat1 : (closedOffDiag (boolSets M) T).card ≤
        (∑ i : Fin m, a i * (a i - 1)) + ∑ p ∈ Eall, a p.1 * a p.2 := by
      have h := card_closedOffDiag_le (boolSets M) T
      dsimp only at h
      refine h.trans_eq ?_
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp [Eall, H]
    have hnat : (closedOffDiag (boolSets M) T).card ≤
        (∑ i : Fin m, a i * (a i - 1)) +
        ((∑ p ∈ E00, a p.1 * a p.2) + 2 * (∑ p ∈ E0B, a p.1 * a p.2) + ∑ p ∈ EBB, a p.1 * a p.2) :=
      hnat1.trans (Nat.add_le_add_left hsplit_offDiag _)
    have hr := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
    linarith
  linarith

end Erdos620.Upper
