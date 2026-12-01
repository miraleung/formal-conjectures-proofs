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

public import Erdos643PartsI.Defs
public import Mathlib

/-!
# Local Star Potential Method for High-Rank Hypergraphs
-/

@[expose] public section

namespace Erdos643

open Filter Asymptotics

/- === Module: LocalStar === -/
section Mod_LocalStar
namespace Erdos643LocalStar

open Finset
open scoped BigOperators Classical

/- ### Section 1: Core Definitions and Basic Properties -/

/-- The common link of two vertices `x` and `y` in a hypergraph `H`.
For `r`-uniform `H` (`r ≥ 1`), this agrees with the `(r-1)`-sets disjoint from `{x, y}`
whose union with `x` and with `y` both lie in `H`. -/
def commonLink {n : ℕ} (H : Finset (Finset (Fin n))) (x y : Fin n) :
    Finset (Finset (Fin n)) :=
  (H.image (fun e => e.erase x)).filter
    (fun S => x ∉ S ∧ y ∉ S ∧ insert x S ∈ H ∧ insert y S ∈ H)

/-- A family of sets is a star if it is empty or all its members share a common vertex. -/
def IsStar {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  F = ∅ ∨ ∃ v : Fin n, ∀ S ∈ F, v ∈ S

/-- A family of sets is intersecting if every pair of members has nonempty intersection. -/
def IsIntersecting {n : ℕ} (A : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty

/-- `C` is a vertex cover (transversal) of `A` if every member of `A` meets `C`. -/
def IsCover {n : ℕ} (A : Finset (Finset (Fin n))) (C : Finset (Fin n)) : Prop :=
  ∀ S ∈ A, (S ∩ C).Nonempty

/-- `A` has a vertex cover of cardinality at most `k`. -/
def HasCoverOfSize {n : ℕ} (A : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ C : Finset (Fin n), C.card ≤ k ∧ IsCover A C

/-- Canonical representatives of unordered vertex pairs: ordered pairs `(x, y)` with `x < y`. -/
def ordPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

lemma mem_commonLink {n : ℕ} {H : Finset (Finset (Fin n))} {x y : Fin n} {S : Finset (Fin n)} :
    S ∈ commonLink H x y ↔ x ∉ S ∧ y ∉ S ∧ insert x S ∈ H ∧ insert y S ∈ H := by
  unfold commonLink
  simp only [mem_filter, mem_image, and_iff_right_iff_imp]
  rintro ⟨hx, -, hxS, -⟩
  exact ⟨insert x S, hxS, Finset.erase_insert hx⟩

lemma commonLink_eq_powersetCard {n r : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H.IsUniform r) (hr : 1 ≤ r) (x y : Fin n) :
    commonLink H x y =
      ((((Finset.univ : Finset (Fin n)).erase x).erase y).powersetCard (r - 1)).filter
        (fun S => insert x S ∈ H ∧ insert y S ∈ H) := by
  ext S
  rw [mem_commonLink, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨hx, hy, hxS, hyS⟩
    refine ⟨⟨?_, ?_⟩, hxS, hyS⟩
    · intro z hz
      simp only [mem_erase, mem_univ, and_true]
      exact ⟨fun h => hy (h ▸ hz), fun h => hx (h ▸ hz)⟩
    · have hcard := hH (insert x S) hxS
      rw [card_insert_of_notMem hx] at hcard
      omega
  · rintro ⟨⟨hsub, -⟩, hxS, hyS⟩
    have hx : x ∉ S := fun hx => by
      have := hsub hx
      simp at this
    have hy : y ∉ S := fun hy => by
      have := hsub hy
      simp at this
    exact ⟨hx, hy, hxS, hyS⟩

lemma commonLink_comm {n : ℕ} (H : Finset (Finset (Fin n))) (x y : Fin n) :
    commonLink H x y = commonLink H y x := by
  ext S
  simp only [mem_commonLink]
  tauto

lemma commonLink_mono {n : ℕ} {G H : Finset (Finset (Fin n))} (hsub : G ⊆ H) (x y : Fin n) :
    commonLink G x y ⊆ commonLink H x y := by
  intro S hS
  rw [mem_commonLink] at hS ⊢
  exact ⟨hS.1, hS.2.1, hsub hS.2.2.1, hsub hS.2.2.2⟩

lemma commonLink_isUniform {n r : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H.IsUniform r) (x y : Fin n) :
    (commonLink H x y).IsUniform (r - 1) := by
  intro S hS
  rw [mem_commonLink] at hS
  have hcard := hH (insert x S) hS.2.2.1
  rw [card_insert_of_notMem hS.1] at hcard
  omega

lemma isUniform_mono {n r : ℕ} {G H : Finset (Finset (Fin n))}
    (hsub : G ⊆ H) (hH : H.IsUniform r) : G.IsUniform r :=
  fun e he => hH e (hsub he)

lemma not_hasRepeatedDisjointUnion_mono {n : ℕ} {G H : Finset (Finset (Fin n))}
    (hsub : G ⊆ H) (hH : ¬ H.HasRepeatedDisjointUnion) : ¬ G.HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, hD, hrest⟩
  exact hH ⟨A, hsub hA, B, hsub hB, C, hsub hC, D, hsub hD, hrest⟩

lemma isStar_empty {n : ℕ} : IsStar (∅ : Finset (Finset (Fin n))) := Or.inl rfl

lemma isStar_mono {n : ℕ} {A B : Finset (Finset (Fin n))} (hsub : A ⊆ B) (hB : IsStar B) :
    IsStar A := by
  rcases hB with rfl | ⟨v, hv⟩
  · exact Or.inl (Finset.subset_empty.mp hsub)
  · exact Or.inr ⟨v, fun S hS => hv S (hsub hS)⟩

lemma hasCoverOfSize_mono {n : ℕ} {A B : Finset (Finset (Fin n))} {k : ℕ}
    (hsub : A ⊆ B) (hB : HasCoverOfSize B k) : HasCoverOfSize A k := by
  rcases hB with ⟨C, hC, hcov⟩
  exact ⟨C, hC, fun S hS => hcov S (hsub hS)⟩

lemma hasCoverOfSize_zero_iff {n : ℕ} {A : Finset (Finset (Fin n))} :
    HasCoverOfSize A 0 ↔ A = ∅ := by
  constructor
  · rintro ⟨C, hC, hcov⟩
    have hCe : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hC)
    subst hCe
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rcases hcov S hS with ⟨v, hv⟩
    simp at hv
  · rintro rfl
    exact ⟨∅, le_rfl, fun S hS => by simp at hS⟩

lemma hasCoverOfSize_one_iff {n : ℕ} {A : Finset (Finset (Fin n))} :
    HasCoverOfSize A 1 ↔ IsStar A := by
  constructor
  · rintro ⟨C, hC, hcov⟩
    by_cases hCe : C = ∅
    · subst hCe
      left
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      rcases hcov S hS with ⟨v, hv⟩
      simp at hv
    · have hC1 : C.card = 1 := by
        have hpos : 0 < C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hCe)
        omega
      rcases Finset.card_eq_one.mp hC1 with ⟨v, rfl⟩
      right
      refine ⟨v, fun S hS => ?_⟩
      rcases hcov S hS with ⟨w, hw⟩
      simp only [mem_inter, mem_singleton] at hw
      exact hw.2 ▸ hw.1
  · rintro (rfl | ⟨v, hv⟩)
    · exact ⟨∅, by simp, fun S hS => by simp at hS⟩
    · refine ⟨{v}, by simp, fun S hS => ⟨v, mem_inter.mpr ⟨hv S hS, mem_singleton_self v⟩⟩⟩

lemma commonLink_isIntersecting_of_not_hasRepeatedDisjointUnion
    {n r : ℕ} {H : Finset (Finset (Fin n))} (hH : H.IsUniform r) (hr : 2 ≤ r)
    (hfree : ¬ H.HasRepeatedDisjointUnion) {x y : Fin n} (hxy : x ≠ y) :
    IsIntersecting (commonLink H x y) := by
  intro S hS T hT
  by_contra hdisj
  have hST : Disjoint S T := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.not_nonempty_iff_eq_empty.mp hdisj)
  rw [mem_commonLink] at hS hT
  rcases hS with ⟨hxS, hyS, hxS_mem, hyS_mem⟩
  rcases hT with ⟨hxT, hyT, hxT_mem, hyT_mem⟩
  have hScard : S.card = r - 1 := by
    have := hH (insert x S) hxS_mem
    rw [card_insert_of_notMem hxS] at this
    omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hSne with ⟨s₀, hs₀⟩
  have hs₀_notT : s₀ ∉ T := Finset.disjoint_left.mp hST hs₀
  have hs₀_nex : s₀ ≠ x := fun h => hxS (h ▸ hs₀)
  have hs₀_ney : s₀ ≠ y := fun h => hyS (h ▸ hs₀)
  refine hfree ⟨insert x S, hxS_mem, insert y T, hyT_mem, insert y S, hyS_mem, insert x T, hxT_mem,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [mem_insert] at hv1 hv2
    rcases hv1 with rfl | hvS
    · rcases hv2 with h | hvT
      · exact hxy h
      · exact hxT hvT
    · rcases hv2 with rfl | hvT
      · exact hyS hvS
      · exact Finset.disjoint_left.mp hST hvS hvT
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [mem_insert] at hv1 hv2
    rcases hv1 with rfl | hvS
    · rcases hv2 with h | hvT
      · exact hxy h.symm
      · exact hyT hvT
    · rcases hv2 with rfl | hvT
      · exact hxS hvS
      · exact Finset.disjoint_left.mp hST hvS hvT
  · ext v
    simp only [mem_union, mem_insert]
    tauto
  · intro h
    have : x ∈ insert y T := h ▸ mem_insert_self x S
    simp only [mem_insert] at this
    rcases this with h1 | h2
    · exact hxy h1
    · exact hxT h2
  · intro h
    have : y ∈ insert x T := h ▸ mem_insert_self y S
    simp only [mem_insert] at this
    rcases this with h1 | h2
    · exact hxy h1.symm
    · exact hyT h2
  · intro h
    have : x ∈ insert y S := h ▸ mem_insert_self x S
    simp only [mem_insert] at this
    rcases this with h1 | h2
    · exact hxy h1
    · exact hxS h2
  · intro h
    have : s₀ ∈ insert x T := h ▸ mem_insert_of_mem hs₀
    simp only [mem_insert] at this
    rcases this with h1 | h2
    · exact hs₀_nex h1
    · exact hs₀_notT h2
  · intro h
    have : s₀ ∈ insert y T := h.symm ▸ mem_insert_of_mem hs₀
    simp only [mem_insert] at this
    rcases this with h1 | h2
    · exact hs₀_ney h1
    · exact hs₀_notT h2
  · intro h
    have : y ∈ insert x T := h ▸ mem_insert_self y T
    simp only [mem_insert] at this
    rcases this with h1 | h2
    · exact hxy h1.symm
    · exact hyT h2

lemma mem_ordPairs {n : ℕ} {p : Fin n × Fin n} : p ∈ ordPairs n ↔ p.1 < p.2 := by
  simp [ordPairs]

lemma two_mul_card_ordPairs_subset {n : ℕ} (U : Finset (Fin n)) :
    2 * ((ordPairs n).filter (fun q => q.1 ∈ U ∧ q.2 ∈ U)).card = U.offDiag.card := by
  let A := (ordPairs n).filter (fun q => q.1 ∈ U ∧ q.2 ∈ U)
  let B := Finset.univ.filter (fun q : Fin n × Fin n => q.2 < q.1 ∧ q.1 ∈ U ∧ q.2 ∈ U)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    simp only [A, B, ordPairs, mem_filter, mem_univ, true_and] at hqA hqB
    exact lt_asymm hqA.1 hqB.1
  have hunion : A ∪ B = U.offDiag := by
    ext q
    simp only [A, B, ordPairs, mem_union, mem_filter, mem_univ, true_and,
      mem_offDiag, ne_iff_lt_or_gt]
    tauto
  have hcardB : B.card = A.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [A, B, ordPairs, mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨hq.1, hq.2.2, hq.2.1⟩
    · intro q₁ _ q₂ _ h
      cases q₁; cases q₂
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [A, B, ordPairs, mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨hq.1, hq.2.2, hq.2.1⟩
  rw [← hunion, card_union_of_disjoint hdisj, hcardB, two_mul]

lemma two_mul_card_ordPairs (n : ℕ) :
    2 * (ordPairs n).card = (Finset.univ : Finset (Fin n)).offDiag.card := by
  have h := two_mul_card_ordPairs_subset (Finset.univ : Finset (Fin n))
  simpa using h

lemma two_mul_card_ordPairs_le (n : ℕ) : 2 * (ordPairs n).card ≤ n ^ 2 := by
  rw [two_mul_card_ordPairs, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
  exact Nat.sub_le _ _

lemma sum_offDiag_eq_two_mul_sum_ordPairs {n : ℕ}
    (f : Fin n → Fin n → ℕ) (hsym : ∀ x y, f x y = f y x) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1 p.2 =
      2 * ∑ p ∈ ordPairs n, f p.1 p.2 := by
  let A := ordPairs n
  let B := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, ordPairs, mem_filter, mem_univ, true_and] at hpA hpB
    exact lt_asymm hpA hpB
  have hunion : A ∪ B = (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [A, B, ordPairs, mem_union, mem_filter, mem_univ, true_and, mem_offDiag, ne_iff_lt_or_gt]
  have hsumB : ∑ p ∈ B, f p.1 p.2 = ∑ p ∈ A, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A, B, ordPairs, mem_filter, mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [A, B, ordPairs, mem_filter, mem_univ, true_and] at hq ⊢
      exact hq
    · intro p _
      exact hsym p.1 p.2
  rw [← hunion, Finset.sum_union hdisj, hsumB, two_mul]

/- ### Section 2: Elementary Intersecting-Family Union Bounds -/

lemma choose_le_pow_nat (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.descFactorial k = k.factorial * n.choose k :=
    Nat.descFactorial_eq_factorial_mul_choose n k
  have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have h3 : n.choose k ≤ k.factorial * n.choose k :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  exact h3.trans (h1 ▸ h2)

lemma card_filter_superset_le {n m : ℕ} {A : Finset (Finset (Fin n))} (hU : A.IsUniform m)
    (K : Finset (Fin n)) (_hK : K.card ≤ m) :
    (A.filter (fun S => K ⊆ S)).card ≤ n.choose (m - K.card) := by
  let target := (Finset.univ : Finset (Fin n)).powersetCard (m - K.card)
  have hcard_target : target.card = n.choose (m - K.card) := by
    simp only [target, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_target]
  refine Finset.card_le_card_of_injOn (fun S => S \ K) ?_ ?_
  · intro S hS
    have hSm := mem_filter.mp (Finset.mem_coe.mp hS)
    refine Finset.mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ _, ?_⟩)
    rw [Finset.card_sdiff_of_subset hSm.2, hU S hSm.1]
  · intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    have hS₁m := mem_filter.mp (Finset.mem_coe.mp hS₁)
    have hS₂m := mem_filter.mp (Finset.mem_coe.mp hS₂)
    have h1 : (S₁ \ K) ∪ K = S₁ := Finset.sdiff_union_of_subset hS₁m.2
    have h2 : (S₂ \ K) ∪ K = S₂ := Finset.sdiff_union_of_subset hS₂m.2
    rw [← h1, ← h2, heq]

lemma card_filter_superset_le_pow {n m : ℕ} {A : Finset (Finset (Fin n))} (hU : A.IsUniform m)
    (K : Finset (Fin n)) (hK : K.card ≤ m) :
    (A.filter (fun S => K ⊆ S)).card ≤ n ^ (m - K.card) :=
  (card_filter_superset_le hU K hK).trans (choose_le_pow_nat n (m - K.card))

/-- 1-step intersecting union bound (replaces EKR). -/
lemma intersecting_card_le {n m : ℕ} (hm : 1 ≤ m)
    {A : Finset (Finset (Fin n))} (hU : A.IsUniform m) (hI : IsIntersecting A) :
    A.card ≤ m * n.choose (m - 1) := by
  by_cases hA : A = ∅
  · simp [hA]
  · rcases Finset.nonempty_iff_ne_empty.mpr hA with ⟨E₀, hE₀⟩
    have hsub : A ⊆ E₀.biUnion (fun x => A.filter (fun S => ({x} : Finset (Fin n)) ⊆ S)) := by
      intro S hS
      rcases hI S hS E₀ hE₀ with ⟨x, hx⟩
      rw [mem_inter] at hx
      exact mem_biUnion.mpr ⟨x, hx.2, mem_filter.mpr ⟨hS, singleton_subset_iff.mpr hx.1⟩⟩
    calc
      A.card ≤ (E₀.biUnion (fun x => A.filter (fun S => ({x} : Finset (Fin n)) ⊆ S))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ x ∈ E₀, (A.filter (fun S => ({x} : Finset (Fin n)) ⊆ S)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ E₀, n.choose (m - 1) := by
        refine Finset.sum_le_sum fun x _ => ?_
        simpa using card_filter_superset_le hU {x} (by simpa using hm)
      _ = m * n.choose (m - 1) := by
        rw [Finset.sum_const, smul_eq_mul, hU E₀ hE₀]

lemma intersecting_card_le_pow {n m : ℕ} (hm : 1 ≤ m)
    {A : Finset (Finset (Fin n))} (hU : A.IsUniform m) (hI : IsIntersecting A) :
    A.card ≤ m * n ^ (m - 1) :=
  (intersecting_card_le hm hU hI).trans (Nat.mul_le_mul_left m (choose_le_pow_nat n (m - 1)))

/-- 2-step covering-number ≥ 2 bound (replaces Hilton–Milner). -/
lemma intersecting_not_star_card_le {n m : ℕ} (hm : 2 ≤ m)
    {A : Finset (Finset (Fin n))} (hU : A.IsUniform m) (hI : IsIntersecting A)
    (hns : ¬ IsStar A) :
    A.card ≤ m ^ 2 * n.choose (m - 2) := by
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hns (Or.inl h))
  rcases hAne with ⟨E₀, hE₀⟩
  have hmiss : ∀ x : Fin n, ∃ E ∈ A, x ∉ E := by
    intro x
    by_contra h
    push Not at h
    exact hns (Or.inr ⟨x, h⟩)
  choose E₁ hE₁_mem hE₁_notMem using hmiss
  have hsub :
      A ⊆ E₀.biUnion (fun x => (E₁ x).biUnion
        (fun y => A.filter (fun S => ({x, y} : Finset (Fin n)) ⊆ S))) := by
    intro S hS
    rcases hI S hS E₀ hE₀ with ⟨x, hx⟩
    rw [mem_inter] at hx
    rcases hI S hS (E₁ x) (hE₁_mem x) with ⟨y, hy⟩
    rw [mem_inter] at hy
    refine mem_biUnion.mpr ⟨x, hx.2, mem_biUnion.mpr ⟨y, hy.2, mem_filter.mpr ⟨hS, ?_⟩⟩⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx.1
    · exact hy.1
  calc
    A.card ≤ (E₀.biUnion (fun x => (E₁ x).biUnion
        (fun y => A.filter (fun S => ({x, y} : Finset (Fin n)) ⊆ S)))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ x ∈ E₀, ((E₁ x).biUnion
        (fun y => A.filter (fun S => ({x, y} : Finset (Fin n)) ⊆ S))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ x ∈ E₀, ∑ y ∈ E₁ x, (A.filter (fun S => ({x, y} : Finset (Fin n)) ⊆ S)).card :=
      Finset.sum_le_sum fun x _ => Finset.card_biUnion_le
    _ ≤ ∑ x ∈ E₀, ∑ _y ∈ E₁ x, n.choose (m - 2) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => ?_
      have hxy : x ≠ y := fun h => hE₁_notMem x (h ▸ hy)
      have hcard2 : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
      simpa [hcard2] using card_filter_superset_le hU {x, y} (by omega)
    _ = m ^ 2 * n.choose (m - 2) := by
      simp [Finset.sum_const, smul_eq_mul, hU E₀ hE₀, hU (E₁ _) (hE₁_mem _), sq, mul_assoc]

lemma intersecting_not_star_card_le_pow {n m : ℕ} (hm : 2 ≤ m)
    {A : Finset (Finset (Fin n))} (hU : A.IsUniform m) (hI : IsIntersecting A)
    (hns : ¬ IsStar A) :
    A.card ≤ m ^ 2 * n ^ (m - 2) :=
  (intersecting_not_star_card_le hm hU hI hns).trans
    (Nat.mul_le_mul_left (m ^ 2) (choose_le_pow_nat n (m - 2)))

/-- Elementary tail bound for intersecting families (export #4, replaces Frankl tail bound). -/
theorem non_star_tail_bound {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (A : Finset (Finset (Fin n))) (hU : A.IsUniform m) (hI : IsIntersecting A) :
    ∃ v : Fin n, (A.filter (fun S => v ∉ S)).card ≤ m ^ 2 * n ^ (m - 2) := by
  by_cases hstar : IsStar A
  · rcases hstar with rfl | ⟨v, hv⟩
    · exact ⟨⟨0, hn⟩, by simp⟩
    · refine ⟨v, ?_⟩
      have hempty : A.filter (fun S => v ∉ S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS
        exact not_not.mpr (hv S hS)
      simp [hempty]
  · refine ⟨⟨0, hn⟩, ?_⟩
    exact (Finset.card_filter_le _ _).trans (intersecting_not_star_card_le_pow hm hU hI hstar)

/-- 3-step covering-number ≥ 3 bound (replaces Frankl 1980). -/
lemma intersecting_cover_ge_three_card_le {n m : ℕ} (hm : 3 ≤ m)
    {A : Finset (Finset (Fin n))} (hU : A.IsUniform m) (hI : IsIntersecting A)
    (hnc : ¬ HasCoverOfSize A 2) :
    A.card ≤ m ^ 3 * n.choose (m - 3) := by
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hnc ⟨∅, by simp, fun S hS => by simp [h] at hS⟩
  rcases hAne with ⟨E₀, hE₀⟩
  have hmiss1 : ∀ x : Fin n, ∃ E ∈ A, x ∉ E := by
    intro x
    by_contra h
    push Not at h
    exact hnc ⟨{x}, by simp, fun S hS => ⟨x, mem_inter.mpr ⟨h S hS, mem_singleton_self x⟩⟩⟩
  choose E₁ hE₁_mem hE₁_notMem using hmiss1
  have hmiss2 : ∀ x y : Fin n, ∃ E ∈ A, x ∉ E ∧ y ∉ E := by
    intro x y
    by_contra h
    push Not at h
    refine hnc ⟨{x, y}, Finset.card_le_two, fun S hS => ?_⟩
    by_cases hx : x ∈ S
    · exact ⟨x, mem_inter.mpr ⟨hx, by simp⟩⟩
    · exact ⟨y, mem_inter.mpr ⟨h S hS hx, by simp⟩⟩
  choose E₂ hE₂_mem hE₂_notMemX hE₂_notMemY using hmiss2
  have hsub :
      A ⊆ E₀.biUnion (fun x => (E₁ x).biUnion (fun y => (E₂ x y).biUnion
        (fun z => A.filter (fun S => ({x, y, z} : Finset (Fin n)) ⊆ S)))) := by
    intro S hS
    rcases hI S hS E₀ hE₀ with ⟨x, hx⟩
    rw [mem_inter] at hx
    rcases hI S hS (E₁ x) (hE₁_mem x) with ⟨y, hy⟩
    rw [mem_inter] at hy
    rcases hI S hS (E₂ x y) (hE₂_mem x y) with ⟨z, hz⟩
    rw [mem_inter] at hz
    refine mem_biUnion.mpr ⟨x, hx.2, mem_biUnion.mpr ⟨y, hy.2,
      mem_biUnion.mpr ⟨z, hz.2, mem_filter.mpr ⟨hS, ?_⟩⟩⟩⟩
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx.1
    · exact hy.1
    · exact hz.1
  calc
    A.card ≤ (E₀.biUnion (fun x => (E₁ x).biUnion (fun y => (E₂ x y).biUnion
        (fun z => A.filter (fun S => ({x, y, z} : Finset (Fin n)) ⊆ S))))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ x ∈ E₀, ((E₁ x).biUnion (fun y => (E₂ x y).biUnion
        (fun z => A.filter (fun S => ({x, y, z} : Finset (Fin n)) ⊆ S)))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ x ∈ E₀, ∑ y ∈ E₁ x, ((E₂ x y).biUnion
        (fun z => A.filter (fun S => ({x, y, z} : Finset (Fin n)) ⊆ S))).card :=
      Finset.sum_le_sum fun x _ => Finset.card_biUnion_le
    _ ≤ ∑ x ∈ E₀, ∑ y ∈ E₁ x, ∑ z ∈ E₂ x y,
        (A.filter (fun S => ({x, y, z} : Finset (Fin n)) ⊆ S)).card :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.card_biUnion_le
    _ ≤ ∑ x ∈ E₀, ∑ y ∈ E₁ x, ∑ _z ∈ E₂ x y, n.choose (m - 3) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy =>
        Finset.sum_le_sum fun z hz => ?_
      have hxy : x ≠ y := fun h => hE₁_notMem x (h ▸ hy)
      have hxz : x ≠ z := fun h => hE₂_notMemX x y (h ▸ hz)
      have hyz : y ≠ z := fun h => hE₂_notMemY x y (h ▸ hz)
      have hcard3 : ({x, y, z} : Finset (Fin n)).card = 3 := by
        rw [card_insert_of_notMem, card_pair hyz]
        simp [hxy, hxz]
      simpa [hcard3] using card_filter_superset_le hU {x, y, z} (by omega)
    _ = m ^ 3 * n.choose (m - 3) := by
      simp [Finset.sum_const, smul_eq_mul, hU E₀ hE₀, hU (E₁ _) (hE₁_mem _),
        hU (E₂ _ _) (hE₂_mem _ _), pow_succ, mul_assoc]

lemma intersecting_cover_ge_three_card_le_pow {n m : ℕ} (hm : 3 ≤ m)
    {A : Finset (Finset (Fin n))} (hU : A.IsUniform m) (hI : IsIntersecting A)
    (hnc : ¬ HasCoverOfSize A 2) :
    A.card ≤ m ^ 3 * n ^ (m - 3) :=
  (intersecting_cover_ge_three_card_le hm hU hI hnc).trans
    (Nat.mul_le_mul_left (m ^ 3) (choose_le_pow_nat n (m - 3)))

/- ### Section 3: Covering-Number-2 Triple-Root Lemma (`lem:cover2-abc`) -/

/-- Lemma `lem:cover2-abc`: an intersecting `k`-uniform family (`k ≥ 3`) with covering number 2
in which every vertex misses at least `k^2 * n^(k-3) + 1` edges has three distinct vertices
such that every edge contains at least two of them. -/
lemma cover_two_triple_roots {n k : ℕ} (hk : 3 ≤ k)
    {A : Finset (Finset (Fin n))} (hU : A.IsUniform k) (hI : IsIntersecting A)
    (hcov2 : HasCoverOfSize A 2) (hns : ¬ IsStar A)
    (htail : ∀ v : Fin n, k ^ 2 * n ^ (k - 3) + 1 ≤ (A.filter (fun S => v ∉ S)).card) :
    ∃ a b c : Fin n,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∃ S ∈ A, a ∈ S) ∧ (∃ S ∈ A, b ∈ S) ∧ (∃ S ∈ A, c ∈ S) ∧
      ∀ S ∈ A, 2 ≤ (S ∩ ({a, b, c} : Finset (Fin n))).card := by
  rcases hcov2 with ⟨C, hCcard, hCcov⟩
  have hCeq2 : C.card = 2 := by
    by_contra hne
    have hle1 : C.card ≤ 1 := by omega
    exact hns (hasCoverOfSize_one_iff.mp ⟨C, hle1, hCcov⟩)
  rcases Finset.card_eq_two.mp hCeq2 with ⟨a, b, hab, rfl⟩
  let Aa := A.filter (fun S => a ∈ S ∧ b ∉ S)
  let Ab := A.filter (fun S => b ∈ S ∧ a ∉ S)
  have hAa_eq : Aa = A.filter (fun S => b ∉ S) := by
    ext S
    simp only [Aa, mem_filter]
    constructor
    · rintro ⟨hS, -, hb⟩; exact ⟨hS, hb⟩
    · rintro ⟨hS, hb⟩
      refine ⟨hS, ?_, hb⟩
      rcases hCcov S hS with ⟨w, hw⟩
      simp only [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with rfl | rfl
      · exact hw.1
      · exact (hb hw.1).elim
  have hAb_eq : Ab = A.filter (fun S => a ∉ S) := by
    ext S
    simp only [Ab, mem_filter]
    constructor
    · rintro ⟨hS, -, ha⟩; exact ⟨hS, ha⟩
    · rintro ⟨hS, ha⟩
      refine ⟨hS, ?_, ha⟩
      rcases hCcov S hS with ⟨w, hw⟩
      simp only [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with rfl | rfl
      · exact (ha hw.1).elim
      · exact hw.1
  have hAa_lb : k ^ 2 * n ^ (k - 3) + 1 ≤ Aa.card := hAa_eq ▸ htail b
  have hAb_lb : k ^ 2 * n ^ (k - 3) + 1 ≤ Ab.card := hAb_eq ▸ htail a
  let Aa' := Aa.image (fun S => S.erase a)
  have hAa'_card : Aa'.card = Aa.card := by
    refine Finset.card_image_of_injOn ?_
    intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    have hS₁m := mem_filter.mp (Finset.mem_coe.mp hS₁)
    have hS₂m := mem_filter.mp (Finset.mem_coe.mp hS₂)
    have h1 := Finset.insert_erase hS₁m.2.1
    have h2 := Finset.insert_erase hS₂m.2.1
    rw [← h1, ← h2, heq]
  have hAa'_unif : Aa'.IsUniform (k - 1) := by
    intro S' hS'
    rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
    have hSm := mem_filter.mp hS
    rw [Finset.card_erase_of_mem hSm.2.1, hU S hSm.1]
  have hAa'_inter : IsIntersecting Aa' := by
    intro S₁' hS₁' S₂' hS₂'
    by_contra hdisj
    have hST : Disjoint S₁' S₂' := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hdisj)
    rcases Finset.mem_image.mp hS₁' with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp hS₂' with ⟨S₂, hS₂, rfl⟩
    have hS₁m := mem_filter.mp hS₁
    have hS₂m := mem_filter.mp hS₂
    have hsub : Ab ⊆ (S₁.erase a).biUnion (fun x => (S₂.erase a).biUnion
        (fun y => Ab.filter (fun T => ({b, x, y} : Finset (Fin n)) ⊆ T))) := by
      intro T hT
      have hTm := mem_filter.mp hT
      rcases hI T hTm.1 S₁ hS₁m.1 with ⟨x, hx⟩
      rw [mem_inter] at hx
      have hxa : x ≠ a := fun h => hTm.2.2 (h ▸ hx.1)
      have hx1 : x ∈ S₁.erase a := mem_erase.mpr ⟨hxa, hx.2⟩
      rcases hI T hTm.1 S₂ hS₂m.1 with ⟨y, hy⟩
      rw [mem_inter] at hy
      have hya : y ≠ a := fun h => hTm.2.2 (h ▸ hy.1)
      have hy2 : y ∈ S₂.erase a := mem_erase.mpr ⟨hya, hy.2⟩
      refine mem_biUnion.mpr ⟨x, hx1, mem_biUnion.mpr ⟨y, hy2, mem_filter.mpr ⟨hT, ?_⟩⟩⟩
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hTm.2.1
      · exact hx.1
      · exact hy.1
    have hAb_ub : Ab.card ≤ (k - 1) ^ 2 * n ^ (k - 3) := by
      have hAb_unif : Ab.IsUniform k := isUniform_mono (Finset.filter_subset _ _) hU
      calc
        Ab.card ≤ ((S₁.erase a).biUnion (fun x => (S₂.erase a).biUnion
            (fun y => Ab.filter (fun T => ({b, x, y} : Finset (Fin n)) ⊆ T)))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ x ∈ S₁.erase a, ((S₂.erase a).biUnion
            (fun y => Ab.filter (fun T => ({b, x, y} : Finset (Fin n)) ⊆ T))).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ x ∈ S₁.erase a, ∑ y ∈ S₂.erase a,
            (Ab.filter (fun T => ({b, x, y} : Finset (Fin n)) ⊆ T)).card :=
          Finset.sum_le_sum fun x _ => Finset.card_biUnion_le
        _ ≤ ∑ x ∈ S₁.erase a, ∑ _y ∈ S₂.erase a, n ^ (k - 3) := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
          have hbx : b ≠ x := fun h => hS₁m.2.2 (h ▸ (mem_erase.mp hx).2)
          have hby : b ≠ y := fun h => hS₂m.2.2 (h ▸ (mem_erase.mp hy).2)
          have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hST hx (h ▸ hy)
          have hcard3 : ({b, x, y} : Finset (Fin n)).card = 3 := by
            rw [card_insert_of_notMem, card_pair hxy]
            simp [hbx, hby]
          simpa [hcard3] using card_filter_superset_le_pow hAb_unif {b, x, y} (by omega)
        _ = (k - 1) ^ 2 * n ^ (k - 3) := by
          have hc1 : (S₁.erase a).card = k - 1 := by
            rw [Finset.card_erase_of_mem hS₁m.2.1, hU S₁ hS₁m.1]
          have hc2 : (S₂.erase a).card = k - 1 := by
            rw [Finset.card_erase_of_mem hS₂m.2.1, hU S₂ hS₂m.1]
          simp [Finset.sum_const, smul_eq_mul, hc1, hc2, sq, mul_assoc]
    have hlt : (k - 1) ^ 2 * n ^ (k - 3) < k ^ 2 * n ^ (k - 3) + 1 := by
      have : (k - 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.sub_le k 1) 2
      have := Nat.mul_le_mul_right (n ^ (k - 3)) this
      omega
    omega
  have hAa'_star : IsStar Aa' := by
    by_contra hns'
    have hbound := intersecting_not_star_card_le_pow (n := n) (m := k - 1) (by omega) hAa'_unif hAa'_inter hns'
    rw [hAa'_card] at hbound
    have hsub_eq : k - 1 - 2 = k - 3 := by omega
    rw [hsub_eq] at hbound
    have hlt : (k - 1) ^ 2 * n ^ (k - 3) < k ^ 2 * n ^ (k - 3) + 1 := by
      have : (k - 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.sub_le k 1) 2
      have := Nat.mul_le_mul_right (n ^ (k - 3)) this
      omega
    omega
  have hAa_ne : Aa.Nonempty := Finset.card_pos.mp (by omega)
  have hAb_ne : Ab.Nonempty := Finset.card_pos.mp (by omega)
  have hAa'_ne : Aa'.Nonempty := hAa_ne.image _
  rcases hAa'_star with hEmpty | ⟨c, hc⟩
  · exact (Finset.nonempty_iff_ne_empty.mp hAa'_ne hEmpty).elim
  have hc_in_Aa : ∀ S ∈ Aa, c ∈ S := fun S hS =>
    Finset.mem_of_mem_erase (hc (S.erase a) (Finset.mem_image_of_mem _ hS))
  rcases hAa_ne with ⟨S₀, hS₀⟩
  have hS₀m := mem_filter.mp hS₀
  have hca : a ≠ c := by
    intro h
    have hc_er : c ∈ S₀.erase a := hc (S₀.erase a) (Finset.mem_image_of_mem _ hS₀)
    exact (mem_erase.mp hc_er).1 h.symm
  have hcb : b ≠ c := fun h => hS₀m.2.2 (h ▸ hc_in_Aa S₀ hS₀)
  have hc_in_Ab : ∀ T ∈ Ab, c ∈ T := by
    intro T hT
    by_contra hcT
    have hTm := mem_filter.mp hT
    have hsub : Aa ⊆ T.biUnion (fun x => Aa.filter (fun S => ({a, c, x} : Finset (Fin n)) ⊆ S)) := by
      intro S hS
      have hSm := mem_filter.mp hS
      rcases hI S hSm.1 T hTm.1 with ⟨x, hx⟩
      rw [mem_inter] at hx
      refine mem_biUnion.mpr ⟨x, hx.2, mem_filter.mpr ⟨hS, ?_⟩⟩
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hSm.2.1
      · exact hc_in_Aa S hS
      · exact hx.1
    have hAa_ub : Aa.card ≤ k * n ^ (k - 3) := by
      have hAa_unif : Aa.IsUniform k := isUniform_mono (Finset.filter_subset _ _) hU
      calc
        Aa.card ≤ (T.biUnion (fun x => Aa.filter (fun S => ({a, c, x} : Finset (Fin n)) ⊆ S))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ x ∈ T, (Aa.filter (fun S => ({a, c, x} : Finset (Fin n)) ⊆ S)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ T, n ^ (k - 3) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hax : a ≠ x := fun h => hTm.2.2 (h ▸ hx)
          have hcx : c ≠ x := fun h => hcT (h ▸ hx)
          have hcard3 : ({a, c, x} : Finset (Fin n)).card = 3 := by
            rw [card_insert_of_notMem, card_pair hcx]
            simp [hca, hax]
          simpa [hcard3] using card_filter_superset_le_pow hAa_unif {a, c, x} (by omega)
        _ = k * n ^ (k - 3) := by
          rw [Finset.sum_const, smul_eq_mul, hU T hTm.1]
    have hlt : k * n ^ (k - 3) < k ^ 2 * n ^ (k - 3) + 1 := by
      have : k ≤ k ^ 2 := by nlinarith
      have := Nat.mul_le_mul_right (n ^ (k - 3)) this
      omega
    omega
  rcases hAb_ne with ⟨T₀, hT₀⟩
  refine ⟨a, b, c, hab, hca, hcb,
    ⟨S₀, hS₀m.1, hS₀m.2.1⟩,
    ⟨T₀, (mem_filter.mp hT₀).1, (mem_filter.mp hT₀).2.1⟩,
    ⟨S₀, hS₀m.1, hc_in_Aa S₀ hS₀⟩, ?_⟩
  intro S hS
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · have hsub : ({a, b} : Finset (Fin n)) ⊆ S ∩ {a, b, c} := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨ha, by simp⟩
        · exact mem_inter.mpr ⟨hb, by simp⟩
      calc
        2 = ({a, b} : Finset (Fin n)).card := (Finset.card_pair hab).symm
        _ ≤ (S ∩ {a, b, c}).card := Finset.card_le_card hsub
    · have hSAa : S ∈ Aa := mem_filter.mpr ⟨hS, ha, hb⟩
      have hcS : c ∈ S := hc_in_Aa S hSAa
      have hsub : ({a, c} : Finset (Fin n)) ⊆ S ∩ {a, b, c} := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨ha, by simp⟩
        · exact mem_inter.mpr ⟨hcS, by simp⟩
      calc
        2 = ({a, c} : Finset (Fin n)).card := (Finset.card_pair hca).symm
        _ ≤ (S ∩ {a, b, c}).card := Finset.card_le_card hsub
  · have hb : b ∈ S := by
      rcases hCcov S hS with ⟨w, hw⟩
      simp only [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with rfl | rfl
      · exact (ha hw.1).elim
      · exact hw.1
    have hSAb : S ∈ Ab := mem_filter.mpr ⟨hS, hb, ha⟩
    have hcS : c ∈ S := hc_in_Ab S hSAb
    have hsub : ({b, c} : Finset (Fin n)) ⊆ S ∩ {a, b, c} := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hb, by simp⟩
      · exact mem_inter.mpr ⟨hcS, by simp⟩
    calc
      2 = ({b, c} : Finset (Fin n)).card := (Finset.card_pair hcb).symm
      _ ≤ (S ∩ {a, b, c}).card := Finset.card_le_card hsub

lemma triple_roots_card_le {n k : ℕ} (hk : 2 ≤ k)
    {A : Finset (Finset (Fin n))} (hU : A.IsUniform k)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htrip : ∀ S ∈ A, 2 ≤ (S ∩ ({a, b, c} : Finset (Fin n))).card) :
    A.card ≤ 3 * n ^ (k - 2) := by
  let Aab := A.filter (fun S => ({a, b} : Finset (Fin n)) ⊆ S)
  let Aac := A.filter (fun S => ({a, c} : Finset (Fin n)) ⊆ S)
  let Abc := A.filter (fun S => ({b, c} : Finset (Fin n)) ⊆ S)
  have hsub : A ⊆ Aab ∪ (Aac ∪ Abc) := by
    intro S hS
    have h2 := htrip S hS
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · refine mem_union_left _ (mem_filter.mpr ⟨hS, ?_⟩)
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      · have hc : c ∈ S := by
          by_contra hc
          have hsub1 : S ∩ {a, b, c} ⊆ {a} := by
            intro w hw
            simp only [mem_inter, mem_insert, mem_singleton] at hw ⊢
            rcases hw.2 with rfl | rfl | rfl
            · rfl
            · exact (hb hw.1).elim
            · exact (hc hw.1).elim
          have := (Finset.card_le_card hsub1).trans (by simp : ({a} : Finset (Fin n)).card ≤ 1)
          omega
        refine mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, ?_⟩))
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
    · have hsub2 : S ∩ {a, b, c} ⊆ {b, c} := by
        intro w hw
        simp only [mem_inter, mem_insert, mem_singleton] at hw ⊢
        rcases hw.2 with rfl | rfl | rfl
        · exact (ha hw.1).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have heq : S ∩ {a, b, c} = {b, c} := Finset.eq_of_subset_of_card_le hsub2
        (by rw [Finset.card_pair hbc]; exact h2)
      have hb : b ∈ S := (mem_inter.mp (heq ▸ (by simp : b ∈ ({b, c} : Finset (Fin n))))).1
      have hc : c ∈ S := (mem_inter.mp (heq ▸ (by simp : c ∈ ({b, c} : Finset (Fin n))))).1
      refine mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, ?_⟩))
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
  have h1 : Aab.card ≤ n ^ (k - 2) := by
    simpa [Finset.card_pair hab] using card_filter_superset_le_pow hU {a, b} (by rw [card_pair hab]; exact hk)
  have h2 : Aac.card ≤ n ^ (k - 2) := by
    simpa [Finset.card_pair hac] using card_filter_superset_le_pow hU {a, c} (by rw [card_pair hac]; exact hk)
  have h3 : Abc.card ≤ n ^ (k - 2) := by
    simpa [Finset.card_pair hbc] using card_filter_superset_le_pow hU {b, c} (by rw [card_pair hbc]; exact hk)
  calc
    A.card ≤ (Aab ∪ (Aac ∪ Abc)).card := Finset.card_le_card hsub
    _ ≤ Aab.card + (Aac ∪ Abc).card := Finset.card_union_le _ _
    _ ≤ Aab.card + (Aac.card + Abc.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 3 * n ^ (k - 2) := by omega

/- ### Section 4: Counting Non-Intersecting Common-Link Pairs (`lem:counting-C4-pairs`) -/

lemma eventually_le_rpow_nat (C α : ℝ) (hα : 0 < α) :
    ∀ᶠ n : ℕ in Filter.atTop, C ≤ (n : ℝ) ^ α := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  exact ht.eventually_ge_atTop C

/-- Degree of a `(k-1)`-subset `T` in a `k`-uniform hypergraph `H`. -/
def subsetDeg {n : ℕ} (H : Finset (Finset (Fin n))) (T : Finset (Fin n)) : ℕ :=
  (H.filter (fun e => T ⊆ e)).card

lemma subsetDeg_eq_card_ext {n k : ℕ} {H : Finset (Finset (Fin n))} (hU : H.IsUniform k)
    (hk : 1 ≤ k) {T : Finset (Fin n)} (hT : T.card = k - 1) :
    subsetDeg H T = (Finset.univ.filter (fun v : Fin n => v ∉ T ∧ insert v T ∈ H)).card := by
  unfold subsetDeg
  refine (Finset.card_bij (fun v _ => insert v T) ?_ ?_ ?_).symm
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact ⟨hv.2, Finset.subset_insert v T⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [mem_filter, mem_univ, true_and] at hv₁ hv₂
    have h1 : (insert v₁ T) \ T = {v₁} := by
      ext w
      simp only [Finset.mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hw, hnot⟩
        · rfl
        · exact (hnot hw).elim
      · rintro rfl; exact ⟨Or.inl rfl, hv₁.1⟩
    have h2 : (insert v₂ T) \ T = {v₂} := by
      ext w
      simp only [Finset.mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hw, hnot⟩
        · rfl
        · exact (hnot hw).elim
      · rintro rfl; exact ⟨Or.inl rfl, hv₂.1⟩
    have hsing : ({v₁} : Finset (Fin n)) = {v₂} := by rw [← h1, ← h2, heq]
    exact Finset.singleton_injective hsing
  · intro e he
    simp only [mem_filter] at he
    have hdiff_card : (e \ T).card = 1 := by
      rw [Finset.card_sdiff_of_subset he.2, hU e he.1, hT]
      omega
    rcases Finset.card_eq_one.mp hdiff_card with ⟨v, hv⟩
    have hv_mem : v ∈ e \ T := hv ▸ mem_singleton_self v
    rw [Finset.mem_sdiff] at hv_mem
    have hins : insert v T = e := by
      ext w
      constructor
      · intro hw
        simp only [mem_insert] at hw
        rcases hw with rfl | hw
        · exact hv_mem.1
        · exact he.2 hw
      · intro hw
        by_cases hwT : w ∈ T
        · exact mem_insert_of_mem hwT
        · have : w ∈ e \ T := Finset.mem_sdiff.mpr ⟨hw, hwT⟩
          rw [hv, mem_singleton] at this
          exact this ▸ mem_insert_self v T
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv_mem.2, hins.symm ▸ he.1⟩, hins⟩

lemma sum_subsetDeg_eq {n k : ℕ} {H : Finset (Finset (Fin n))} (hU : H.IsUniform k) (hk : 1 ≤ k) :
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1), subsetDeg H T = k * H.card := by
  have h1 :
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1), subsetDeg H T =
      ∑ e ∈ H, (((Finset.univ : Finset (Fin n)).powersetCard (k - 1)).filter (fun T => T ⊆ e)).card := by
    simp only [subsetDeg, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h1]
  have h2 : ∀ e ∈ H,
      (((Finset.univ : Finset (Fin n)).powersetCard (k - 1)).filter (fun T => T ⊆ e)).card = k := by
    intro e he
    have hfilt :
        ((Finset.univ : Finset (Fin n)).powersetCard (k - 1)).filter (fun T => T ⊆ e) =
          e.powersetCard (k - 1) := by
      ext T
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
    rw [hfilt, Finset.card_powersetCard, hU e he]
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.choose_succ_self_right]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

lemma two_mul_sum_commonLink_card {n k : ℕ} {H : Finset (Finset (Fin n))}
    (hU : H.IsUniform k) (hk : 2 ≤ k) :
    2 * ∑ p ∈ ordPairs n, (commonLink H p.1 p.2).card =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        subsetDeg H T * (subsetDeg H T - 1) := by
  rw [← sum_offDiag_eq_two_mul_sum_ordPairs (fun x y => (commonLink H x y).card)
    (fun x y => by rw [commonLink_comm])]
  have h1 :
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (commonLink H p.1 p.2).card =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
          if (p.1 ∉ T ∧ p.2 ∉ T ∧ insert p.1 T ∈ H ∧ insert p.2 T ∈ H) then 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext T
    rw [mem_commonLink, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hcard := hU (insert p.1 T) h3
      rw [card_insert_of_notMem h1] at hcard
      exact ⟨⟨subset_univ _, by omega⟩, h1, h2, h3, h4⟩
    · rintro ⟨-, hrest⟩
      exact hrest
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTcard : T.card = k - 1 := (mem_powersetCard.mp hT).2
  let N := Finset.univ.filter (fun v : Fin n => v ∉ T ∧ insert v T ∈ H)
  have hNcard : N.card = subsetDeg H T := (subsetDeg_eq_card_ext hU (by omega) hTcard).symm
  rw [← Finset.card_filter]
  have hfilt :
      ((Finset.univ : Finset (Fin n)).offDiag.filter
        (fun p => p.1 ∉ T ∧ p.2 ∉ T ∧ insert p.1 T ∈ H ∧ insert p.2 T ∈ H)) =
      N.offDiag := by
    ext p
    simp only [N, mem_filter, mem_offDiag, mem_univ, true_and]
    tauto
  rw [hfilt, Finset.offDiag_card, hNcard]
  cases hd : subsetDeg H T with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_succ, Nat.add_sub_cancel]

/-- Lemma `lem:counting-C4-pairs` using our 1-step intersecting bound in place of EKR. -/
lemma counting_non_intersecting_pairs (k : ℕ) (hk : 2 ≤ k) (δ : ℝ) (_hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ H : Finset (Finset (Fin n)), H.IsUniform k →
        (n : ℝ) ^ ((k : ℝ) - δ) ≤ (H.card : ℝ) →
        (0.2 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤
          (((ordPairs n).filter (fun p : Fin n × Fin n => ¬ IsIntersecting (commonLink H p.1 p.2))).card : ℝ) := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ (1 - δ) := by
    filter_upwards [eventually_le_rpow_nat (2 : ℝ) (1 - δ) (by linarith)] with n hn
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (1 - δ)]
  have h3 : ∀ᶠ n : ℕ in Filter.atTop,
      2 * ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - 2 * δ) :=
    eventually_le_rpow_nat (2 * ((k - 1 : ℕ) : ℝ)) (1 - 2 * δ) (by linarith)
  filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 H hU hHcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
  set P := (Finset.univ : Finset (Fin n)).powersetCard (k - 1)
  have hM_le : (P.card : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
    have hnat : P.card ≤ n ^ (k - 1) := by
      simpa [P] using choose_le_pow_nat n (k - 1)
    exact_mod_cast hnat
  have hM_pos : (0 : ℝ) < (P.card : ℝ) := by
    have hHpos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hHcard
    have hHne : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast hHpos)
    rcases hHne with ⟨e, he⟩
    have hPne : P.Nonempty := by
      rcases Finset.exists_subset_card_eq (by rw [hU e he]; omega : k - 1 ≤ e.card) with ⟨T, -, hT⟩
      exact ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hPne)
  have hsum_deg : ∑ T ∈ P, (subsetDeg H T : ℝ) = (k : ℝ) * (H.card : ℝ) := by
    exact_mod_cast sum_subsetDeg_eq hU (by omega)
  have hCS : (∑ T ∈ P, (subsetDeg H T : ℝ)) ^ 2 ≤
      (P.card : ℝ) * ∑ T ∈ P, (subsetDeg H T : ℝ) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := P) (f := fun T => (subsetDeg H T : ℝ))
  have hsum_deg2_ge :
      ((k : ℝ) * (H.card : ℝ)) ^ 2 / (P.card : ℝ) ≤ ∑ T ∈ P, (subsetDeg H T : ℝ) ^ 2 := by
    rw [div_le_iff₀ hM_pos, ← hsum_deg, mul_comm (∑ T ∈ P, (subsetDeg H T : ℝ) ^ 2)]
    exact hCS
  have hsum_pair_eq :
      2 * ∑ p ∈ ordPairs n, ((commonLink H p.1 p.2).card : ℝ) =
      ∑ T ∈ P, ((subsetDeg H T : ℝ) ^ 2 - (subsetDeg H T : ℝ)) := by
    have hnat := two_mul_sum_commonLink_card hU hk
    have hreal : (2 : ℝ) * ∑ p ∈ ordPairs n, ((commonLink H p.1 p.2).card : ℝ) =
        ∑ T ∈ P, ((subsetDeg H T * (subsetDeg H T - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hreal]
    refine Finset.sum_congr rfl fun T _ => ?_
    cases hd : subsetDeg H T with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  have havg_ge : (2 : ℝ) ≤ (k : ℝ) * (H.card : ℝ) / (P.card : ℝ) := by
    have hpow_eq : (n : ℝ) ^ ((k : ℝ) - δ) = (n : ℝ) ^ (k - 1) * (n : ℝ) ^ (1 - δ) := by
      rw [← Real.rpow_natCast (n : ℝ) (k - 1), ← Real.rpow_add hn_pos]
      congr 1
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hnum : (2 : ℝ) * (n : ℝ) ^ (k - 1) ≤ (k : ℝ) * (H.card : ℝ) := by
      calc
        (2 : ℝ) * (n : ℝ) ^ (k - 1)
            ≤ ((k : ℝ) * (n : ℝ) ^ (1 - δ)) * (n : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hn2 (pow_nonneg hn_nn _)
        _ = (k : ℝ) * ((n : ℝ) ^ (k - 1) * (n : ℝ) ^ (1 - δ)) := by ring
        _ = (k : ℝ) * (n : ℝ) ^ ((k : ℝ) - δ) := by rw [hpow_eq]
        _ ≤ (k : ℝ) * (H.card : ℝ) :=
          mul_le_mul_of_nonneg_left hHcard (Nat.cast_nonneg k)
    rw [le_div_iff₀ hM_pos]
    calc
      (2 : ℝ) * (P.card : ℝ) ≤ (2 : ℝ) * (n : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left hM_le (by norm_num)
      _ ≤ (k : ℝ) * (H.card : ℝ) := hnum
  have hsum_cd_lb :
      (n : ℝ) ^ ((k : ℝ) + 1 - 2 * δ) ≤ ∑ p ∈ ordPairs n, ((commonLink H p.1 p.2).card : ℝ) := by
    have hS_nn : 0 ≤ (k : ℝ) * (H.card : ℝ) := by positivity
    have h1_lb : (1 / 2 : ℝ) * (((k : ℝ) * (H.card : ℝ)) ^ 2 / (P.card : ℝ)) ≤
        ((k : ℝ) * (H.card : ℝ)) ^ 2 / (P.card : ℝ) - (k : ℝ) * (H.card : ℝ) := by
      have hsub : (k : ℝ) * (H.card : ℝ) ≤
          (1 / 2 : ℝ) * (((k : ℝ) * (H.card : ℝ)) ^ 2 / (P.card : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left havg_ge hS_nn
        have hrew : (k : ℝ) * (H.card : ℝ) * ((k : ℝ) * (H.card : ℝ) / (P.card : ℝ)) =
            ((k : ℝ) * (H.card : ℝ)) ^ 2 / (P.card : ℝ) := by ring
        linarith
      linarith
    have h2_lb : (2 : ℝ) * (n : ℝ) ^ ((k : ℝ) + 1 - 2 * δ) ≤
        (1 / 2 : ℝ) * (((k : ℝ) * (H.card : ℝ)) ^ 2 / (P.card : ℝ)) := by
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hH2 : (n : ℝ) ^ (2 * (k : ℝ) - 2 * δ) ≤ (H.card : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hn_nn _) hHcard 2
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((k : ℝ) - δ)) 2, ← Real.rpow_mul hn_nn] at hsq
        have hexp : ((k : ℝ) - δ) * ((2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 * δ := by push_cast; ring
        rwa [hexp] at hsq
      have hpow_div : (n : ℝ) ^ (2 * (k : ℝ) - 2 * δ) / (n : ℝ) ^ (k - 1) =
          (n : ℝ) ^ ((k : ℝ) + 1 - 2 * δ) := by
        rw [← Real.rpow_natCast (n : ℝ) (k - 1), ← Real.rpow_sub hn_pos]
        congr 1
        have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hfrac_le : (n : ℝ) ^ (2 * (k : ℝ) - 2 * δ) / (n : ℝ) ^ (k - 1) ≤
          (H.card : ℝ) ^ 2 / (P.card : ℝ) := by
        calc
          (n : ℝ) ^ (2 * (k : ℝ) - 2 * δ) / (n : ℝ) ^ (k - 1)
              ≤ (n : ℝ) ^ (2 * (k : ℝ) - 2 * δ) / (P.card : ℝ) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hn_nn _) hM_pos hM_le
          _ ≤ (H.card : ℝ) ^ 2 / (P.card : ℝ) :=
            div_le_div_of_nonneg_right hH2 hM_pos.le
      calc
        (2 : ℝ) * (n : ℝ) ^ ((k : ℝ) + 1 - 2 * δ)
            = (1 / 2 : ℝ) * ((4 : ℝ) * ((n : ℝ) ^ (2 * (k : ℝ) - 2 * δ) / (n : ℝ) ^ (k - 1))) := by
              rw [hpow_div]; ring
        _ ≤ (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * ((H.card : ℝ) ^ 2 / (P.card : ℝ))) := by
              have hnn : 0 ≤ (n : ℝ) ^ (2 * (k : ℝ) - 2 * δ) / (n : ℝ) ^ (k - 1) := by positivity
              nlinarith [mul_le_mul hk2 hfrac_le hnn (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
        _ = (1 / 2 : ℝ) * (((k : ℝ) * (H.card : ℝ)) ^ 2 / (P.card : ℝ)) := by ring
    have htot : (2 : ℝ) * (n : ℝ) ^ ((k : ℝ) + 1 - 2 * δ) ≤
        2 * ∑ p ∈ ordPairs n, ((commonLink H p.1 p.2).card : ℝ) := by
      rw [hsum_pair_eq, Finset.sum_sub_distrib, hsum_deg]
      linarith
    linarith
  set Bad := (ordPairs n).filter (fun p : Fin n × Fin n => ¬ IsIntersecting (commonLink H p.1 p.2))
  set Good := (ordPairs n).filter (fun p : Fin n × Fin n => IsIntersecting (commonLink H p.1 p.2))
  have hsplit : ∑ p ∈ ordPairs n, ((commonLink H p.1 p.2).card : ℝ) =
      ∑ p ∈ Bad, ((commonLink H p.1 p.2).card : ℝ) +
      ∑ p ∈ Good, ((commonLink H p.1 p.2).card : ℝ) := by
    have := (Finset.sum_filter_add_sum_filter_not (ordPairs n)
      (fun p : Fin n × Fin n => IsIntersecting (commonLink H p.1 p.2))
      (fun p : Fin n × Fin n => ((commonLink H p.1 p.2).card : ℝ))).symm
    linarith
  have hBad_ub : ∑ p ∈ Bad, ((commonLink H p.1 p.2).card : ℝ) ≤
      (Bad.card : ℝ) * (n : ℝ) ^ (k - 1) := by
    calc
      ∑ p ∈ Bad, ((commonLink H p.1 p.2).card : ℝ)
          ≤ ∑ _p ∈ Bad, (n : ℝ) ^ (k - 1) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hnat : (commonLink H p.1 p.2).card ≤ n ^ (k - 1) := by
              have hsub : commonLink H p.1 p.2 ⊆ P := by
                intro S hS
                exact mem_powersetCard.mpr ⟨subset_univ _, commonLink_isUniform hU p.1 p.2 S hS⟩
              exact (Finset.card_le_card hsub).trans (by simpa [P] using choose_le_pow_nat n (k - 1))
            exact_mod_cast hnat
      _ = (Bad.card : ℝ) * (n : ℝ) ^ (k - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hGood_ub : ∑ p ∈ Good, ((commonLink H p.1 p.2).card : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ k := by
    have hgood_card : (Good.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : Good.card ≤ n ^ 2 :=
        (Finset.card_filter_le _ _).trans (by linarith [two_mul_card_ordPairs_le n])
      exact_mod_cast hnat
    calc
      ∑ p ∈ Good, ((commonLink H p.1 p.2).card : ℝ)
          ≤ ∑ _p ∈ Good, ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ (k - 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hI : IsIntersecting (commonLink H p.1 p.2) := (mem_filter.mp hp).2
            have hnat := intersecting_card_le_pow (n := n) (m := k - 1) (by omega)
              (commonLink_isUniform hU p.1 p.2) hI
            have hsub_eq : k - 1 - 1 = k - 2 := by omega
            rw [hsub_eq] at hnat
            exact_mod_cast hnat
      _ = (Good.card : ℝ) * (((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ (k - 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ (k - 2)) :=
            mul_le_mul_of_nonneg_right hgood_card (by positivity)
      _ = ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ k := by
            have hk_eq : (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) = (n : ℝ) ^ k := by
              rw [← pow_add]
              congr 1
              omega
            rw [← hk_eq]; ring
  have hGood_half : ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ k ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ ((k : ℝ) + 1 - 2 * δ) := by
    have hpow : (n : ℝ) ^ ((k : ℝ) + 1 - 2 * δ) = (n : ℝ) ^ k * (n : ℝ) ^ (1 - 2 * δ) := by
      rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_add hn_pos]
      congr 1; ring
    rw [hpow]
    have := mul_le_mul_of_nonneg_right hn3 (pow_nonneg hn_nn k)
    linarith
  have hBad_mul : (1 / 2 : ℝ) * (n : ℝ) ^ ((k : ℝ) + 1 - 2 * δ) ≤
      (Bad.card : ℝ) * (n : ℝ) ^ (k - 1) := by linarith
  have hpow_fac : (n : ℝ) ^ ((k : ℝ) + 1 - 2 * δ) =
      (n : ℝ) ^ (2 - 2 * δ) * (n : ℝ) ^ (k - 1) := by
    rw [← Real.rpow_natCast (n : ℝ) (k - 1), ← Real.rpow_add hn_pos]
    congr 1
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  rw [hpow_fac] at hBad_mul
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) := pow_pos hn_pos _
  have hBad_half : (1 / 2 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤ (Bad.card : ℝ) := by
    have : ((1 / 2 : ℝ) * (n : ℝ) ^ (2 - 2 * δ)) * (n : ℝ) ^ (k - 1) ≤
        (Bad.card : ℝ) * (n : ℝ) ^ (k - 1) := by linarith
    exact le_of_mul_le_mul_right this hpow_pos
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (2 - 2 * δ) := Real.rpow_nonneg hn_nn _
  linarith

/- ### Section 5: Potential Function and Modular Claims 1–4 -/

/-- Capped covering number of a family `L` in `{0, 1, 2, 3}`. -/
noncomputable def covCapFamily {n : ℕ} (L : Finset (Finset (Fin n))) : ℕ :=
  if L = ∅ then 0
  else if IsStar L then 1
  else if HasCoverOfSize L 2 then 2
  else 3

/-- Capped covering number of `commonLink G x y` in `{0, 1, 2, 3}`. -/
noncomputable def covCap {n : ℕ} (G : Finset (Finset (Fin n))) (x y : Fin n) : ℕ :=
  covCapFamily (commonLink G x y)

lemma covCapFamily_le_three {n : ℕ} (L : Finset (Finset (Fin n))) :
    covCapFamily L ≤ 3 := by
  unfold covCapFamily
  split_ifs <;> omega

lemma covCap_le_three {n : ℕ} (G : Finset (Finset (Fin n))) (x y : Fin n) :
    covCap G x y ≤ 3 :=
  covCapFamily_le_three _

lemma covCap_comm {n : ℕ} (G : Finset (Finset (Fin n))) (x y : Fin n) :
    covCap G x y = covCap G y x := by
  unfold covCap
  rw [commonLink_comm]

lemma covCapFamily_eq_zero_iff {n : ℕ} {L : Finset (Finset (Fin n))} :
    covCapFamily L = 0 ↔ L = ∅ := by
  unfold covCapFamily
  split_ifs with h0 h1 h2 <;> simp [h0]

lemma covCap_eq_zero_iff {n : ℕ} {G : Finset (Finset (Fin n))} {x y : Fin n} :
    covCap G x y = 0 ↔ commonLink G x y = ∅ :=
  covCapFamily_eq_zero_iff

lemma covCapFamily_le_one_iff {n : ℕ} {L : Finset (Finset (Fin n))} :
    covCapFamily L ≤ 1 ↔ IsStar L := by
  unfold covCapFamily
  split_ifs with h0 h1 h2
  · simp [h0, isStar_empty]
  · simp [h1]
  · simp [h1]
  · simp [h1]

lemma covCap_le_one_iff {n : ℕ} {G : Finset (Finset (Fin n))} {x y : Fin n} :
    covCap G x y ≤ 1 ↔ IsStar (commonLink G x y) :=
  covCapFamily_le_one_iff

lemma covCapFamily_le_two_iff {n : ℕ} {L : Finset (Finset (Fin n))} :
    covCapFamily L ≤ 2 ↔ HasCoverOfSize L 2 := by
  unfold covCapFamily
  split_ifs with h0 h1 h2
  · simp [h0, show HasCoverOfSize (∅ : Finset (Finset (Fin n))) 2 from
      ⟨∅, by simp, fun S hS => by simp at hS⟩]
  · simp only [Nat.one_le_ofNat, true_iff]
    rcases hasCoverOfSize_one_iff.mpr h1 with ⟨C, hC, hcov⟩
    exact ⟨C, by omega, hcov⟩
  · simp [h2]
  · simp [h2]

lemma covCap_le_two_iff {n : ℕ} {G : Finset (Finset (Fin n))} {x y : Fin n} :
    covCap G x y ≤ 2 ↔ HasCoverOfSize (commonLink G x y) 2 :=
  covCapFamily_le_two_iff

lemma covCap_eq_two_iff {n : ℕ} {G : Finset (Finset (Fin n))} {x y : Fin n} :
    covCap G x y = 2 ↔ ¬ IsStar (commonLink G x y) ∧ HasCoverOfSize (commonLink G x y) 2 := by
  rw [← covCap_le_one_iff, ← covCap_le_two_iff]
  omega

lemma covCap_eq_three_iff {n : ℕ} {G : Finset (Finset (Fin n))} {x y : Fin n} :
    covCap G x y = 3 ↔ ¬ HasCoverOfSize (commonLink G x y) 2 := by
  rw [← covCap_le_two_iff]
  have h3 := covCap_le_three G x y
  omega

lemma covCap_mono {n : ℕ} {G' G : Finset (Finset (Fin n))} (hsub : G' ⊆ G) (x y : Fin n) :
    covCap G' x y ≤ covCap G x y := by
  have hL : commonLink G' x y ⊆ commonLink G x y := commonLink_mono hsub x y
  by_cases h0 : commonLink G x y = ∅
  · have h0' : commonLink G' x y = ∅ := Finset.subset_empty.mp (hL.trans (by simp [h0]))
    rw [covCap_eq_zero_iff.mpr h0', covCap_eq_zero_iff.mpr h0]
  · by_cases h1 : IsStar (commonLink G x y)
    · have h1' : covCap G' x y ≤ 1 := covCap_le_one_iff.mpr (isStar_mono hL h1)
      have hge1 : 1 ≤ covCap G x y := by
        have hne0 : covCap G x y ≠ 0 := mt covCap_eq_zero_iff.mp h0
        omega
      omega
    · by_cases h2 : HasCoverOfSize (commonLink G x y) 2
      · have h2' : covCap G' x y ≤ 2 := covCap_le_two_iff.mpr (hasCoverOfSize_mono hL h2)
        have heq2 : covCap G x y = 2 := covCap_eq_two_iff.mpr ⟨h1, h2⟩
        omega
      · have heq3 : covCap G x y = 3 := covCap_eq_three_iff.mpr h2
        rw [heq3]
        exact covCap_le_three G' x y

/-- Total potential `|P₁(G)| + 2|P₂(G)| + 3|P₃(G)|`. -/
noncomputable def potential {n : ℕ} (G : Finset (Finset (Fin n))) : ℕ :=
  ∑ p ∈ ordPairs n, covCap G p.1 p.2

lemma potential_le {n : ℕ} (G : Finset (Finset (Fin n))) :
    potential G ≤ 3 * (ordPairs n).card := by
  calc
    potential G ≤ ∑ _p ∈ ordPairs n, 3 :=
      Finset.sum_le_sum fun p _ => covCap_le_three G p.1 p.2
    _ = 3 * (ordPairs n).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma potential_add_le_of_strict {n : ℕ} {G' G : Finset (Finset (Fin n))} (hsub : G' ⊆ G)
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ ordPairs n)
    (hstrict : ∀ p ∈ S, covCap G' p.1 p.2 < covCap G p.1 p.2) :
    potential G' + S.card ≤ potential G := by
  have hpoint : ∀ p ∈ ordPairs n,
      covCap G' p.1 p.2 + (if p ∈ S then 1 else 0) ≤ covCap G p.1 p.2 := by
    intro p _
    by_cases hp : p ∈ S
    · simp only [hp, ↓reduceIte]
      exact hstrict p hp
    · simp only [hp, ↓reduceIte, add_zero]
      exact covCap_mono hsub p.1 p.2
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum
  have hScard : ∑ p ∈ ordPairs n, (if p ∈ S then 1 else 0) = S.card := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  rw [hScard] at hsum
  exact hsum

/-- The auxiliary potential function `g(G)` from equation (equ:g-function). -/
noncomputable def gPot (r : ℕ) (δ : ℝ) {n : ℕ} (F G : Finset (Finset (Fin n))) : ℝ :=
  (F.card : ℝ) - 3 * (n : ℝ) ^ ((r : ℝ) - 1 - δ) +
    (potential G : ℝ) * (n : ℝ) ^ ((r : ℝ) - 3 - δ)

lemma gPot_self_le {n r : ℕ} (hn : 1 ≤ n) (δ : ℝ) (F : Finset (Finset (Fin n))) :
    gPot r δ F F ≤ (F.card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpot : (potential F : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 2 := by
    have h1 : (potential F : ℝ) ≤ 3 * ((ordPairs n).card : ℝ) := by exact_mod_cast potential_le F
    have h2 : (2 : ℝ) * ((ordPairs n).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast two_mul_card_ordPairs_le n
    linarith
  have hpow_nn : 0 ≤ (n : ℝ) ^ ((r : ℝ) - 3 - δ) := Real.rpow_nonneg hn_pos.le _
  have hmul : (n : ℝ) ^ 2 * (n : ℝ) ^ ((r : ℝ) - 3 - δ) = (n : ℝ) ^ ((r : ℝ) - 1 - δ) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
    congr 1; push_cast; ring
  unfold gPot
  have hterm : (potential F : ℝ) * (n : ℝ) ^ ((r : ℝ) - 3 - δ) ≤
      (3 / 2 : ℝ) * (n : ℝ) ^ ((r : ℝ) - 1 - δ) := by
    calc
      (potential F : ℝ) * (n : ℝ) ^ ((r : ℝ) - 3 - δ)
          ≤ ((3 / 2 : ℝ) * (n : ℝ) ^ 2) * (n : ℝ) ^ ((r : ℝ) - 3 - δ) :=
        mul_le_mul_of_nonneg_right hpot hpow_nn
      _ = (3 / 2 : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ ((r : ℝ) - 3 - δ)) := by ring
      _ = (3 / 2 : ℝ) * (n : ℝ) ^ ((r : ℝ) - 1 - δ) := by rw [hmul]
  have hnn : 0 ≤ (n : ℝ) ^ ((r : ℝ) - 1 - δ) := Real.rpow_nonneg hn_pos.le _
  linarith

/-- Minimal subgraph `G ⊆ F` satisfying `gPot r δ F G ≤ G.card`, together with the generalized
Claim `clm:many-root-edges` lower bound on deletions that strictly lower `covCap` on `S`. -/
lemma exists_minimal_subgraph {n r : ℕ} (hn : 1 ≤ n) (δ : ℝ) (F : Finset (Finset (Fin n))) :
    ∃ G ⊆ F,
      (F.card : ℝ) - 3 * (n : ℝ) ^ ((r : ℝ) - 1 - δ) ≤ (G.card : ℝ) ∧
      (∀ G' ⊆ G, ∀ S ⊆ ordPairs n, S.Nonempty →
        (∀ p ∈ S, covCap G' p.1 p.2 < covCap G p.1 p.2) →
        (S.card : ℝ) * (n : ℝ) ^ ((r : ℝ) - 3 - δ) < ((G \ G').card : ℝ)) := by
  let Good := F.powerset.filter (fun G => gPot r δ F G ≤ (G.card : ℝ))
  have hF_in : F ∈ Good :=
    mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, gPot_self_le hn δ F⟩
  obtain ⟨G, hG_mem, hG_min⟩ := Finset.exists_min_image Good Finset.card ⟨F, hF_in⟩
  have hGm := mem_filter.mp hG_mem
  have hGsub : G ⊆ F := mem_powerset.mp hGm.1
  have hGg : gPot r δ F G ≤ (G.card : ℝ) := hGm.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : 0 < (n : ℝ) ^ ((r : ℝ) - 3 - δ) := Real.rpow_pos_of_pos hn_pos _
  refine ⟨G, hGsub, ?_, ?_⟩
  · unfold gPot at hGg
    have hnn : 0 ≤ (potential G : ℝ) * (n : ℝ) ^ ((r : ℝ) - 3 - δ) := by positivity
    linarith
  · intro G' hG'sub S hSsub hSne hstrict
    have hG'ne : G' ≠ G := by
      intro heq
      subst heq
      rcases hSne with ⟨p, hp⟩
      exact lt_irrefl _ (hstrict p hp)
    have hG'lt : G'.card < G.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hG'sub, hG'ne⟩)
    have hG'_notGood : G' ∉ Good := fun hmem =>
      not_le_of_gt hG'lt (hG_min G' hmem)
    have hG'gt : (G'.card : ℝ) < gPot r δ F G' := by
      by_contra hle
      push Not at hle
      exact hG'_notGood (mem_filter.mpr ⟨mem_powerset.mpr (hG'sub.trans hGsub), hle⟩)
    have hpot : (potential G' : ℝ) + (S.card : ℝ) ≤ (potential G : ℝ) := by
      exact_mod_cast potential_add_le_of_strict hG'sub hSsub hstrict
    have hcard_diff : ((G \ G').card : ℝ) = (G.card : ℝ) - (G'.card : ℝ) := by
      have h1 : (G \ G').card + G'.card = G.card := Finset.card_sdiff_add_card_eq_card hG'sub
      have h2 : ((G \ G').card : ℝ) + (G'.card : ℝ) = (G.card : ℝ) := by exact_mod_cast h1
      linarith
    have hg_diff : (S.card : ℝ) * (n : ℝ) ^ ((r : ℝ) - 3 - δ) ≤ gPot r δ F G - gPot r δ F G' := by
      unfold gPot
      have : (S.card : ℝ) ≤ (potential G : ℝ) - (potential G' : ℝ) := by linarith
      nlinarith
    linarith

/-- Helper: if `S₁, S₂` have `S₁ ∩ S₂ ⊆ {a, b}`, and `R` is either a singleton hitting both
or a set of size ≤ 3 meeting both in ≥ 2 elements, then `a ∈ R ∨ b ∈ R`. -/
lemma mem_roots_of_inter_subset_pair {n : ℕ} {S₁ S₂ R : Finset (Fin n)} {a b : Fin n}
    (hinter : S₁ ∩ S₂ ⊆ ({a, b} : Finset (Fin n)))
    (hR : (∃ w, R = {w} ∧ w ∈ S₁ ∧ w ∈ S₂) ∨
          (R.card ≤ 3 ∧ 2 ≤ (S₁ ∩ R).card ∧ 2 ≤ (S₂ ∩ R).card)) :
    a ∈ R ∨ b ∈ R := by
  rcases hR with ⟨w, rfl, hw1, hw2⟩ | ⟨hRcard, h1, h2⟩
  · have hw : w ∈ ({a, b} : Finset (Fin n)) := hinter (mem_inter.mpr ⟨hw1, hw2⟩)
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Or.inl (mem_singleton_self _)
    · exact Or.inr (mem_singleton_self _)
  · have hunion : ((S₁ ∩ R) ∪ (S₂ ∩ R)).card ≤ 3 :=
      (Finset.card_le_card (Finset.union_subset inter_subset_right inter_subset_right)).trans hRcard
    have hie := Finset.card_union_add_card_inter (S₁ ∩ R) (S₂ ∩ R)
    have hpos : 0 < ((S₁ ∩ R) ∩ (S₂ ∩ R)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
    simp only [mem_inter] at hw
    have hwab : w ∈ ({a, b} : Finset (Fin n)) := hinter (mem_inter.mpr ⟨hw.1.1, hw.2.1⟩)
    simp only [mem_insert, mem_singleton] at hwab
    rcases hwab with rfl | rfl
    · exact Or.inl hw.1.2
    · exact Or.inr hw.1.2

/-- Claim `clm:P3` part 1: no pair in a minimal subgraph has `covCap = 3`. -/
lemma claim_no_P3 {n r : ℕ} (hr : 4 ≤ r) (hn1 : 1 ≤ n) (δ : ℝ)
    (hnP3 : ((r - 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ (1 - δ))
    {G : Finset (Finset (Fin n))} (hGU : G.IsUniform r) (hGfree : ¬ G.HasRepeatedDisjointUnion)
    (hGmin1 : ∀ G' ⊆ G, ∀ p ∈ ordPairs n,
      covCap G' p.1 p.2 < covCap G p.1 p.2 →
      (n : ℝ) ^ ((r : ℝ) - 3 - δ) < ((G \ G').card : ℝ)) :
    ∀ p ∈ ordPairs n, covCap G p.1 p.2 ≤ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  intro p hp
  by_contra hgt
  have h3 : covCap G p.1 p.2 = 3 := by have := covCap_le_three G p.1 p.2; omega
  have hnc2 : ¬ HasCoverOfSize (commonLink G p.1 p.2) 2 := covCap_eq_three_iff.mp h3
  have hne : p.1 ≠ p.2 := ne_of_lt (mem_ordPairs.mp hp)
  have hcd_ub : (commonLink G p.1 p.2).card ≤ (r - 1) ^ 3 * n ^ (r - 4) := by
    have := intersecting_cover_ge_three_card_le_pow (n := n) (m := r - 1) (by omega)
      (commonLink_isUniform hGU p.1 p.2)
      (commonLink_isIntersecting_of_not_hasRepeatedDisjointUnion hGU (by omega) hGfree hne) hnc2
    have hsub : r - 1 - 3 = r - 4 := by omega
    rwa [hsub] at this
  let G' := G \ (commonLink G p.1 p.2).image (insert p.1)
  have hG'sub : G' ⊆ G := Finset.sdiff_subset
  have hLempty : commonLink G' p.1 p.2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have hS_G : S ∈ commonLink G p.1 p.2 := commonLink_mono hG'sub p.1 p.2 hS
    have hxS : insert p.1 S ∈ G' := (mem_commonLink.mp hS).2.2.1
    exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_image_of_mem _ hS_G)
  have hlt_cov : covCap G' p.1 p.2 < covCap G p.1 p.2 := by
    rw [covCap_eq_zero_iff.mpr hLempty, h3]; omega
  have hlb := hGmin1 G' hG'sub p hp hlt_cov
  have hdel_le : (G \ G').card ≤ (r - 1) ^ 3 * n ^ (r - 4) := by
    have h1 : G \ G' ⊆ (commonLink G p.1 p.2).image (insert p.1) := by
      intro e he
      have hem := Finset.mem_sdiff.mp he
      by_contra hnot
      exact hem.2 (Finset.mem_sdiff.mpr ⟨hem.1, hnot⟩)
    exact ((Finset.card_le_card h1).trans Finset.card_image_le).trans hcd_ub
  have hdel_real : ((G \ G').card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) ^ (r - 4) := by
    exact_mod_cast hdel_le
  have hpow : (n : ℝ) ^ ((r : ℝ) - 3 - δ) = (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (r - 4) := by
    rw [← Real.rpow_natCast (n : ℝ) (r - 4), ← Real.rpow_add hn_pos]
    congr 1
    have : ((r - 4 : ℕ) : ℝ) = (r : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    linarith
  have hcontra : ((r - 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) ^ (r - 4) ≤ (n : ℝ) ^ ((r : ℝ) - 3 - δ) := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hnP3 (pow_nonneg hn_pos.le _)
  linarith

/-- Claim `clm:P3` part 2: every pair with `covCap = 2` has 3 distinct degenerate roots
disjoint from `{p.1, p.2}` and `cd(p.1, p.2) ≤ 3 * n^(r - 3)`. -/
lemma claim_P2_roots {n r : ℕ} (hr : 4 ≤ r) (hn1 : 1 ≤ n) (δ : ℝ)
    (hnP3 : ((r - 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ (1 - δ))
    {G : Finset (Finset (Fin n))} (hGU : G.IsUniform r) (hGfree : ¬ G.HasRepeatedDisjointUnion)
    (hGmin1 : ∀ G' ⊆ G, ∀ p ∈ ordPairs n,
      covCap G' p.1 p.2 < covCap G p.1 p.2 →
      (n : ℝ) ^ ((r : ℝ) - 3 - δ) < ((G \ G').card : ℝ))
    {p : Fin n × Fin n} (hp : p ∈ ordPairs n) (h2 : covCap G p.1 p.2 = 2) :
    ∃ a b c : Fin n,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ≠ p.1 ∧ a ≠ p.2 ∧ b ≠ p.1 ∧ b ≠ p.2 ∧ c ≠ p.1 ∧ c ≠ p.2 ∧
      (∀ S ∈ commonLink G p.1 p.2, 2 ≤ (S ∩ ({a, b, c} : Finset (Fin n))).card) ∧
      (commonLink G p.1 p.2).card ≤ 3 * n ^ (r - 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : p.1 ≠ p.2 := ne_of_lt (mem_ordPairs.mp hp)
  rcases covCap_eq_two_iff.mp h2 with ⟨hns, hcov2⟩
  have htail : ∀ v : Fin n,
      (r - 1) ^ 2 * n ^ (r - 1 - 3) + 1 ≤
        ((commonLink G p.1 p.2).filter (fun S => v ∉ S)).card := by
    intro v
    by_contra hlt
    have hsub_idx : r - 1 - 3 = r - 4 := by omega
    rw [hsub_idx] at hlt
    have hle : ((commonLink G p.1 p.2).filter (fun S => v ∉ S)).card ≤ (r - 1) ^ 2 * n ^ (r - 4) := by
      omega
    let Bad_v := (commonLink G p.1 p.2).filter (fun S => v ∉ S)
    let G' := G \ Bad_v.image (insert p.1)
    have hG'sub : G' ⊆ G := Finset.sdiff_subset
    have hstar' : IsStar (commonLink G' p.1 p.2) := by
      right
      refine ⟨v, fun S hS => ?_⟩
      by_contra hvS
      have hS_G : S ∈ commonLink G p.1 p.2 := commonLink_mono hG'sub p.1 p.2 hS
      have hS_bad : S ∈ Bad_v := mem_filter.mpr ⟨hS_G, hvS⟩
      have hxS : insert p.1 S ∈ G' := (mem_commonLink.mp hS).2.2.1
      exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_image_of_mem _ hS_bad)
    have hlt_cov : covCap G' p.1 p.2 < covCap G p.1 p.2 := by
      have hle1 : covCap G' p.1 p.2 ≤ 1 := covCap_le_one_iff.mpr hstar'
      omega
    have hlb := hGmin1 G' hG'sub p hp hlt_cov
    have hdel_le : (G \ G').card ≤ (r - 1) ^ 2 * n ^ (r - 4) := by
      have h1 : G \ G' ⊆ Bad_v.image (insert p.1) := by
        intro e he
        have hem := Finset.mem_sdiff.mp he
        by_contra hnot
        exact hem.2 (Finset.mem_sdiff.mpr ⟨hem.1, hnot⟩)
      exact ((Finset.card_le_card h1).trans Finset.card_image_le).trans hle
    have hdel_real : ((G \ G').card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (r - 4) := by
      exact_mod_cast hdel_le
    have hpow : (n : ℝ) ^ ((r : ℝ) - 3 - δ) = (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (r - 4) := by
      rw [← Real.rpow_natCast (n : ℝ) (r - 4), ← Real.rpow_add hn_pos]
      congr 1
      have : ((r - 4 : ℕ) : ℝ) = (r : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    have hsq_le_cube : ((r - 1 : ℕ) : ℝ) ^ 2 ≤ ((r - 1 : ℕ) : ℝ) ^ 3 := by
      have hge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
      nlinarith
    have hcontra : ((r - 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (r - 4) ≤ (n : ℝ) ^ ((r : ℝ) - 3 - δ) := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (hsq_le_cube.trans hnP3) (pow_nonneg hn_pos.le _)
    linarith
  obtain ⟨a, b, c, hab, hac, hbc, ⟨Sa, hSa, haSa⟩, ⟨Sb, hSb, hbSb⟩, ⟨Sc, hSc, hcSc⟩, htrip⟩ :=
    cover_two_triple_roots (k := r - 1) (by omega)
      (commonLink_isUniform hGU p.1 p.2)
      (commonLink_isIntersecting_of_not_hasRepeatedDisjointUnion hGU (by omega) hGfree hne)
      hcov2 hns htail
  have hcard_le : (commonLink G p.1 p.2).card ≤ 3 * n ^ (r - 3) := by
    have := triple_roots_card_le (k := r - 1) (by omega) (commonLink_isUniform hGU p.1 p.2) hab hac hbc htrip
    have hsub : r - 1 - 2 = r - 3 := by omega
    rwa [hsub] at this
  have ha1 : a ≠ p.1 := fun h => (mem_commonLink.mp hSa).1 (h ▸ haSa)
  have ha2 : a ≠ p.2 := fun h => (mem_commonLink.mp hSa).2.1 (h ▸ haSa)
  have hb1 : b ≠ p.1 := fun h => (mem_commonLink.mp hSb).1 (h ▸ hbSb)
  have hb2 : b ≠ p.2 := fun h => (mem_commonLink.mp hSb).2.1 (h ▸ hbSb)
  have hc1 : c ≠ p.1 := fun h => (mem_commonLink.mp hSc).1 (h ▸ hcSc)
  have hc2 : c ≠ p.2 := fun h => (mem_commonLink.mp hSc).2.1 (h ▸ hcSc)
  exact ⟨a, b, c, hab, hac, hbc, ha1, ha2, hb1, hb2, hc1, hc2, htrip, hcard_le⟩

/-- Bound on the number of heavy vertices: `|heavy| ≤ 15 * n^(2δ)`. -/
lemma card_heavy_le {n : ℕ} (hn1 : 1 ≤ n) (δ : ℝ)
    (roots : Fin n × Fin n → Finset (Fin n)) (hroots_card : ∀ p, (roots p).card ≤ 3) :
    ((Finset.univ.filter (fun v : Fin n =>
        (0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤
          (((ordPairs n).filter (fun p => v ∈ roots p)).card : ℝ))).card : ℝ) ≤
      15 * (n : ℝ) ^ (2 * δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let rootDeg : Fin n → ℕ := fun v => ((ordPairs n).filter (fun p => v ∈ roots p)).card
  let heavy : Finset (Fin n) :=
    Finset.univ.filter (fun v => (0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤ (rootDeg v : ℝ))
  have hsum_deg : ∑ v : Fin n, rootDeg v = ∑ p ∈ ordPairs n, (roots p).card := by
    simp only [rootDeg, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp
  have hsum_ub : (∑ v ∈ heavy, (rootDeg v : ℝ)) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 2 := by
    have h1 : ∑ v ∈ heavy, rootDeg v ≤ ∑ v : Fin n, rootDeg v :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have h2 : ∑ p ∈ ordPairs n, (roots p).card ≤ 3 * (ordPairs n).card := by
      calc
        ∑ p ∈ ordPairs n, (roots p).card ≤ ∑ _p ∈ ordPairs n, 3 :=
          Finset.sum_le_sum fun p _ => hroots_card p
        _ = 3 * (ordPairs n).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : (∑ v ∈ heavy, (rootDeg v : ℝ)) ≤ 3 * ((ordPairs n).card : ℝ) := by
      exact_mod_cast (h1.trans (hsum_deg ▸ h2))
    have h4 : (2 : ℝ) * ((ordPairs n).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast two_mul_card_ordPairs_le n
    linarith
  have hsum_lb : (heavy.card : ℝ) * ((0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ)) ≤
      ∑ v ∈ heavy, (rootDeg v : ℝ) := by
    calc
      (heavy.card : ℝ) * ((0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ))
          = ∑ _v ∈ heavy, (0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ heavy, (rootDeg v : ℝ) :=
            Finset.sum_le_sum fun v hv => (mem_filter.mp hv).2
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 - 2 * δ) := Real.rpow_pos_of_pos hn_pos _
  have hpow_mul : (n : ℝ) ^ (2 * δ) * (n : ℝ) ^ (2 - 2 * δ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) 2]
    congr 1; push_cast; ring
  have hmul : (heavy.card : ℝ) * ((0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ)) ≤
      (15 * (n : ℝ) ^ (2 * δ)) * ((0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ)) := by
    have : (15 * (n : ℝ) ^ (2 * δ)) * ((0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ)) =
        (3 / 2 : ℝ) * (n : ℝ) ^ 2 := by
      calc
        (15 * (n : ℝ) ^ (2 * δ)) * ((0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ))
            = (3 / 2 : ℝ) * ((n : ℝ) ^ (2 * δ) * (n : ℝ) ^ (2 - 2 * δ)) := by ring
        _ = (3 / 2 : ℝ) * (n : ℝ) ^ 2 := by rw [hpow_mul]
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- Claim `clm:two-heavy` core step: for any pair `a, b` among the three degenerate roots of
`p ∈ P₂`, at least one of `a, b` is heavy. -/
lemma claim_pair_has_heavy {n r : ℕ} (hr : 4 ≤ r) (hn1 : 1 ≤ n) (δ : ℝ)
    (hnr4 : (5 : ℝ) ≤ (n : ℝ) ^ (1 - δ))
    (hnc4 : 5 ≤ r →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform (r - 3) →
        (n : ℝ) ^ (((r - 3 : ℕ) : ℝ) - δ) ≤ (H.card : ℝ) →
        (0.2 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤
          (((ordPairs n).filter (fun q : Fin n × Fin n => ¬ IsIntersecting (commonLink H q.1 q.2))).card : ℝ))
    {G : Finset (Finset (Fin n))} (hGU : G.IsUniform r)
    (hGmin1 : ∀ G' ⊆ G, ∀ p ∈ ordPairs n,
      covCap G' p.1 p.2 < covCap G p.1 p.2 →
      (n : ℝ) ^ ((r : ℝ) - 3 - δ) < ((G \ G').card : ℝ))
    (roots : Fin n × Fin n → Finset (Fin n))
    (hroots_inter : ∀ q ∈ ordPairs n, ∀ S₁ ∈ commonLink G q.1 q.2, ∀ S₂ ∈ commonLink G q.1 q.2,
      ∀ u v : Fin n, S₁ ∩ S₂ ⊆ ({u, v} : Finset (Fin n)) → u ∈ roots q ∨ v ∈ roots q)
    {p : Fin n × Fin n} (hp : p ∈ ordPairs n) (h2 : covCap G p.1 p.2 = 2)
    {a b c : Fin n} (hab : a ≠ b)
    (ha1 : a ≠ p.1) (hb1 : b ≠ p.1)
    (htrip : ∀ S ∈ commonLink G p.1 p.2, 2 ≤ (S ∩ ({a, b, c} : Finset (Fin n))).card) :
    let rootDeg : Fin n → ℕ := fun v => ((ordPairs n).filter (fun q => v ∈ roots q)).card
    (0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤ (rootDeg a : ℝ) ∨
    (0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤ (rootDeg b : ℝ) := by
  intro rootDeg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
  have hxy : p.1 ≠ p.2 := ne_of_lt (mem_ordPairs.mp hp)
  let Kx : Finset (Fin n) := {p.1, a, b}
  let Ky : Finset (Fin n) := {p.2, a, b}
  let Forb : Finset (Fin n) := {p.1, p.2, a, b}
  have hKx_sub_Forb : Kx ⊆ Forb := by
    intro w hw
    simp only [Kx, Forb, mem_insert, mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hKy_sub_Forb : Ky ⊆ Forb := by
    intro w hw
    simp only [Ky, Forb, mem_insert, mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  let Hab : Finset (Finset (Fin n)) :=
    ((Finset.univ \ Forb).powersetCard (r - 3)).filter
      (fun S => (Kx ∪ S) ∈ G ∧ (Ky ∪ S) ∈ G)
  have hHab_unif : Hab.IsUniform (r - 3) := fun S hS =>
    (mem_powersetCard.mp (mem_filter.mp hS).1).2
  -- Helper union identity
  have hunion_eq : ∀ (z : Fin n) (T : Finset (Fin n)),
      ({a, b} : Finset (Fin n)) ⊆ T → ({z, a, b} : Finset (Fin n)) ∪ (T \ {a, b}) = insert z T := by
    intro z T habT
    ext w
    simp only [mem_union, mem_insert, mem_singleton, Finset.mem_sdiff]
    constructor
    · rintro ((rfl | rfl | rfl) | ⟨hwT, -⟩)
      · exact Or.inl rfl
      · exact Or.inr (habT (by simp))
      · exact Or.inr (habT (by simp))
      · exact Or.inr hwT
    · rintro (rfl | hwT)
      · exact Or.inl (Or.inl rfl)
      · by_cases hwa : w = a
        · exact Or.inl (Or.inr (Or.inl hwa))
        · by_cases hwb : w = b
          · exact Or.inl (Or.inr (Or.inr hwb))
          · exact Or.inr ⟨hwT, by simp [hwa, hwb]⟩
  -- Lower bound `|Hab| > n^(r - 3 - δ)`
  have hHab_lb : (n : ℝ) ^ ((r : ℝ) - 3 - δ) < (Hab.card : ℝ) := by
    let G' := G \ Hab.image (fun S => Kx ∪ S)
    have hG'sub : G' ⊆ G := Finset.sdiff_subset
    have hstar' : IsStar (commonLink G' p.1 p.2) := by
      right
      refine ⟨c, fun T hT => ?_⟩
      by_contra hcT
      have hT_G : T ∈ commonLink G p.1 p.2 := commonLink_mono hG'sub p.1 p.2 hT
      have hTm := mem_commonLink.mp hT_G
      have hT2 := htrip T hT_G
      have hab_sub_T : ({a, b} : Finset (Fin n)) ⊆ T := by
        have hsub : T ∩ {a, b, c} ⊆ {a, b} := by
          intro w hw
          simp only [mem_inter, mem_insert, mem_singleton] at hw ⊢
          rcases hw.2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hcT hw.1).elim
        have heq : T ∩ {a, b, c} = {a, b} := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hab]; exact hT2)
        intro w hw
        exact (mem_inter.mp (heq ▸ hw)).1
      let S := T \ ({a, b} : Finset (Fin n))
      have hS_in_Hab : S ∈ Hab := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · intro w hw
          have hwm := Finset.mem_sdiff.mp hw
          refine Finset.mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          simp only [Forb, mem_insert, mem_singleton]
          rintro (rfl | rfl | rfl | rfl)
          · exact hTm.1 hwm.1
          · exact hTm.2.1 hwm.1
          · exact hwm.2 (by simp)
          · exact hwm.2 (by simp)
        · rw [Finset.card_sdiff_of_subset hab_sub_T, commonLink_isUniform hGU p.1 p.2 T hT_G,
            Finset.card_pair hab]
          omega
        · rw [hunion_eq p.1 T hab_sub_T]; exact hTm.2.2.1
        · rw [hunion_eq p.2 T hab_sub_T]; exact hTm.2.2.2
      have hxT : insert p.1 T ∈ G' := (mem_commonLink.mp hT).2.2.1
      exact (Finset.mem_sdiff.mp hxT).2
        ((hunion_eq p.1 T hab_sub_T) ▸ Finset.mem_image_of_mem _ hS_in_Hab)
    have hlt_cov : covCap G' p.1 p.2 < covCap G p.1 p.2 := by
      have hle1 := covCap_le_one_iff.mpr hstar'
      omega
    have hlb := hGmin1 G' hG'sub p hp hlt_cov
    have hdel_le : (G \ G').card ≤ Hab.card := by
      have h1 : G \ G' ⊆ Hab.image (fun S => Kx ∪ S) := by
        intro e he
        have hem := Finset.mem_sdiff.mp he
        by_contra hnot
        exact hem.2 (Finset.mem_sdiff.mpr ⟨hem.1, hnot⟩)
      exact (Finset.card_le_card h1).trans Finset.card_image_le
    have hdel_real : ((G \ G').card : ℝ) ≤ (Hab.card : ℝ) := by exact_mod_cast hdel_le
    linarith
  -- Show at least `0.2 * n^(2 - 2δ)` pairs `q ∈ ordPairs n` have `a ∈ roots q ∨ b ∈ roots q`
  have hhit_lb : (0.2 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤
      (((ordPairs n).filter (fun q => a ∈ roots q ∨ b ∈ roots q)).card : ℝ) := by
    by_cases hr4 : r = 4
    · let U := Finset.univ.filter (fun u : Fin n => ({u} : Finset (Fin n)) ∈ Hab)
      have hUcard : U.card = Hab.card := by
        refine Finset.card_bij (fun u _ => ({u} : Finset (Fin n))) ?_ ?_ ?_
        · intro u hu; exact (mem_filter.mp hu).2
        · intro u₁ _ u₂ _ h; exact Finset.singleton_injective h
        · intro S hS
          have hScard : S.card = 1 := by
            have := hHab_unif S hS
            omega
          rcases Finset.card_eq_one.mp hScard with ⟨u, rfl⟩
          exact ⟨u, mem_filter.mpr ⟨mem_univ _, hS⟩, rfl⟩
      have hU_lb : (n : ℝ) ^ (1 - δ) ≤ (U.card : ℝ) := by
        rw [hUcard]
        have : (r : ℝ) - 3 - δ = 1 - δ := by rw [hr4]; norm_num
        linarith [this ▸ hHab_lb]
      let Upairs := (ordPairs n).filter (fun q => q.1 ∈ U ∧ q.2 ∈ U)
      have hUpairs_sub : Upairs ⊆ (ordPairs n).filter (fun q => a ∈ roots q ∨ b ∈ roots q) := by
        intro q hq
        simp only [Upairs, mem_filter] at hq ⊢
        refine ⟨hq.1, ?_⟩
        have hu_in : ({q.1} : Finset (Fin n)) ∈ Hab := (mem_filter.mp hq.2.1).2
        have hv_in : ({q.2} : Finset (Fin n)) ∈ Hab := (mem_filter.mp hq.2.2).2
        have hu_not : q.1 ∉ Forb :=
          (Finset.mem_sdiff.mp ((mem_powersetCard.mp (mem_filter.mp hu_in).1).1 (mem_singleton_self _))).2
        have hv_not : q.2 ∉ Forb :=
          (Finset.mem_sdiff.mp ((mem_powersetCard.mp (mem_filter.mp hv_in).1).1 (mem_singleton_self _))).2
        have hKx_link : Kx ∈ commonLink G q.1 q.2 := by
          rw [mem_commonLink]
          refine ⟨fun h => hu_not (hKx_sub_Forb h), fun h => hv_not (hKx_sub_Forb h), ?_, ?_⟩
          · rw [← Finset.union_singleton]; exact (mem_filter.mp hu_in).2.1
          · rw [← Finset.union_singleton]; exact (mem_filter.mp hv_in).2.1
        have hKy_link : Ky ∈ commonLink G q.1 q.2 := by
          rw [mem_commonLink]
          refine ⟨fun h => hu_not (hKy_sub_Forb h), fun h => hv_not (hKy_sub_Forb h), ?_, ?_⟩
          · rw [← Finset.union_singleton]; exact (mem_filter.mp hu_in).2.2
          · rw [← Finset.union_singleton]; exact (mem_filter.mp hv_in).2.2
        have hinter : Kx ∩ Ky ⊆ ({a, b} : Finset (Fin n)) := by
          intro w hw
          simp only [Kx, Ky, mem_inter, mem_insert, mem_singleton] at hw ⊢
          rcases hw.1 with rfl | rfl | rfl
          · rcases hw.2 with h | h | h
            · exact (hxy h).elim
            · exact (ha1 h.symm).elim
            · exact (hb1 h.symm).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact hroots_inter q hq.1 Kx hKx_link Ky hKy_link a b hinter
      have hUpairs_card : 2 * Upairs.card = U.card * (U.card - 1) := by
        rw [two_mul_card_ordPairs_subset U, Finset.offDiag_card]
        cases hu : U.card with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          rw [Nat.mul_succ, Nat.add_sub_cancel]
      have hUpairs_lb : (0.2 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤ (Upairs.card : ℝ) := by
        have hUge5 : (5 : ℝ) ≤ (U.card : ℝ) := hnr4.trans hU_lb
        have hUpos : 1 ≤ U.card := by
          have : (1 : ℝ) ≤ (U.card : ℝ) := by linarith
          exact_mod_cast this
        have hreal : (2 : ℝ) * (Upairs.card : ℝ) = (U.card : ℝ) * ((U.card : ℝ) - 1) := by
          have h1 : (2 : ℝ) * (Upairs.card : ℝ) = ((U.card * (U.card - 1) : ℕ) : ℝ) := by
            exact_mod_cast hUpairs_card
          rw [h1, Nat.cast_mul, Nat.cast_sub hUpos, Nat.cast_one]
        have hU2 : (n : ℝ) ^ (2 - 2 * δ) ≤ (U.card : ℝ) ^ 2 := by
          have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hn_nn _) hU_lb 2
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - δ)) 2, ← Real.rpow_mul hn_nn] at hsq
          have hexp : (1 - δ) * ((2 : ℕ) : ℝ) = 2 - 2 * δ := by push_cast; ring
          rwa [hexp] at hsq
        nlinarith
      exact hUpairs_lb.trans (by exact_mod_cast Finset.card_le_card hUpairs_sub)
    · have hr5 : 5 ≤ r := by omega
      have hHab_lb' : (n : ℝ) ^ (((r - 3 : ℕ) : ℝ) - δ) ≤ (Hab.card : ℝ) := by
        have hcast : ((r - 3 : ℕ) : ℝ) - δ = (r : ℝ) - 3 - δ := by
          rw [Nat.cast_sub (by omega)]; norm_num
        linarith [hcast ▸ hHab_lb]
      have hc4_lb := hnc4 hr5 Hab hHab_unif hHab_lb'
      let Bad := (ordPairs n).filter (fun q : Fin n × Fin n => ¬ IsIntersecting (commonLink Hab q.1 q.2))
      have hBad_sub : Bad ⊆ (ordPairs n).filter (fun q => a ∈ roots q ∨ b ∈ roots q) := by
        intro q hq
        simp only [Bad, mem_filter] at hq ⊢
        refine ⟨hq.1, ?_⟩
        unfold IsIntersecting at hq
        push Not at hq
        rcases hq.2 with ⟨S, hS, T, hT, hST_empty⟩
        have hST_disj : Disjoint S T := Finset.disjoint_iff_inter_eq_empty.mpr hST_empty
        rw [mem_commonLink] at hS hT
        have huS_sub : insert q.1 S ⊆ Finset.univ \ Forb :=
          (mem_powersetCard.mp (mem_filter.mp hS.2.2.1).1).1
        have hvS_sub : insert q.2 S ⊆ Finset.univ \ Forb :=
          (mem_powersetCard.mp (mem_filter.mp hS.2.2.2).1).1
        have huT_sub : insert q.1 T ⊆ Finset.univ \ Forb :=
          (mem_powersetCard.mp (mem_filter.mp hT.2.2.1).1).1
        have hu_not : q.1 ∉ Forb := (Finset.mem_sdiff.mp (huS_sub (mem_insert_self _ _))).2
        have hv_not : q.2 ∉ Forb := (Finset.mem_sdiff.mp (hvS_sub (mem_insert_self _ _))).2
        have hS_disj : Disjoint S Forb := by
          rw [Finset.disjoint_left]
          intro w hw
          exact (Finset.mem_sdiff.mp (huS_sub (mem_insert_of_mem hw))).2
        have hT_disj : Disjoint T Forb := by
          rw [Finset.disjoint_left]
          intro w hw
          exact (Finset.mem_sdiff.mp (huT_sub (mem_insert_of_mem hw))).2
        let S₁ := Kx ∪ S
        let S₂ := Ky ∪ T
        have hS₁_link : S₁ ∈ commonLink G q.1 q.2 := by
          rw [mem_commonLink]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [S₁, mem_union, not_or]
            exact ⟨fun h => hu_not (hKx_sub_Forb h), hS.1⟩
          · simp only [S₁, mem_union, not_or]
            exact ⟨fun h => hv_not (hKx_sub_Forb h), hS.2.1⟩
          · rw [← Finset.union_insert]; exact (mem_filter.mp hS.2.2.1).2.1
          · rw [← Finset.union_insert]; exact (mem_filter.mp hS.2.2.2).2.1
        have hS₂_link : S₂ ∈ commonLink G q.1 q.2 := by
          rw [mem_commonLink]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [S₂, mem_union, not_or]
            exact ⟨fun h => hu_not (hKy_sub_Forb h), hT.1⟩
          · simp only [S₂, mem_union, not_or]
            exact ⟨fun h => hv_not (hKy_sub_Forb h), hT.2.1⟩
          · rw [← Finset.union_insert]; exact (mem_filter.mp hT.2.2.1).2.2
          · rw [← Finset.union_insert]; exact (mem_filter.mp hT.2.2.2).2.2
        have hinter : S₁ ∩ S₂ ⊆ ({a, b} : Finset (Fin n)) := by
          intro w hw
          simp only [S₁, S₂, mem_inter, mem_union] at hw
          rcases hw.1 with hwKx | hwS
          · rcases hw.2 with hwKy | hwT
            · simp only [Kx, Ky, mem_insert, mem_singleton] at hwKx hwKy ⊢
              rcases hwKx with rfl | rfl | rfl
              · rcases hwKy with h | h | h
                · exact (hxy h).elim
                · exact (ha1 h.symm).elim
                · exact (hb1 h.symm).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            · exact (Finset.disjoint_left.mp hT_disj hwT (hKx_sub_Forb hwKx)).elim
          · rcases hw.2 with hwKy | hwT
            · exact (Finset.disjoint_left.mp hS_disj hwS (hKy_sub_Forb hwKy)).elim
            · exact (Finset.disjoint_left.mp hST_disj hwS hwT).elim
        exact hroots_inter q hq.1 S₁ hS₁_link S₂ hS₂_link a b hinter
      exact hc4_lb.trans (by exact_mod_cast Finset.card_le_card hBad_sub)
  have hunion_le :
      ((ordPairs n).filter (fun q => a ∈ roots q ∨ b ∈ roots q)).card ≤
        rootDeg a + rootDeg b := by
    have hsub : (ordPairs n).filter (fun q => a ∈ roots q ∨ b ∈ roots q) ⊆
        (ordPairs n).filter (fun q => a ∈ roots q) ∪
        (ordPairs n).filter (fun q => b ∈ roots q) := by
      intro q hq
      simp only [mem_filter, mem_union] at hq ⊢
      rcases hq.2 with ha | hb
      · exact Or.inl ⟨hq.1, ha⟩
      · exact Or.inr ⟨hq.1, hb⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsum_ab : (0.2 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤ (rootDeg a : ℝ) + (rootDeg b : ℝ) :=
    hhit_lb.trans (by exact_mod_cast hunion_le)
  by_cases ha : (0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤ (rootDeg a : ℝ)
  · exact Or.inl ha
  · exact Or.inr (by linarith)

/-- Claim `clm:No-P2`: `|P₂(G)| < 100 * n^(1 + 5δ)`. -/
lemma claim_No_P2 {n r : ℕ} (hr : 4 ≤ r) (hn1 : 1 ≤ n) (δ : ℝ)
    {G : Finset (Finset (Fin n))} (hGU : G.IsUniform r)
    (hGmin : ∀ G' ⊆ G, ∀ S ⊆ ordPairs n, S.Nonempty →
      (∀ p ∈ S, covCap G' p.1 p.2 < covCap G p.1 p.2) →
      (S.card : ℝ) * (n : ℝ) ^ ((r : ℝ) - 3 - δ) < ((G \ G').card : ℝ))
    (roots : Fin n × Fin n → Finset (Fin n))
    (heavy : Finset (Fin n)) (hheavy_card : (heavy.card : ℝ) ≤ 15 * (n : ℝ) ^ (2 * δ))
    (hP2_desc : ∀ p ∈ ordPairs n, covCap G p.1 p.2 = 2 →
      ∃ a b c : Fin n,
        roots p = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        a ≠ p.1 ∧ a ≠ p.2 ∧ b ≠ p.1 ∧ b ≠ p.2 ∧ c ≠ p.1 ∧ c ≠ p.2 ∧
        ∀ S ∈ commonLink G p.1 p.2, 2 ≤ (S ∩ ({a, b, c} : Finset (Fin n))).card)
    (htwo_heavy : ∀ p ∈ ordPairs n, covCap G p.1 p.2 = 2 →
      ∃ a b : Fin n, a < b ∧ a ∈ heavy ∧ b ∈ heavy ∧ a ∈ roots p ∧ b ∈ roots p) :
    (((ordPairs n).filter (fun p => covCap G p.1 p.2 = 2)).card : ℝ) <
      100 * (n : ℝ) ^ (1 + 5 * δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
  let P2 := (ordPairs n).filter (fun p => covCap G p.1 p.2 = 2)
  by_contra hge
  push Not at hge
  -- First averaging: pick `x` appearing in at least `2 * |P2| / n` pairs of `P2`
  let degP2 : Fin n → ℕ := fun x => (Finset.univ.filter (fun y : Fin n => x ≠ y ∧ covCap G x y = 2)).card
  have hsum_degP2 : ∑ x : Fin n, degP2 x = 2 * P2.card := by
    have hsym := sum_offDiag_eq_two_mul_sum_ordPairs
      (n := n) (fun x y => if covCap G x y = 2 then (1 : ℕ) else 0)
      (fun x y => by rw [covCap_comm])
    have hRHS : ∑ p ∈ ordPairs n, (if covCap G p.1 p.2 = 2 then (1 : ℕ) else 0) = P2.card := by
      rw [← Finset.card_filter]
    rw [hRHS] at hsym
    rw [← hsym]
    have hLHS : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (if covCap G p.1 p.2 = 2 then (1 : ℕ) else 0) =
        ∑ x : Fin n, ∑ y : Fin n, (if x ≠ y ∧ covCap G x y = 2 then (1 : ℕ) else 0) := by
      rw [← Finset.sum_product']
      have h1 : ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (if p.1 ≠ p.2 ∧ covCap G p.1 p.2 = 2 then (1 : ℕ) else 0) =
          ∑ p ∈ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p => p.1 ≠ p.2),
          (if covCap G p.1 p.2 = 2 then (1 : ℕ) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hne : p.1 ≠ p.2 <;> simp [hne]
      rw [h1]
      congr 1
      ext p
      simp [mem_offDiag]
    rw [hLHS]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [degP2]
    rw [Finset.card_filter]
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨x, -, hx_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) degP2 hne_univ
  have hx_nat : 2 * P2.card ≤ n * degP2 x := by
    calc
      2 * P2.card = ∑ v : Fin n, degP2 v := hsum_degP2.symm
      _ ≤ ∑ _v : Fin n, degP2 x := Finset.sum_le_sum fun v _ => hx_max v (mem_univ v)
      _ = n * degP2 x := by simp [Finset.sum_const, smul_eq_mul]
  let Y := Finset.univ.filter (fun y : Fin n => x ≠ y ∧ covCap G x y = 2)
  have hY_lb : 200 * (n : ℝ) ^ (5 * δ) ≤ (Y.card : ℝ) := by
    have hreal : (2 : ℝ) * (P2.card : ℝ) ≤ (n : ℝ) * (Y.card : ℝ) := by exact_mod_cast hx_nat
    have hpow : (n : ℝ) ^ (1 + 5 * δ) = (n : ℝ) * (n : ℝ) ^ (5 * δ) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    have : (200 * (n : ℝ) ^ (5 * δ)) * (n : ℝ) ≤ (Y.card : ℝ) * (n : ℝ) := by
      rw [hpow] at hge
      linarith
    exact le_of_mul_le_mul_right this hn_pos
  -- Second averaging: pick heavy pair `(a, b)` with `a < b`
  let Hpairs := (ordPairs n).filter (fun q => q.1 ∈ heavy ∧ q.2 ∈ heavy)
  let mkPair : Fin n → Fin n × Fin n := fun y => if x < y then (x, y) else (y, x)
  have hmkPair_mem : ∀ y ∈ Y, mkPair y ∈ ordPairs n ∧ covCap G (mkPair y).1 (mkPair y).2 = 2 := by
    intro y hy
    have hym := (mem_filter.mp hy).2
    dsimp only [mkPair]
    split_ifs with hlt
    · exact ⟨mem_ordPairs.mpr hlt, hym.2⟩
    · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hym.1.symm
      exact ⟨mem_ordPairs.mpr hgt, by rw [covCap_comm]; exact hym.2⟩
  have hY_cov : Y ⊆ Hpairs.biUnion
      (fun q => Y.filter (fun y => q.1 ∈ roots (mkPair y) ∧ q.2 ∈ roots (mkPair y))) := by
    intro y hy
    rcases hmkPair_mem y hy with ⟨hmem, h2⟩
    obtain ⟨a, b, hab, haH, hbH, haR, hbR⟩ := htwo_heavy (mkPair y) hmem h2
    exact mem_biUnion.mpr ⟨(a, b), mem_filter.mpr ⟨mem_ordPairs.mpr hab, haH, hbH⟩,
      mem_filter.mpr ⟨hy, haR, hbR⟩⟩
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (by positivity) hY_lb
    exact_mod_cast hpos)
  have hHpairs_ne : Hpairs.Nonempty := by
    rcases hY_ne with ⟨y₀, hy₀⟩
    rcases mem_biUnion.mp (hY_cov hy₀) with ⟨q, hq, -⟩
    exact ⟨q, hq⟩
  let fiberCard : Fin n × Fin n → ℕ :=
    fun q => (Y.filter (fun y => q.1 ∈ roots (mkPair y) ∧ q.2 ∈ roots (mkPair y))).card
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := Finset.exists_max_image Hpairs fiberCard hHpairs_ne
  have hY_le_mul : Y.card ≤ Hpairs.card * fiberCard q₀ := by
    calc
      Y.card ≤ (Hpairs.biUnion
          (fun q => Y.filter (fun y => q.1 ∈ roots (mkPair y) ∧ q.2 ∈ roots (mkPair y)))).card :=
        Finset.card_le_card hY_cov
      _ ≤ ∑ q ∈ Hpairs, fiberCard q := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Hpairs, fiberCard q₀ := Finset.sum_le_sum fun q hq => hq₀_max q hq
      _ = Hpairs.card * fiberCard q₀ := by rw [Finset.sum_const, smul_eq_mul]
  have hHpairs_ub : (Hpairs.card : ℝ) ≤ (225 / 2 : ℝ) * (n : ℝ) ^ (4 * δ) := by
    have h2H : 2 * Hpairs.card ≤ heavy.card ^ 2 := by
      rw [two_mul_card_ordPairs_subset heavy, Finset.offDiag_card, sq]
      exact Nat.sub_le _ _
    have h2H_real : (2 : ℝ) * (Hpairs.card : ℝ) ≤ (heavy.card : ℝ) ^ 2 := by exact_mod_cast h2H
    have hheavy_sq : (heavy.card : ℝ) ^ 2 ≤ 225 * (n : ℝ) ^ (4 * δ) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hheavy_card 2
      have hpow : ((n : ℝ) ^ (2 * δ)) ^ 2 = (n : ℝ) ^ (4 * δ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (2 * δ)) 2, ← Real.rpow_mul hn_nn]
        congr 1; push_cast; ring
      nlinarith [show (15 * (n : ℝ) ^ (2 * δ)) ^ 2 = 225 * ((n : ℝ) ^ (2 * δ)) ^ 2 by ring]
    linarith
  set a := q₀.1
  set b := q₀.2
  have hab : a ≠ b := ne_of_lt (mem_ordPairs.mp (mem_filter.mp hq₀_mem).1)
  let Y' := Y.filter (fun y => a ∈ roots (mkPair y) ∧ b ∈ roots (mkPair y))
  have hY'_lb : (n : ℝ) ^ δ < (Y'.card : ℝ) := by
    have hreal : (Y.card : ℝ) ≤ (Hpairs.card : ℝ) * (Y'.card : ℝ) := by exact_mod_cast hY_le_mul
    have hpow : (n : ℝ) ^ (5 * δ) = (n : ℝ) ^ (4 * δ) * (n : ℝ) ^ δ := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    have hpow4_pos : (0 : ℝ) < (n : ℝ) ^ (4 * δ) := Real.rpow_pos_of_pos hn_pos _
    have hpowd_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos _
    have hprod : (225 / 2 : ℝ) * (n : ℝ) ^ (4 * δ) * (n : ℝ) ^ δ < 200 * (n : ℝ) ^ (5 * δ) := by
      rw [hpow]
      have : (0 : ℝ) < (n : ℝ) ^ (4 * δ) * (n : ℝ) ^ δ := mul_pos hpow4_pos hpowd_pos
      linarith
    have h1 : (Hpairs.card : ℝ) * (Y'.card : ℝ) ≤
        (225 / 2 : ℝ) * (n : ℝ) ^ (4 * δ) * (Y'.card : ℝ) :=
      mul_le_mul_of_nonneg_right hHpairs_ub (Nat.cast_nonneg _)
    have h2 : (225 / 2 : ℝ) * (n : ℝ) ^ (4 * δ) * (n : ℝ) ^ δ <
        (225 / 2 : ℝ) * (n : ℝ) ^ (4 * δ) * (Y'.card : ℝ) := by linarith
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  have hY'_ne : Y'.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (Y'.card : ℝ) := lt_trans (Real.rpow_pos_of_pos hn_pos _) hY'_lb
    exact_mod_cast this)
  have hxab : x ≠ a ∧ x ≠ b := by
    rcases hY'_ne with ⟨y₀, hy₀⟩
    have hy₀m := mem_filter.mp hy₀
    rcases hmkPair_mem y₀ hy₀m.1 with ⟨hmem, h2⟩
    obtain ⟨u, v, w, hReq, -, -, -, hu1, hu2, hv1, hv2, hw1, hw2, -⟩ :=
      hP2_desc (mkPair y₀) hmem h2
    have hx_eq : x = (mkPair y₀).1 ∨ x = (mkPair y₀).2 := by
      dsimp only [mkPair]; split_ifs <;> simp
    have ha_mem : a ∈ ({u, v, w} : Finset (Fin n)) := hReq ▸ hy₀m.2.1
    have hb_mem : b ∈ ({u, v, w} : Finset (Fin n)) := hReq ▸ hy₀m.2.2
    simp only [mem_insert, mem_singleton] at ha_mem hb_mem
    constructor
    · intro h; subst h
      rcases hx_eq with hx1 | hx2
      · rcases ha_mem with rfl | rfl | rfl <;> [exact hu1 hx1; exact hv1 hx1; exact hw1 hx1]
      · rcases ha_mem with rfl | rfl | rfl <;> [exact hu2 hx2; exact hv2 hx2; exact hw2 hx2]
    · intro h; subst h
      rcases hx_eq with hx1 | hx2
      · rcases hb_mem with rfl | rfl | rfl <;> [exact hu1 hx1; exact hv1 hx1; exact hw1 hx1]
      · rcases hb_mem with rfl | rfl | rfl <;> [exact hu2 hx2; exact hv2 hx2; exact hw2 hx2]
  -- Delete all edges containing `{x, a, b}`
  let G' := G.filter (fun e => ¬ ({x, a, b} : Finset (Fin n)) ⊆ e)
  have hG'sub : G' ⊆ G := Finset.filter_subset _ _
  have hdel_ub : (G \ G').card ≤ n ^ (r - 3) := by
    have hcard3 : ({x, a, b} : Finset (Fin n)).card = 3 := by
      rw [card_insert_of_notMem, card_pair hab]
      simp [hxab.1, hxab.2]
    have heq : G \ G' = G.filter (fun e => ({x, a, b} : Finset (Fin n)) ⊆ e) := by
      ext e
      simp only [G', Finset.mem_sdiff, mem_filter]
      tauto
    rw [heq]
    simpa [hcard3] using card_filter_superset_le_pow hGU {x, a, b} (by omega)
  let Spairs := Y'.image mkPair
  have hSpairs_sub : Spairs ⊆ ordPairs n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    exact (hmkPair_mem y (mem_filter.mp hy).1).1
  have hSpairs_card : Spairs.card = Y'.card := by
    refine Finset.card_image_of_injOn ?_
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 : x ≠ y₁ := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hy₁)).1).2.1
    have h2 : x ≠ y₂ := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hy₂)).1).2.1
    dsimp only [mkPair] at heq
    split_ifs at heq with hlt1 hlt2 hlt2
    · exact (Prod.mk.inj heq).2
    · exact (h2 (Prod.mk.inj heq).1).elim
    · exact (h1 (Prod.mk.inj heq).1.symm).elim
    · exact (Prod.mk.inj heq).1
  have hSpairs_strict : ∀ p ∈ Spairs, covCap G' p.1 p.2 < covCap G p.1 p.2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    have hym := mem_filter.mp hy
    rcases hmkPair_mem y hym.1 with ⟨hmem, h2⟩
    obtain ⟨u, v, w, hReq, huv, huw, hvw, -, -, -, -, -, -, htrip⟩ :=
      hP2_desc (mkPair y) hmem h2
    have hRcard : (roots (mkPair y)).card = 3 := by
      rw [hReq, card_insert_of_notMem, card_pair hvw]
      simp [huv, huw]
    have ha_in : a ∈ roots (mkPair y) := hym.2.1
    have hb_in : b ∈ roots (mkPair y) := hym.2.2
    have hrem_card : (((roots (mkPair y)).erase a).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb_in⟩),
        Finset.card_erase_of_mem ha_in, hRcard]
    rcases Finset.card_eq_one.mp hrem_card with ⟨c, hc_eq⟩
    have hR_eq_abc : roots (mkPair y) = {a, b, c} := by
      ext z
      constructor
      · intro hz
        by_cases hza : z = a
        · simp [hza]
        · by_cases hzb : z = b
          · simp [hzb]
          · have : z ∈ ((roots (mkPair y)).erase a).erase b :=
              mem_erase.mpr ⟨hzb, mem_erase.mpr ⟨hza, hz⟩⟩
            rw [hc_eq, mem_singleton] at this
            simp [this]
      · intro hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha_in
        · exact hb_in
        · have : z ∈ ((roots (mkPair y)).erase a).erase b := hc_eq ▸ mem_singleton_self z
          exact mem_of_mem_erase (mem_of_mem_erase this)
    have hstar' : IsStar (commonLink G' (mkPair y).1 (mkPair y).2) := by
      right
      refine ⟨c, fun S hS => ?_⟩
      by_contra hcS
      have hS_G : S ∈ commonLink G (mkPair y).1 (mkPair y).2 :=
        commonLink_mono hG'sub _ _ hS
      have h2S : 2 ≤ (S ∩ ({a, b, c} : Finset (Fin n))).card := by
        have := htrip S hS_G
        rwa [← hReq, hR_eq_abc] at this
      have hab_in_S : a ∈ S ∧ b ∈ S := by
        have hsub : S ∩ {a, b, c} ⊆ {a, b} := by
          intro z hz
          simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
          rcases hz.2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hcS hz.1).elim
        have heq : S ∩ {a, b, c} = {a, b} := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hab]; exact h2S)
        exact ⟨(mem_inter.mp (heq ▸ (by simp : a ∈ ({a, b} : Finset (Fin n))))).1,
               (mem_inter.mp (heq ▸ (by simp : b ∈ ({a, b} : Finset (Fin n))))).1⟩
      have hxS_G' : insert x S ∈ G' := by
        have hSm := mem_commonLink.mp hS
        dsimp only [mkPair] at hSm
        split_ifs at hSm
        · exact hSm.2.2.1
        · exact hSm.2.2.2
      have hnot_sub := (mem_filter.mp hxS_G').2
      apply hnot_sub
      intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hab_in_S.1
      · exact Or.inr hab_in_S.2
    have hle1 := covCap_le_one_iff.mpr hstar'
    omega
  have hlb := hGmin G' hG'sub Spairs hSpairs_sub (hY'_ne.image _) hSpairs_strict
  rw [hSpairs_card] at hlb
  have hpow : (n : ℝ) ^ δ * (n : ℝ) ^ ((r : ℝ) - 3 - δ) = (n : ℝ) ^ (r - 3) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) (r - 3)]
    congr 1
    rw [Nat.cast_sub (by omega)]; norm_num
  have hpow_pos : 0 < (n : ℝ) ^ ((r : ℝ) - 3 - δ) := Real.rpow_pos_of_pos hn_pos _
  have hdel_real : ((G \ G').card : ℝ) ≤ (n : ℝ) ^ (r - 3) := by exact_mod_cast hdel_ub
  have hstrict_lb : (n : ℝ) ^ (r - 3) < ((G \ G').card : ℝ) := by
    have := mul_lt_mul_of_pos_right hY'_lb hpow_pos
    linarith
  linarith

/- ### Section 6: Main Local Starification Theorems -/

/-- Local starification for any fixed `0 < δ < 1 / 6`. -/
theorem local_starification_delta (r : ℕ) (hr : 4 ≤ r) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 6) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ F : Finset (Finset (Fin n)), F.IsUniform r → ¬ F.HasRepeatedDisjointUnion →
        ∃ G ⊆ F,
          (F.card : ℝ) - 4 * (n : ℝ) ^ ((r : ℝ) - 1 - δ) ≤ (G.card : ℝ) ∧
          ∀ x y : Fin n, x ≠ y → IsStar (commonLink G x y) := by
  have hN1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hN_P3 : ∀ᶠ n : ℕ in Filter.atTop,
      ((r - 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ (1 - δ) :=
    eventually_le_rpow_nat (((r - 1 : ℕ) : ℝ) ^ 3) (1 - δ) (by linarith)
  have hN_r4 : ∀ᶠ n : ℕ in Filter.atTop, (5 : ℝ) ≤ (n : ℝ) ^ (1 - δ) :=
    eventually_le_rpow_nat 5 (1 - δ) (by linarith)
  have hN_del : ∀ᶠ n : ℕ in Filter.atTop, (300 : ℝ) ≤ (n : ℝ) ^ (1 - 6 * δ) :=
    eventually_le_rpow_nat 300 (1 - 6 * δ) (by linarith)
  have hN_c4 : ∀ᶠ n : ℕ in Filter.atTop,
      5 ≤ r →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform (r - 3) →
        (n : ℝ) ^ (((r - 3 : ℕ) : ℝ) - δ) ≤ (H.card : ℝ) →
        (0.2 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤
          (((ordPairs n).filter (fun p : Fin n × Fin n => ¬ IsIntersecting (commonLink H p.1 p.2))).card : ℝ) := by
    by_cases hr5 : 5 ≤ r
    · filter_upwards [counting_non_intersecting_pairs (r - 3) (by omega) δ hδ0.le (by linarith)] with n hn _
      exact hn
    · exact Filter.Eventually.of_forall fun _ h => (hr5 h).elim
  filter_upwards [hN1, hN_P3, hN_r4, hN_del, hN_c4] with n hn1 hnP3 hnr4 hndel hnc4 F hFU hFfree
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
  -- Choose minimal subgraph `G ⊆ F`
  obtain ⟨G, hGsubF, hGcard, hGmin⟩ := exists_minimal_subgraph (r := r) hn1 δ F
  have hGU : G.IsUniform r := isUniform_mono hGsubF hFU
  have hGfree : ¬ G.HasRepeatedDisjointUnion := not_hasRepeatedDisjointUnion_mono hGsubF hFfree
  have hGmin1 : ∀ G' ⊆ G, ∀ p ∈ ordPairs n,
      covCap G' p.1 p.2 < covCap G p.1 p.2 →
      (n : ℝ) ^ ((r : ℝ) - 3 - δ) < ((G \ G').card : ℝ) := by
    intro G' hG' p hp hlt
    have := hGmin G' hG' {p} (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_nonempty p)
      (by simpa using hlt)
    simpa using this
  -- Claim `clm:P3`
  have hNoP3 : ∀ p ∈ ordPairs n, covCap G p.1 p.2 ≤ 2 :=
    claim_no_P3 hr hn1 δ hnP3 hGU hGfree hGmin1
  -- Assign root set `roots p` of size ≤ 3 to every `p ∈ ordPairs n`
  have hroots_exists : ∀ p : Fin n × Fin n,
      ∃ R : Finset (Fin n),
        R.card ≤ 3 ∧
        (p ∈ ordPairs n →
          (∀ S₁ ∈ commonLink G p.1 p.2, ∀ S₂ ∈ commonLink G p.1 p.2, ∀ u v : Fin n,
            S₁ ∩ S₂ ⊆ ({u, v} : Finset (Fin n)) → u ∈ R ∨ v ∈ R) ∧
          (covCap G p.1 p.2 = 2 →
            ∃ a b c : Fin n,
              R = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              a ≠ p.1 ∧ a ≠ p.2 ∧ b ≠ p.1 ∧ b ≠ p.2 ∧ c ≠ p.1 ∧ c ≠ p.2 ∧
              ∀ S ∈ commonLink G p.1 p.2, 2 ≤ (S ∩ ({a, b, c} : Finset (Fin n))).card)) := by
    intro p
    by_cases hp : p ∈ ordPairs n
    · have hle2 := hNoP3 p hp
      by_cases h0 : covCap G p.1 p.2 = 0
      · refine ⟨∅, by simp, fun _ => ⟨?_, fun h2 => by omega⟩⟩
        intro S₁ hS₁
        rw [covCap_eq_zero_iff.mp h0] at hS₁
        simp at hS₁
      · by_cases h1 : covCap G p.1 p.2 = 1
        · have hstar : IsStar (commonLink G p.1 p.2) := covCap_le_one_iff.mp (by omega)
          have hne : commonLink G p.1 p.2 ≠ ∅ := fun h => h0 (covCap_eq_zero_iff.mpr h)
          rcases hstar with hE | ⟨w, hw⟩
          · exact (hne hE).elim
          · refine ⟨{w}, by simp, fun _ => ⟨?_, fun h2 => by omega⟩⟩
            intro S₁ hS₁ S₂ hS₂ u v hinter
            exact mem_roots_of_inter_subset_pair hinter (Or.inl ⟨w, rfl, hw S₁ hS₁, hw S₂ hS₂⟩)
        · have h2 : covCap G p.1 p.2 = 2 := by omega
          obtain ⟨a, b, c, hab, hac, hbc, ha1, ha2, hb1, hb2, hc1, hc2, htrip, -⟩ :=
            claim_P2_roots hr hn1 δ hnP3 hGU hGfree hGmin1 hp h2
          have hRcard : ({a, b, c} : Finset (Fin n)).card ≤ 3 := by
            calc
              ({a, b, c} : Finset (Fin n)).card ≤ ({b, c} : Finset (Fin n)).card + 1 :=
                Finset.card_insert_le _ _
              _ ≤ 3 := by rw [Finset.card_pair hbc]
          refine ⟨{a, b, c}, hRcard, fun _ => ⟨?_, fun _ =>
            ⟨a, b, c, rfl, hab, hac, hbc, ha1, ha2, hb1, hb2, hc1, hc2, htrip⟩⟩⟩
          intro S₁ hS₁ S₂ hS₂ u v hinter
          exact mem_roots_of_inter_subset_pair hinter
            (Or.inr ⟨hRcard, htrip S₁ hS₁, htrip S₂ hS₂⟩)
    · exact ⟨∅, by simp, fun h => (hp h).elim⟩
  choose roots hroots_card hroots_prop using hroots_exists
  -- Heavy vertices
  let heavy : Finset (Fin n) :=
    Finset.univ.filter (fun v =>
      (0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤
        (((ordPairs n).filter (fun p => v ∈ roots p)).card : ℝ))
  have hheavy_card : (heavy.card : ℝ) ≤ 15 * (n : ℝ) ^ (2 * δ) :=
    card_heavy_le hn1 δ roots hroots_card
  -- Claim `clm:two-heavy`
  have htwo_heavy : ∀ p ∈ ordPairs n, covCap G p.1 p.2 = 2 →
      ∃ a b : Fin n, a < b ∧ a ∈ heavy ∧ b ∈ heavy ∧ a ∈ roots p ∧ b ∈ roots p := by
    intro p hp h2
    obtain ⟨a, b, c, hReq, hab, hac, hbc, ha1, -, hb1, -, hc1, -, htrip⟩ :=
      (hroots_prop p hp).2 h2
    have hroots_inter : ∀ q ∈ ordPairs n, ∀ S₁ ∈ commonLink G q.1 q.2, ∀ S₂ ∈ commonLink G q.1 q.2,
        ∀ u v : Fin n, S₁ ∩ S₂ ⊆ ({u, v} : Finset (Fin n)) → u ∈ roots q ∨ v ∈ roots q :=
      fun q hq => (hroots_prop q hq).1
    have h1 := claim_pair_has_heavy hr hn1 δ hnr4 hnc4 hGU hGmin1 roots hroots_inter hp h2 hab ha1 hb1 htrip
    have h2' := claim_pair_has_heavy hr hn1 δ hnr4 hnc4 hGU hGmin1 roots hroots_inter hp h2 hac ha1 hc1
      (fun S hS => by
        have heq : ({a, c, b} : Finset (Fin n)) = {a, b, c} := by rw [Finset.pair_comm c b]
        rw [heq]; exact htrip S hS)
    have h3 := claim_pair_has_heavy hr hn1 δ hnr4 hnc4 hGU hGmin1 roots hroots_inter hp h2 hbc hb1 hc1
      (fun S hS => by
        have heq : ({b, c, a} : Finset (Fin n)) = {a, b, c} := by
          rw [Finset.insert_comm b c, Finset.pair_comm b a, Finset.insert_comm c a, Finset.pair_comm c b]
        rw [heq]; exact htrip S hS)
    have hmk : ∀ u v : Fin n, u ≠ v → u ∈ heavy → v ∈ heavy → u ∈ roots p → v ∈ roots p →
        ∃ x y : Fin n, x < y ∧ x ∈ heavy ∧ y ∈ heavy ∧ x ∈ roots p ∧ y ∈ roots p := by
      intro u v huv hu hv hur hvr
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨u, v, hlt, hu, hv, hur, hvr⟩
      · exact ⟨v, u, hgt, hv, hu, hvr, hur⟩
    have haR : a ∈ roots p := by rw [hReq]; simp
    have hbR : b ∈ roots p := by rw [hReq]; simp
    have hcR : c ∈ roots p := by rw [hReq]; simp
    have hmemH : ∀ u : Fin n,
        (0.1 : ℝ) * (n : ℝ) ^ (2 - 2 * δ) ≤ (((ordPairs n).filter (fun q => u ∈ roots q)).card : ℝ) →
        u ∈ heavy := fun u hu => mem_filter.mpr ⟨mem_univ _, hu⟩
    rcases h1 with haH | hbH
    · rcases h3 with hbH | hcH
      · exact hmk a b hab (hmemH a haH) (hmemH b hbH) haR hbR
      · exact hmk a c hac (hmemH a haH) (hmemH c hcH) haR hcR
    · rcases h2' with haH | hcH
      · exact hmk a b hab (hmemH a haH) (hmemH b hbH) haR hbR
      · exact hmk b c hbc (hmemH b hbH) (hmemH c hcH) hbR hcR
  -- Claim `clm:No-P2`
  let P2 := (ordPairs n).filter (fun p => covCap G p.1 p.2 = 2)
  have hP2_ub : (P2.card : ℝ) < 100 * (n : ℝ) ^ (1 + 5 * δ) :=
    claim_No_P2 hr hn1 δ hGU hGmin roots heavy hheavy_card
      (fun p hp h2 => (hroots_prop p hp).2 h2) htwo_heavy
  -- Final deletion of all edges arising from `P2`
  let delEdges := P2.biUnion (fun p => (commonLink G p.1 p.2).image (insert p.1))
  let Gfinal := G \ delEdges
  refine ⟨Gfinal, Finset.sdiff_subset.trans hGsubF, ?_, ?_⟩
  · have hdel_nat : delEdges.card ≤ P2.card * (3 * n ^ (r - 3)) := by
      calc
        delEdges.card ≤ ∑ p ∈ P2, ((commonLink G p.1 p.2).image (insert p.1)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P2, (commonLink G p.1 p.2).card :=
          Finset.sum_le_sum fun p _ => Finset.card_image_le
        _ ≤ ∑ _p ∈ P2, (3 * n ^ (r - 3)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpm := mem_filter.mp hp
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hcard⟩ :=
            claim_P2_roots hr hn1 δ hnP3 hGU hGfree hGmin1 hpm.1 hpm.2
          exact hcard
        _ = P2.card * (3 * n ^ (r - 3)) := by rw [Finset.sum_const, smul_eq_mul]
    have hdel_real : (delEdges.card : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) - 1 - δ) := by
      have h1 : (delEdges.card : ℝ) ≤ (P2.card : ℝ) * (3 * (n : ℝ) ^ (r - 3)) := by
        exact_mod_cast hdel_nat
      have h2 : (P2.card : ℝ) * (3 * (n : ℝ) ^ (r - 3)) ≤
          (100 * (n : ℝ) ^ (1 + 5 * δ)) * (3 * (n : ℝ) ^ (r - 3)) :=
        mul_le_mul_of_nonneg_right hP2_ub.le (by positivity)
      have h3 : (100 * (n : ℝ) ^ (1 + 5 * δ)) * (3 * (n : ℝ) ^ (r - 3)) =
          300 * (n : ℝ) ^ ((r : ℝ) - 2 + 5 * δ) := by
        have hpow : (n : ℝ) ^ (1 + 5 * δ) * (n : ℝ) ^ (r - 3) =
            (n : ℝ) ^ ((r : ℝ) - 2 + 5 * δ) := by
          rw [← Real.rpow_natCast (n : ℝ) (r - 3), ← Real.rpow_add hn_pos]
          congr 1
          rw [Nat.cast_sub (by omega)]; norm_num; ring
        calc
          (100 * (n : ℝ) ^ (1 + 5 * δ)) * (3 * (n : ℝ) ^ (r - 3))
              = 300 * ((n : ℝ) ^ (1 + 5 * δ) * (n : ℝ) ^ (r - 3)) := by ring
          _ = 300 * (n : ℝ) ^ ((r : ℝ) - 2 + 5 * δ) := by rw [hpow]
      have h4 : 300 * (n : ℝ) ^ ((r : ℝ) - 2 + 5 * δ) ≤ (n : ℝ) ^ ((r : ℝ) - 1 - δ) := by
        have hpow : (n : ℝ) ^ ((r : ℝ) - 1 - δ) =
            (n : ℝ) ^ (1 - 6 * δ) * (n : ℝ) ^ ((r : ℝ) - 2 + 5 * δ) := by
          rw [← Real.rpow_add hn_pos]
          congr 1; ring
        rw [hpow]
        exact mul_le_mul_of_nonneg_right hndel (Real.rpow_nonneg hn_nn _)
      linarith
    have hcard_final : (G.card : ℝ) - (delEdges.card : ℝ) ≤ (Gfinal.card : ℝ) := by
      have hsub_le : G.card ≤ Gfinal.card + delEdges.card := by
        calc
          G.card ≤ (Gfinal ∪ delEdges).card :=
            Finset.card_le_card (fun e he => by
              by_cases hd : e ∈ delEdges
              · exact mem_union_right _ hd
              · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hd⟩))
          _ ≤ Gfinal.card + delEdges.card := Finset.card_union_le _ _
      have hreal : (G.card : ℝ) ≤ (Gfinal.card : ℝ) + (delEdges.card : ℝ) := by
        exact_mod_cast hsub_le
      linarith
    linarith
  · intro x y hxy
    have hsym : ∀ u v : Fin n, u < v → IsStar (commonLink Gfinal u v) := by
      intro u v huv
      have hp : (u, v) ∈ ordPairs n := mem_ordPairs.mpr huv
      have hle2 : covCap G u v ≤ 2 := hNoP3 (u, v) hp
      by_cases h2 : covCap G u v = 2
      · left
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        have hS_G : S ∈ commonLink G u v := commonLink_mono Finset.sdiff_subset u v hS
        have huS : insert u S ∈ Gfinal := (mem_commonLink.mp hS).2.2.1
        have hmem_del : insert u S ∈ delEdges :=
          mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨hp, h2⟩, Finset.mem_image_of_mem _ hS_G⟩
        exact (Finset.mem_sdiff.mp huS).2 hmem_del
      · have hstar_G : IsStar (commonLink G u v) := covCap_le_one_iff.mp (by omega)
        exact isStar_mono (commonLink_mono Finset.sdiff_subset u v) hstar_G
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hsym x y hlt
    · rw [commonLink_comm]
      exact hsym y x hgt

/-- Main theorem (Huang–Ma–Yang Lemma 2.1): local starification with `δ = 1/10`. -/
theorem local_starification (r : ℕ) (hr : 4 ≤ r) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ F : Finset (Finset (Fin n)), F.IsUniform r → ¬ F.HasRepeatedDisjointUnion →
        ∃ G ⊆ F,
          (F.card : ℝ) - 4 * (n : ℝ) ^ ((r : ℝ) - 1 - 1 / 10) ≤ (G.card : ℝ) ∧
          ∀ x y : Fin n, x ≠ y → IsStar (commonLink G x y) :=
  local_starification_delta r hr (1 / 10) (by norm_num) (by norm_num)

/-- Little-o corollary of `local_starification`: for any `ε > 0`, deleting at most `ε n^(r-1)` edges
makes every pair's common link a star. -/
theorem local_starification_littleo (r : ℕ) (hr : 4 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ F : Finset (Finset (Fin n)), F.IsUniform r → ¬ F.HasRepeatedDisjointUnion →
        ∃ G ⊆ F,
          (F.card : ℝ) - ε * (n : ℝ) ^ (r - 1) ≤ (G.card : ℝ) ∧
          ∀ x y : Fin n, x ≠ y → IsStar (commonLink G x y) := by
  have hN1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hNeps : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
    eventually_le_rpow_nat (4 / ε) (1 / 10) (by norm_num)
  filter_upwards [hN1, hNeps, local_starification r hr] with n hn1 hneps hloc F hU hfree
  obtain ⟨G, hGsub, hGcard, hGstar⟩ := hloc F hU hfree
  refine ⟨G, hGsub, ?_, hGstar⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (n : ℝ) ^ (r - 1) =
      (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((r : ℝ) - 1 - 1 / 10) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) (r - 1)]
    congr 1
    rw [Nat.cast_sub (by omega)]; norm_num
  have h4 : (4 : ℝ) ≤ ε * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    rwa [div_le_iff₀ hε, mul_comm] at hneps
  have hbound : 4 * (n : ℝ) ^ ((r : ℝ) - 1 - 1 / 10) ≤ ε * (n : ℝ) ^ (r - 1) := by
    rw [hpow]
    have hnn := Real.rpow_nonneg hn_pos.le ((r : ℝ) - 1 - 1 / 10)
    have := mul_le_mul_of_nonneg_right h4 hnn
    linarith
  linarith

end Erdos643LocalStar
end Mod_LocalStar

end Erdos643
