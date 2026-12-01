/-
Copyright 2026 Mira Leung.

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

public import Erdos597.Defs
import Mathlib

/-!
# Proof of Erdős Problem 597 (Disproof in ZFC)
-/

section Erdos597Helpers


open Cardinal Ordinal
open scoped Cardinal Ordinal

private abbrev TreeVertex : Type := List (ω_ 1 : Ordinal.{0}).ToType

private def treeGraph : SimpleGraph TreeVertex where
  Adj u v := ∃ x, u = x :: v ∨ v = x :: u
  symm := ⟨fun _ _ ⟨x, h⟩ => ⟨x, h.symm⟩⟩
  loopless := ⟨fun _ ⟨x, h⟩ => by
    rcases h with h | h <;> have := congr_arg List.length h <;> simp at this⟩

private lemma card_omega1_toType : #(ω_ 1 : Ordinal.{0}).ToType = ℵ_ 1 := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

private lemma card_treeVertex_le_aleph1 : #TreeVertex ≤ ℵ_ 1 := by
  calc
    #TreeVertex ≤ max ℵ₀ #(ω_ 1 : Ordinal.{0}).ToType := Cardinal.mk_list_le_max _
    _ = max ℵ₀ (ℵ_ 1) := by rw [card_omega1_toType]
    _ = ℵ_ 1 := max_eq_right (Cardinal.aleph0_le_aleph 1)

private lemma treeGraph_adj_length_tail {u v : TreeVertex} (h : treeGraph.Adj u v) :
    (u.length = v.length + 1 ∧ v = u.tail) ∨ (v.length = u.length + 1 ∧ u = v.tail) := by
  rcases h with ⟨x, rfl | rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private lemma treeGraph_cliqueFree_three : treeGraph.CliqueFree 3 := by
  intro s ⟨hclique, hcard⟩
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have h1 := treeGraph_adj_length_tail (hclique (by simp) (by simp) hab)
  have h2 := treeGraph_adj_length_tail (hclique (by simp) (by simp) hac)
  have h3 := treeGraph_adj_length_tail (hclique (by simp) (by simp) hbc)
  omega

private lemma treeGraph_cliqueFree_four : treeGraph.CliqueFree 4 :=
  treeGraph_cliqueFree_three.mono (by norm_num)

private lemma treeGraph_no_K_omega_omega :
    ¬ ∃ A B : Set TreeVertex, Disjoint A B ∧ A.Infinite ∧ B.Infinite ∧
      ∀ a ∈ A, ∀ b ∈ B, treeGraph.Adj a b := by
  rintro ⟨A, B, _, hA, hB, hadj⟩
  obtain ⟨a₁, ha₁⟩ := hA.nonempty
  obtain ⟨a₂, ha₂, ha₂₁⟩ := (hA.sdiff (Set.finite_singleton a₁)).nonempty
  have ha : a₁ ≠ a₂ := fun h => ha₂₁ (h ▸ Set.mem_singleton a₁)
  obtain ⟨b₁, hb₁⟩ := hB.nonempty
  obtain ⟨b₂, hb₂, hb₂₁⟩ := (hB.sdiff (Set.finite_singleton b₁)).nonempty
  have hb : b₁ ≠ b₂ := fun h => hb₂₁ (h ▸ Set.mem_singleton b₁)
  have h11 := treeGraph_adj_length_tail (hadj a₁ ha₁ b₁ hb₁)
  have h12 := treeGraph_adj_length_tail (hadj a₁ ha₁ b₂ hb₂)
  have h21 := treeGraph_adj_length_tail (hadj a₂ ha₂ b₁ hb₁)
  have h22 := treeGraph_adj_length_tail (hadj a₂ ha₂ b₂ hb₂)
  rcases h11 with ⟨hl11, ht11⟩ | ⟨hl11, ht11⟩ <;>
    rcases h12 with ⟨hl12, ht12⟩ | ⟨hl12, ht12⟩ <;>
    rcases h21 with ⟨hl21, ht21⟩ | ⟨hl21, ht21⟩ <;>
    rcases h22 with ⟨hl22, ht22⟩ | ⟨hl22, ht22⟩
  all_goals first
    | omega
    | exact ha (ht11.trans ht21.symm)
    | exact ha (ht12.trans ht22.symm)
    | exact hb (ht11.trans ht12.symm)
    | exact hb (ht21.trans ht22.symm)

private def gStar :
    SimpleGraph ((ω_ 1 : Ordinal.{0}).ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType) where
  Adj p q :=
    let (a, b) := ofLex p
    let (r, s) := ofLex q
    (a < r ∧ r < s ∧ s < b) ∨ (r < a ∧ a < b ∧ b < s)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact lt_irrefl _ h⟩

private noncomputable def omega1_sq_orderIso :
    ((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType ≃o
      (ω_ 1 : Ordinal.{0}).ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType := by
  have h : typeLT ((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType =
      typeLT ((ω_ 1 : Ordinal.{0}).ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType) := by
    change type (LT.lt : ((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType → _ → Prop) =
      type (Prod.Lex (LT.lt : (ω_ 1 : Ordinal.{0}).ToType → _ → Prop) LT.lt)
    rw [type_prod_lex]
    change typeLT ((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType =
      (typeLT (ω_ 1 : Ordinal.{0}).ToType) * (typeLT (ω_ 1 : Ordinal.{0}).ToType)
    rw [type_toType, type_toType, pow_two]
  exact OrderIso.ofRelIsoLT (Classical.choice (type_eq.mp h))

private lemma countable_Iio_omega1 (x : (ω_ 1 : Ordinal.{0}).ToType) : (Set.Iio x).Countable := by
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
  have hlt : typein (LT.lt : (ω_ 1 : Ordinal.{0}).ToType → _ → Prop) x < ω_ 1 := by
    simpa [type_toType] using typein_lt_type (LT.lt : (ω_ 1 : Ordinal.{0}).ToType → _ → Prop) x
  have hcard : #(Set.Iio x) < (ℵ_ 1 : Cardinal.{0}) := by
    change #{y : (ω_ 1 : Ordinal.{0}).ToType // y < x} < _
    rw [← card_typein (r := (LT.lt : (ω_ 1 : Ordinal.{0}).ToType → _ → Prop)) x]
    exact lt_ord.mp (by rwa [ord_aleph])
  rw [show (ℵ_ 1 : Cardinal.{0}) = Order.succ ℵ₀ by simp] at hcard
  exact Order.le_of_lt_succ hcard

private lemma countable_Iic_omega1 (x : (ω_ 1 : Ordinal.{0}).ToType) : (Set.Iic x).Countable := by
  have h : Set.Iic x = insert x (Set.Iio x) := by
    ext y
    simp [le_iff_eq_or_lt]
  rw [h]
  exact (countable_Iio_omega1 x).insert x

private lemma exists_gt_of_uncountable {A : Set (ω_ 1 : Ordinal.{0}).ToType} (hA : ¬ A.Countable)
    (b : (ω_ 1 : Ordinal.{0}).ToType) : ∃ s ∈ A, b < s := by
  by_contra h
  push Not at h
  exact hA ((countable_Iic_omega1 b).mono h)

private lemma typeLT_le_omega1_of_countable_pred {α : Type} [LinearOrder α] [WellFoundedLT α]
    (h : ∀ x : α, {y : α | y < x}.Countable) : typeLT α ≤ ω_ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := typein_surj (LT.lt : α → α → Prop) hlt
  have hcnt : (Set.Iio x).Countable := h x
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff] at hcnt
  have hcard : #(Set.Iio x) = (ℵ_ 1 : Cardinal.{0}) := by
    change #{y : α // y < x} = _
    rw [← card_typein (r := (LT.lt : α → α → Prop)) x, hx, card_omega]
  rw [hcard] at hcnt
  have hlt_aleph : (ℵ₀ : Cardinal.{0}) < ℵ_ 1 := by simp
  exact not_le_of_gt hlt_aleph hcnt

private lemma typeLT_union_of_lt {α : Type} [LinearOrder α] [WellFoundedLT α]
    (S₁ S₂ : Set α) (h : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y) :
    typeLT (S₁ ∪ S₂ : Set α) = typeLT S₁ + typeLT S₂ := by
  classical
  have hdisj : ∀ x ∈ S₁, x ∉ S₂ := fun x hx1 hx2 => (h x hx1 x hx2).false
  let e : Sum.Lex (LT.lt : S₁ → _ → Prop) (LT.lt : S₂ → _ → Prop) ≃r
      (LT.lt : (S₁ ∪ S₂ : Set α) → _ → Prop) :=
    { toFun := fun s =>
        match s with
        | Sum.inl x => ⟨x.1, Or.inl x.2⟩
        | Sum.inr y => ⟨y.1, Or.inr y.2⟩
      invFun := fun z =>
        if hz : z.1 ∈ S₁ then Sum.inl ⟨z.1, hz⟩
        else Sum.inr ⟨z.1, z.2.resolve_left hz⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
          have hy : y.1 ∉ S₁ := fun hy1 => hdisj y.1 hy1 y.2
          simp [hy]
      right_inv := fun z => by
        by_cases hz : z.1 ∈ S₁ <;> simp [hz]
      map_rel_iff' := by
        intro s₁ s₂
        cases s₁ with
        | inl x₁ =>
          cases s₂ with
          | inl x₂ => simp; rfl
          | inr y₂ =>
            exact iff_of_true (h x₁.1 x₁.2 y₂.1 y₂.2) (Sum.Lex.sep x₁ y₂)
        | inr y₁ =>
          cases s₂ with
          | inl x₂ =>
            exact iff_of_false (not_lt_of_gt (h x₂.1 x₂.2 y₁.1 y₁.2)) (by rintro ⟨⟩)
          | inr y₂ => simp; rfl }
  have hsum : type (Sum.Lex (LT.lt : S₁ → _ → Prop) LT.lt) = typeLT S₁ + typeLT S₂ :=
    type_sum_lex (LT.lt : S₁ → _ → Prop) (LT.lt : S₂ → _ → Prop)
  rw [← hsum]
  exact type_eq.mpr ⟨e.symm⟩

private lemma countable_pred_of_rows_countable
    {T : Set ((ω_ 1 : Ordinal.{0}).ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType)}
    (hT : ∀ p ∈ T, ∀ a < (ofLex p).1, {b | toLex (a, b) ∈ T}.Countable)
    (p : T) : {q : T | q < p}.Countable := by
  let a₀ := (ofLex p.1).1
  let b₀ := (ofLex p.1).2
  have hsub : Subtype.val '' {q : T | q < p} ⊆
      (⋃ a ∈ Set.Iio a₀, (fun b => toLex (a, b)) '' {b | toLex (a, b) ∈ T}) ∪
      ((fun b => toLex (a₀, b)) '' Set.Iio b₀) := by
    rintro _ ⟨q, hqp, rfl⟩
    have hlt : q.1 < p.1 := hqp
    rw [Prod.Lex.lt_iff] at hlt
    rcases hlt with h1 | ⟨h1, h2⟩
    · left
      refine Set.mem_iUnion₂.mpr ⟨(ofLex q.1).1, h1, (ofLex q.1).2, ?_, ?_⟩
      · simp [q.2]
      · simp
    · right
      refine ⟨(ofLex q.1).2, h2, ?_⟩
      apply ofLex.injective
      apply Prod.ext
      · exact h1.symm
      · rfl
  have hcnt_union :
      ((⋃ a ∈ Set.Iio a₀, (fun b => toLex (a, b)) '' {b | toLex (a, b) ∈ T}) ∪
      ((fun b => toLex (a₀, b)) '' Set.Iio b₀)).Countable := by
    refine Set.Countable.union ?_ ?_
    · refine (countable_Iio_omega1 a₀).biUnion fun a ha => ?_
      exact (hT p.1 p.2 a ha).image _
    · exact (countable_Iio_omega1 b₀).image _
  have himg : (Subtype.val '' {q : T | q < p}).Countable := hcnt_union.mono hsub
  rw [← Set.preimage_image_eq {q : T | q < p} Subtype.val_injective]
  exact himg.preimage Subtype.val_injective

private lemma exists_two_uncountable_rows
    {S : Set ((ω_ 1 : Ordinal.{0}).ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType)}
    (hS : typeLT S = (ω_ 1 : Ordinal.{0}) * ω) :
    ∃ a r : (ω_ 1 : Ordinal.{0}).ToType, a < r ∧
      ¬ {b | toLex (a, b) ∈ S}.Countable ∧
      ¬ {b | toLex (r, b) ∈ S}.Countable := by
  let U : Set (ω_ 1 : Ordinal.{0}).ToType := {a | ¬ {b | toLex (a, b) ∈ S}.Countable}
  by_contra h
  have hsub : U.Subsingleton := by
    intro a ha r hr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h ⟨a, r, hlt, ha, hr⟩
    · exact h ⟨r, a, hgt, hr, ha⟩
  have hle : typeLT S ≤ (ω_ 1 : Ordinal.{0}) + ω_ 1 := by
    by_cases hU : U.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hU
      let S₁ : Set ((ω_ 1 : Ordinal.{0}).ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType) :=
        {p ∈ S | (ofLex p).1 ≤ a₀}
      let S₂ : Set ((ω_ 1 : Ordinal.{0}).ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType) :=
        {p ∈ S | a₀ < (ofLex p).1}
      have hS_eq : S = S₁ ∪ S₂ := by
        ext p
        simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro hp
          rcases le_or_gt (ofLex p).1 a₀ with hle | hgt
          · exact Or.inl ⟨hp, hle⟩
          · exact Or.inr ⟨hp, hgt⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hlt12 : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y := by
        intro x hx y hy
        rw [Prod.Lex.lt_iff]
        exact Or.inl (lt_of_le_of_lt hx.2 hy.2)
      have h1 : typeLT S₁ ≤ ω_ 1 := by
        apply typeLT_le_omega1_of_countable_pred
        apply countable_pred_of_rows_countable
        intro p hp a ha
        have hne : a ≠ a₀ := ne_of_lt (lt_of_lt_of_le ha hp.2)
        have haU : a ∉ U := fun hmem => hne (hsub hmem ha₀)
        have hcnt : {b | toLex (a, b) ∈ S}.Countable := by
          simpa [U] using haU
        exact hcnt.mono fun b hb => hb.1
      have h2 : typeLT S₂ ≤ ω_ 1 := by
        apply typeLT_le_omega1_of_countable_pred
        apply countable_pred_of_rows_countable
        intro p hp a ha
        by_cases hle0 : a ≤ a₀
        · have hempty : {b | toLex (a, b) ∈ S₂} = ∅ := by
            ext b
            simp only [S₂, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro _
            exact not_lt_of_ge hle0
          rw [hempty]
          exact Set.countable_empty
        · push Not at hle0
          have hne : a ≠ a₀ := ne_of_gt hle0
          have haU : a ∉ U := fun hmem => hne (hsub hmem ha₀)
          have hcnt : {b | toLex (a, b) ∈ S}.Countable := by
            simpa [U] using haU
          exact hcnt.mono fun b hb => hb.1
      rw [hS_eq, typeLT_union_of_lt S₁ S₂ hlt12]
      exact add_le_add h1 h2
    · have h1 : typeLT S ≤ ω_ 1 := by
        apply typeLT_le_omega1_of_countable_pred
        apply countable_pred_of_rows_countable
        intro _ _ a _
        have haU : a ∉ U := fun hmem => hU ⟨a, hmem⟩
        simpa [U] using haU
      exact h1.trans le_self_add
  rw [hS] at hle
  have hlt : (ω_ 1 : Ordinal.{0}) + ω_ 1 < (ω_ 1 : Ordinal.{0}) * ω := by
    have h2 : (ω_ 1 : Ordinal.{0}) + ω_ 1 = (ω_ 1 : Ordinal.{0}) * (2 : ℕ) := by
      rw [show ((2 : ℕ) : Ordinal.{0}) = 1 + 1 by norm_num, mul_add, mul_one]
    rw [h2]
    exact mul_lt_mul_of_pos_left (natCast_lt_omega0 2) (omega_pos 1)
  exact not_le_of_gt hlt hle

private lemma no_embed_treeGraph_gStar :
    ¬ ∃ f : TreeVertex → (ω_ 1 : Ordinal.{0}).ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType,
      Function.Injective f ∧ ∀ u v, treeGraph.Adj u v → gStar.Adj (f u) (f v) := by
  rintro ⟨f, hf_inj, hf_adj⟩
  let S : Set (ω_ 1 : Ordinal.{0}).ToType := Set.range (fun u => (ofLex (f u)).1)
  have hS : S.Nonempty := ⟨(ofLex (f [])).1, [], rfl⟩
  let a := wellFounded_lt.min S hS
  obtain ⟨u, hu⟩ : ∃ u : TreeVertex, (ofLex (f u)).1 = a := wellFounded_lt.min_mem S hS
  let b := (ofLex (f u)).2
  have hmem : ∀ x : (ω_ 1 : Ordinal.{0}).ToType,
      ofLex (f (x :: u)) ∈ Set.Iio b ×ˢ Set.Iio b := by
    intro x
    have hadj : gStar.Adj (f (x :: u)) (f u) := hf_adj (x :: u) u ⟨x, Or.inl rfl⟩
    dsimp [gStar] at hadj
    rw [hu] at hadj
    rcases hadj with ⟨hr, _, _⟩ | ⟨_, hrs, hsb⟩
    · exfalso
      exact wellFounded_lt.not_lt_min S ⟨x :: u, rfl⟩ hr
    · exact ⟨lt_trans hrs hsb, hsb⟩
  let g : (ω_ 1 : Ordinal.{0}).ToType → ↥(Set.Iio b ×ˢ Set.Iio b) :=
    fun x => ⟨ofLex (f (x :: u)), hmem x⟩
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ h
    have h1 : ofLex (f (x₁ :: u)) = ofLex (f (x₂ :: u)) := congr_arg Subtype.val h
    have h2 : f (x₁ :: u) = f (x₂ :: u) := ofLex.injective h1
    exact (List.cons.inj (hf_inj h2)).1
  have hcount : Countable ↥(Set.Iio b ×ˢ Set.Iio b) :=
    ((countable_Iio_omega1 b).prod (countable_Iio_omega1 b)).to_subtype
  have hcount_w1 : Countable (ω_ 1 : Ordinal.{0}).ToType := hg_inj.countable
  have hle : #(ω_ 1 : Ordinal.{0}).ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [card_omega1_toType] at hle
  exact not_lt_of_ge hle (by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one)

private lemma typeLT_image_orderIso {α β : Type} [LinearOrder α] [LinearOrder β]
    [WellFoundedLT α] [WellFoundedLT β] (e : α ≃o β) (s : Set α) :
    typeLT (e '' s) = typeLT s := by
  let iso : (LT.lt : (e '' s : Set β) → _ → Prop) ≃r (LT.lt : s → _ → Prop) :=
    { toFun := fun y => ⟨e.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        simpa [← hxy] using hx⟩
      invFun := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      map_rel_iff' := fun {y₁ y₂} => by
        change e.symm y₁.1 < e.symm y₂.1 ↔ y₁.1 < y₂.1
        exact e.symm.lt_iff_lt }
  exact type_eq.mpr ⟨iso⟩

end Erdos597Helpers

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace Erdos597

theorem erdos_597_proof :
    ¬ ∀ (W : Type) (G : SimpleGraph W), #W ≤ ℵ_ 1 → G.CliqueFree 4 →
      (¬ ∃ A B : Set W, Disjoint A B ∧ A.Infinite ∧ B.Infinite ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) →
      OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) G := by
  intro h
  have hramsey := h TreeVertex treeGraph card_treeVertex_le_aleph1
    treeGraph_cliqueFree_four treeGraph_no_K_omega_omega
  let e := omega1_sq_orderIso
  let blue : SimpleGraph ((ω_ 1) ^ (2 : ℕ)).ToType := gStar.comap e
  let red : SimpleGraph ((ω_ 1) ^ (2 : ℕ)).ToType := blueᶜ
  rcases hramsey red blue isCompl_compl.symm with
    ⟨s, hclique, htype⟩ | ⟨f, hf_inj, hf_adj⟩
  · have htype_img : typeLT (e '' s) = (ω_ 1) * ω := by
      rw [typeLT_image_orderIso, htype]
    obtain ⟨a, r, har, ha_unc, hr_unc⟩ := exists_two_uncountable_rows htype_img
    obtain ⟨s_col, hs_mem, hrs⟩ := exists_gt_of_uncountable hr_unc r
    obtain ⟨b, hb_mem, hsb⟩ := exists_gt_of_uncountable ha_unc s_col
    obtain ⟨x, hx_s, hx_eq⟩ := hb_mem
    obtain ⟨y, hy_s, hy_eq⟩ := hs_mem
    have hne : x ≠ y := by
      intro hxy
      subst hxy
      have hpair := congr_arg ofLex (hx_eq.symm.trans hy_eq)
      exact har.ne (congr_arg Prod.fst hpair)
    have hred : red.Adj x y := hclique hx_s hy_s hne
    have hnot_blue : ¬ blue.Adj x y := by
      simpa [red, SimpleGraph.compl_adj] using hred.2
    apply hnot_blue
    change gStar.Adj (e x) (e y)
    rw [hx_eq, hy_eq]
    exact Or.inl ⟨har, hrs, hsb⟩
  · exact no_embed_treeGraph_gStar ⟨e ∘ f, e.injective.comp hf_inj,
      fun u v huv => hf_adj u v huv⟩


end Erdos597
