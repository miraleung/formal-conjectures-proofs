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
public import Erdos643PartsI.Case12
public import Erdos643PartsI.LocalStar
public import Erdos643PartsI.Baranyai
public import Erdos643PartsI.DeletionLemma
public import Mathlib

/-!
# Asymptotic Extremal Formula for Ranks t ≥ 4
-/

@[expose] public section

namespace Erdos643

open Filter Asymptotics

/- === Module: RankGe4 === -/
section Mod_RankGe4
namespace Erdos643RankGe4

open Filter Asymptotics Set
open scoped BigOperators Classical

/- ## Section 1: Bridge Helpers and Intersecting 2-Graph Dichotomy -/

section Helpers

private lemma commonLink_baranyai_eq_localStar {n : ℕ} (G : Finset (Finset (Fin n))) (x y : Fin n) :
    Erdos643Baranyai.commonLink G {x} {y} = Erdos643LocalStar.commonLink G x y := by
  ext S
  rw [Erdos643LocalStar.mem_commonLink]
  simp only [Erdos643Baranyai.commonLink, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.disjoint_singleton_left, Finset.singleton_union]

private lemma isStar_baranyai_of_localStar {n : ℕ} {F : Finset (Finset (Fin n))}
    (h : Erdos643LocalStar.IsStar F) : Erdos643Baranyai.IsStar F :=
  h

private lemma isStar2_iff_baranyai {n : ℕ} {E : Finset (Finset (Fin n))} :
    Erdos643Deletion.IsStar2 E ↔ Erdos643Baranyai.IsStar E := Iff.rfl

private lemma exists_sorted_triangle {Y : Type*} [LinearOrder Y] {a b c : Y}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Erdos643Deletion.IsTriangle2 ({({a, b} : Finset Y), {b, c}, {a, c}} : Finset (Finset Y)) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
  rcases lt_or_gt_of_ne hac with h3 | h3
  · exact ⟨a, b, c, h1, h2, rfl⟩
  · exact (lt_asymm (lt_trans h1 h2) h3).elim
  · refine ⟨a, c, b, h3, h2, ?_⟩
    ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.pair_comm c b]; tauto
  · refine ⟨c, a, b, h3, h1, ?_⟩
    ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.pair_comm c a, Finset.pair_comm c b]; tauto
  · refine ⟨b, a, c, h1, h3, ?_⟩
    ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.pair_comm b a]; tauto
  · refine ⟨b, c, a, h2, h3, ?_⟩
    ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.pair_comm c a, Finset.pair_comm b a]; tauto
  · exact (lt_asymm (lt_trans h2 h1) h3).elim
  · refine ⟨c, b, a, h2, h1, ?_⟩
    ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.pair_comm c b, Finset.pair_comm b a, Finset.pair_comm c a]; tauto

private lemma intersecting_two_sets_star_or_triangle {Y : Type*} [LinearOrder Y]
    {E : Finset (Finset Y)} (h2 : ∀ p ∈ E, p.card = 2)
    (hint : ∀ p ∈ E, ∀ q ∈ E, (p ∩ q).Nonempty) :
    Erdos643Deletion.IsStar2 E ∨ Erdos643Deletion.IsTriangle2 E := by
  by_cases hempty : E = ∅
  · exact Or.inl (Or.inl hempty)
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (h2 p₀ hp₀)
    by_cases ha : ∀ p ∈ E, a ∈ p
    · exact Or.inl (Or.inr ⟨a, ha⟩)
    · by_cases hb : ∀ p ∈ E, b ∈ p
      · exact Or.inl (Or.inr ⟨b, hb⟩)
      · right
        push Not at ha hb
        obtain ⟨p₁, hp₁, ha_not⟩ := ha
        obtain ⟨p₂, hp₂, hb_not⟩ := hb
        have hb_p1 : b ∈ p₁ := by
          obtain ⟨v, hv⟩ := hint p₁ hp₁ {a, b} hp₀
          obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
          rcases hv2 with rfl | rfl
          · exact (ha_not hv1).elim
          · exact hv1
        obtain ⟨c, hcb, hp1_eq⟩ : ∃ c : Y, c ≠ b ∧ p₁ = {b, c} := by
          obtain ⟨x, y, hxy, hpeq⟩ := Finset.card_eq_two.mp (h2 p₁ hp₁)
          rw [hpeq] at hb_p1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_p1
          rcases hb_p1 with rfl | rfl
          · exact ⟨y, hxy.symm, hpeq⟩
          · exact ⟨x, hxy, hpeq.trans (Finset.pair_comm _ _)⟩
        have hca : c ≠ a := by
          intro h; subst h
          exact ha_not (hp1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
        have ha_p2 : a ∈ p₂ := by
          obtain ⟨v, hv⟩ := hint p₂ hp₂ {a, b} hp₀
          obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
          rcases hv2 with rfl | rfl
          · exact hv1
          · exact (hb_not hv1).elim
        have hc_p2 : c ∈ p₂ := by
          obtain ⟨v, hv⟩ := hint p₂ hp₂ p₁ hp₁
          obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
          rw [hp1_eq] at hv2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
          rcases hv2 with rfl | rfl
          · exact (hb_not hv1).elim
          · exact hv1
        have hp2_eq : p₂ = {a, c} := by
          have hsub : ({a, c} : Finset Y) ⊆ p₂ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [h2 p₂ hp₂, Finset.card_pair hca.symm])).symm
        have hE_eq : E = {{a, b}, {b, c}, {a, c}} := by
          ext q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hq
            have hq2 := h2 q hq
            by_cases haq : a ∈ q
            · by_cases hbq : b ∈ q
              · left
                have hsub : ({a, b} : Finset Y) ⊆ q := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                exact (Finset.eq_of_subset_of_card_le hsub (by rw [hq2, Finset.card_pair hab])).symm
              · right; right
                have hcq : c ∈ q := by
                  obtain ⟨v, hv⟩ := hint q hq p₁ hp₁
                  obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
                  rw [hp1_eq] at hv2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
                  rcases hv2 with rfl | rfl
                  · exact (hbq hv1).elim
                  · exact hv1
                have hsub : ({a, c} : Finset Y) ⊆ q := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                exact (Finset.eq_of_subset_of_card_le hsub (by rw [hq2, Finset.card_pair hca.symm])).symm
            · right; left
              have hbq : b ∈ q := by
                obtain ⟨v, hv⟩ := hint q hq {a, b} hp₀
                obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
                rcases hv2 with rfl | rfl
                · exact (haq hv1).elim
                · exact hv1
              have hcq : c ∈ q := by
                obtain ⟨v, hv⟩ := hint q hq p₂ hp₂
                obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
                rw [hp2_eq] at hv2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
                rcases hv2 with rfl | rfl
                · exact (haq hv1).elim
                · exact hv1
              have hsub : ({b, c} : Finset Y) ⊆ q := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [hq2, Finset.card_pair hcb.symm])).symm
          · rintro (rfl | rfl | rfl)
            · exact hp₀
            · exact hp1_eq ▸ hp₁
            · exact hp2_eq ▸ hp₂
        rw [hE_eq]
        exact exists_sorted_triangle hab hcb.symm hca.symm

private lemma mem_commonLink_singleton_of_H_proj {n r : ℕ} {G : Finset (Finset (Fin n))}
    {B : Finset (Fin n)} {u v w : Fin n}
    (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : (B, ({u, w} : Finset (Fin n))) ∈ Erdos643Baranyai.H_proj r G)
    (h2 : (B, ({v, w} : Finset (Fin n))) ∈ Erdos643Baranyai.H_proj r G) :
    insert w B ∈ Erdos643Baranyai.commonLink G {u} {v} := by
  simp only [Erdos643Baranyai.H_proj, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powersetCard, Finset.subset_univ, true_and] at h1 h2
  obtain ⟨_, hdisj1, hG1⟩ := h1
  obtain ⟨_, hdisj2, hG2⟩ := h2
  have huB : u ∉ B := fun hu =>
    Finset.disjoint_left.mp hdisj1 hu (Finset.mem_insert_self u {w})
  have hvB : v ∉ B := fun hv =>
    Finset.disjoint_left.mp hdisj2 hv (Finset.mem_insert_self v {w})
  have hU1 : ({u} : Finset (Fin n)) ∪ insert w B = B ∪ {u, w} := by
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU2 : ({v} : Finset (Fin n)) ∪ insert w B = B ∪ {v, w} := by
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  simp only [Erdos643Baranyai.commonLink, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
  exact ⟨⟨huw, huB⟩, ⟨hvw, hvB⟩, hU1 ▸ hG1, hU2 ▸ hG2⟩

private lemma triangle_decompose_of_mem {Y : Type*} [LinearOrder Y]
    {T : Finset (Finset Y)} (hT : Erdos643Deletion.IsTriangle2 T) {p : Finset Y} (hp : p ∈ T) :
    ∃ u v w : Y, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ p = {u, v} ∧
      ({u, w} : Finset Y) ∈ T ∧ ({v, w} : Finset Y) ∈ T ∧
      T = {{u, v}, {u, w}, {v, w}} := by
  rcases hT with ⟨a, b, c, hab, hbc, rfl⟩
  have hac : a < c := lt_trans hab hbc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨a, b, c, ne_of_lt hab, ne_of_lt hac, ne_of_lt hbc, rfl,
      by simp, by simp, ?_⟩
    ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨b, c, a, ne_of_lt hbc, ne_of_gt hab, ne_of_gt hac, rfl,
      by simp [Finset.pair_comm b a], by simp [Finset.pair_comm c a], ?_⟩
    ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.pair_comm b a, Finset.pair_comm c a]; tauto
  · refine ⟨a, c, b, ne_of_lt hac, ne_of_lt hab, ne_of_gt hbc, rfl,
      by simp, by simp [Finset.pair_comm c b], ?_⟩
    ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.pair_comm c b]; tauto

end Helpers

/- ## Section 2: `clm:H-properties` and Per-Block Edge Bound -/

section BlockBound

/-- Explicit deletion-lemma constant `C_del(r)` for compatibility degree `d = (r - 2) * (r - 2)`. -/
def delConst (r : ℕ) : ℕ :=
  100 * ((r - 2) * (r - 2) + 1) ^ 2 + 100

/-- **`clm:H-properties`** (Huang–Ma–Yang Lemma 5.2): any subgraph `H_sub` of the projected
bipartite 3-graph `H_proj r G` restricted to a block `B_set` is a good bipartite 3-graph
(`Erdos643Deletion.IsGood`) with respect to intersection compatibility. -/
theorem clm_H_properties {r n : ℕ} (hr : 4 ≤ r)
    (G : Finset (Finset (Fin n))) (hG_unif : G.IsUniform r)
    (hG_free : ¬ G.HasRepeatedDisjointUnion)
    (hG_star : ∀ x y : Fin n, x ≠ y → Erdos643Baranyai.IsStar (Erdos643Baranyai.commonLink G {x} {y}))
    (B_set : Finset (Finset (Fin n)))
    (H_sub : Finset (Finset (Fin n) × Finset (Fin n)))
    (hH_sub : H_sub ⊆ Erdos643Baranyai.H_restrict (Erdos643Baranyai.H_proj r G) B_set) :
    let eX := Fintype.equivFin { B : Finset (Fin n) // B ∈ B_set }
    let toSet : Fin (Fintype.card { B : Finset (Fin n) // B ∈ B_set }) → Finset (Fin n) :=
      fun a => (eX.symm a).1
    let compat : Fin (Fintype.card { B : Finset (Fin n) // B ∈ B_set }) →
        Fin (Fintype.card { B : Finset (Fin n) // B ∈ B_set }) → Prop :=
      fun a b => (toSet a ∩ toSet b).Nonempty
    let F_i : Finset (Fin (Fintype.card { B : Finset (Fin n) // B ∈ B_set }) × Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin (Fintype.card { B : Finset (Fin n) // B ∈ B_set }))) ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard 2)).filter
        fun ep => (toSet ep.1, ep.2) ∈ H_sub
    Erdos643Deletion.IsGood compat F_i := by
  intro eX toSet compat F_i
  have hF_to_proj : ∀ {a p}, (a, p) ∈ F_i → (toSet a, p) ∈ Erdos643Baranyai.H_proj r G := by
    intro a p hmem
    have hsub_mem : (toSet a, p) ∈ H_sub := (Finset.mem_filter.mp hmem).2
    exact (Finset.mem_filter.mp (hH_sub hsub_mem)).1
  have hF_card2 : ∀ {a p}, (a, p) ∈ F_i → p.card = 2 := by
    intro a p hmem
    have hprod := (Finset.mem_filter.mp hmem).1
    exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod).2).2
  constructor
  · -- Property (1): incompatible pairs have common link either a star or a triangle.
    intro x₁ x₂ _ hnc
    refine intersecting_two_sets_star_or_triangle
      (fun p hp => (Erdos643Deletion.mem_CN_iff.mp hp).1) ?_
    intro p₁ hp₁ p₂ hp₂
    have hdisj : Disjoint (toSet x₁) (toSet x₂) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnc)
    have hp1_1 := hF_to_proj (Erdos643Deletion.mem_CN_iff.mp hp₁).2.1
    have hp1_2 := hF_to_proj (Erdos643Deletion.mem_CN_iff.mp hp₁).2.2
    have hp2_1 := hF_to_proj (Erdos643Deletion.mem_CN_iff.mp hp₂).2.1
    have hp2_2 := hF_to_proj (Erdos643Deletion.mem_CN_iff.mp hp₂).2.2
    simp only [Erdos643Baranyai.H_proj, Finset.mem_filter, Finset.mem_product,
      Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp1_1 hp1_2 hp2_1 hp2_2
    have hx1_card : (toSet x₁).card = r - 2 := hp1_1.1.1
    have hx2_card : (toSet x₂).card = r - 2 := hp1_2.1.1
    have hint := Erdos643Baranyai.commonLink_isIntersecting hG_unif hG_free hdisj
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) (by omega) (by omega)
    have hm1 : p₁ ∈ Erdos643Baranyai.commonLink G (toSet x₁) (toSet x₂) := by
      simp only [Erdos643Baranyai.commonLink, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp1_1.2.1, hp1_2.2.1, hp1_1.2.2, hp1_2.2.2⟩
    have hm2 : p₂ ∈ Erdos643Baranyai.commonLink G (toSet x₁) (toSet x₂) := by
      simp only [Erdos643Baranyai.commonLink, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp2_1.2.1, hp2_2.2.1, hp2_1.2.2, hp2_2.2.2⟩
    exact hint p₁ hm1 p₂ hm2
  · -- Property (2): distinct β-triangles are edge-disjoint.
    intro x₁ x₂ x₃ x₄ _ hnc12 htri12 _ hnc34 htri34 hinter
    obtain ⟨p, hp⟩ := hinter
    obtain ⟨hp12, hp34⟩ := Finset.mem_inter.mp hp
    obtain ⟨u, v, w₁, huv, huw₁, hvw₁, hp_eq1, huw1_mem, hvw1_mem, hT1_eq⟩ :=
      triangle_decompose_of_mem htri12 hp12
    obtain ⟨u', v', w₂, hu'v', hu'w₂, hv'w₂, hp_eq2, huw2_mem, hvw2_mem, hT2_eq⟩ :=
      triangle_decompose_of_mem htri34 hp34
    -- Align `{u', v'} = {u, v}` so that `({u, w₂}, {v, w₂}) ∈ CN F_i x₃ x₄`.
    have hpair_eq : ({u', v'} : Finset (Fin n)) = {u, v} := hp_eq2.symm.trans hp_eq1
    have hu_in : u ∈ ({u', v'} : Finset (Fin n)) := hpair_eq.symm ▸ Finset.mem_insert_self u {v}
    have hv_in : v ∈ ({u', v'} : Finset (Fin n)) :=
      hpair_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
    have huw2_aligned : u ≠ w₂ ∧ v ≠ w₂ ∧
        ({u, w₂} : Finset (Fin n)) ∈ Erdos643Deletion.CN F_i x₃ x₄ ∧
        ({v, w₂} : Finset (Fin n)) ∈ Erdos643Deletion.CN F_i x₃ x₄ ∧
        Erdos643Deletion.CN F_i x₃ x₄ = {{u, v}, {u, w₂}, {v, w₂}} := by
      rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
      · exact (huv rfl).elim
      · exact ⟨hu'w₂, hv'w₂, huw2_mem, hvw2_mem, hT2_eq⟩
      · refine ⟨hv'w₂, hu'w₂, hvw2_mem, huw2_mem, ?_⟩
        rw [hT2_eq, Finset.pair_comm v u]
        ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact (huv rfl).elim
    obtain ⟨huw₂, hvw₂, huw2_CN, hvw2_CN, hT2_aligned⟩ := huw2_aligned
    -- Both `insert w₁ (toSet x₁), insert w₁ (toSet x₂)` and `insert w₂ (toSet x₃), insert w₂ (toSet x₄)`
    -- lie in `commonLink G {u} {v}`, which is a star by `hG_star u v huv`.
    have hw1_x1 : insert w₁ (toSet x₁) ∈ Erdos643Baranyai.commonLink G {u} {v} :=
      mem_commonLink_singleton_of_H_proj huw₁ hvw₁
        (hF_to_proj (Erdos643Deletion.mem_CN_iff.mp huw1_mem).2.1)
        (hF_to_proj (Erdos643Deletion.mem_CN_iff.mp hvw1_mem).2.1)
    have hw1_x2 : insert w₁ (toSet x₂) ∈ Erdos643Baranyai.commonLink G {u} {v} :=
      mem_commonLink_singleton_of_H_proj huw₁ hvw₁
        (hF_to_proj (Erdos643Deletion.mem_CN_iff.mp huw1_mem).2.2)
        (hF_to_proj (Erdos643Deletion.mem_CN_iff.mp hvw1_mem).2.2)
    have hw2_x3 : insert w₂ (toSet x₃) ∈ Erdos643Baranyai.commonLink G {u} {v} :=
      mem_commonLink_singleton_of_H_proj huw₂ hvw₂
        (hF_to_proj (Erdos643Deletion.mem_CN_iff.mp huw2_CN).2.1)
        (hF_to_proj (Erdos643Deletion.mem_CN_iff.mp hvw2_CN).2.1)
    have hw2_x4 : insert w₂ (toSet x₄) ∈ Erdos643Baranyai.commonLink G {u} {v} :=
      mem_commonLink_singleton_of_H_proj huw₂ hvw₂
        (hF_to_proj (Erdos643Deletion.mem_CN_iff.mp huw2_CN).2.2)
        (hF_to_proj (Erdos643Deletion.mem_CN_iff.mp hvw2_CN).2.2)
    rcases hG_star u v huv with hempty | ⟨z, hz⟩
    · rw [hempty] at hw1_x1; exact (Finset.notMem_empty _ hw1_x1).elim
    · have hz1 : z = w₁ := by
        have h1 := Finset.mem_insert.mp (hz _ hw1_x1)
        have h2 := Finset.mem_insert.mp (hz _ hw1_x2)
        rcases h1 with rfl | hzB1
        · rfl
        · rcases h2 with rfl | hzB2
          · rfl
          · exact (hnc12 ⟨z, Finset.mem_inter.mpr ⟨hzB1, hzB2⟩⟩).elim
      have hz2 : z = w₂ := by
        have h3 := Finset.mem_insert.mp (hz _ hw2_x3)
        have h4 := Finset.mem_insert.mp (hz _ hw2_x4)
        rcases h3 with rfl | hzB3
        · rfl
        · rcases h4 with rfl | hzB4
          · rfl
          · exact (hnc34 ⟨z, Finset.mem_inter.mpr ⟨hzB3, hzB4⟩⟩).elim
      have hw_eq : w₁ = w₂ := hz1.symm.trans hz2
      rw [hT1_eq, hT2_aligned, hw_eq]
  · -- Property (3): for `u ≠ v`, at most one exceptional `w` for `CN(uy, vy)`.
    intro u v huv ⟨y₀, x₀, h0u, h0v⟩
    have huy0 : u ≠ y₀ := by
      intro h; subst h
      have hc := hF_card2 h0u
      simp at hc
    have hvy0 : v ≠ y₀ := by
      intro h; subst h
      have hc := hF_card2 h0v
      simp at hc
    have hmem0 : insert y₀ (toSet x₀) ∈ Erdos643Baranyai.commonLink G {u} {v} :=
      mem_commonLink_singleton_of_H_proj huy0 hvy0 (hF_to_proj h0u) (hF_to_proj h0v)
    rcases hG_star u v huv with hempty | ⟨w, hw⟩
    · rw [hempty] at hmem0; exact (Finset.notMem_empty _ hmem0).elim
    · refine ⟨w, fun y hyu hyv hyw x₁ x₂ _ h1u h1v h2u h2v => ?_⟩
      have h1 : insert y (toSet x₁) ∈ Erdos643Baranyai.commonLink G {u} {v} :=
        mem_commonLink_singleton_of_H_proj hyu.symm hyv.symm (hF_to_proj h1u) (hF_to_proj h1v)
      have h2 : insert y (toSet x₂) ∈ Erdos643Baranyai.commonLink G {u} {v} :=
        mem_commonLink_singleton_of_H_proj hyu.symm hyv.symm (hF_to_proj h2u) (hF_to_proj h2v)
      have hw1 : w ∈ toSet x₁ := by
        rcases Finset.mem_insert.mp (hw _ h1) with hwy | hwB
        · exact (hyw hwy.symm).elim
        · exact hwB
      have hw2 : w ∈ toSet x₂ := by
        rcases Finset.mem_insert.mp (hw _ h2) with hwy | hwB
        · exact (hyw hwy.symm).elim
        · exact hwB
      exact ⟨w, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩

/-- Per-block edge bound obtained by applying `Erdos643Deletion.bipartite_3graph_deletion`
to a block subgraph `H_sub ⊆ H_restrict (H_proj r G) B_set`. -/
theorem block_edge_bound {r n : ℕ} (hr : 4 ≤ r)
    (G : Finset (Finset (Fin n))) (hG_unif : G.IsUniform r)
    (hG_free : ¬ G.HasRepeatedDisjointUnion)
    (hG_star : ∀ x y : Fin n, x ≠ y → Erdos643Baranyai.IsStar (Erdos643Baranyai.commonLink G {x} {y}))
    (B_set : Finset (Finset (Fin n)))
    (hB_card : B_set.card ≤ n)
    (hB_deg : ∀ B ∈ B_set,
      (B_set.filter fun B' => B ≠ B' ∧ (B ∩ B').Nonempty).card ≤ (r - 2) * (r - 2))
    (hB_inter : ∀ S ⊆ B_set, (∀ e₁ ∈ S, ∀ e₂ ∈ S, (e₁ ∩ e₂).Nonempty) → S.card ≤ r - 2)
    (H_sub : Finset (Finset (Fin n) × Finset (Fin n)))
    (hH_sub : H_sub ⊆ Erdos643Baranyai.H_restrict (Erdos643Baranyai.H_proj r G) B_set) :
    H_sub.card ≤
      r * n.choose 2 + 2 * delConst r * n * (Erdos643Baranyai.alphaCount H_sub + 1) := by
  let eX := Fintype.equivFin { B : Finset (Fin n) // B ∈ B_set }
  let mX := Fintype.card { B : Finset (Fin n) // B ∈ B_set }
  let toSet : Fin mX → Finset (Fin n) := fun a => (eX.symm a).1
  let compat : Fin mX → Fin mX → Prop := fun a b => (toSet a ∩ toSet b).Nonempty
  let F_i : Finset (Fin mX × Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin mX)) ×ˢ
      ((Finset.univ : Finset (Fin n)).powersetCard 2)).filter
      fun ep => (toSet ep.1, ep.2) ∈ H_sub
  have htoSet_inj : Function.Injective toSet := by
    intro a b hab
    exact eX.symm.injective (Subtype.ext hab)
  have hmX_eq : mX = B_set.card := Fintype.card_coe B_set
  have hcompat_symm : ∀ a b, compat a b → compat b a := by
    intro a b hab
    dsimp only [compat] at hab ⊢
    rwa [Finset.inter_comm]
  have hdeg : ∀ a : Fin mX,
      (Finset.univ.filter fun b => b ≠ a ∧ compat a b).card ≤ (r - 2) * (r - 2) := by
    intro a
    have hbij : (Finset.univ.filter fun b => b ≠ a ∧ compat a b).card ≤
        (B_set.filter fun B' => toSet a ≠ B' ∧ (toSet a ∩ B').Nonempty).card := by
      refine Finset.card_le_card_of_injOn toSet ?_ ?_
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact ⟨(eX.symm b).2, fun heq => hb.1 (htoSet_inj heq.symm), hb.2⟩
      · intro b₁ _ b₂ _ heq; exact htoSet_inj heq
    exact le_trans hbij (hB_deg (toSet a) (eX.symm a).2)
  have hF_card2 : ∀ ep ∈ F_i, ep.2.card = 2 := by
    intro ep hep
    exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hep).1).2).2
  have hF_good : Erdos643Deletion.IsGood compat F_i :=
    clm_H_properties hr G hG_unif hG_free hG_star B_set H_sub hH_sub
  have hF_card_eq : F_i.card = H_sub.card := by
    refine Finset.card_bij (fun ep _ => (toSet ep.1, ep.2)) ?_ ?_ ?_
    · intro ep hep; exact (Finset.mem_filter.mp hep).2
    · intro ep₁ _ ep₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (htoSet_inj h1) h2
    · intro e he
      have hres := Finset.mem_filter.mp (hH_sub he)
      have hp2 : e.2 ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hres.1).1).2
      refine ⟨(eX ⟨e.1, hres.2⟩, e.2), ?_, ?_⟩
      · simp only [F_i, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, toSet,
          Equiv.symm_apply_apply]
        exact ⟨hp2, he⟩
      · simp [toSet]
  have hCN_eq : ∀ a b : Fin mX,
      Erdos643Deletion.CN F_i a b = Erdos643Baranyai.commonNbr H_sub (toSet a) (toSet b) := by
    intro a b
    ext p
    simp only [Erdos643Deletion.CN, Erdos643Baranyai.commonNbr, F_i, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  have halpha_le : (Erdos643Deletion.alphaSet compat F_i).card ≤ Erdos643Baranyai.alphaCount H_sub := by
    let emb : Fin mX ↪ Finset (Fin n) := ⟨toSet, htoSet_inj⟩
    refine Finset.card_le_card_of_injOn (Finset.map emb) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Erdos643Deletion.alphaSet, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and] at hq
      obtain ⟨hq2, x₁, x₂, rfl, hc12, hnotstar⟩ := hq
      have hne12 : x₁ ≠ x₂ := by
        intro h; subst h; simp at hq2
      have hne_cn : (Erdos643Deletion.CN F_i x₁ x₂).Nonempty := by
        by_contra hemp
        exact hnotstar (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hemp))
      obtain ⟨p₀, hp₀⟩ := hne_cn
      have hp₀_1 : (toSet x₁, p₀) ∈ H_sub :=
        (Finset.mem_filter.mp (Erdos643Deletion.mem_CN_iff.mp hp₀).2.1).2
      have hp₀_2 : (toSet x₂, p₀) ∈ H_sub :=
        (Finset.mem_filter.mp (Erdos643Deletion.mem_CN_iff.mp hp₀).2.2).2
      simp only [Finset.mem_coe, Erdos643Baranyai.alphaSet, Finset.mem_filter,
        Finset.mem_powersetCard]
      refine ⟨⟨?_, by rw [Finset.card_map]; exact hq2⟩, toSet x₁, toSet x₂, ?_,
        fun h => hne12 (htoSet_inj h), hc12, ?_⟩
      · intro B hB
        rcases Finset.mem_map.mp hB with ⟨a, ha, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha_eq | ha_eq
        · rw [ha_eq]; exact Finset.mem_image.mpr ⟨(toSet x₁, p₀), hp₀_1, rfl⟩
        · rw [ha_eq]; exact Finset.mem_image.mpr ⟨(toSet x₂, p₀), hp₀_2, rfl⟩
      · ext B
        simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, emb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨a, rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl)
          · exact ⟨x₁, Or.inl rfl, rfl⟩
          · exact ⟨x₂, Or.inr rfl, rfl⟩
      · rw [← hCN_eq x₁ x₂]; exact hnotstar
    · intro q₁ _ q₂ _ heq; exact Finset.map_injective emb heq
  -- Apply the simplified 3-graph deletion lemma!
  obtain ⟨F', hF'_sub, hF'_cost, hF'_nbr⟩ :=
    Erdos643Deletion.bipartite_3graph_deletion compat hcompat_symm ((r - 2) * (r - 2)) hdeg
      F_i hF_card2 hF_good
  -- Bound `F'.card ≤ (r - 2) * n.choose 2`.
  have hF'_card_le : F'.card ≤ (r - 2) * n.choose 2 := by
    have hmaps : ∀ ep ∈ F', ep.2 ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
      intro ep hep
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (hF'_sub hep)).1).2
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    calc
      ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          (F'.filter fun ep => ep.2 = p).card
          ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, (r - 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
            obtain ⟨y₁, y₂, hy12, rfl⟩ := Finset.card_eq_two.mp hp2
            let N := Finset.univ.filter (fun x : Fin mX => (x, ({y₁, y₂} : Finset (Fin n))) ∈ F')
            have hN_eq : (F'.filter fun ep => ep.2 = ({y₁, y₂} : Finset (Fin n))).card = N.card := by
              refine Finset.card_bij (fun ep _ => ep.1) ?_ ?_ ?_
              · intro ep hep
                obtain ⟨hepF', hep2⟩ := Finset.mem_filter.mp hep
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hep2]; exact hepF'⟩
              · intro ep₁ hep₁ ep₂ hep₂ heq
                exact Prod.ext heq ((Finset.mem_filter.mp hep₁).2.trans (Finset.mem_filter.mp hep₂).2.symm)
              · intro x hx
                exact ⟨(x, {y₁, y₂}), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩
            rw [hN_eq]
            rcases hF'_nbr y₁ y₂ hy12 with hcomp | hle2
            · let S := N.image toSet
              have hS_card : S.card = N.card := Finset.card_image_of_injective N htoSet_inj
              have hS_sub : S ⊆ B_set := by
                intro B hB
                rcases Finset.mem_image.mp hB with ⟨x, _, rfl⟩
                exact (eX.symm x).2
              have hS_int : ∀ e₁ ∈ S, ∀ e₂ ∈ S, (e₁ ∩ e₂).Nonempty := by
                intro e₁ he₁ e₂ he₂
                rcases Finset.mem_image.mp he₁ with ⟨x₁, hx₁, rfl⟩
                rcases Finset.mem_image.mp he₂ with ⟨x₂, hx₂, rfl⟩
                by_cases h12 : x₁ = x₂
                · subst h12
                  have hmemH := (Finset.mem_filter.mp (hF'_sub (Finset.mem_filter.mp hx₁).2)).2
                  have hproj := (Finset.mem_filter.mp (hH_sub hmemH)).1
                  have hcard : (toSet x₁).card = r - 2 :=
                    (Finset.mem_powersetCard.mp
                      (Finset.mem_product.mp (Finset.mem_filter.mp hproj).1).1).2
                  rw [Finset.inter_self]
                  exact Finset.card_pos.mp (by omega)
                · exact hcomp x₁ hx₁ x₂ hx₂ h12
              rw [← hS_card]
              exact hB_inter S hS_sub hS_int
            · exact le_trans hle2 (by omega)
      _ = ((Finset.univ : Finset (Fin n)).powersetCard 2).card * (r - 2) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (r - 2) * n.choose 2 := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_comm]
  -- Combine `F'.card` and `F_i.card - F'.card`.
  have hF'_le_F : F'.card ≤ F_i.card := Finset.card_le_card hF'_sub
  have hX_card : Fintype.card (Fin mX) = B_set.card := by rw [Fintype.card_fin, hmX_eq]
  have hY_card : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [hX_card, hY_card] at hF'_cost
  have hBch : B_set.card.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hB_card
  have hsum_le : B_set.card + n ≤ 2 * n := by omega
  have hcost_simp :
      F_i.card - F'.card ≤
        2 * n.choose 2 + 2 * delConst r * n * (Erdos643Baranyai.alphaCount H_sub + 1) := by
    have hmul :
        delConst r * (B_set.card + n) * ((Erdos643Deletion.alphaSet compat F_i).card + 1) ≤
          2 * delConst r * n * (Erdos643Baranyai.alphaCount H_sub + 1) := by
      calc
        delConst r * (B_set.card + n) * ((Erdos643Deletion.alphaSet compat F_i).card + 1)
            ≤ delConst r * (2 * n) * (Erdos643Baranyai.alphaCount H_sub + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsum_le) (Nat.add_le_add_right halpha_le 1)
        _ = 2 * delConst r * n * (Erdos643Baranyai.alphaCount H_sub + 1) := by ring
    change F_i.card - F'.card ≤
      B_set.card.choose 2 + n.choose 2 +
        delConst r * (B_set.card + n) * ((Erdos643Deletion.alphaSet compat F_i).card + 1) at hF'_cost
    omega
  have hr_split : (r - 2) * n.choose 2 + 2 * n.choose 2 = r * n.choose 2 := by
    calc
      (r - 2) * n.choose 2 + 2 * n.choose 2 = (r - 2 + 2) * n.choose 2 := by ring
      _ = r * n.choose 2 := by rw [Nat.sub_add_cancel (by omega)]
  rw [← hF_card_eq]
  omega

end BlockBound

/- ## Section 3: Summing Over Blocks (`equ:upbd-G`) and Asymptotics -/

section MainTheorems

/-- Explicit natural-number lower-order constant `K(r)` for the starified hypergraph bound. -/
def rankGe4Const (r : ℕ) : ℕ :=
  let cErr :=
    2 * delConst r * (Erdos643Baranyai.partitionHC2 r + 1) * (2 ^ (r - 2) + 2) +
      Erdos643Baranyai.partitionHC1 r
  2 * (cErr + 1) * (r - 2).factorial

/-- Pure `ℕ` upper bound for starified `r`-uniform `C_4^r`-free hypergraphs (`r ≥ 4`, `n ≥ 2 * r`):
`(r - 1)! * |G| ≤ (n + r)^(r - 1) + K(r) * n^(r - 2)`. -/
theorem starified_card_bound_nat {r n : ℕ} (hr : 4 ≤ r) (hn : 2 * r ≤ n)
    (G : Finset (Finset (Fin n))) (hG_unif : G.IsUniform r)
    (hG_free : ¬ G.HasRepeatedDisjointUnion)
    (hG_star : ∀ x y : Fin n, x ≠ y → Erdos643LocalStar.IsStar (Erdos643LocalStar.commonLink G x y)) :
    (r - 1).factorial * G.card ≤ (n + r) ^ (r - 1) + rankGe4Const r * n ^ (r - 2) := by
  have hG_star' : ∀ x y : Fin n, x ≠ y →
      Erdos643Baranyai.IsStar (Erdos643Baranyai.commonLink G {x} {y}) := by
    intro x y hxy
    rw [commonLink_baranyai_eq_localStar]
    exact isStar_baranyai_of_localStar (hG_star x y hxy)
  set m := Erdos643Baranyai.baranyaiNumBlocks n (r - 2)
  set n' := Erdos643Baranyai.baranyaiPad n (r - 2)
  obtain ⟨A, H_sub, _, _, _, _, hA_card, hA_deg, hA_inter, hH_sub, hH_card, halpha_sum⟩ :=
    Erdos643Baranyai.lem_partition_H hr hn G hG_unif hG_free hG_star'
  have hr2 : 1 ≤ r - 2 := by omega
  have hmn_pad : m * n ≤ n'.choose (r - 2) + n' :=
    Erdos643Baranyai.baranyaiNumBlocks_mul_le (n := n) (k := r - 2) hr2
  have hn'_le_add : n' ≤ n + r := by
    have := Erdos643Baranyai.baranyaiPad_le (n := n) (k := r - 2)
    omega
  have hn'_le_2n : n' ≤ 2 * n := by omega
  have hmn_pow : m * n ≤ (2 ^ (r - 2) + 2) * n ^ (r - 2) := by
    have hch_le : n'.choose (r - 2) ≤ (2 * n) ^ (r - 2) := by
      calc
        n'.choose (r - 2) ≤ n'.choose (r - 2) * (r - 2).factorial :=
          Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
        _ = n'.descFactorial (r - 2) := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ n' ^ (r - 2) := Nat.descFactorial_le_pow _ _
        _ ≤ (2 * n) ^ (r - 2) := Nat.pow_le_pow_left hn'_le_2n _
    have h2n_le : 2 * n ≤ 2 * n ^ (r - 2) :=
      Nat.mul_le_mul_left 2 (Nat.le_self_pow (by omega) n)
    calc
      m * n ≤ n'.choose (r - 2) + n' := hmn_pad
      _ ≤ (2 * n) ^ (r - 2) + 2 * n := Nat.add_le_add hch_le hn'_le_2n
      _ ≤ 2 ^ (r - 2) * n ^ (r - 2) + 2 * n ^ (r - 2) := by
            rw [mul_pow]; exact Nat.add_le_add_left h2n_le _
      _ = (2 ^ (r - 2) + 2) * n ^ (r - 2) := by ring
  -- Sum the per-block deletion bound over all `i : Fin m`.
  set cErr :=
    2 * delConst r * (Erdos643Baranyai.partitionHC2 r + 1) * (2 ^ (r - 2) + 2) +
      Erdos643Baranyai.partitionHC1 r
  have hsum_H : ∑ i : Fin m, (H_sub i).card ≤
      m * (r * n.choose 2) +
        2 * delConst r * (Erdos643Baranyai.partitionHC2 r + 1) * (m * n) := by
    have h1 : ∑ i : Fin m, (H_sub i).card ≤
        ∑ i : Fin m, (r * n.choose 2 +
          2 * delConst r * n * (Erdos643Baranyai.alphaCount (H_sub i) + 1)) :=
      Finset.sum_le_sum fun i _ =>
        block_edge_bound hr G hG_unif hG_free hG_star' (A i) (hA_card i) (hA_deg i)
          (hA_inter i) (H_sub i) (hH_sub i)
    have h2 : ∑ i : Fin m, (r * n.choose 2 +
          2 * delConst r * n * (Erdos643Baranyai.alphaCount (H_sub i) + 1)) =
        m * (r * n.choose 2) +
          2 * delConst r * n * ((∑ i : Fin m, Erdos643Baranyai.alphaCount (H_sub i)) + m) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [h2] at h1
    have h3 : (∑ i : Fin m, Erdos643Baranyai.alphaCount (H_sub i)) + m ≤
        (Erdos643Baranyai.partitionHC2 r + 1) * m := by
      calc
        (∑ i : Fin m, Erdos643Baranyai.alphaCount (H_sub i)) + m
            ≤ Erdos643Baranyai.partitionHC2 r * m + m := Nat.add_le_add_right halpha_sum m
        _ = (Erdos643Baranyai.partitionHC2 r + 1) * m := by ring
    calc
      ∑ i : Fin m, (H_sub i).card
          ≤ m * (r * n.choose 2) +
              2 * delConst r * n * ((Erdos643Baranyai.partitionHC2 r + 1) * m) :=
            le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _)
      _ = m * (r * n.choose 2) +
            2 * delConst r * (Erdos643Baranyai.partitionHC2 r + 1) * (m * n) := by ring
  have hG_choose : r.choose 2 * G.card ≤ m * (r * n.choose 2) + cErr * n ^ (r - 2) := by
    rw [← Erdos643Baranyai.card_H_proj hG_unif]
    calc
      (Erdos643Baranyai.H_proj r G).card
          ≤ (∑ i : Fin m, (H_sub i).card) + Erdos643Baranyai.partitionHC1 r * n ^ (r - 2) := hH_card
      _ ≤ (m * (r * n.choose 2) +
            2 * delConst r * (Erdos643Baranyai.partitionHC2 r + 1) * (m * n)) +
            Erdos643Baranyai.partitionHC1 r * n ^ (r - 2) :=
          Nat.add_le_add_right hsum_H _
      _ ≤ (m * (r * n.choose 2) +
            2 * delConst r * (Erdos643Baranyai.partitionHC2 r + 1) * ((2 ^ (r - 2) + 2) * n ^ (r - 2))) +
            Erdos643Baranyai.partitionHC1 r * n ^ (r - 2) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmn_pow) _) _
      _ = m * (r * n.choose 2) + cErr * n ^ (r - 2) := by simp only [cErr]; ring
  -- Multiply by `2` to eliminate `.choose 2` denominators: `2 * k.choose 2 = k * (k - 1)`.
  have h2ch : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := fun k => by
    have h : 2 * k.choose 2 = k.descFactorial 2 := by
      simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose k 2).symm
    have h2 : k.descFactorial 2 = k * (k - 1) := by
      simp [Nat.descFactorial_succ, mul_comm]
    rw [h, h2]
  have h2ch_r : 2 * r.choose 2 = r * (r - 1) := h2ch r
  have h2ch_n : 2 * n.choose 2 = n * (n - 1) := h2ch n
  have h2G : r * (r - 1) * G.card ≤ (m * n) * (r * (n - 1)) + 2 * cErr * n ^ (r - 2) := by
    have hmul2 := Nat.mul_le_mul_left 2 hG_choose
    calc
      r * (r - 1) * G.card = 2 * (r.choose 2 * G.card) := by
        rw [← mul_assoc, h2ch_r]
      _ ≤ 2 * (m * (r * n.choose 2) + cErr * n ^ (r - 2)) := hmul2
      _ = m * r * (2 * n.choose 2) + 2 * cErr * n ^ (r - 2) := by ring
      _ = m * r * (n * (n - 1)) + 2 * cErr * n ^ (r - 2) := by rw [h2ch_n]
      _ = (m * n) * (r * (n - 1)) + 2 * cErr * n ^ (r - 2) := by ring
  -- Multiply by `(r - 2)!` and use `(r - 1) * (r - 2)! = (r - 1)!` and `n'.choose (r-2) * (r-2)! ≤ (n+r)^(r-2)`.
  have hfac_eq : (r - 1) * (r - 2).factorial = (r - 1).factorial := by
    have hsub : r - 1 = (r - 2) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
  have hn'_ch_fac : n'.choose (r - 2) * (r - 2).factorial ≤ (n + r) ^ (r - 2) := by
    calc
      n'.choose (r - 2) * (r - 2).factorial = n'.descFactorial (r - 2) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ n' ^ (r - 2) := Nat.descFactorial_le_pow n' (r - 2)
      _ ≤ (n + r) ^ (r - 2) := Nat.pow_le_pow_left hn'_le_add _
  have hlead : (n - 1) * (n'.choose (r - 2) * (r - 2).factorial) ≤ (n + r) ^ (r - 1) := by
    have hsub : r - 1 = (r - 2) + 1 := by omega
    calc
      (n - 1) * (n'.choose (r - 2) * (r - 2).factorial)
          ≤ (n + r) * (n + r) ^ (r - 2) := Nat.mul_le_mul (by omega) hn'_ch_fac
      _ = (n + r) ^ ((r - 2) + 1) := by rw [pow_succ']
      _ = (n + r) ^ (r - 1) := by rw [← hsub]
  have hterm2 : (n - 1) * n' * (r - 2).factorial ≤ 2 * (r - 2).factorial * n ^ (r - 2) := by
    have hn2_le : n ^ 2 ≤ n ^ (r - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      (n - 1) * n' * (r - 2).factorial
          ≤ n * (2 * n) * (r - 2).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le n 1) hn'_le_2n)
      _ = 2 * (r - 2).factorial * n ^ 2 := by ring
      _ ≤ 2 * (r - 2).factorial * n ^ (r - 2) := Nat.mul_le_mul_left _ hn2_le
  have hterm3 : 2 * cErr * (r - 2).factorial * n ^ (r - 2) ≤
      r * (2 * cErr * (r - 2).factorial * n ^ (r - 2)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hmul_r :
      r * ((r - 1).factorial * G.card) ≤
        r * ((n + r) ^ (r - 1) + rankGe4Const r * n ^ (r - 2)) := by
    calc
      r * ((r - 1).factorial * G.card)
          = (r * (r - 1) * G.card) * (r - 2).factorial := by
              rw [← hfac_eq]; ring
      _ ≤ ((m * n) * (r * (n - 1)) + 2 * cErr * n ^ (r - 2)) * (r - 2).factorial :=
            Nat.mul_le_mul_right _ h2G
      _ ≤ ((n'.choose (r - 2) + n') * (r * (n - 1)) + 2 * cErr * n ^ (r - 2)) * (r - 2).factorial :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hmn_pad) _)
      _ = r * ((n - 1) * (n'.choose (r - 2) * (r - 2).factorial)) +
          r * ((n - 1) * n' * (r - 2).factorial) +
          2 * cErr * (r - 2).factorial * n ^ (r - 2) := by ring
      _ ≤ r * (n + r) ^ (r - 1) +
          r * (2 * (r - 2).factorial * n ^ (r - 2)) +
          r * (2 * cErr * (r - 2).factorial * n ^ (r - 2)) :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left r hlead)
              (Nat.mul_le_mul_left r hterm2)) hterm3
      _ = r * ((n + r) ^ (r - 1) + rankGe4Const r * n ^ (r - 2)) := by
            simp only [rankGe4Const, cErr]; ring
  exact Nat.le_of_mul_le_mul_left hmul_r (by omega)

/-- Elementary lower bound `(n - k)^k ≤ k! * n.choose k` for `k ≤ n`. -/
private lemma pow_sub_le_factorial_mul_choose {n k : ℕ} (hk : k ≤ n) :
    (n - k) ^ k ≤ k.factorial * n.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc
    (n - k) ^ k = ∏ _i ∈ Finset.range k, (n - k) := by
      rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range k, (n - i) := by
      refine Finset.prod_le_prod' fun i hi => ?_
      have := Finset.mem_range.mp hi
      omega

/-- Asymptotic upper bound for `forcingThreshold n r` when `r ≥ 4` (`equ:upbd-G`). -/
theorem forcingThreshold_ge_four_upper (r : ℕ) (hr : 4 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Erdos643.forcingThreshold n r : ℝ) ≤ (1 + ε) * (n.choose (r - 1) : ℝ) := by
  have hfac_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (r - 1))
  let ε' : ℝ := ε / (4 * ((r - 1).factorial : ℝ))
  have hε'_pos : 0 < ε' := by positivity
  -- Show the normalized LHS converges to `1 + ε / 4` while RHS converges to `1 + ε`.
  have h_r_div : Tendsto (fun n : ℕ => (r : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_lhs_tend : Tendsto (fun n : ℕ =>
      (1 + (r : ℝ) / (n : ℝ)) ^ (r - 1) +
      (rankGe4Const r : ℝ) / (n : ℝ) +
      ε / 4 +
      ((r - 1).factorial : ℝ) / (n : ℝ)) atTop (nhds (1 + ε / 4)) := by
    have h1 : Tendsto (fun n : ℕ => (1 + (r : ℝ) / (n : ℝ)) ^ (r - 1)) atTop (nhds ((1 + 0) ^ (r - 1))) :=
      (tendsto_const_nhds.add h_r_div).pow (r - 1)
    have h2 : Tendsto (fun n : ℕ => (rankGe4Const r : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => ((r - 1).factorial : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hall := ((h1.add h2).add (tendsto_const_nhds (x := ε / 4))).add h3
    simpa using hall
  have h_rhs_tend : Tendsto (fun n : ℕ =>
      (1 + ε) * (1 - (r : ℝ) / (n : ℝ)) ^ (r - 1)) atTop (nhds (1 + ε)) := by
    have h1 : Tendsto (fun n : ℕ => (1 - (r : ℝ) / (n : ℝ)) ^ (r - 1)) atTop (nhds ((1 - 0) ^ (r - 1))) :=
      (tendsto_const_nhds.sub h_r_div).pow (r - 1)
    have hall := tendsto_const_nhds (x := 1 + ε) |>.mul h1
    simpa using hall
  have hev_ineq : ∀ᶠ n : ℕ in atTop,
      (1 + (r : ℝ) / (n : ℝ)) ^ (r - 1) +
      (rankGe4Const r : ℝ) / (n : ℝ) +
      ε / 4 +
      ((r - 1).factorial : ℝ) / (n : ℝ) ≤
      (1 + ε) * (1 - (r : ℝ) / (n : ℝ)) ^ (r - 1) := by
    have hdiff := h_rhs_tend.sub h_lhs_tend
    have hpos : 0 < (1 + ε) - (1 + ε / 4) := by linarith
    filter_upwards [hdiff.eventually (Ioi_mem_nhds hpos)] with n hn
    linarith
  filter_upwards [Filter.eventually_ge_atTop (2 * r),
    Erdos643LocalStar.local_starification_littleo r hr ε' hε'_pos, hev_ineq] with n hn2r hloc hineq
  obtain ⟨F, hF_unif, hF_free, hF_card⟩ := Erdos643.exists_avoiding_maximizer n r
  obtain ⟨G, hG_sub, hG_card, hG_star⟩ := hloc F hF_unif hF_free
  have hG_unif : G.IsUniform r := Erdos643LocalStar.isUniform_mono hG_sub hF_unif
  have hG_free : ¬ G.HasRepeatedDisjointUnion :=
    Erdos643LocalStar.not_hasRepeatedDisjointUnion_mono hG_sub hF_free
  have hG_nat := starified_card_bound_nat hr hn2r G hG_unif hG_free hG_star
  have hG_real : ((r - 1).factorial : ℝ) * (G.card : ℝ) ≤
      ((n : ℝ) + (r : ℝ)) ^ (r - 1) + (rankGe4Const r : ℝ) * (n : ℝ) ^ (r - 2) := by
    exact_mod_cast hG_nat
  have hF_le : ((r - 1).factorial : ℝ) * (Erdos643.forcingThreshold n r : ℝ) ≤
      ((n : ℝ) + (r : ℝ)) ^ (r - 1) +
      (rankGe4Const r : ℝ) * (n : ℝ) ^ (r - 2) +
      (ε / 4) * (n : ℝ) ^ (r - 1) +
      ((r - 1).factorial : ℝ) := by
    have hft : (Erdos643.forcingThreshold n r : ℝ) = (F.card : ℝ) + 1 := by
      rw [← hF_card]; push_cast; ring
    have hF_G : (F.card : ℝ) ≤ (G.card : ℝ) + ε' * (n : ℝ) ^ (r - 1) := by linarith
    have hmul : ((r - 1).factorial : ℝ) * (F.card : ℝ) ≤
        ((r - 1).factorial : ℝ) * (G.card : ℝ) +
        ((r - 1).factorial : ℝ) * (ε' * (n : ℝ) ^ (r - 1)) := by
      have := mul_le_mul_of_nonneg_left hF_G hfac_pos.le
      linarith
    have heps_simp : ((r - 1).factorial : ℝ) * (ε' * (n : ℝ) ^ (r - 1)) =
        (ε / 4) * (n : ℝ) ^ (r - 1) := by
      simp only [ε']
      field_simp [hfac_pos.ne']
    rw [hft, mul_add, mul_one]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ (r - 1) := pow_pos hn_pos (r - 1)
  have hpow_split : (n : ℝ) ^ (r - 1) = (n : ℝ) ^ (r - 2) * (n : ℝ) := by
    have hsub : r - 1 = (r - 2) + 1 := by omega
    rw [hsub, pow_succ]
  have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (r - 2) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact one_le_pow₀ hn1
  have hmul_ineq := mul_le_mul_of_nonneg_right hineq hn_pow_pos.le
  have hlhs_eq :
      ((1 + (r : ℝ) / (n : ℝ)) ^ (r - 1) +
        (rankGe4Const r : ℝ) / (n : ℝ) +
        ε / 4 +
        ((r - 1).factorial : ℝ) / (n : ℝ)) * (n : ℝ) ^ (r - 1) =
      ((n : ℝ) + (r : ℝ)) ^ (r - 1) +
        (rankGe4Const r : ℝ) * (n : ℝ) ^ (r - 2) +
        (ε / 4) * (n : ℝ) ^ (r - 1) +
        ((r - 1).factorial : ℝ) * (n : ℝ) ^ (r - 2) := by
    have hadd_pow : (1 + (r : ℝ) / (n : ℝ)) ^ (r - 1) * (n : ℝ) ^ (r - 1) =
        ((n : ℝ) + (r : ℝ)) ^ (r - 1) := by
      rw [← mul_pow]
      congr 1
      field_simp [hn_pos.ne']
    have hdiv_pow : ∀ c : ℝ, (c / (n : ℝ)) * (n : ℝ) ^ (r - 1) = c * (n : ℝ) ^ (r - 2) := by
      intro c
      rw [hpow_split]
      field_simp [hn_pos.ne']
    calc
      ((1 + (r : ℝ) / (n : ℝ)) ^ (r - 1) +
          (rankGe4Const r : ℝ) / (n : ℝ) +
          ε / 4 +
          ((r - 1).factorial : ℝ) / (n : ℝ)) * (n : ℝ) ^ (r - 1)
          = (1 + (r : ℝ) / (n : ℝ)) ^ (r - 1) * (n : ℝ) ^ (r - 1) +
            ((rankGe4Const r : ℝ) / (n : ℝ)) * (n : ℝ) ^ (r - 1) +
            (ε / 4) * (n : ℝ) ^ (r - 1) +
            (((r - 1).factorial : ℝ) / (n : ℝ)) * (n : ℝ) ^ (r - 1) := by ring
      _ = ((n : ℝ) + (r : ℝ)) ^ (r - 1) +
            (rankGe4Const r : ℝ) * (n : ℝ) ^ (r - 2) +
            (ε / 4) * (n : ℝ) ^ (r - 1) +
            ((r - 1).factorial : ℝ) * (n : ℝ) ^ (r - 2) := by
          rw [hadd_pow, hdiv_pow, hdiv_pow]
  have hrhs_eq :
      ((1 + ε) * (1 - (r : ℝ) / (n : ℝ)) ^ (r - 1)) * (n : ℝ) ^ (r - 1) =
      (1 + ε) * ((n : ℝ) - (r : ℝ)) ^ (r - 1) := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp [hn_pos.ne']
  rw [hlhs_eq, hrhs_eq] at hmul_ineq
  have hfac_term : ((r - 1).factorial : ℝ) ≤ ((r - 1).factorial : ℝ) * (n : ℝ) ^ (r - 2) := by
    nlinarith
  have hch_lo : ((n : ℝ) - (r : ℝ)) ^ (r - 1) ≤
      ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) := by
    have hnat : (n - r) ^ (r - 1) ≤ (r - 1).factorial * n.choose (r - 1) := by
      have h1 : (n - r) ^ (r - 1) ≤ (n - (r - 1)) ^ (r - 1) :=
        Nat.pow_le_pow_left (by omega) (r - 1)
      exact le_trans h1 (pow_sub_le_factorial_mul_choose (by omega))
    have hcast : (((n - r : ℕ) : ℝ)) ^ (r - 1) ≤
        ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega)] at hcast
  have hcombined :
      ((r - 1).factorial : ℝ) * (Erdos643.forcingThreshold n r : ℝ) ≤
      ((r - 1).factorial : ℝ) * ((1 + ε) * (n.choose (r - 1) : ℝ)) := by
    have h1 : (1 + ε) * ((n : ℝ) - (r : ℝ)) ^ (r - 1) ≤
        (1 + ε) * (((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ)) :=
      mul_le_mul_of_nonneg_left hch_lo (by linarith)
    linarith
  exact le_of_mul_le_mul_left hcombined hfac_pos

/-- Main asymptotic equivalence for Erdős Problem 643 in rank `r ≥ 4`:
`forcingThreshold n r ~ n.choose (r - 1)` as `n → ∞`. -/
theorem forcingThreshold_ge_four_isEquivalent (r : ℕ) (hr : 4 ≤ r) :
    (fun n => (Erdos643.forcingThreshold n r : ℝ)) ~[Filter.atTop]
      (fun n => (n.choose (r - 1) : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    have hup := forcingThreshold_ge_four_upper r hr (δ / 2) (by linarith)
    have hratio_tend : Tendsto (fun n : ℕ => ((r - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hev_lo : ∀ᶠ n : ℕ in atTop, ((r - 1 : ℕ) : ℝ) / (n : ℝ) < δ :=
      hratio_tend.eventually (Iio_mem_nhds hδ)
    have hev_all := (Filter.eventually_ge_atTop r).and (hup.and hev_lo)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_all
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hnr, hupper, hlo_eps⟩ := hN n hn
    have hch_pos : (0 : ℝ) < (n.choose (r - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Pi.div_apply, Real.dist_eq, abs_lt]
    constructor
    · -- Lower bound from `Erdos643Case12.forcingThreshold_ge_three_lower`.
      have hlb_nat := Erdos643Case12.forcingThreshold_ge_three_lower r (by omega) n (by omega)
      have hlb_real : ((n - 1).choose (r - 1) : ℝ) ≤ (Erdos643.forcingThreshold n r : ℝ) := by
        exact_mod_cast (le_trans (Nat.le_succ _) hlb_nat)
      -- Identity `n * (n - 1).choose (r - 1) = (n - (r - 1)) * n.choose (r - 1)`.
      have hid_nat : n * (n - 1).choose (r - 1) = (n - (r - 1)) * n.choose (r - 1) := by
        have h1 : n * (n - 1).choose (n - r) = (n - (r - 1)) * n.choose (n - (r - 1)) := by
          have := Nat.add_one_mul_choose_eq (n - 1) (n - r)
          have ha : n - 1 + 1 = n := by omega
          have hb : n - r + 1 = n - (r - 1) := by omega
          rw [ha, hb] at this
          simpa [mul_comm] using this
        rw [← Nat.choose_symm (by omega : r - 1 ≤ n - 1),
          show n - 1 - (r - 1) = n - r by omega,
          ← Nat.choose_symm (by omega : r - 1 ≤ n)]
        exact h1
      have hid_real : (n : ℝ) * ((n - 1).choose (r - 1) : ℝ) =
          ((n : ℝ) - ((r - 1 : ℕ) : ℝ)) * (n.choose (r - 1) : ℝ) := by
        have hcast : (n : ℝ) * ((n - 1).choose (r - 1) : ℝ) =
            ((n - (r - 1) : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) := by exact_mod_cast hid_nat
        rwa [Nat.cast_sub (by omega)] at hcast
      have hratio_eq : ((n - 1).choose (r - 1) : ℝ) / (n.choose (r - 1) : ℝ) =
          1 - ((r - 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [div_eq_iff hch_pos.ne']
        have : (1 - ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (n.choose (r - 1) : ℝ) =
            (((n : ℝ) - ((r - 1 : ℕ) : ℝ)) * (n.choose (r - 1) : ℝ)) / (n : ℝ) := by
          field_simp [hn_pos.ne']
        rw [this, ← hid_real]
        field_simp [hn_pos.ne']
      have hdiv_ge : 1 - ((r - 1 : ℕ) : ℝ) / (n : ℝ) ≤
          (Erdos643.forcingThreshold n r : ℝ) / (n.choose (r - 1) : ℝ) := by
        rw [← hratio_eq]
        exact div_le_div_of_nonneg_right hlb_real hch_pos.le
      linarith
    · -- Upper bound from `forcingThreshold_ge_four_upper`.
      have hdiv_le : (Erdos643.forcingThreshold n r : ℝ) / (n.choose (r - 1) : ℝ) ≤ 1 + δ / 2 :=
        (div_le_iff₀ hch_pos).mpr hupper
      linarith
  · filter_upwards [Filter.eventually_ge_atTop r] with n hn
    exact ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

end MainTheorems

end Erdos643RankGe4
end Mod_RankGe4

end Erdos643
