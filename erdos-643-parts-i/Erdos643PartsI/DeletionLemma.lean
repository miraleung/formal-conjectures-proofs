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
# Bipartite Hypergraph Deletion Lemma
-/

@[expose] public section

namespace Erdos643

open Filter Asymptotics

/- === Module: DeletionLemma === -/
section Mod_DeletionLemma
namespace Erdos643Deletion

open scoped Classical

/- ## Section 1: Core Definitions and Elementary Properties -/

section CoreDefs

variable {X Y : Type*}

/-- Common link of two vertices `x₁, x₂ ∈ X` in a bipartite 3-graph `F`. -/
def CN [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (F : Finset (X × Finset Y)) (x₁ x₂ : X) : Finset (Finset Y) :=
  ((Finset.univ : Finset Y).powersetCard 2).filter (fun p => (x₁, p) ∈ F ∧ (x₂, p) ∈ F)

/-- A family of 2-sets in `Y` is a star (including the empty family). -/
def IsStar2 (E : Finset (Finset Y)) : Prop :=
  E = ∅ ∨ ∃ v : Y, ∀ p ∈ E, v ∈ p

/-- A family of 2-sets in `Y` is a triangle `{{a,b}, {b,c}, {a,c}}` with `a < b < c`. -/
def IsTriangle2 [LinearOrder Y] (E : Finset (Finset Y)) : Prop :=
  ∃ a b c : Y, a < b ∧ b < c ∧ E = {{a, b}, {b, c}, {a, c}}

/-- Compatible pairs in `X` whose common link is not a star. -/
noncomputable def alphaSet [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (compat : X → X → Prop) (F : Finset (X × Finset Y)) :
    Finset (Finset X) :=
  ((Finset.univ : Finset X).powersetCard 2).filter
    (fun q => ∃ x₁ x₂, q = {x₁, x₂} ∧ compat x₁ x₂ ∧ ¬ IsStar2 (CN F x₁ x₂))

/-- Definition 5.1 (`Prop:3graph-relation`): good bipartite 3-graph. -/
structure IsGood [Fintype Y] [LinearOrder Y] [DecidableEq X]
    (compat : X → X → Prop) (F : Finset (X × Finset Y)) : Prop where
  incompat_dichotomy :
    ∀ x₁ x₂ : X, x₁ ≠ x₂ → ¬ compat x₁ x₂ → IsStar2 (CN F x₁ x₂) ∨ IsTriangle2 (CN F x₁ x₂)
  beta_edge_disjoint :
    ∀ x₁ x₂ x₃ x₄ : X,
      x₁ ≠ x₂ → ¬ compat x₁ x₂ → IsTriangle2 (CN F x₁ x₂) →
      x₃ ≠ x₄ → ¬ compat x₃ x₄ → IsTriangle2 (CN F x₃ x₄) →
      (CN F x₁ x₂ ∩ CN F x₃ x₄).Nonempty →
      CN F x₁ x₂ = CN F x₃ x₄
  y_pair_exceptional :
    ∀ u v : Y, u ≠ v →
      (∃ y : Y, ∃ x : X, (x, ({u, y} : Finset Y)) ∈ F ∧ (x, ({v, y} : Finset Y)) ∈ F) →
      ∃ w : Y, ∀ y : Y, y ≠ u → y ≠ v → y ≠ w →
        ∀ x₁ x₂ : X, x₁ ≠ x₂ →
          (x₁, ({u, y} : Finset Y)) ∈ F → (x₁, ({v, y} : Finset Y)) ∈ F →
          (x₂, ({u, y} : Finset Y)) ∈ F → (x₂, ({v, y} : Finset Y)) ∈ F →
          compat x₁ x₂

/- ### Elementary helper lemmas on `Finset`, `CN`, `IsStar2`, `IsTriangle2`, `IsGood` -/

lemma mem_CN_iff [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Finset (X × Finset Y)} {x₁ x₂ : X} {p : Finset Y} :
    p ∈ CN F x₁ x₂ ↔ p.card = 2 ∧ (x₁, p) ∈ F ∧ (x₂, p) ∈ F := by
  simp [CN, Finset.mem_powersetCard]

lemma CN_comm [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (F : Finset (X × Finset Y)) (x₁ x₂ : X) :
    CN F x₁ x₂ = CN F x₂ x₁ := by
  ext p
  simp only [mem_CN_iff]
  tauto

lemma CN_mono [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F' F : Finset (X × Finset Y)} (h : F' ⊆ F) (x₁ x₂ : X) :
    CN F' x₁ x₂ ⊆ CN F x₁ x₂ := by
  intro p hp
  rw [mem_CN_iff] at hp ⊢
  exact ⟨hp.1, h hp.2.1, h hp.2.2⟩

lemma isStar2_subset {E' E : Finset (Finset Y)} (hsub : E' ⊆ E) (h : IsStar2 E) :
    IsStar2 E' := by
  rcases h with rfl | ⟨v, hv⟩
  · left; exact Finset.subset_empty.mp hsub
  · right; exact ⟨v, fun p hp => hv p (hsub hp)⟩

lemma pair_ne_of_lt [LinearOrder Y] {a b c : Y} (hab : a < b) (hbc : b < c) :
    ({a, b} : Finset Y) ≠ {b, c} ∧ ({a, b} : Finset Y) ≠ {a, c} ∧ ({b, c} : Finset Y) ≠ {a, c} := by
  have hac : a < c := lt_trans hab hbc
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have ha : a ∈ ({b, c} : Finset Y) := h ▸ Finset.mem_insert_self a {b}
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> exact lt_irrefl _ (by assumption)
  · intro h
    have hb : b ∈ ({a, c} : Finset Y) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact lt_irrefl _ hab
    · exact lt_irrefl _ hbc
  · intro h
    have ha : a ∈ ({b, c} : Finset Y) := h.symm ▸ Finset.mem_insert_self a {c}
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact lt_irrefl _ hab
    · exact lt_irrefl _ hac

lemma isTriangle2_card [LinearOrder Y] {E : Finset (Finset Y)} (h : IsTriangle2 E) : E.card = 3 := by
  rcases h with ⟨a, b, c, hab, hbc, rfl⟩
  obtain ⟨h1, h2, h3⟩ := pair_ne_of_lt hab hbc
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h3]
  · simp [h1, h2]

lemma isTriangle2_nonempty [LinearOrder Y] {E : Finset (Finset Y)} (h : IsTriangle2 E) :
    E.Nonempty := by
  rw [← Finset.card_pos, isTriangle2_card h]
  omega

lemma isTriangle2_not_isStar2 [LinearOrder Y] {E : Finset (Finset Y)} (h : IsTriangle2 E) :
    ¬ IsStar2 E := by
  rcases h with ⟨a, b, c, hab, hbc, rfl⟩
  have hac : a < c := lt_trans hab hbc
  rintro (hempty | ⟨v, hv⟩)
  · have : ({a, b} : Finset Y) ∈ (∅ : Finset (Finset Y)) := by
      rw [← hempty]; simp
    exact Finset.notMem_empty _ this
  · have h1 : v ∈ ({a, b} : Finset Y) := hv _ (by simp)
    have h2 : v ∈ ({b, c} : Finset Y) := hv _ (by simp)
    have h3 : v ∈ ({a, c} : Finset Y) := hv _ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    rcases h1 with rfl | rfl
    · rcases h2 with h2 | h2
      · exact ne_of_lt hab h2
      · exact ne_of_lt hac h2
    · rcases h3 with h3 | h3
      · exact ne_of_gt hab h3
      · exact ne_of_lt hbc h3

lemma isTriangle2_subset_dichotomy [LinearOrder Y] {E' E : Finset (Finset Y)}
    (hsub : E' ⊆ E) (hT : IsTriangle2 E) :
    IsStar2 E' ∨ E' = E := by
  rcases hT with ⟨a, b, c, hab, hbc, rfl⟩
  by_cases h1 : ({a, b} : Finset Y) ∈ E'
  · by_cases h2 : ({b, c} : Finset Y) ∈ E'
    · by_cases h3 : ({a, c} : Finset Y) ∈ E'
      · right
        refine Finset.Subset.antisymm hsub ?_
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      · left; right; refine ⟨b, fun p hp => ?_⟩
        have hp' := hsub hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
        rcases hp' with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hp h3
    · left; right; refine ⟨a, fun p hp => ?_⟩
      have hp' := hsub hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl
      · simp
      · exact absurd hp h2
      · simp
  · left; right; refine ⟨c, fun p hp => ?_⟩
    have hp' := hsub hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact absurd hp h1
    · simp
    · simp

lemma isTriangle2_biUnion_eq [LinearOrder Y] (a b c : Y) :
    (({{a, b}, {b, c}, {a, c}} : Finset (Finset Y)).biUnion id) = {a, b, c} := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq]
  constructor
  · rintro ⟨s, rfl | rfl | rfl, hz⟩ <;> simp at hz <;> tauto
  · rintro (hz | hz | hz)
    · exact ⟨{a, b}, Or.inl rfl, by simp [hz]⟩
    · exact ⟨{a, b}, Or.inl rfl, by simp [hz]⟩
    · exact ⟨{b, c}, Or.inr (Or.inl rfl), by simp [hz]⟩

lemma isTriangle2_unique_verts [LinearOrder Y] {a b c a' b' c' : Y}
    (hab : a < b) (hbc : b < c) (hab' : a' < b') (hbc' : b' < c')
    (heq : ({{a, b}, {b, c}, {a, c}} : Finset (Finset Y)) = {{a', b'}, {b', c'}, {a', c'}}) :
    a = a' ∧ b = b' ∧ c = c' := by
  have hset : ({a, b, c} : Finset Y) = {a', b', c'} := by
    rw [← isTriangle2_biUnion_eq a b c, ← isTriangle2_biUnion_eq a' b' c', heq]
  have ha_mem : a ∈ ({a', b', c'} : Finset Y) := hset ▸ by simp
  have ha'_mem : a' ∈ ({a, b, c} : Finset Y) := hset.symm ▸ by simp
  have hc_mem : c ∈ ({a', b', c'} : Finset Y) := hset ▸ by simp
  have hc'_mem : c' ∈ ({a, b, c} : Finset Y) := hset.symm ▸ by simp
  have hb_mem : b ∈ ({a', b', c'} : Finset Y) := hset ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem ha'_mem hc_mem hc'_mem hb_mem
  have ha : a = a' := by
    apply le_antisymm
    · rcases ha'_mem with h | h | h
      · exact le_of_eq h.symm
      · exact le_of_lt (h ▸ hab)
      · exact le_of_lt (h ▸ lt_trans hab hbc)
    · rcases ha_mem with h | h | h
      · exact le_of_eq h.symm
      · exact le_of_lt (h ▸ hab')
      · exact le_of_lt (h ▸ lt_trans hab' hbc')
  have hc : c = c' := by
    apply le_antisymm
    · rcases hc_mem with h | h | h
      · exact le_of_lt (h ▸ lt_trans hab' hbc')
      · exact le_of_lt (h ▸ hbc')
      · exact le_of_eq h
    · rcases hc'_mem with h | h | h
      · exact le_of_lt (h ▸ lt_trans hab hbc)
      · exact le_of_lt (h ▸ hbc)
      · exact le_of_eq h
  subst ha; subst hc
  have hb : b = b' := by
    rcases hb_mem with h | h | h
    · exact absurd (h ▸ hab) (lt_irrefl _)
    · exact h
    · exact absurd (h ▸ hbc) (lt_irrefl _)
  exact ⟨rfl, hb, rfl⟩

lemma isGood_subset [Fintype Y] [LinearOrder Y] [DecidableEq X]
    {compat : X → X → Prop} {F' F : Finset (X × Finset Y)}
    (hgood : IsGood compat F) (hsub : F' ⊆ F) : IsGood compat F' where
  incompat_dichotomy := by
    intro x₁ x₂ hne hnc
    rcases hgood.incompat_dichotomy x₁ x₂ hne hnc with hS | hT
    · exact Or.inl (isStar2_subset (CN_mono hsub x₁ x₂) hS)
    · rcases isTriangle2_subset_dichotomy (CN_mono hsub x₁ x₂) hT with hS | heq
      · exact Or.inl hS
      · exact Or.inr (heq ▸ hT)
  beta_edge_disjoint := by
    intro x₁ x₂ x₃ x₄ hne1 hnc1 hT1 hne2 hnc2 hT2 hne_inter
    have h1 : CN F' x₁ x₂ = CN F x₁ x₂ := by
      rcases hgood.incompat_dichotomy x₁ x₂ hne1 hnc1 with hS | hT
      · exact absurd (isStar2_subset (CN_mono hsub x₁ x₂) hS) (isTriangle2_not_isStar2 hT1)
      · exact Finset.eq_of_subset_of_card_le (CN_mono hsub x₁ x₂)
          (by rw [isTriangle2_card hT1, isTriangle2_card hT])
    have h2 : CN F' x₃ x₄ = CN F x₃ x₄ := by
      rcases hgood.incompat_dichotomy x₃ x₄ hne2 hnc2 with hS | hT
      · exact absurd (isStar2_subset (CN_mono hsub x₃ x₄) hS) (isTriangle2_not_isStar2 hT2)
      · exact Finset.eq_of_subset_of_card_le (CN_mono hsub x₃ x₄)
          (by rw [isTriangle2_card hT2, isTriangle2_card hT])
    rw [h1, h2] at hne_inter ⊢
    exact hgood.beta_edge_disjoint x₁ x₂ x₃ x₄ hne1 hnc1 (h1 ▸ hT1) hne2 hnc2 (h2 ▸ hT2) hne_inter
  y_pair_exceptional := by
    intro u v huv ⟨y, x, h1, h2⟩
    obtain ⟨w, hw⟩ := hgood.y_pair_exceptional u v huv ⟨y, x, hsub h1, hsub h2⟩
    exact ⟨w, fun y' h1' h2' h3' x₁ x₂ hne hx1 hx2 hx3 hx4 =>
      hw y' h1' h2' h3' x₁ x₂ hne (hsub hx1) (hsub hx2) (hsub hx3) (hsub hx4)⟩

lemma CN_eq_of_triangle_subset [Fintype Y] [LinearOrder Y] [DecidableEq X]
    {compat : X → X → Prop} {F : Finset (X × Finset Y)}
    (hgood : IsGood compat F) {x₁ x₂ : X} {T : Finset (Finset Y)}
    (hne : x₁ ≠ x₂) (hnc : ¬ compat x₁ x₂) (hT : IsTriangle2 T) (hsub : T ⊆ CN F x₁ x₂) :
    CN F x₁ x₂ = T := by
  rcases hgood.incompat_dichotomy x₁ x₂ hne hnc with hS | hT'
  · exact absurd (isStar2_subset hsub hS) (isTriangle2_not_isStar2 hT)
  · exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [isTriangle2_card hT, isTriangle2_card hT'])).symm

lemma pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b} : Finset α) = {a, c} ↔ b = c := by
  constructor
  · intro h
    have hb : b ∈ ({a, c} : Finset α) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    exact hb.resolve_left hab.symm
  · rintro rfl; rfl

end CoreDefs

/- ## Section 2: Part 1 — Bipartite Graph Diagonal Removal (`lem:graph-remove-diagonals`) -/

section GraphRemoval

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Common neighbors in `Y` of `x₁, x₂ ∈ X` in bipartite graph `H ⊆ X × Y`. -/
def CNX (H : Finset (X × Y)) (x₁ x₂ : X) : Finset Y :=
  Finset.univ.filter (fun y => (x₁, y) ∈ H ∧ (x₂, y) ∈ H)

/-- Common neighbors in `X` of `y₁, y₂ ∈ Y` in bipartite graph `H ⊆ X × Y`. -/
def CNY (H : Finset (X × Y)) (y₁ y₂ : Y) : Finset X :=
  Finset.univ.filter (fun x => (x, y₁) ∈ H ∧ (x, y₂) ∈ H)

/-- `X`-side diagonals of `H`: pairs `{x₁, x₂}` with at least 2 common neighbors in `Y`. -/
noncomputable def DX (H : Finset (X × Y)) : Finset (Finset X) :=
  ((Finset.univ : Finset X).powersetCard 2).filter
    (fun q => ∃ x₁ x₂, q = {x₁, x₂} ∧ 2 ≤ (CNX H x₁ x₂).card)

/-- `Y`-side diagonals of `H`: pairs `{y₁, y₂}` with at least 2 common neighbors in `X`. -/
noncomputable def DY (H : Finset (X × Y)) : Finset (Finset Y) :=
  ((Finset.univ : Finset Y).powersetCard 2).filter
    (fun p => ∃ y₁ y₂, p = {y₁, y₂} ∧ 2 ≤ (CNY H y₁ y₂).card)

/-- A set of `X`-vertices is pairwise compatible. -/
def IsCompatSet (compat : X → X → Prop) (S : Finset X) : Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → compat x₁ x₂

/-- Ordered compatible 3-chains `(x₁, x₂, x₃)` with a common neighbor in `H` (`dfn:T-H`). -/
noncomputable def graphTriples (compat : X → X → Prop) (H : Finset (X × Y)) :
    Finset (X × X × X) :=
  ((Finset.univ : Finset X) ×ˢ ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X))).filter
    (fun t =>
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
      ({t.1, t.2.1} : Finset X) ∈ DX H ∧ ({t.2.1, t.2.2} : Finset X) ∈ DX H ∧
      compat t.1 t.2.1 ∧ compat t.2.1 t.2.2 ∧
      ∃ y : Y, (t.1, y) ∈ H ∧ (t.2.1, y) ∈ H ∧ (t.2.2, y) ∈ H)

omit [Fintype X] in
lemma CNX_comm (H : Finset (X × Y)) (x₁ x₂ : X) : CNX H x₁ x₂ = CNX H x₂ x₁ := by
  ext y; simp [CNX, and_comm]

omit [Fintype Y] in
lemma CNY_comm (H : Finset (X × Y)) (y₁ y₂ : Y) : CNY H y₁ y₂ = CNY H y₂ y₁ := by
  ext x; simp [CNY, and_comm]

omit [Fintype X] in
lemma CNX_mono {H' H : Finset (X × Y)} (h : H' ⊆ H) (x₁ x₂ : X) :
    CNX H' x₁ x₂ ⊆ CNX H x₁ x₂ := by
  intro y hy; simp only [CNX, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact ⟨h hy.1, h hy.2⟩

omit [Fintype Y] in
lemma CNY_mono {H' H : Finset (X × Y)} (h : H' ⊆ H) (y₁ y₂ : Y) :
    CNY H' y₁ y₂ ⊆ CNY H y₁ y₂ := by
  intro x hx; simp only [CNY, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨h hx.1, h hx.2⟩

lemma mem_DX_pair_iff {H : Finset (X × Y)} {x₁ x₂ : X} :
    ({x₁, x₂} : Finset X) ∈ DX H ↔ x₁ ≠ x₂ ∧ 2 ≤ (CNX H x₁ x₂).card := by
  simp only [DX, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hcard, u, v, heq, hle⟩
    have hne : x₁ ≠ x₂ := by
      intro h; subst h; simp at hcard
    refine ⟨hne, ?_⟩
    have hu : u ∈ ({x₁, x₂} : Finset X) := heq ▸ by simp
    have hv : v ∈ ({x₁, x₂} : Finset X) := heq ▸ by simp
    have huv : u ≠ v := by
      intro h; subst h; rw [heq] at hcard; simp at hcard
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hle
    · rwa [CNX_comm]
    · exact absurd rfl huv
  · rintro ⟨hne, hle⟩
    exact ⟨Finset.card_pair hne, x₁, x₂, rfl, hle⟩

lemma mem_DY_pair_iff {H : Finset (X × Y)} {y₁ y₂ : Y} :
    ({y₁, y₂} : Finset Y) ∈ DY H ↔ y₁ ≠ y₂ ∧ 2 ≤ (CNY H y₁ y₂).card := by
  simp only [DY, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hcard, u, v, heq, hle⟩
    have hne : y₁ ≠ y₂ := by
      intro h; subst h; simp at hcard
    refine ⟨hne, ?_⟩
    have hu : u ∈ ({y₁, y₂} : Finset Y) := heq ▸ by simp
    have hv : v ∈ ({y₁, y₂} : Finset Y) := heq ▸ by simp
    have huv : u ≠ v := by
      intro h; subst h; rw [heq] at hcard; simp at hcard
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hle
    · rwa [CNY_comm]
    · exact absurd rfl huv
  · rintro ⟨hne, hle⟩
    exact ⟨Finset.card_pair hne, y₁, y₂, rfl, hle⟩

lemma DX_mono {H' H : Finset (X × Y)} (h : H' ⊆ H) : DX H' ⊆ DX H := by
  intro q hq
  simp only [DX, Finset.mem_filter] at hq ⊢
  rcases hq with ⟨hmem, x₁, x₂, rfl, hle⟩
  exact ⟨hmem, x₁, x₂, rfl, le_trans hle (Finset.card_le_card (CNX_mono h x₁ x₂))⟩

lemma DY_mono {H' H : Finset (X × Y)} (h : H' ⊆ H) : DY H' ⊆ DY H := by
  intro p hp
  simp only [DY, Finset.mem_filter] at hp ⊢
  rcases hp with ⟨hmem, y₁, y₂, rfl, hle⟩
  exact ⟨hmem, y₁, y₂, rfl, le_trans hle (Finset.card_le_card (CNY_mono h y₁ y₂))⟩

lemma graphTriples_mono {compat : X → X → Prop} {H' H : Finset (X × Y)} (h : H' ⊆ H) :
    graphTriples compat H' ⊆ graphTriples compat H := by
  intro t ht
  simp only [graphTriples, Finset.mem_filter] at ht ⊢
  rcases ht with ⟨hmem, h1, h2, h3, h4, h5, h6, h7, y, hy1, hy2, hy3⟩
  exact ⟨hmem, h1, h2, h3, DX_mono h h4, DX_mono h h5, h6, h7, y, h hy1, h hy2, h hy3⟩

/-- Lemma 6.3 (`lem:graph-remove-diagonals`): bipartite graph diagonal removal with compatibility. -/
theorem graph_remove_diagonals
    (compat : X → X → Prop)
    (hcompat_symm : ∀ x₁ x₂, compat x₁ x₂ → compat x₂ x₁)
    (H : Finset (X × Y))
    (PX : Finset (Finset X)) (PY : Finset (Finset Y))
    (hPX_card : ∀ q ∈ PX, q.card = 2)
    (hPY_card : ∀ p ∈ PY, p.card = 2)
    (hLX : ∀ q ∈ DX H \ PX, IsCompatSet compat q)
    (hLY : ∀ p ∈ DY H \ PY, ∀ y₁ y₂, p = {y₁, y₂} → IsCompatSet compat (CNY H y₁ y₂)) :
    ∃ H' ⊆ H,
      H.card - H'.card ≤ PX.card + PY.card + (graphTriples compat H).card ∧
      ∀ x₁ x₂ : X, ({x₁, x₂} : Finset X) ∈ PX → ¬ compat x₁ x₂ → CNX H' x₁ x₂ = ∅ := by
  -- Strong induction on `PX.card`
  suffices ∀ n : ℕ, ∀ (H : Finset (X × Y)) (PX : Finset (Finset X)) (PY : Finset (Finset Y)),
      PX.card ≤ n →
      (∀ q ∈ PX, q.card = 2) →
      (∀ p ∈ PY, p.card = 2) →
      (∀ q ∈ DX H \ PX, IsCompatSet compat q) →
      (∀ p ∈ DY H \ PY, ∀ y₁ y₂, p = {y₁, y₂} → IsCompatSet compat (CNY H y₁ y₂)) →
      ∃ H' ⊆ H,
        H.card - H'.card ≤ PX.card + PY.card + (graphTriples compat H).card ∧
        ∀ x₁ x₂ : X, ({x₁, x₂} : Finset X) ∈ PX → ¬ compat x₁ x₂ → CNX H' x₁ x₂ = ∅ by
    exact this PX.card H PX PY le_rfl hPX_card hPY_card hLX hLY
  intro n
  induction n with
  | zero =>
    intro H PX PY hcard _ _ _ _
    have hPX_empty : PX = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨H, Finset.Subset.refl H, by simp, fun x₁ x₂ hmem _ => ?_⟩
    rw [hPX_empty] at hmem
    exact absurd hmem (Finset.notMem_empty _)
  | succ n ih =>
    intro H PX PY hcard hPX_card hPY_card hLX hLY
    by_cases h_exists : ∃ x₁ x₂ : X, ({x₁, x₂} : Finset X) ∈ PX ∧ ¬ compat x₁ x₂
    · rcases h_exists with ⟨x, x', hxx'_PX, hnc_xx'⟩
      have hne_xx' : x ≠ x' := by
        intro h; subst h
        have hc := hPX_card _ hxx'_PX
        simp at hc
      -- Split on `(CNX H x x').card`: 0, 1, or ≥ 2
      by_cases hcd0 : (CNX H x x').card = 0
      · -- Case 1: codegree 0
        have hCN0 : CNX H x x' = ∅ := Finset.card_eq_zero.mp hcd0
        let PX' := PX.erase ({x, x'} : Finset X)
        have hPX'_card_lt : PX'.card ≤ n := by
          have : PX'.card + 1 = PX.card := Finset.card_erase_add_one hxx'_PX
          omega
        have hLX' : ∀ q ∈ DX H \ PX', IsCompatSet compat q := by
          intro q hq
          rw [Finset.mem_sdiff] at hq
          by_cases hqeq : q = {x, x'}
          · subst hqeq
            have h2 := (mem_DX_pair_iff.mp hq.1).2
            omega
          · exact hLX q (Finset.mem_sdiff.mpr ⟨hq.1, fun hmem => hq.2 (Finset.mem_erase.mpr ⟨hqeq, hmem⟩)⟩)
        obtain ⟨H', hH'_sub, hH'_cost, hH'_cd⟩ :=
          ih H PX' PY hPX'_card_lt
            (fun q hq => hPX_card q (Finset.mem_of_mem_erase hq))
            hPY_card hLX' hLY
        refine ⟨H', hH'_sub, ?_, ?_⟩
        · have : PX'.card + 1 = PX.card := Finset.card_erase_add_one hxx'_PX
          omega
        · intro u₁ u₂ hu_PX hnc_u
          by_cases heq : ({u₁, u₂} : Finset X) = {x, x'}
          · have hu₁ : u₁ ∈ ({x, x'} : Finset X) := heq ▸ by simp
            have hu₂ : u₂ ∈ ({x, x'} : Finset X) := heq ▸ by simp
            have hne_u : u₁ ≠ u₂ := by
              intro h; subst h; have hc := hPX_card _ hu_PX; simp at hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
            have hsub := CNX_mono hH'_sub u₁ u₂
            rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
            · exact absurd rfl hne_u
            · exact Finset.subset_empty.mp (hCN0 ▸ hsub)
            · rw [CNX_comm H] at hsub; exact Finset.subset_empty.mp (hCN0 ▸ hsub)
            · exact absurd rfl hne_u
          · exact hH'_cd u₁ u₂ (Finset.mem_erase.mpr ⟨heq, hu_PX⟩) hnc_u
      · by_cases hcd1 : (CNX H x x').card = 1
        · -- Case 2: codegree 1
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcd1
          have hy_mem : y ∈ CNX H x x' := by rw [hy_eq]; simp
          have hxy_H : (x, y) ∈ H := (Finset.mem_filter.mp hy_mem).2.1
          let H1 := H.erase (x, y)
          let PX' := PX.erase ({x, x'} : Finset X)
          have hH1_sub : H1 ⊆ H := Finset.erase_subset _ _
          have hH1_card : H1.card + 1 = H.card := Finset.card_erase_add_one hxy_H
          have hPX'_card_eq : PX'.card + 1 = PX.card := Finset.card_erase_add_one hxx'_PX
          have hCN1_xx' : CNX H1 x x' = ∅ := by
            ext w
            simp only [CNX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro hw1 hw2
            have hw_old : w ∈ CNX H x x' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH1_sub hw1, hH1_sub hw2⟩
            rw [hy_eq, Finset.mem_singleton] at hw_old
            subst hw_old
            exact (Finset.mem_erase.mp hw1).1 rfl
          have hLX' : ∀ q ∈ DX H1 \ PX', IsCompatSet compat q := by
            intro q hq
            rw [Finset.mem_sdiff] at hq
            by_cases hqeq : q = {x, x'}
            · subst hqeq
              have h2 := (mem_DX_pair_iff.mp hq.1).2
              rw [hCN1_xx'] at h2; simp at h2
            · exact hLX q (Finset.mem_sdiff.mpr
                ⟨DX_mono hH1_sub hq.1, fun hmem => hq.2 (Finset.mem_erase.mpr ⟨hqeq, hmem⟩)⟩)
          have hLY' : ∀ p ∈ DY H1 \ PY, ∀ y₁ y₂, p = {y₁, y₂} → IsCompatSet compat (CNY H1 y₁ y₂) := by
            intro p hp y₁ y₂ hp_eq u₁ hu₁ u₂ hu₂ hne
            have hp' : p ∈ DY H \ PY :=
              Finset.mem_sdiff.mpr ⟨DY_mono hH1_sub (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
            exact hLY p hp' y₁ y₂ hp_eq u₁ (CNY_mono hH1_sub _ _ hu₁) u₂ (CNY_mono hH1_sub _ _ hu₂) hne
          obtain ⟨H', hH'_sub, hH'_cost, hH'_cd⟩ :=
            ih H1 PX' PY (by omega)
              (fun q hq => hPX_card q (Finset.mem_of_mem_erase hq))
              hPY_card hLX' hLY'
          have hT_le : (graphTriples compat H1).card ≤ (graphTriples compat H).card :=
            Finset.card_le_card (graphTriples_mono hH1_sub)
          have hH'_sub_H : H' ⊆ H := Finset.Subset.trans hH'_sub hH1_sub
          have hH'_le_H1 : H'.card ≤ H1.card := Finset.card_le_card hH'_sub
          refine ⟨H', hH'_sub_H, by omega, ?_⟩
          intro u₁ u₂ hu_PX hnc_u
          by_cases heq : ({u₁, u₂} : Finset X) = {x, x'}
          · have hu₁ : u₁ ∈ ({x, x'} : Finset X) := heq ▸ by simp
            have hu₂ : u₂ ∈ ({x, x'} : Finset X) := heq ▸ by simp
            have hne_u : u₁ ≠ u₂ := by
              intro h; subst h; have hc := hPX_card _ hu_PX; simp at hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
            have hsub := CNX_mono hH'_sub u₁ u₂
            rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
            · exact absurd rfl hne_u
            · exact Finset.subset_empty.mp (hCN1_xx' ▸ hsub)
            · rw [CNX_comm H1] at hsub; exact Finset.subset_empty.mp (hCN1_xx' ▸ hsub)
            · exact absurd rfl hne_u
          · exact hH'_cd u₁ u₂ (Finset.mem_erase.mpr ⟨heq, hu_PX⟩) hnc_u
        · -- Case 3: codegree ≥ 2
          have hcd2 : 2 ≤ (CNX H x x').card := by omega
          obtain ⟨y, hy_CN⟩ := Finset.card_pos.mp (by omega : 0 < (CNX H x x').card)
          have hxy_H : (x, y) ∈ H := (Finset.mem_filter.mp hy_CN).2.1
          have hx'y_H : (x', y) ∈ H := (Finset.mem_filter.mp hy_CN).2.2
          let LX := DX H \ PX
          let LY := DY H \ PY
          let U : Finset X := Finset.univ.filter (fun u => ({x, u} : Finset X) ∈ PX ∧ (u, y) ∈ H)
          let U' : Finset X := Finset.univ.filter (fun u' => ({x, u'} : Finset X) ∈ LX ∧ (u', y) ∈ H)
          let V : Finset Y := Finset.univ.filter (fun v => ({y, v} : Finset Y) ∈ PY ∧ (x, v) ∈ H)
          let V' : Finset Y := Finset.univ.filter (fun v' => ({y, v'} : Finset Y) ∈ LY ∧ (x, v') ∈ H)
          let Ts : Finset (X × X) := (U' ×ˢ U').filter (fun p => p.1 ≠ p.2 ∧ ¬ compat p.1 p.2)
          let U'' : Finset X := Ts.image Prod.fst
          -- Basic membership/disjointness facts
          have hx'_U : x' ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxx'_PX, hx'y_H⟩
          have hU_ne_x : ∀ u ∈ U, u ≠ x := by
            intro u hu hux; subst hux
            have hc := hPX_card _ (Finset.mem_filter.mp hu).2.1
            simp at hc
          have hU'_ne_x : ∀ u' ∈ U', u' ≠ x := by
            intro u' hu' hux; subst hux
            have hmem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu').2.1).1
            exact (mem_DX_pair_iff.mp hmem).1 rfl
          have hV_ne_y : ∀ v ∈ V, v ≠ y := by
            intro v hv hvy; subst hvy
            have hc := hPY_card _ (Finset.mem_filter.mp hv).2.1
            simp at hc
          have hV'_ne_y : ∀ v' ∈ V', v' ≠ y := by
            intro v' hv' hvy; subst hvy
            have hmem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv').2.1).1
            exact (mem_DY_pair_iff.mp hmem).1 rfl
          have hU''_sub_U' : U'' ⊆ U' := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
            exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          -- Deleted edges and updated sets
          let R_V : Finset (X × Y) := V.image (fun v => (x, v))
          let R_U : Finset (X × Y) := (U ∪ U'').image (fun u => (u, y))
          let H1 : Finset (X × Y) := H \ (R_V ∪ R_U)
          let PX_rem : Finset (Finset X) := U.image (fun u => ({x, u} : Finset X))
          let PY_rem : Finset (Finset Y) := V.image (fun v => ({y, v} : Finset Y))
          let PX' : Finset (Finset X) := PX \ PX_rem
          let PY' : Finset (Finset Y) := PY \ PY_rem
          have hH1_sub : H1 ⊆ H := Finset.sdiff_subset
          have hPX_rem_sub : PX_rem ⊆ PX := by
            intro q hq; rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
            exact (Finset.mem_filter.mp hu).2.1
          have hPY_rem_sub : PY_rem ⊆ PY := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
            exact (Finset.mem_filter.mp hv).2.1
          have hPX_rem_card : PX_rem.card = U.card := by
            apply Finset.card_image_of_injOn
            intro u₁ hu₁ u₂ hu₂ heq
            exact (pair_eq_pair_iff (hU_ne_x u₁ hu₁).symm (hU_ne_x u₂ hu₂).symm).mp heq
          have hPY_rem_card : PY_rem.card = V.card := by
            apply Finset.card_image_of_injOn
            intro v₁ hv₁ v₂ hv₂ heq
            exact (pair_eq_pair_iff (hV_ne_y v₁ hv₁).symm (hV_ne_y v₂ hv₂).symm).mp heq
          have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x', hx'_U⟩
          have hPX'_card_add : PX'.card + U.card = PX.card := by
            have := Finset.card_sdiff_add_card_eq_card hPX_rem_sub
            change PX'.card + PX_rem.card = PX.card at this
            omega
          have hPY'_card_add : PY'.card + V.card = PY.card := by
            have := Finset.card_sdiff_add_card_eq_card hPY_rem_sub
            change PY'.card + PY_rem.card = PY.card at this
            omega
          -- Claim `clm:R`: edge deletion count
          have hRV_RU_sub : R_V ∪ R_U ⊆ H := by
            intro e he
            rcases Finset.mem_union.mp he with hV_e | hU_e
            · rcases Finset.mem_image.mp hV_e with ⟨v, hv, rfl⟩
              exact (Finset.mem_filter.mp hv).2.2
            · rcases Finset.mem_image.mp hU_e with ⟨u, hu, rfl⟩
              rcases Finset.mem_union.mp hu with hu1 | hu2
              · exact (Finset.mem_filter.mp hu1).2.2
              · exact (Finset.mem_filter.mp (hU''_sub_U' hu2)).2.2
          have hH1_cost : H.card - H1.card ≤ U.card + V.card + Ts.card := by
            have hdiff : H.card - H1.card = (R_V ∪ R_U).card := by
              have := Finset.card_sdiff_add_card_eq_card hRV_RU_sub
              change H1.card + (R_V ∪ R_U).card = H.card at this
              omega
            have h1 : (R_V ∪ R_U).card ≤ R_V.card + R_U.card := Finset.card_union_le _ _
            have h2 : R_V.card ≤ V.card := Finset.card_image_le
            have h3 : R_U.card ≤ (U ∪ U'').card := Finset.card_image_le
            have h4 : (U ∪ U'').card ≤ U.card + U''.card := Finset.card_union_le _ _
            have h5 : U''.card ≤ Ts.card := Finset.card_image_le
            omega
          -- Claim `clm:Case-3-CN` (1) & (2)
          have hCN_xu : ∀ u ∈ U ∪ U', ∀ w ∈ CNX H x u, w = y ∨ w ∈ V ∨ w ∈ V' := by
            intro u hu w hw
            by_cases hwy : w = y
            · exact Or.inl hwy
            · right
              have hu_ne : u ≠ x := by
                rcases Finset.mem_union.mp hu with hu1 | hu2
                · exact hU_ne_x u hu1
                · exact hU'_ne_x u hu2
              have huy : (u, y) ∈ H := by
                rcases Finset.mem_union.mp hu with hu1 | hu2
                · exact (Finset.mem_filter.mp hu1).2.2
                · exact (Finset.mem_filter.mp hu2).2.2
              have hxw : (x, w) ∈ H := (Finset.mem_filter.mp hw).2.1
              have huw : (u, w) ∈ H := (Finset.mem_filter.mp hw).2.2
              have h2CN : 2 ≤ (CNY H y w).card := by
                have hsub : ({x, u} : Finset X) ⊆ CNY H y w := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy_H, hxw⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy, huw⟩
                calc 2 = ({x, u} : Finset X).card := (Finset.card_pair hu_ne.symm).symm
                  _ ≤ (CNY H y w).card := Finset.card_le_card hsub
              have hyw_DY : ({y, w} : Finset Y) ∈ DY H :=
                mem_DY_pair_iff.mpr ⟨Ne.symm hwy, h2CN⟩
              by_cases hPY_mem : ({y, w} : Finset Y) ∈ PY
              · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPY_mem, hxw⟩)
              · exact Or.inr (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hyw_DY, hPY_mem⟩, hxw⟩)
          have hCN_yv : ∀ v ∈ V ∪ V', ∀ z ∈ CNY H y v, z = x ∨ z ∈ U ∨ z ∈ U' := by
            intro v hv z hz
            by_cases hzx : z = x
            · exact Or.inl hzx
            · right
              have hv_ne : v ≠ y := by
                rcases Finset.mem_union.mp hv with hv1 | hv2
                · exact hV_ne_y v hv1
                · exact hV'_ne_y v hv2
              have hxv : (x, v) ∈ H := by
                rcases Finset.mem_union.mp hv with hv1 | hv2
                · exact (Finset.mem_filter.mp hv1).2.2
                · exact (Finset.mem_filter.mp hv2).2.2
              have hzy : (z, y) ∈ H := (Finset.mem_filter.mp hz).2.1
              have hzv : (z, v) ∈ H := (Finset.mem_filter.mp hz).2.2
              have h2CN : 2 ≤ (CNX H x z).card := by
                have hsub : ({y, v} : Finset Y) ⊆ CNX H x z := by
                  intro w hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy_H, hzy⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, hzv⟩
                calc 2 = ({y, v} : Finset Y).card := (Finset.card_pair hv_ne.symm).symm
                  _ ≤ (CNX H x z).card := Finset.card_le_card hsub
              have hxz_DX : ({x, z} : Finset X) ∈ DX H :=
                mem_DX_pair_iff.mpr ⟨Ne.symm hzx, h2CN⟩
              by_cases hPX_mem : ({x, z} : Finset X) ∈ PX
              · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPX_mem, hzy⟩)
              · exact Or.inr (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hxz_DX, hPX_mem⟩, hzy⟩)
          have hCN1_xu : ∀ u ∈ U ∪ U'', ∀ w ∈ CNX H1 x u, w ∈ V' := by
            intro u hu w hw
            have hu_UU' : u ∈ U ∪ U' := by
              rcases Finset.mem_union.mp hu with h1 | h2
              · exact Finset.mem_union_left _ h1
              · exact Finset.mem_union_right _ (hU''_sub_U' h2)
            have hw_H := CNX_mono hH1_sub x u hw
            rcases hCN_xu u hu_UU' w hw_H with hwy | hwV | hwV'
            · subst hwy
              have huy_H1 : (u, w) ∈ H1 := (Finset.mem_filter.mp hw).2.2
              have huy_RU : (u, w) ∈ R_U := Finset.mem_image.mpr ⟨u, hu, rfl⟩
              exact absurd (Finset.mem_union_right _ huy_RU) (Finset.mem_sdiff.mp huy_H1).2
            · have hxw_H1 : (x, w) ∈ H1 := (Finset.mem_filter.mp hw).2.1
              have hxw_RV : (x, w) ∈ R_V := Finset.mem_image.mpr ⟨w, hwV, rfl⟩
              exact absurd (Finset.mem_union_left _ hxw_RV) (Finset.mem_sdiff.mp hxw_H1).2
            · exact hwV'
          have hCN1_yv : ∀ v ∈ V, ∀ z ∈ CNY H1 y v, z = x ∨ (z ∈ U' ∧ z ∉ U'') := by
            intro v hv z hz
            have hz_H := CNY_mono hH1_sub y v hz
            rcases hCN_yv v (Finset.mem_union_left _ hv) z hz_H with rfl | hzU | hzU'
            · exact Or.inl rfl
            · have hzy_H1 : (z, y) ∈ H1 := (Finset.mem_filter.mp hz).2.1
              have hzy_RU : (z, y) ∈ R_U :=
                Finset.mem_image.mpr ⟨z, Finset.mem_union_left _ hzU, rfl⟩
              exact absurd (Finset.mem_union_right _ hzy_RU) (Finset.mem_sdiff.mp hzy_H1).2
            · right; refine ⟨hzU', fun hzU'' => ?_⟩
              have hzy_H1 : (z, y) ∈ H1 := (Finset.mem_filter.mp hz).2.1
              have hzy_RU : (z, y) ∈ R_U :=
                Finset.mem_image.mpr ⟨z, Finset.mem_union_right _ hzU'', rfl⟩
              exact absurd (Finset.mem_union_right _ hzy_RU) (Finset.mem_sdiff.mp hzy_H1).2
          -- Helper: if `u ∈ U` has ANY common neighbor with `x` in `H1`, then `compat x u`
          have hU_compat_of_CN1 : ∀ u ∈ U, (CNX H1 x u).Nonempty → compat x u := by
            intro u hu ⟨w, hw⟩
            have hwV' : w ∈ V' := hCN1_xu u (Finset.mem_union_left _ hu) w hw
            have hyw_LY : ({y, w} : Finset Y) ∈ LY := (Finset.mem_filter.mp hwV').2.1
            have huy_H : (u, y) ∈ H := (Finset.mem_filter.mp hu).2.2
            have hxw_H : (x, w) ∈ H := hH1_sub (Finset.mem_filter.mp hw).2.1
            have huw_H : (u, w) ∈ H := hH1_sub (Finset.mem_filter.mp hw).2.2
            have hx_CNY : x ∈ CNY H y w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy_H, hxw_H⟩
            have hu_CNY : u ∈ CNY H y w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy_H, huw_H⟩
            exact hLY ({y, w}) hyw_LY y w rfl x hx_CNY u hu_CNY (hU_ne_x u hu).symm
          -- Claim `clm:L`: invariants hold for `(H1, PX', PY')`
          have hLX1 : ∀ q ∈ DX H1 \ PX', IsCompatSet compat q := by
            intro q hq
            rw [Finset.mem_sdiff] at hq
            by_cases hq_PX : q ∈ PX
            · have hq_rem : q ∈ PX_rem := by
                by_contra hnot
                exact hq.2 (Finset.mem_sdiff.mpr ⟨hq_PX, hnot⟩)
              rcases Finset.mem_image.mp hq_rem with ⟨u, hu, rfl⟩
              have h2 := (mem_DX_pair_iff.mp hq.1).2
              have hne_CN : (CNX H1 x u).Nonempty := Finset.card_pos.mp (by omega)
              have hcxu : compat x u := hU_compat_of_CN1 u hu hne_CN
              intro a ha b hb hab
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact absurd rfl hab
              · exact hcxu
              · exact hcompat_symm _ _ hcxu
              · exact absurd rfl hab
            · exact hLX q (Finset.mem_sdiff.mpr ⟨DX_mono hH1_sub hq.1, hq_PX⟩)
          have hLY1 : ∀ p ∈ DY H1 \ PY', ∀ y₁ y₂, p = {y₁, y₂} → IsCompatSet compat (CNY H1 y₁ y₂) := by
            intro p hp y₁ y₂ hp_eq
            rw [Finset.mem_sdiff] at hp
            by_cases hp_PY : p ∈ PY
            · have hp_rem : p ∈ PY_rem := by
                by_contra hnot
                exact hp.2 (Finset.mem_sdiff.mpr ⟨hp_PY, hnot⟩)
              rcases Finset.mem_image.mp hp_rem with ⟨v, hv, hv_eq⟩
              have hCNY_eq : CNY H1 y₁ y₂ = CNY H1 y v := by
                have hp_eq' : ({y₁, y₂} : Finset Y) = {y, v} := hp_eq.symm.trans hv_eq.symm
                have hy1_mem : y₁ ∈ ({y, v} : Finset Y) := hp_eq' ▸ by simp
                have hy2_mem : y₂ ∈ ({y, v} : Finset Y) := hp_eq' ▸ by simp
                have hne_y12 : y₁ ≠ y₂ := by
                  intro h; subst h
                  have hc := hPY_card _ hp_PY
                  rw [hp_eq] at hc; simp at hc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_mem hy2_mem
                rcases hy1_mem with h1 | h1 <;> rcases hy2_mem with h2 | h2
                · exact absurd (h1.trans h2.symm) hne_y12
                · rw [h1, h2]
                · rw [h1, h2]; exact CNY_comm H1 v y
                · exact absurd (h1.trans h2.symm) hne_y12
              rw [hCNY_eq]
              intro w₁ hw₁ w₂ hw₂ hne_w
              rcases hCN1_yv v hv w₁ hw₁ with hw1_x | ⟨hw1_U', hw1_not⟩
              · rcases hCN1_yv v hv w₂ hw₂ with hw2_x | ⟨hw2_U', _⟩
                · exact absurd (hw1_x.trans hw2_x.symm) hne_w
                · rw [hw1_x] at hne_w ⊢
                  have hxw2_LX : ({x, w₂} : Finset X) ∈ LX := (Finset.mem_filter.mp hw2_U').2.1
                  exact hLX ({x, w₂}) hxw2_LX x (by simp) w₂ (by simp) hne_w
              · rcases hCN1_yv v hv w₂ hw₂ with hw2_x | ⟨hw2_U', _⟩
                · rw [hw2_x] at hne_w ⊢
                  have hxw1_LX : ({x, w₁} : Finset X) ∈ LX := (Finset.mem_filter.mp hw1_U').2.1
                  exact hLX ({x, w₁}) hxw1_LX w₁ (by simp) x (by simp) hne_w
                · by_contra hnc
                  have hp_Ts : (w₁, w₂) ∈ Ts :=
                    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw1_U', hw2_U'⟩, hne_w, hnc⟩
                  exact hw1_not (Finset.mem_image.mpr ⟨(w₁, w₂), hp_Ts, rfl⟩)
            · intro u₁ hu₁ u₂ hu₂ hne
              exact hLY p (Finset.mem_sdiff.mpr ⟨DY_mono hH1_sub hp.1, hp_PY⟩) y₁ y₂ hp_eq
                u₁ (CNY_mono hH1_sub _ _ hu₁) u₂ (CNY_mono hH1_sub _ _ hu₂) hne
          -- Claim `clm:T`: `Ts` maps injectively into `graphTriples compat H \ graphTriples compat H1`
          let Ts3 : Finset (X × X × X) := Ts.image (fun p => (p.1, x, p.2))
          have hTs3_card : Ts3.card = Ts.card := by
            apply Finset.card_image_of_injective
            intro p₁ p₂ hp
            simp only [Prod.mk.injEq] at hp
            exact Prod.ext hp.1 hp.2.2
          have hTs3_sub_T : Ts3 ⊆ graphTriples compat H := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨⟨u₁, u₂⟩, hp_Ts, rfl⟩
            simp only [Ts, Finset.mem_filter, Finset.mem_product] at hp_Ts
            rcases hp_Ts with ⟨⟨hu1_U', hu2_U'⟩, hne12, _⟩
            have hu1_LX : ({x, u₁} : Finset X) ∈ LX := (Finset.mem_filter.mp hu1_U').2.1
            have hu2_LX : ({x, u₂} : Finset X) ∈ LX := (Finset.mem_filter.mp hu2_U').2.1
            have hu1y : (u₁, y) ∈ H := (Finset.mem_filter.mp hu1_U').2.2
            have hu2y : (u₂, y) ∈ H := (Finset.mem_filter.mp hu2_U').2.2
            have hu1_ne_x : u₁ ≠ x := hU'_ne_x u₁ hu1_U'
            have hu2_ne_x : u₂ ≠ x := hU'_ne_x u₂ hu2_U'
            have hc1 : compat u₁ x := hLX _ hu1_LX u₁ (by simp) x (by simp) hu1_ne_x
            have hc2 : compat x u₂ := hLX _ hu2_LX x (by simp) u₂ (by simp) hu2_ne_x.symm
            have hDX1 : ({u₁, x} : Finset X) ∈ DX H := by
              rw [Finset.pair_comm]; exact (Finset.mem_sdiff.mp hu1_LX).1
            have hDX2 : ({x, u₂} : Finset X) ∈ DX H := (Finset.mem_sdiff.mp hu2_LX).1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hu1_ne_x, hu2_ne_x.symm, hne12, hDX1, hDX2, hc1, hc2, y,
                hu1y, hxy_H, hu2y⟩
          have hTs3_disj_T1 : Disjoint Ts3 (graphTriples compat H1) := by
            rw [Finset.disjoint_left]
            intro t ht_Ts3 ht_T1
            rcases Finset.mem_image.mp ht_Ts3 with ⟨⟨u₁, u₂⟩, hp_Ts, rfl⟩
            have hp_Ts' := hp_Ts
            simp only [Ts, Finset.mem_filter, Finset.mem_product] at hp_Ts'
            rcases hp_Ts' with ⟨⟨hu1_U', hu2_U'⟩, hne12, hnc12⟩
            have ht_T1' := (Finset.mem_filter.mp ht_T1).2
            rcases ht_T1'.2.2.2.2.2.2.2 with ⟨w, hw1, hwx, hw2⟩
            have hu1_U'' : u₁ ∈ U'' := Finset.mem_image.mpr ⟨(u₁, u₂), hp_Ts, rfl⟩
            have hw_CN1 : w ∈ CNX H1 x u₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx, hw1⟩
            have hwV' : w ∈ V' := hCN1_xu u₁ (Finset.mem_union_right _ hu1_U'') w hw_CN1
            have hyw_LY : ({y, w} : Finset Y) ∈ LY := (Finset.mem_filter.mp hwV').2.1
            have hu1y : (u₁, y) ∈ H := (Finset.mem_filter.mp hu1_U').2.2
            have hu2y : (u₂, y) ∈ H := (Finset.mem_filter.mp hu2_U').2.2
            have hu1_CNY : u₁ ∈ CNY H y w :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1y, hH1_sub hw1⟩
            have hu2_CNY : u₂ ∈ CNY H y w :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2y, hH1_sub hw2⟩
            exact hnc12 (hLY ({y, w}) hyw_LY y w rfl u₁ hu1_CNY u₂ hu2_CNY hne12)
          have hT_split : Ts.card + (graphTriples compat H1).card ≤ (graphTriples compat H).card := by
            rw [← hTs3_card, ← Finset.card_union_of_disjoint hTs3_disj_T1]
            exact Finset.card_le_card
              (Finset.union_subset hTs3_sub_T (graphTriples_mono hH1_sub))
          -- Apply IH to `(H1, PX', PY')`
          obtain ⟨H', hH'_sub, hH'_cost, hH'_cd⟩ :=
            ih H1 PX' PY' (by omega)
              (fun q hq => hPX_card q (Finset.mem_sdiff.mp hq).1)
              (fun p hp => hPY_card p (Finset.mem_sdiff.mp hp).1)
              hLX1 hLY1
          have hH'_sub_H : H' ⊆ H := Finset.Subset.trans hH'_sub hH1_sub
          have hH'_le_H1 : H'.card ≤ H1.card := Finset.card_le_card hH'_sub
          have hH1_le_H : H1.card ≤ H.card := Finset.card_le_card hH1_sub
          refine ⟨H', hH'_sub_H, by omega, ?_⟩
          -- Claim `clm:cdeq0`: every incompatible pair in `PX` has codegree 0 in `H'`
          intro u₁ u₂ hu_PX hnc_u
          by_cases hu_PX' : ({u₁, u₂} : Finset X) ∈ PX'
          · exact hH'_cd u₁ u₂ hu_PX' hnc_u
          · have hu_rem : ({u₁, u₂} : Finset X) ∈ PX_rem := by
              by_contra hnot
              exact hu_PX' (Finset.mem_sdiff.mpr ⟨hu_PX, hnot⟩)
            rcases Finset.mem_image.mp hu_rem with ⟨u, hu_U, hu_eq⟩
            have hCN1_eq : CNX H1 u₁ u₂ = CNX H1 x u := by
              have hu1_mem : u₁ ∈ ({x, u} : Finset X) := hu_eq.symm ▸ by simp
              have hu2_mem : u₂ ∈ ({x, u} : Finset X) := hu_eq.symm ▸ by simp
              have hne_u12 : u₁ ≠ u₂ := by
                intro h; subst h; have hc := hPX_card _ hu_PX; simp at hc
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_mem hu2_mem
              rcases hu1_mem with h1 | h1 <;> rcases hu2_mem with h2 | h2
              · exact absurd (h1.trans h2.symm) hne_u12
              · rw [h1, h2]
              · rw [h1, h2]; exact CNX_comm H1 u x
              · exact absurd (h1.trans h2.symm) hne_u12
            have hnc_xu : ¬ compat x u := by
              have hu1_mem : u₁ ∈ ({x, u} : Finset X) := hu_eq.symm ▸ by simp
              have hu2_mem : u₂ ∈ ({x, u} : Finset X) := hu_eq.symm ▸ by simp
              have hne_u12 : u₁ ≠ u₂ := by
                intro h; subst h; have hc := hPX_card _ hu_PX; simp at hc
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_mem hu2_mem
              rcases hu1_mem with h1 | h1 <;> rcases hu2_mem with h2 | h2
              · exact absurd (h1.trans h2.symm) hne_u12
              · rw [← h1, ← h2]; exact hnc_u
              · rw [← h1, ← h2]; exact fun h => hnc_u (hcompat_symm _ _ h)
              · exact absurd (h1.trans h2.symm) hne_u12
            have hCN1_empty : CNX H1 x u = ∅ := by
              by_contra hne
              exact hnc_xu (hU_compat_of_CN1 u hu_U (Finset.nonempty_iff_ne_empty.mpr hne))
            have hsub := CNX_mono hH'_sub u₁ u₂
            rw [hCN1_eq, hCN1_empty] at hsub
            exact Finset.subset_empty.mp hsub
    · -- Base case: no incompatible pair in `PX`
      push Not at h_exists
      exact ⟨H, Finset.Subset.refl H, by simp, fun x₁ x₂ hmem hnc => absurd (h_exists x₁ x₂ hmem) hnc⟩

end GraphRemoval

/- ## Section 3: Part 2 — Preparing the `β`-Triangles (`clm:tilde-H`) -/

section PrepareBeta

variable {X Y : Type*} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]

/-- Pairs `{x₁, x₂} ⊆ X` with nonempty common link in `G` (`D_X(G) ∪ E_X(G)`). -/
noncomputable def posCodegX (G : Finset (X × Finset Y)) : Finset (Finset X) :=
  ((Finset.univ : Finset X).powersetCard 2).filter
    (fun q => ∃ x₁ x₂, q = {x₁, x₂} ∧ (CN G x₁ x₂).Nonempty)

/-- The set of `β(G)`-triangles. -/
noncomputable def betaTriangles (compat : X → X → Prop) (G : Finset (X × Finset Y)) :
    Finset (Finset (Finset Y)) :=
  (((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X)).filter
    (fun p => p.1 ≠ p.2 ∧ ¬ compat p.1 p.2 ∧ IsTriangle2 (CN G p.1 p.2))).image
    (fun p => CN G p.1 p.2)

/-- The kernel `K_G(T)` of a triangle `T`: vertices in `X` adjacent to all 3 edges of `T`. -/
def kernel (G : Finset (X × Finset Y)) (T : Finset (Finset Y)) : Finset X :=
  Finset.univ.filter (fun x => ∀ p ∈ T, (x, p) ∈ G)

lemma mem_posCodegX_pair_iff {G : Finset (X × Finset Y)} {x₁ x₂ : X} :
    ({x₁, x₂} : Finset X) ∈ posCodegX G ↔ x₁ ≠ x₂ ∧ (CN G x₁ x₂).Nonempty := by
  simp only [posCodegX, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hcard, u, v, heq, hne_cn⟩
    have hne : x₁ ≠ x₂ := by intro h; subst h; simp at hcard
    refine ⟨hne, ?_⟩
    have hu : u ∈ ({x₁, x₂} : Finset X) := heq ▸ by simp
    have hv : v ∈ ({x₁, x₂} : Finset X) := heq ▸ by simp
    have huv : u ≠ v := by intro h; subst h; rw [heq] at hcard; simp at hcard
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hne_cn
    · rwa [CN_comm]
    · exact absurd rfl huv
  · rintro ⟨hne, hne_cn⟩
    exact ⟨Finset.card_pair hne, x₁, x₂, rfl, hne_cn⟩

lemma posCodegX_mono {G' G : Finset (X × Finset Y)} (h : G' ⊆ G) :
    posCodegX G' ⊆ posCodegX G := by
  intro q hq
  simp only [posCodegX, Finset.mem_filter] at hq ⊢
  rcases hq with ⟨hmem, x₁, x₂, rfl, hne⟩
  exact ⟨hmem, x₁, x₂, rfl, hne.mono (CN_mono h x₁ x₂)⟩

lemma posCodegX_card_le (G : Finset (X × Finset Y)) :
    (posCodegX G).card ≤ (Fintype.card X).choose 2 := by
  calc (posCodegX G).card
      ≤ ((Finset.univ : Finset X).powersetCard 2).card := Finset.card_filter_le _ _
    _ = (Fintype.card X).choose 2 := by simp [Finset.card_powersetCard]

lemma mem_betaTriangles_iff {compat : X → X → Prop} {G : Finset (X × Finset Y)}
    {T : Finset (Finset Y)} :
    T ∈ betaTriangles compat G ↔
      ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ ¬ compat x₁ x₂ ∧ IsTriangle2 T ∧ CN G x₁ x₂ = T := by
  simp only [betaTriangles, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, ⟨hne, hnc, hT⟩, rfl⟩
    exact ⟨x₁, x₂, hne, hnc, hT, rfl⟩
  · rintro ⟨x₁, x₂, hne, hnc, hT, heq⟩
    exact ⟨(x₁, x₂), ⟨hne, hnc, heq ▸ hT⟩, heq⟩

lemma betaTriangles_mono {compat : X → X → Prop} {G' G : Finset (X × Finset Y)}
    (hgood : IsGood compat G) (hsub : G' ⊆ G) :
    betaTriangles compat G' ⊆ betaTriangles compat G := by
  intro T hT
  rw [mem_betaTriangles_iff] at hT ⊢
  rcases hT with ⟨x₁, x₂, hne, hnc, hTri, heq⟩
  have hsub_cn : T ⊆ CN G x₁ x₂ := heq ▸ CN_mono hsub x₁ x₂
  exact ⟨x₁, x₂, hne, hnc, hTri, CN_eq_of_triangle_subset hgood hne hnc hTri hsub_cn⟩

lemma kernel_mono {G' G : Finset (X × Finset Y)} (h : G' ⊆ G) (T : Finset (Finset Y)) :
    kernel G' T ⊆ kernel G T := by
  intro x hx
  simp only [kernel, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact fun p hp => h (hx p hp)

lemma mem_kernel_iff {G : Finset (X × Finset Y)} {T : Finset (Finset Y)} {x : X} :
    x ∈ kernel G T ↔ ∀ p ∈ T, (x, p) ∈ G := by
  simp [kernel]

lemma card_kernel_ge_two {compat : X → X → Prop} {G : Finset (X × Finset Y)}
    {T : Finset (Finset Y)} (hT : T ∈ betaTriangles compat G) :
    2 ≤ (kernel G T).card := by
  rcases mem_betaTriangles_iff.mp hT with ⟨x₁, x₂, hne, _, _, heq⟩
  have hsub : ({x₁, x₂} : Finset X) ⊆ kernel G T := by
    intro x hx
    rw [mem_kernel_iff]
    intro p hp
    rw [← heq, mem_CN_iff] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp.2.1
    · exact hp.2.2
  calc 2 = ({x₁, x₂} : Finset X).card := (Finset.card_pair hne).symm
    _ ≤ (kernel G T).card := Finset.card_le_card hsub

lemma CN_eq_of_mem_kernel {compat : X → X → Prop} {G : Finset (X × Finset Y)}
    (hgood : IsGood compat G) {T : Finset (Finset Y)} (hTri : IsTriangle2 T)
    {x₁ x₂ : X} (hx1 : x₁ ∈ kernel G T) (hx2 : x₂ ∈ kernel G T)
    (hne : x₁ ≠ x₂) (hnc : ¬ compat x₁ x₂) :
    CN G x₁ x₂ = T := by
  apply CN_eq_of_triangle_subset hgood hne hnc hTri
  intro p hp
  rw [mem_CN_iff]
  have hp_card : p.card = 2 := by
    rcases hTri with ⟨a, b, c, hab, hbc, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.card_pair (ne_of_lt hab)
    · exact Finset.card_pair (ne_of_lt hbc)
    · exact Finset.card_pair (ne_of_lt (lt_trans hab hbc))
  exact ⟨hp_card, mem_kernel_iff.mp hx1 p hp, mem_kernel_iff.mp hx2 p hp⟩

lemma betaTriangles_eq_of_inter {compat : X → X → Prop} {G : Finset (X × Finset Y)}
    (hgood : IsGood compat G) {T₁ T₂ : Finset (Finset Y)}
    (h1 : T₁ ∈ betaTriangles compat G) (h2 : T₂ ∈ betaTriangles compat G)
    (hinter : (T₁ ∩ T₂).Nonempty) :
    T₁ = T₂ := by
  rcases mem_betaTriangles_iff.mp h1 with ⟨x₁, x₂, hne1, hnc1, hTri1, heq1⟩
  rcases mem_betaTriangles_iff.mp h2 with ⟨x₃, x₄, hne2, hnc2, hTri2, heq2⟩
  rw [← heq1, ← heq2] at hinter ⊢
  exact hgood.beta_edge_disjoint x₁ x₂ x₃ x₄ hne1 hnc1 (heq1 ▸ hTri1) hne2 hnc2 (heq2 ▸ hTri2) hinter

lemma pair_eq_of_lt {α : Type*} [LinearOrder α] {a b c d : α}
    (hab : a < b) (hcd : c < d) (heq : ({a, b} : Finset α) = {c, d}) :
    a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset α) := heq ▸ by simp
  have hc : c ∈ ({a, b} : Finset α) := heq.symm ▸ by simp
  have hb : b ∈ ({c, d} : Finset α) := heq ▸ by simp
  have hd : d ∈ ({a, b} : Finset α) := heq.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc hb hd
  have hac : a = c := le_antisymm
    (by rcases hc with h | h; exact le_of_eq h.symm; exact le_of_lt (h ▸ hab))
    (by rcases ha with h | h; exact le_of_eq h.symm; exact le_of_lt (h ▸ hcd))
  have hbd : b = d := le_antisymm
    (by rcases hb with h | h; exact le_of_lt (h ▸ hcd); exact le_of_eq h)
    (by rcases hd with h | h; exact le_of_lt (h ▸ hab); exact le_of_eq h)
  exact ⟨hac, hbd⟩

/-- Number of ordered pairs `(x₁, x₂)` with `{x₁, x₂} ∈ alphaSet compat F` is `≤ 2 * |alphaSet|`. -/
lemma ordered_alpha_card_le
    (compat : X → X → Prop) (F : Finset (X × Finset Y)) :
    (((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X)).filter
      (fun p => p.1 ≠ p.2 ∧ compat p.1 p.2 ∧ ¬ IsStar2 (CN F p.1 p.2))).card ≤
      2 * (alphaSet compat F).card := by
  let S := ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X)).filter
    (fun p => p.1 ≠ p.2 ∧ compat p.1 p.2 ∧ ¬ IsStar2 (CN F p.1 p.2))
  let S1 := S.filter (fun p => p.1 < p.2)
  let S2 := S.filter (fun p => p.2 < p.1)
  have hcov : S ⊆ S1 ∪ S2 := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hgt⟩)
  have h1 : S1.card ≤ (alphaSet compat F).card := by
    have himg : S1.image (fun p => ({p.1, p.2} : Finset X)) ⊆ alphaSet compat F := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hpS := (Finset.mem_filter.mp hp).1
      have ⟨hne, hc, hns⟩ := (Finset.mem_filter.mp hpS).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩,
          p.1, p.2, rfl, hc, hns⟩
    have hinj : Set.InjOn (fun p : X × X => ({p.1, p.2} : Finset X)) S1 := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hlt1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hlt2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      obtain ⟨h1, h2⟩ := pair_eq_of_lt hlt1 hlt2 heq
      exact Prod.ext h1 h2
    calc S1.card = (S1.image (fun p => ({p.1, p.2} : Finset X))).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (alphaSet compat F).card := Finset.card_le_card himg
  have h2 : S2.card ≤ (alphaSet compat F).card := by
    have himg : S2.image (fun p => ({p.2, p.1} : Finset X)) ⊆ alphaSet compat F := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hpS := (Finset.mem_filter.mp hp).1
      have ⟨hne, hc, hns⟩ := (Finset.mem_filter.mp hpS).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne.symm⟩,
          p.1, p.2, Finset.pair_comm p.2 p.1, hc, hns⟩
    have hinj : Set.InjOn (fun p : X × X => ({p.2, p.1} : Finset X)) S2 := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hlt1 : p₁.2 < p₁.1 := (Finset.mem_filter.mp hp₁).2
      have hlt2 : p₂.2 < p₂.1 := (Finset.mem_filter.mp hp₂).2
      obtain ⟨h1, h2⟩ := pair_eq_of_lt hlt1 hlt2 heq
      exact Prod.ext h2 h1
    calc S2.card = (S2.image (fun p => ({p.2, p.1} : Finset X))).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (alphaSet compat F).card := Finset.card_le_card himg
  have h3 : S.card ≤ S1.card + S2.card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le S1 S2)
  change S.card ≤ 2 * (alphaSet compat F).card
  omega

/-- Compatible neighbors of `x` (canonical Classical decidability instance). -/
noncomputable def compatNeighbors (compat : X → X → Prop) (x : X) : Finset X :=
  Finset.univ.filter (fun x' => x' ≠ x ∧ compat x x')

/-- Number of compatible 2-step chains `(x, z, x'')` is at most `|X| * d^2`. -/
lemma compat_chains_card_le
    (compat : X → X → Prop)
    (hcompat_symm : ∀ x₁ x₂, compat x₁ x₂ → compat x₂ x₁)
    (d : ℕ)
    (hdeg : ∀ x : X, (compatNeighbors compat x).card ≤ d) :
    (((Finset.univ : Finset X) ×ˢ ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X))).filter
      (fun t => t.1 ≠ t.2.1 ∧ compat t.1 t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ compat t.2.1 t.2.2)).card ≤
      Fintype.card X * d ^ 2 := by
  let N (z : X) : Finset X := compatNeighbors compat z
  let B : Finset (X × X × X) :=
    (Finset.univ : Finset X).biUnion (fun z => (N z ×ˢ N z).image (fun p => (p.1, z, p.2)))
  have hsub :
      (((Finset.univ : Finset X) ×ˢ ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X))).filter
        (fun t => t.1 ≠ t.2.1 ∧ compat t.1 t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ compat t.2.1 t.2.2)) ⊆ B := by
    intro ⟨x, z, x''⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨h1, h2, h3, h4⟩
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, ?_⟩
    refine Finset.mem_image.mpr ⟨(x, x''), ?_, rfl⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1, hcompat_symm x z h2⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ x'', h3.symm, h4⟩⟩
  calc _ ≤ B.card := Finset.card_le_card hsub
    _ ≤ ∑ z : X, ((N z ×ˢ N z).image (fun p => (p.1, z, p.2))).card := Finset.card_biUnion_le
    _ ≤ ∑ z : X, (N z ×ˢ N z).card := Finset.sum_le_sum (fun z _ => Finset.card_image_le)
    _ = ∑ z : X, (N z).card * (N z).card := by simp [Finset.card_product]
    _ ≤ ∑ _z : X, d * d := Finset.sum_le_sum (fun z _ => Nat.mul_le_mul (hdeg z) (hdeg z))
    _ = Fintype.card X * d ^ 2 := by simp [sq]

/-- Arithmetic inequality for kernel truncation: for `k > 3`, `3*(k - 3) ≤ k.choose 2 - 3`. -/
lemma three_mul_sub_three_le_choose_two_sub_three {k : ℕ} (hk : 3 < k) :
    3 * (k - 3) ≤ k.choose 2 - 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  rw [Nat.choose_two_right]
  have hs1 : m + 4 - 1 = m + 3 := by omega
  have hs3 : m + 4 - 3 = m + 1 := by omega
  rw [hs1, hs3]
  have h1 : 2 * (3 * (m + 1) + 3) ≤ (m + 4) * (m + 3) := by nlinarith
  have h2 : 3 * (m + 1) + 3 ≤ (m + 4) * (m + 3) / 2 := by omega
  omega

/-- Lemma 6.6 (`clm:tilde-H`): prepare `β`-triangles via the 3 reductions. -/
theorem prepare_beta_triangles
    (compat : X → X → Prop)
    (hcompat_symm : ∀ x₁ x₂, compat x₁ x₂ → compat x₂ x₁)
    (d : ℕ)
    (hdeg : ∀ x : X, (compatNeighbors compat x).card ≤ d)
    (F : Finset (X × Finset Y))
    (hgood : IsGood compat F) :
    ∃ F_tilde ⊆ F,
      F.card - F_tilde.card ≤
        (posCodegX F).card - (posCodegX F_tilde).card +
          18 * Fintype.card X * (alphaSet compat F).card + 9 * Fintype.card X * d ^ 2 ∧
      (∀ T ∈ betaTriangles compat F_tilde,
        ((kernel F_tilde T).card = 2 ∨ (kernel F_tilde T).card = 3) ∧
        (∀ x₁ ∈ kernel F_tilde T, ∀ x₂ ∈ kernel F_tilde T, x₁ ≠ x₂ → ¬ compat x₁ x₂)) ∧
      (∀ T ∈ betaTriangles compat F_tilde,
        ∀ x₁ ∈ kernel F_tilde T, ∀ x₂ ∈ kernel F_tilde T, x₁ ≠ x₂ →
          ∀ z : X, z ≠ x₁ → z ≠ x₂ → ¬ (compat x₁ z ∧ compat z x₂)) := by
  -- Step 2a: Remove mixed compatible-incompatible configurations inside kernels
  let MixedTriples : Finset (X × X × X) :=
    ((Finset.univ : Finset X) ×ˢ ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X))).filter
      (fun t => t.1 ≠ t.2.1 ∧ ¬ compat t.1 t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ compat t.2.1 t.2.2 ∧
        IsTriangle2 (CN F t.1 t.2.1) ∧ ∀ p ∈ CN F t.1 t.2.1, (t.2.2, p) ∈ F)
  let AlphaOrd : Finset (X × X) :=
    ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X)).filter
      (fun p => p.1 ≠ p.2 ∧ compat p.1 p.2 ∧ ¬ IsStar2 (CN F p.1 p.2))
  have hMixed_sub : MixedTriples ⊆ (Finset.univ : Finset X) ×ˢ AlphaOrd := by
    intro ⟨x, x', x''⟩ ht
    simp only [MixedTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨_, _, hne2, hc2, hTri, hall⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_univ x, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ x', Finset.mem_univ x''⟩, hne2, hc2, ?_⟩⟩
    intro hS
    have hsub_cn : CN F x x' ⊆ CN F x' x'' := by
      intro p hp
      rw [mem_CN_iff] at hp ⊢
      exact ⟨hp.1, hp.2.2, hall p (mem_CN_iff.mpr hp)⟩
    exact isTriangle2_not_isStar2 hTri (isStar2_subset hsub_cn hS)
  have hMixed_card : MixedTriples.card ≤ 2 * Fintype.card X * (alphaSet compat F).card := by
    have h1 := Finset.card_le_card hMixed_sub
    rw [Finset.card_product, Finset.card_univ] at h1
    have h2 := ordered_alpha_card_le compat F
    calc MixedTriples.card ≤ Fintype.card X * AlphaOrd.card := h1
      _ ≤ Fintype.card X * (2 * (alphaSet compat F).card) := Nat.mul_le_mul_left _ h2
      _ = 2 * Fintype.card X * (alphaSet compat F).card := by ring
  let Del1 : Finset (X × Finset Y) :=
    MixedTriples.biUnion (fun t => ({t.1, t.2.1, t.2.2} : Finset X) ×ˢ CN F t.1 t.2.1)
  let F1 : Finset (X × Finset Y) := F \ Del1
  have hF1_sub : F1 ⊆ F := Finset.sdiff_subset
  have hF1_good : IsGood compat F1 := isGood_subset hgood hF1_sub
  have hDel1_card : Del1.card ≤ 18 * Fintype.card X * (alphaSet compat F).card := by
    have h1 : Del1.card ≤ ∑ t ∈ MixedTriples, (({t.1, t.2.1, t.2.2} : Finset X) ×ˢ CN F t.1 t.2.1).card :=
      Finset.card_biUnion_le
    have h2 : ∀ t ∈ MixedTriples, (({t.1, t.2.1, t.2.2} : Finset X) ×ˢ CN F t.1 t.2.1).card ≤ 9 := by
      intro t ht
      have hTri : IsTriangle2 (CN F t.1 t.2.1) := (Finset.mem_filter.mp ht).2.2.2.2.2.1
      rw [Finset.card_product, isTriangle2_card hTri]
      have h3 : ({t.1, t.2.1, t.2.2} : Finset X).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
      omega
    calc Del1.card
        ≤ ∑ _t ∈ MixedTriples, 9 := le_trans h1 (Finset.sum_le_sum h2)
      _ = MixedTriples.card * 9 := by simp
      _ ≤ (2 * Fintype.card X * (alphaSet compat F).card) * 9 := Nat.mul_le_mul_right 9 hMixed_card
      _ = 18 * Fintype.card X * (alphaSet compat F).card := by ring
  have hF1_cost : F.card - F1.card ≤ 18 * Fintype.card X * (alphaSet compat F).card := by
    have hle : F.card - F1.card ≤ Del1.card := by
      have h1 : F.card ≤ F1.card + Del1.card := by
        calc F.card ≤ (F1 ∪ Del1).card := Finset.card_le_card (fun e he => by
                by_cases h : e ∈ Del1
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h⟩))
          _ ≤ F1.card + Del1.card := Finset.card_union_le _ _
      omega
    exact le_trans hle hDel1_card
  have hF1_incompat : ∀ T ∈ betaTriangles compat F1,
      ∀ y₁ ∈ kernel F1 T, ∀ y₂ ∈ kernel F1 T, y₁ ≠ y₂ → ¬ compat y₁ y₂ := by
    intro T hT y₁ hy1 y₂ hy2 hne_y hc_y
    rcases mem_betaTriangles_iff.mp hT with ⟨u₁, u₂, hne_u, hnc_u, hTri, heq_u⟩
    have hu1_k : u₁ ∈ kernel F1 T := by
      rw [mem_kernel_iff]; intro p hp; rw [← heq_u, mem_CN_iff] at hp; exact hp.2.1
    have hu2_k : u₂ ∈ kernel F1 T := by
      rw [mem_kernel_iff]; intro p hp; rw [← heq_u, mem_CN_iff] at hp; exact hp.2.2
    obtain ⟨p0, hp0⟩ := isTriangle2_nonempty hTri
    have hdel_contra : ∀ a b c : X,
        a ∈ kernel F1 T → b ∈ kernel F1 T → c ∈ kernel F1 T →
        a ≠ b → ¬ compat a b → b ≠ c → compat b c → False := by
      intro a b c ha hb hc hab hnc_ab hbc hc_bc
      have hCN_ab : CN F a b = T :=
        CN_eq_of_mem_kernel hgood hTri (kernel_mono hF1_sub T ha) (kernel_mono hF1_sub T hb) hab hnc_ab
      have ht_mem : (a, b, c) ∈ MixedTriples := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hnc_ab, hbc, hc_bc,
          hCN_ab ▸ hTri, fun p hp => ?_⟩
        rw [hCN_ab] at hp
        exact hF1_sub (mem_kernel_iff.mp hc p hp)
      have hedge_del : (a, p0) ∈ Del1 := by
        refine Finset.mem_biUnion.mpr ⟨(a, b, c), ht_mem, Finset.mem_product.mpr ⟨by simp, ?_⟩⟩
        rwa [hCN_ab]
      exact (Finset.mem_sdiff.mp (mem_kernel_iff.mp ha p0 hp0)).2 hedge_del
    by_cases hu1y1 : u₁ = y₁
    · subst hu1y1
      exact hdel_contra u₂ u₁ y₂ hu2_k hy1 hy2 hne_u.symm
        (fun h => hnc_u (hcompat_symm _ _ h)) hne_y hc_y
    · by_cases hcu1y1 : compat u₁ y₁
      · exact hdel_contra u₂ u₁ y₁ hu2_k hu1_k hy1 hne_u.symm
          (fun h => hnc_u (hcompat_symm _ _ h)) hu1y1 hcu1y1
      · exact hdel_contra u₁ y₁ y₂ hu1_k hy1 hy2 hu1y1 hcu1y1 hne_y hc_y
  -- Step 2b: Truncate large kernels `|K| > 3`
  let B1 := betaTriangles compat F1
  let keep3 (T : Finset (Finset Y)) : Finset X :=
    if h : 3 < (kernel F1 T).card then
      Classical.choose (Finset.exists_subset_card_eq (by omega : 3 ≤ (kernel F1 T).card))
    else kernel F1 T
  have hkeep3_sub : ∀ T, keep3 T ⊆ kernel F1 T := by
    intro T; dsimp only [keep3]
    split_ifs with h
    · exact (Classical.choose_spec (Finset.exists_subset_card_eq (by omega : 3 ≤ (kernel F1 T).card))).1
    · exact Finset.Subset.refl _
  have hkeep3_card : ∀ T, 3 < (kernel F1 T).card → (keep3 T).card = 3 := by
    intro T h; dsimp only [keep3]; rw [dif_pos h]
    exact (Classical.choose_spec (Finset.exists_subset_card_eq (by omega : 3 ≤ (kernel F1 T).card))).2
  let dropK (T : Finset (Finset Y)) : Finset X := kernel F1 T \ keep3 T
  let Del2 : Finset (X × Finset Y) := B1.biUnion (fun T => dropK T ×ˢ T)
  let F2 : Finset (X × Finset Y) := F1 \ Del2
  have hF2_sub : F2 ⊆ F1 := Finset.sdiff_subset
  have hF2_good : IsGood compat F2 := isGood_subset hF1_good hF2_sub
  -- Charge `Del2` to `(posCodegX F1).card - (posCodegX F2).card`
  let lostPairs (T : Finset (Finset Y)) : Finset (Finset X) :=
    (kernel F1 T).powersetCard 2 \ (keep3 T).powersetCard 2
  have hlost_sub : ∀ T ∈ B1, lostPairs T ⊆ posCodegX F1 \ posCodegX F2 := by
    intro T hT q hq
    rw [Finset.mem_sdiff] at hq
    have hq_mem := Finset.mem_powersetCard.mp hq.1
    obtain ⟨w, z, hne_wz, rfl⟩ := Finset.card_eq_two.mp hq_mem.2
    have hw_k : w ∈ kernel F1 T := hq_mem.1 (by simp)
    have hz_k : z ∈ kernel F1 T := hq_mem.1 (by simp)
    have hnc_wz : ¬ compat w z := hF1_incompat T hT w hw_k z hz_k hne_wz
    have hTri : IsTriangle2 T := (mem_betaTriangles_iff.mp hT).choose_spec.choose_spec.2.2.1
    have hCN1 : CN F1 w z = T := CN_eq_of_mem_kernel hF1_good hTri hw_k hz_k hne_wz hnc_wz
    have hnot_both : w ∈ dropK T ∨ z ∈ dropK T := by
      by_contra hboth
      push Not at hboth
      have hw_keep : w ∈ keep3 T := by
        by_contra h; exact hboth.1 (Finset.mem_sdiff.mpr ⟨hw_k, h⟩)
      have hz_keep : z ∈ keep3 T := by
        by_contra h; exact hboth.2 (Finset.mem_sdiff.mpr ⟨hz_k, h⟩)
      apply hq.2
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne_wz⟩
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    refine Finset.mem_sdiff.mpr ⟨mem_posCodegX_pair_iff.mpr ⟨hne_wz, hCN1 ▸ isTriangle2_nonempty hTri⟩, ?_⟩
    intro hmem2
    rcases (mem_posCodegX_pair_iff.mp hmem2).2 with ⟨p, hp⟩
    have hp_T : p ∈ T := hCN1 ▸ CN_mono hF2_sub w z hp
    rw [mem_CN_iff] at hp
    rcases hnot_both with hw_d | hz_d
    · have hdel : (w, p) ∈ Del2 :=
        Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_product.mpr ⟨hw_d, hp_T⟩⟩
      exact (Finset.mem_sdiff.mp hp.2.1).2 hdel
    · have hdel : (z, p) ∈ Del2 :=
        Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_product.mpr ⟨hz_d, hp_T⟩⟩
      exact (Finset.mem_sdiff.mp hp.2.2).2 hdel
  have hlost_disj : Set.PairwiseDisjoint (B1 : Set (Finset (Finset Y))) lostPairs := by
    intro T₁ hT₁ T₂ hT₂ hne_T
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hq1_mem := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hq1).1
    have hq2_mem := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hq2).1
    obtain ⟨w, z, hne_wz, rfl⟩ := Finset.card_eq_two.mp hq1_mem.2
    have hw1 : w ∈ kernel F1 T₁ := hq1_mem.1 (by simp)
    have hz1 : z ∈ kernel F1 T₁ := hq1_mem.1 (by simp)
    have hw2 : w ∈ kernel F1 T₂ := hq2_mem.1 (by simp)
    have hz2 : z ∈ kernel F1 T₂ := hq2_mem.1 (by simp)
    have hnc_wz : ¬ compat w z := hF1_incompat T₁ hT₁ w hw1 z hz1 hne_wz
    have hTri1 : IsTriangle2 T₁ := (mem_betaTriangles_iff.mp hT₁).choose_spec.choose_spec.2.2.1
    have hTri2 : IsTriangle2 T₂ := (mem_betaTriangles_iff.mp hT₂).choose_spec.choose_spec.2.2.1
    have heq1 : CN F1 w z = T₁ := CN_eq_of_mem_kernel hF1_good hTri1 hw1 hz1 hne_wz hnc_wz
    have heq2 : CN F1 w z = T₂ := CN_eq_of_mem_kernel hF1_good hTri2 hw2 hz2 hne_wz hnc_wz
    exact hne_T (heq1.symm.trans heq2)
  have hF2_cost : F1.card - F2.card ≤ (posCodegX F1).card - (posCodegX F2).card := by
    have h1 : F1.card - F2.card ≤ Del2.card := by
      have hcov : F1.card ≤ F2.card + Del2.card := by
        calc F1.card ≤ (F2 ∪ Del2).card := Finset.card_le_card (fun e he => by
                by_cases h : e ∈ Del2
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h⟩))
          _ ≤ F2.card + Del2.card := Finset.card_union_le _ _
      omega
    have h2 : Del2.card ≤ ∑ T ∈ B1, (dropK T ×ˢ T).card := Finset.card_biUnion_le
    have h3 : ∀ T ∈ B1, (dropK T ×ˢ T).card ≤ (lostPairs T).card := by
      intro T hT
      by_cases hgt : 3 < (kernel F1 T).card
      · have hTri : IsTriangle2 T := (mem_betaTriangles_iff.mp hT).choose_spec.choose_spec.2.2.1
        rw [Finset.card_product, isTriangle2_card hTri]
        have hdrop_card : (dropK T).card = (kernel F1 T).card - 3 := by
          have := Finset.card_sdiff_add_card_eq_card (hkeep3_sub T)
          have hk3 := hkeep3_card T hgt
          change (dropK T).card + (keep3 T).card = (kernel F1 T).card at this
          omega
        have hlost_card : (lostPairs T).card = (kernel F1 T).card.choose 2 - 3 := by
          have hsub_p : (keep3 T).powersetCard 2 ⊆ (kernel F1 T).powersetCard 2 :=
            Finset.powersetCard_mono (hkeep3_sub T)
          have := Finset.card_sdiff_add_card_eq_card hsub_p
          change (lostPairs T).card + ((keep3 T).powersetCard 2).card =
            ((kernel F1 T).powersetCard 2).card at this
          rw [Finset.card_powersetCard, Finset.card_powersetCard, hkeep3_card T hgt] at this
          have h32 : (3 : ℕ).choose 2 = 3 := by decide
          omega
        rw [hdrop_card, hlost_card, Nat.mul_comm]
        exact three_mul_sub_three_le_choose_two_sub_three hgt
      · have hkeep_eq : keep3 T = kernel F1 T := by simp [keep3, hgt]
        have hdrop_empty : dropK T = ∅ := by simp [dropK, hkeep_eq]
        simp [hdrop_empty]
    have h4 : ∑ T ∈ B1, (lostPairs T).card = (B1.biUnion lostPairs).card :=
      (Finset.card_biUnion hlost_disj).symm
    have h5 : B1.biUnion lostPairs ⊆ posCodegX F1 \ posCodegX F2 := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨T, hT, hqT⟩
      exact hlost_sub T hT hqT
    have h6 : (posCodegX F1 \ posCodegX F2).card = (posCodegX F1).card - (posCodegX F2).card := by
      have := Finset.card_sdiff_add_card_eq_card (posCodegX_mono hF2_sub)
      omega
    calc F1.card - F2.card ≤ Del2.card := h1
      _ ≤ ∑ T ∈ B1, (dropK T ×ˢ T).card := h2
      _ ≤ ∑ T ∈ B1, (lostPairs T).card := Finset.sum_le_sum h3
      _ = (B1.biUnion lostPairs).card := h4
      _ ≤ (posCodegX F1 \ posCodegX F2).card := Finset.card_le_card h5
      _ = (posCodegX F1).card - (posCodegX F2).card := h6
  have hF2_ker_le3 : ∀ T ∈ betaTriangles compat F2, (kernel F2 T).card ≤ 3 := by
    intro T hT
    have hT1 : T ∈ B1 := betaTriangles_mono hF1_good hF2_sub hT
    have hTri : IsTriangle2 T := (mem_betaTriangles_iff.mp hT).choose_spec.choose_spec.2.2.1
    obtain ⟨p0, hp0⟩ := isTriangle2_nonempty hTri
    have hsub_keep : kernel F2 T ⊆ keep3 T := by
      intro x hx
      have hx1 : x ∈ kernel F1 T := kernel_mono hF2_sub T hx
      by_contra hx_not
      have hx_drop : x ∈ dropK T := Finset.mem_sdiff.mpr ⟨hx1, hx_not⟩
      have hdel : (x, p0) ∈ Del2 :=
        Finset.mem_biUnion.mpr ⟨T, hT1, Finset.mem_product.mpr ⟨hx_drop, hp0⟩⟩
      exact (Finset.mem_sdiff.mp (mem_kernel_iff.mp hx p0 hp0)).2 hdel
    by_cases hgt : 3 < (kernel F1 T).card
    · calc (kernel F2 T).card ≤ (keep3 T).card := Finset.card_le_card hsub_keep
        _ = 3 := hkeep3_card T hgt
    · calc (kernel F2 T).card ≤ (kernel F1 T).card := Finset.card_le_card (kernel_mono hF2_sub T)
        _ ≤ 3 := by omega
  -- Step 2c: Remove compatible 2-step bridges through remaining kernels
  let Chains : Finset (X × X × X) :=
    ((Finset.univ : Finset X) ×ˢ ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X))).filter
      (fun t => t.1 ≠ t.2.1 ∧ compat t.1 t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ compat t.2.1 t.2.2)
  let Bridges : Finset (X × X × X) :=
    Chains.filter (fun t => t.1 ≠ t.2.2 ∧ ¬ compat t.1 t.2.2 ∧ IsTriangle2 (CN F2 t.1 t.2.2))
  let Del3 : Finset (X × Finset Y) :=
    Bridges.biUnion (fun t => kernel F2 (CN F2 t.1 t.2.2) ×ˢ CN F2 t.1 t.2.2)
  let F_tilde : Finset (X × Finset Y) := F2 \ Del3
  have hFt_sub_F2 : F_tilde ⊆ F2 := Finset.sdiff_subset
  have hFt_sub_F : F_tilde ⊆ F := Finset.Subset.trans hFt_sub_F2 (Finset.Subset.trans hF2_sub hF1_sub)
  have hDel3_card : Del3.card ≤ 9 * Fintype.card X * d ^ 2 := by
    have h1 : Del3.card ≤ ∑ t ∈ Bridges, (kernel F2 (CN F2 t.1 t.2.2) ×ˢ CN F2 t.1 t.2.2).card :=
      Finset.card_biUnion_le
    have h2 : ∀ t ∈ Bridges, (kernel F2 (CN F2 t.1 t.2.2) ×ˢ CN F2 t.1 t.2.2).card ≤ 9 := by
      intro t ht
      have ⟨hne, hnc, hTri⟩ := (Finset.mem_filter.mp ht).2
      have hT_B2 : CN F2 t.1 t.2.2 ∈ betaTriangles compat F2 :=
        mem_betaTriangles_iff.mpr ⟨t.1, t.2.2, hne, hnc, hTri, rfl⟩
      rw [Finset.card_product, isTriangle2_card hTri]
      have hk := hF2_ker_le3 _ hT_B2
      omega
    have hB_le : Bridges.card ≤ Fintype.card X * d ^ 2 :=
      le_trans (Finset.card_filter_le _ _) (compat_chains_card_le compat hcompat_symm d hdeg)
    calc Del3.card ≤ ∑ _t ∈ Bridges, 9 := le_trans h1 (Finset.sum_le_sum h2)
      _ = Bridges.card * 9 := by simp
      _ ≤ (Fintype.card X * d ^ 2) * 9 := Nat.mul_le_mul_right 9 hB_le
      _ = 9 * Fintype.card X * d ^ 2 := by ring
  have hFt_cost : F2.card - F_tilde.card ≤ 9 * Fintype.card X * d ^ 2 := by
    have h1 : F2.card - F_tilde.card ≤ Del3.card := by
      have hcov : F2.card ≤ F_tilde.card + Del3.card := by
        calc F2.card ≤ (F_tilde ∪ Del3).card := Finset.card_le_card (fun e he => by
                by_cases h : e ∈ Del3
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h⟩))
          _ ≤ F_tilde.card + Del3.card := Finset.card_union_le _ _
      omega
    exact le_trans h1 hDel3_card
  -- Combine all 3 costs
  have htotal_cost :
      F.card - F_tilde.card ≤
        (posCodegX F).card - (posCodegX F_tilde).card +
          18 * Fintype.card X * (alphaSet compat F).card + 9 * Fintype.card X * d ^ 2 := by
    have hc1 : F_tilde.card ≤ F2.card := Finset.card_le_card hFt_sub_F2
    have hc2 : F2.card ≤ F1.card := Finset.card_le_card hF2_sub
    have hc3 : F1.card ≤ F.card := Finset.card_le_card hF1_sub
    have hp1 : (posCodegX F_tilde).card ≤ (posCodegX F2).card :=
      Finset.card_le_card (posCodegX_mono hFt_sub_F2)
    have hp2 : (posCodegX F2).card ≤ (posCodegX F1).card :=
      Finset.card_le_card (posCodegX_mono hF2_sub)
    have hp3 : (posCodegX F1).card ≤ (posCodegX F).card :=
      Finset.card_le_card (posCodegX_mono hF1_sub)
    omega
  refine ⟨F_tilde, hFt_sub_F, htotal_cost, ?_, ?_⟩
  · intro T hT
    have hT2 : T ∈ betaTriangles compat F2 := betaTriangles_mono hF2_good hFt_sub_F2 hT
    have hT1 : T ∈ B1 := betaTriangles_mono hF1_good hF2_sub hT2
    have hge2 := card_kernel_ge_two hT
    have hle3 : (kernel F_tilde T).card ≤ 3 :=
      le_trans (Finset.card_le_card (kernel_mono hFt_sub_F2 T)) (hF2_ker_le3 T hT2)
    refine ⟨by omega, fun x₁ hx1 x₂ hx2 hne => ?_⟩
    exact hF1_incompat T hT1 x₁
      (kernel_mono (Finset.Subset.trans hFt_sub_F2 hF2_sub) T hx1)
      x₂ (kernel_mono (Finset.Subset.trans hFt_sub_F2 hF2_sub) T hx2) hne
  · intro T hT x₁ hx1 x₂ hx2 hne z hz1 hz2 ⟨hc1, hc2⟩
    have hT2 : T ∈ betaTriangles compat F2 := betaTriangles_mono hF2_good hFt_sub_F2 hT
    have hT1 : T ∈ B1 := betaTriangles_mono hF1_good hF2_sub hT2
    have hTri : IsTriangle2 T := (mem_betaTriangles_iff.mp hT).choose_spec.choose_spec.2.2.1
    have hx1_2 : x₁ ∈ kernel F2 T := kernel_mono hFt_sub_F2 T hx1
    have hx2_2 : x₂ ∈ kernel F2 T := kernel_mono hFt_sub_F2 T hx2
    have hnc : ¬ compat x₁ x₂ :=
      hF1_incompat T hT1 x₁ (kernel_mono hF2_sub T hx1_2) x₂ (kernel_mono hF2_sub T hx2_2) hne
    have hCN2 : CN F2 x₁ x₂ = T := CN_eq_of_mem_kernel hF2_good hTri hx1_2 hx2_2 hne hnc
    have hbr : (x₁, z, x₂) ∈ Bridges := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hz1.symm, hc1, hz2, hc2⟩, hne, hnc, hCN2 ▸ hTri⟩
    obtain ⟨p0, hp0⟩ := isTriangle2_nonempty hTri
    have hdel : (x₁, p0) ∈ Del3 := by
      refine Finset.mem_biUnion.mpr ⟨(x₁, z, x₂), hbr, Finset.mem_product.mpr ?_⟩
      rw [hCN2]; exact ⟨hx1_2, hp0⟩
    exact (Finset.mem_sdiff.mp (mem_kernel_iff.mp hx1 p0 hp0)).2 hdel

end PrepareBeta

/- ## Section 4: Part 3 — Simplified 3-Kernel Normalization (`lem:typeII-normalization`) -/

section NormalizeThreeKernels

variable {X Y : Type*} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]

omit [Fintype X] [Fintype Y] [LinearOrder Y] in
lemma exists_sorted_triple_of_card_three {S : Finset X} (h : S.card = 3) :
    ∃ x₁ x₂ x₃ : X, x₁ < x₂ ∧ x₂ < x₃ ∧ S = {x₁, x₂, x₃} := by
  have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let x₁ := S.min' hne1
  have hx1_mem : x₁ ∈ S := Finset.min'_mem S hne1
  let S1 := S.erase x₁
  have hS1_card : S1.card = 2 := by
    have := Finset.card_erase_add_one hx1_mem
    change S1.card + 1 = S.card at this
    omega
  have hne2 : S1.Nonempty := Finset.card_pos.mp (by omega)
  let x₂ := S1.min' hne2
  have hx2_mem1 : x₂ ∈ S1 := Finset.min'_mem S1 hne2
  have hx2_mem : x₂ ∈ S := Finset.mem_of_mem_erase hx2_mem1
  have h12 : x₁ < x₂ :=
    lt_of_le_of_ne (Finset.min'_le S x₂ hx2_mem) (Finset.ne_of_mem_erase hx2_mem1).symm
  let S2 := S1.erase x₂
  have hS2_card : S2.card = 1 := by
    have := Finset.card_erase_add_one hx2_mem1
    change S2.card + 1 = S1.card at this
    omega
  obtain ⟨x₃, hS2_eq⟩ := Finset.card_eq_one.mp hS2_card
  have hx3_mem2 : x₃ ∈ S2 := by rw [hS2_eq]; simp
  have hx3_mem1 : x₃ ∈ S1 := Finset.mem_of_mem_erase hx3_mem2
  have h23 : x₂ < x₃ :=
    lt_of_le_of_ne (Finset.min'_le S1 x₃ hx3_mem1) (Finset.ne_of_mem_erase hx3_mem2).symm
  refine ⟨x₁, x₂, x₃, h12, h23, ?_⟩
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_cases h1 : z = x₁
    · exact Or.inl h1
    · have hz1 : z ∈ S1 := Finset.mem_erase.mpr ⟨h1, hz⟩
      by_cases h2 : z = x₂
      · exact Or.inr (Or.inl h2)
      · have hz2 : z ∈ S2 := Finset.mem_erase.mpr ⟨h2, hz1⟩
        rw [hS2_eq, Finset.mem_singleton] at hz2
        exact Or.inr (Or.inr hz2)
  · rintro (rfl | rfl | rfl)
    · exact hx1_mem
    · exact hx2_mem
    · exact Finset.mem_of_mem_erase hx3_mem1

/-- Simplified Lemma 6.7 (`lem:typeII-normalization`): unconditionally delete `(x'', {a,b})`
and `(x'', {b,c})` for every 3-kernel `β(F_tilde)`-triangle, protecting `{x, x''}` and `{x', x''}`
in `E0`. -/
theorem normalize_three_kernels
    (compat : X → X → Prop)
    (F_tilde : Finset (X × Finset Y))
    (hgood : IsGood compat F_tilde)
    (hker : ∀ T ∈ betaTriangles compat F_tilde,
      ((kernel F_tilde T).card = 2 ∨ (kernel F_tilde T).card = 3) ∧
      (∀ x₁ ∈ kernel F_tilde T, ∀ x₂ ∈ kernel F_tilde T, x₁ ≠ x₂ → ¬ compat x₁ x₂)) :
    ∃ (F0 : Finset (X × Finset Y)) (E0 : Finset (Finset X)),
      F0 ⊆ F_tilde ∧
      F_tilde.card - F0.card ≤ E0.card ∧
      E0 ⊆ posCodegX F0 ∧
      (∀ q ∈ E0, q.card = 2 ∧
        ∃ T ∈ betaTriangles compat F_tilde,
          ∀ u v : X, q = {u, v} →
            u ∈ kernel F_tilde T ∧ v ∈ kernel F_tilde T ∧
            ∃ p ∈ T, CN F0 u v = {p}) ∧
      (∀ T ∈ betaTriangles compat F_tilde,
        (kernel F_tilde T).card = 3 →
        ∀ a b c : Y, a < b → b < c → T = {{a, b}, {b, c}, {a, c}} →
        ∃ x x' x'' : X, x < x' ∧ x' < x'' ∧ kernel F_tilde T = {x, x', x''} ∧
          (x'', ({a, b} : Finset Y)) ∉ F0 ∧
          (x'', ({b, c} : Finset Y)) ∉ F0 ∧
          CN F0 x x' = T ∧
          ({x, x'} : Finset X) ∉ E0) := by
  let B3 := (betaTriangles compat F_tilde).filter (fun T => (kernel F_tilde T).card = 3)
  by_cases hB3 : B3.Nonempty
  · -- Extract witnesses for Nonempty X and Nonempty Y from any `T0 ∈ B3`
    obtain ⟨T0, hT0⟩ := hB3
    have hT0_beta : T0 ∈ betaTriangles compat F_tilde := (Finset.mem_filter.mp hT0).1
    have hT0_k3 : (kernel F_tilde T0).card = 3 := (Finset.mem_filter.mp hT0).2
    have hT0_tri : IsTriangle2 T0 :=
      (mem_betaTriangles_iff.mp hT0_beta).choose_spec.choose_spec.2.2.1
    obtain ⟨y0, _, _, _, _, _⟩ := hT0_tri
    obtain ⟨x0, _⟩ := Finset.card_pos.mp (by omega : 0 < (kernel F_tilde T0).card)
    -- Canonical sorted vertices `(a, b, c)` and sorted kernel `(x, x', x'')` for each `T ∈ B3`
    have hT_verts : ∀ T : Finset (Finset Y),
        ∃ f : Y × Y × Y, T ∈ B3 →
          f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ T = {{f.1, f.2.1}, {f.2.1, f.2.2}, {f.1, f.2.2}} := by
      intro T
      by_cases hT : T ∈ B3
      · have hTri : IsTriangle2 T :=
          (mem_betaTriangles_iff.mp (Finset.mem_filter.mp hT).1).choose_spec.choose_spec.2.2.1
        rcases hTri with ⟨a, b, c, hab, hbc, heq⟩
        exact ⟨(a, b, c), fun _ => ⟨hab, hbc, heq⟩⟩
      · exact ⟨(y0, y0, y0), fun h => absurd h hT⟩
    have hT_ker : ∀ T : Finset (Finset Y),
        ∃ g : X × X × X, T ∈ B3 →
          g.1 < g.2.1 ∧ g.2.1 < g.2.2 ∧ kernel F_tilde T = {g.1, g.2.1, g.2.2} := by
      intro T
      by_cases hT : T ∈ B3
      · obtain ⟨x, x', x'', h1, h2, heq⟩ :=
          exists_sorted_triple_of_card_three (Finset.mem_filter.mp hT).2
        exact ⟨(x, x', x''), fun _ => ⟨h1, h2, heq⟩⟩
      · exact ⟨(x0, x0, x0), fun h => absurd h hT⟩
    let triV (T : Finset (Finset Y)) : Y × Y × Y := Classical.choose (hT_verts T)
    let kerV (T : Finset (Finset Y)) : X × X × X := Classical.choose (hT_ker T)
    have htriV : ∀ T ∈ B3,
        (triV T).1 < (triV T).2.1 ∧ (triV T).2.1 < (triV T).2.2 ∧
        T = {{(triV T).1, (triV T).2.1}, {(triV T).2.1, (triV T).2.2}, {(triV T).1, (triV T).2.2}} :=
      fun T hT => Classical.choose_spec (hT_verts T) hT
    have hkerV : ∀ T ∈ B3,
        (kerV T).1 < (kerV T).2.1 ∧ (kerV T).2.1 < (kerV T).2.2 ∧
        kernel F_tilde T = {(kerV T).1, (kerV T).2.1, (kerV T).2.2} :=
      fun T hT => Classical.choose_spec (hT_ker T) hT
    let delSet (T : Finset (Finset Y)) : Finset (X × Finset Y) :=
      {((kerV T).2.2, ({(triV T).1, (triV T).2.1} : Finset Y)),
       ((kerV T).2.2, ({(triV T).2.1, (triV T).2.2} : Finset Y))}
    let e0Set (T : Finset (Finset Y)) : Finset (Finset X) :=
      {({(kerV T).1, (kerV T).2.2} : Finset X),
       ({(kerV T).2.1, (kerV T).2.2} : Finset X)}
    let Del : Finset (X × Finset Y) := B3.biUnion delSet
    let F0 : Finset (X × Finset Y) := F_tilde \ Del
    let E0 : Finset (Finset X) := B3.biUnion e0Set
    have hF0_sub : F0 ⊆ F_tilde := Finset.sdiff_subset
    -- Helper: each `q ∈ e0Set T` has `CN F_tilde u v = T`
    have he0_CN_Ft : ∀ T ∈ B3, ∀ q ∈ e0Set T, ∀ u v : X, q = {u, v} →
        u ∈ kernel F_tilde T ∧ v ∈ kernel F_tilde T ∧ u ≠ v ∧ ¬ compat u v ∧ CN F_tilde u v = T := by
      intro T hT q hq u v hquv
      obtain ⟨hx12, hx23, hk_eq⟩ := hkerV T hT
      have hx13 : (kerV T).1 < (kerV T).2.2 := lt_trans hx12 hx23
      have hT_beta : T ∈ betaTriangles compat F_tilde := (Finset.mem_filter.mp hT).1
      have hTri : IsTriangle2 T :=
        (mem_betaTriangles_iff.mp hT_beta).choose_spec.choose_spec.2.2.1
      have h_pair_mem : u ∈ kernel F_tilde T ∧ v ∈ kernel F_tilde T ∧ u ≠ v := by
        simp only [e0Set, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · have hu : u ∈ ({(kerV T).1, (kerV T).2.2} : Finset X) := hquv ▸ by simp
          have hv : v ∈ ({(kerV T).1, (kerV T).2.2} : Finset X) := hquv ▸ by simp
          have hcard : ({u, v} : Finset X).card = 2 := by
            rw [← hquv]; exact Finset.card_pair (ne_of_lt hx13)
          have hne : u ≠ v := by intro h; subst h; simp at hcard
          rw [hk_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
          exact ⟨by tauto, by tauto, hne⟩
        · have hu : u ∈ ({(kerV T).2.1, (kerV T).2.2} : Finset X) := hquv ▸ by simp
          have hv : v ∈ ({(kerV T).2.1, (kerV T).2.2} : Finset X) := hquv ▸ by simp
          have hcard : ({u, v} : Finset X).card = 2 := by
            rw [← hquv]; exact Finset.card_pair (ne_of_lt hx23)
          have hne : u ≠ v := by intro h; subst h; simp at hcard
          rw [hk_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
          exact ⟨by tauto, by tauto, hne⟩
      have hnc : ¬ compat u v := (hker T hT_beta).2 u h_pair_mem.1 v h_pair_mem.2.1 h_pair_mem.2.2
      exact ⟨h_pair_mem.1, h_pair_mem.2.1, h_pair_mem.2.2, hnc,
        CN_eq_of_mem_kernel hgood hTri h_pair_mem.1 h_pair_mem.2.1 h_pair_mem.2.2 hnc⟩
    -- Disjointness of `e0Set T` across `T ∈ B3`
    have he0_disj : Set.PairwiseDisjoint (B3 : Set (Finset (Finset Y))) e0Set := by
      intro T₁ hT₁ T₂ hT₂ hne_T
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have hq1_card : q.card = 2 := by
        obtain ⟨hx12, hx23, _⟩ := hkerV T₁ hT₁
        simp only [e0Set, Finset.mem_insert, Finset.mem_singleton] at hq1
        rcases hq1 with rfl | rfl
        · exact Finset.card_pair (ne_of_lt (lt_trans hx12 hx23))
        · exact Finset.card_pair (ne_of_lt hx23)
      obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hq1_card
      have h1 := (he0_CN_Ft T₁ hT₁ _ hq1 u v rfl).2.2.2.2
      have h2 := (he0_CN_Ft T₂ hT₂ _ hq2 u v rfl).2.2.2.2
      exact hne_T (h1.symm.trans h2)
    -- Cardinality: `E0.card = 2 * B3.card` and `Del.card ≤ 2 * B3.card`
    have hE0_card : E0.card = 2 * B3.card := by
      rw [Finset.card_biUnion he0_disj]
      have h2 : ∀ T ∈ B3, (e0Set T).card = 2 := by
        intro T hT
        obtain ⟨hx12, hx23, _⟩ := hkerV T hT
        apply Finset.card_pair
        intro heq
        have h1 : (kerV T).1 ∈ ({(kerV T).2.1, (kerV T).2.2} : Finset X) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact ne_of_lt hx12 h1
        · exact ne_of_lt (lt_trans hx12 hx23) h1
      rw [Finset.sum_congr rfl h2]
      simp [Nat.mul_comm]
    have hDel_card : Del.card ≤ E0.card := by
      rw [hE0_card]
      calc Del.card ≤ ∑ T ∈ B3, (delSet T).card := Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ B3, 2 := Finset.sum_le_sum (fun T _ =>
              le_trans (Finset.card_insert_le _ _) (by simp))
        _ = 2 * B3.card := by simp [Nat.mul_comm]
    have hF0_cost : F_tilde.card - F0.card ≤ E0.card := by
      have hcov : F_tilde.card ≤ F0.card + Del.card := by
        calc F_tilde.card ≤ (F0 ∪ Del).card := Finset.card_le_card (fun e he => by
                by_cases h : e ∈ Del
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h⟩))
          _ ≤ F0.card + Del.card := Finset.card_union_le _ _
      omega
    -- Helper: `(z, {triA T, triC T}) ∉ Del` for any `T ∈ B3` and any `z`
    have hac_not_del : ∀ T ∈ B3, ∀ z : X,
        (z, ({(triV T).1, (triV T).2.2} : Finset Y)) ∉ Del := by
      intro T hT z hdel
      rcases Finset.mem_biUnion.mp hdel with ⟨T', hT', hmem'⟩
      obtain ⟨hab, hbc, hT_eq⟩ := htriV T hT
      obtain ⟨hab', hbc', hT'_eq⟩ := htriV T' hT'
      have hp_T : ({(triV T).1, (triV T).2.2} : Finset Y) ∈ T :=
        (Finset.ext_iff.mp hT_eq _).mpr (by simp)
      have hp_T' : ({(triV T).1, (triV T).2.2} : Finset Y) ∈ T' := by
        simp only [delSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem'
        have : ({(triV T).1, (triV T).2.2} : Finset Y) ∈
            ({{(triV T').1, (triV T').2.1}, {(triV T').2.1, (triV T').2.2}, {(triV T').1, (triV T').2.2}} :
              Finset (Finset Y)) := by
          rcases hmem' with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] <;> simp
        exact hT'_eq.symm ▸ this
      have hTeq : T = T' := betaTriangles_eq_of_inter hgood
        (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT').1
        ⟨_, Finset.mem_inter.mpr ⟨hp_T, hp_T'⟩⟩
      subst hTeq
      obtain ⟨_, h2, h3⟩ := pair_ne_of_lt hab hbc
      simp only [delSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, hp⟩ | ⟨_, hp⟩
      · exact h2 hp.symm
      · exact h3 hp.symm
    -- Helper: `(z, p) ∉ Del` for `z ∈ {(kerV T).1, (kerV T).2.1}` and `p ∈ T`
    have hker12_not_del : ∀ T ∈ B3, ∀ z : X, (z = (kerV T).1 ∨ z = (kerV T).2.1) →
        ∀ p ∈ T, (z, p) ∉ Del := by
      intro T hT z hz p hp hdel
      rcases Finset.mem_biUnion.mp hdel with ⟨T', hT', hmem'⟩
      obtain ⟨hab', hbc', hT'_eq⟩ := htriV T' hT'
      have hp_T' : p ∈ T' := by
        simp only [delSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem'
        have : p ∈ ({{(triV T').1, (triV T').2.1}, {(triV T').2.1, (triV T').2.2}, {(triV T').1, (triV T').2.2}} :
            Finset (Finset Y)) := by
          rcases hmem' with ⟨_, hp'⟩ | ⟨_, hp'⟩ <;> rw [hp'] <;> simp
        exact hT'_eq.symm ▸ this
      have hTeq : T = T' := betaTriangles_eq_of_inter hgood
        (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT').1
        ⟨p, Finset.mem_inter.mpr ⟨hp, hp_T'⟩⟩
      subst hTeq
      obtain ⟨hx12, hx23, _⟩ := hkerV T hT
      simp only [delSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem'
      have hz_eq : z = (kerV T).2.2 := by rcases hmem' with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      rcases hz with rfl | rfl
      · exact ne_of_lt (lt_trans hx12 hx23) hz_eq
      · exact ne_of_lt hx23 hz_eq
    -- Exact `CN F0 u v` for `{u, v} ∈ e0Set T`
    have he0_CN_F0 : ∀ T ∈ B3, ∀ q ∈ e0Set T, ∀ u v : X, q = {u, v} →
        CN F0 u v = {({(triV T).1, (triV T).2.2} : Finset Y)} := by
      intro T hT q hq u v hquv
      obtain ⟨hu_k, hv_k, hne, hnc, hCN_Ft⟩ := he0_CN_Ft T hT q hq u v hquv
      obtain ⟨hab, hbc, hT_eq⟩ := htriV T hT
      have hac_mem : ({(triV T).1, (triV T).2.2} : Finset Y) ∈ T :=
        (Finset.ext_iff.mp hT_eq _).mpr (by simp)
      have hker3_mem : (kerV T).2.2 = u ∨ (kerV T).2.2 = v := by
        have hmem : (kerV T).2.2 ∈ ({u, v} : Finset X) := by
          rw [← hquv]
          simp only [e0Set, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem
      ext p
      simp only [Finset.mem_singleton]
      constructor
      · intro hp
        have hp_T : p ∈ T := hCN_Ft ▸ CN_mono hF0_sub u v hp
        rw [hT_eq] at hp_T
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_T
        rw [mem_CN_iff] at hp
        rcases hp_T with rfl | rfl | rfl
        · exfalso
          have hdel : ((kerV T).2.2, ({(triV T).1, (triV T).2.1} : Finset Y)) ∈ Del :=
            Finset.mem_biUnion.mpr ⟨T, hT, by simp [delSet]⟩
          rcases hker3_mem with h3 | h3
          · rw [← h3] at hp; exact (Finset.mem_sdiff.mp hp.2.1).2 hdel
          · rw [← h3] at hp; exact (Finset.mem_sdiff.mp hp.2.2).2 hdel
        · exfalso
          have hdel : ((kerV T).2.2, ({(triV T).2.1, (triV T).2.2} : Finset Y)) ∈ Del :=
            Finset.mem_biUnion.mpr ⟨T, hT, by simp [delSet]⟩
          rcases hker3_mem with h3 | h3
          · rw [← h3] at hp; exact (Finset.mem_sdiff.mp hp.2.1).2 hdel
          · rw [← h3] at hp; exact (Finset.mem_sdiff.mp hp.2.2).2 hdel
        · rfl
      · rintro rfl
        rw [mem_CN_iff]
        refine ⟨Finset.card_pair (ne_of_lt (lt_trans hab hbc)),
          Finset.mem_sdiff.mpr ⟨mem_kernel_iff.mp hu_k _ hac_mem, hac_not_del T hT u⟩,
          Finset.mem_sdiff.mpr ⟨mem_kernel_iff.mp hv_k _ hac_mem, hac_not_del T hT v⟩⟩
    refine ⟨F0, E0, hF0_sub, hF0_cost, ?_, ?_, ?_⟩
    · -- `E0 ⊆ posCodegX F0`
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨T, hT, hqT⟩
      obtain ⟨hx12, hx23, _⟩ := hkerV T hT
      have hcard : q.card = 2 := by
        simp only [e0Set, Finset.mem_insert, Finset.mem_singleton] at hqT
        rcases hqT with rfl | rfl
        · exact Finset.card_pair (ne_of_lt (lt_trans hx12 hx23))
        · exact Finset.card_pair (ne_of_lt hx23)
      obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      rw [mem_posCodegX_pair_iff]
      exact ⟨hne, by rw [he0_CN_F0 T hT _ hqT u v rfl]; exact Finset.singleton_nonempty _⟩
    · -- Structure of `E0`
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨T, hT, hqT⟩
      obtain ⟨hx12, hx23, _⟩ := hkerV T hT
      have hcard : q.card = 2 := by
        simp only [e0Set, Finset.mem_insert, Finset.mem_singleton] at hqT
        rcases hqT with rfl | rfl
        · exact Finset.card_pair (ne_of_lt (lt_trans hx12 hx23))
        · exact Finset.card_pair (ne_of_lt hx23)
      refine ⟨hcard, T, (Finset.mem_filter.mp hT).1, fun u v hquv => ?_⟩
      obtain ⟨hu_k, hv_k, _, _, _⟩ := he0_CN_Ft T hT q hqT u v hquv
      obtain ⟨_, _, hT_eq⟩ := htriV T hT
      have hac_T : ({(triV T).1, (triV T).2.2} : Finset Y) ∈ T :=
        (Finset.ext_iff.mp hT_eq _).mpr (by simp)
      exact ⟨hu_k, hv_k, ({(triV T).1, (triV T).2.2} : Finset Y), hac_T,
        he0_CN_F0 T hT q hqT u v hquv⟩
    · -- Properties of every 3-kernel triangle `T`
      intro T hT_beta hk3 a b c hab hbc hT_eq
      have hT_B3 : T ∈ B3 := Finset.mem_filter.mpr ⟨hT_beta, hk3⟩
      obtain ⟨hab', hbc', hT_eq'⟩ := htriV T hT_B3
      obtain ⟨ha_eq, hb_eq, hc_eq⟩ := isTriangle2_unique_verts hab hbc hab' hbc' (hT_eq.symm.trans hT_eq')
      obtain ⟨hx12, hx23, hk_eq⟩ := hkerV T hT_B3
      refine ⟨(kerV T).1, (kerV T).2.1, (kerV T).2.2, hx12, hx23, hk_eq, ?_, ?_, ?_, ?_⟩
      · intro hmem
        have hdel : ((kerV T).2.2, ({a, b} : Finset Y)) ∈ Del := by
          rw [ha_eq, hb_eq]
          exact Finset.mem_biUnion.mpr ⟨T, hT_B3, by simp [delSet]⟩
        exact (Finset.mem_sdiff.mp hmem).2 hdel
      · intro hmem
        have hdel : ((kerV T).2.2, ({b, c} : Finset Y)) ∈ Del := by
          rw [hb_eq, hc_eq]
          exact Finset.mem_biUnion.mpr ⟨T, hT_B3, by simp [delSet]⟩
        exact (Finset.mem_sdiff.mp hmem).2 hdel
      · have hTri : IsTriangle2 T := ⟨a, b, c, hab, hbc, hT_eq⟩
        have hx1_k : (kerV T).1 ∈ kernel F_tilde T := by rw [hk_eq]; simp
        have hx2_k : (kerV T).2.1 ∈ kernel F_tilde T := by rw [hk_eq]; simp
        have hnc : ¬ compat (kerV T).1 (kerV T).2.1 :=
          (hker T hT_beta).2 _ hx1_k _ hx2_k (ne_of_lt hx12)
        have hCN_Ft : CN F_tilde (kerV T).1 (kerV T).2.1 = T :=
          CN_eq_of_mem_kernel hgood hTri hx1_k hx2_k (ne_of_lt hx12) hnc
        apply Finset.Subset.antisymm
        · calc CN F0 (kerV T).1 (kerV T).2.1
              ⊆ CN F_tilde (kerV T).1 (kerV T).2.1 := CN_mono hF0_sub _ _
            _ = T := hCN_Ft
        · intro p hp
          have hp_Ft : p ∈ CN F_tilde (kerV T).1 (kerV T).2.1 := hCN_Ft.symm ▸ hp
          rw [mem_CN_iff] at hp_Ft ⊢
          exact ⟨hp_Ft.1,
            Finset.mem_sdiff.mpr ⟨hp_Ft.2.1, hker12_not_del T hT_B3 _ (Or.inl rfl) p hp⟩,
            Finset.mem_sdiff.mpr ⟨hp_Ft.2.2, hker12_not_del T hT_B3 _ (Or.inr rfl) p hp⟩⟩
      · intro hmem_E0
        rcases Finset.mem_biUnion.mp hmem_E0 with ⟨T', hT', hmem'⟩
        have hTri : IsTriangle2 T := ⟨a, b, c, hab, hbc, hT_eq⟩
        have hx1_k : (kerV T).1 ∈ kernel F_tilde T := by rw [hk_eq]; simp
        have hx2_k : (kerV T).2.1 ∈ kernel F_tilde T := by rw [hk_eq]; simp
        have hnc : ¬ compat (kerV T).1 (kerV T).2.1 :=
          (hker T hT_beta).2 _ hx1_k _ hx2_k (ne_of_lt hx12)
        have hCN_T : CN F_tilde (kerV T).1 (kerV T).2.1 = T :=
          CN_eq_of_mem_kernel hgood hTri hx1_k hx2_k (ne_of_lt hx12) hnc
        have hCN_T' : CN F_tilde (kerV T).1 (kerV T).2.1 = T' :=
          (he0_CN_Ft T' hT' _ hmem' _ _ rfl).2.2.2.2
        have hTeq : T = T' := hCN_T.symm.trans hCN_T'
        subst hTeq
        have hker3_mem : (kerV T).2.2 ∈ ({(kerV T).1, (kerV T).2.1} : Finset X) := by
          simp only [e0Set, Finset.mem_insert, Finset.mem_singleton] at hmem'
          rcases hmem' with h | h <;> rw [h] <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hker3_mem
        rcases hker3_mem with h | h
        · exact ne_of_gt (lt_trans hx12 hx23) h
        · exact ne_of_gt hx23 h
  · -- `B3 = ∅`: no 3-kernel triangles, return `F0 = F_tilde, E0 = ∅`
    have hB3_empty : B3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB3
    refine ⟨F_tilde, ∅, Finset.Subset.refl _, by simp, Finset.empty_subset _,
      fun q hq => absurd hq (Finset.notMem_empty _), ?_⟩
    intro T hT hk3
    exfalso
    have : T ∈ B3 := Finset.mem_filter.mpr ⟨hT, hk3⟩
    rw [hB3_empty] at this
    exact Finset.notMem_empty _ this

end NormalizeThreeKernels

/- ## Section 5: Part 4 — Ordered `Y`-Link Iteration (`clm:Hn`) and Final Assembly -/

section FinalAssembly

variable {X Y : Type*} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]

/-- The `y`-link bipartite graph `G_y ⊆ X × Y` of a bipartite 3-graph `G`. -/
def linkGraph (G : Finset (X × Finset Y)) (y : Y) : Finset (X × Y) :=
  ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y)).filter
    (fun e => e.2 ≠ y ∧ (e.1, ({y, e.2} : Finset Y)) ∈ G)

/-- `Y`-pairs that appear as diagonals in at least one `y`-link of `G`. -/
noncomputable def DY3 (G : Finset (X × Finset Y)) : Finset (Finset Y) :=
  ((Finset.univ : Finset Y).powersetCard 2).filter (fun p => ∃ y : Y, p ∈ DY (linkGraph G y))

/-- Common link of a set `q : Finset X` (for `q = {x₁, x₂}`, equals `CN G x₁ x₂`). -/
def CNpair (G : Finset (X × Finset Y)) (q : Finset X) : Finset (Finset Y) :=
  ((Finset.univ : Finset Y).powersetCard 2).filter (fun p => ∀ x ∈ q, (x, p) ∈ G)

lemma CNpair_pair (G : Finset (X × Finset Y)) (x₁ x₂ : X) :
    CNpair G {x₁, x₂} = CN G x₁ x₂ := by
  ext p
  simp [CNpair, CN, Finset.mem_insert, Finset.mem_singleton]

lemma mem_linkGraph_iff {G : Finset (X × Finset Y)} {y : Y} {x : X} {z : Y} :
    (x, z) ∈ linkGraph G y ↔ z ≠ y ∧ (x, ({y, z} : Finset Y)) ∈ G := by
  simp [linkGraph]

lemma linkGraph_mono {G' G : Finset (X × Finset Y)} (h : G' ⊆ G) (y : Y) :
    linkGraph G' y ⊆ linkGraph G y := by
  intro e he
  rw [mem_linkGraph_iff] at he ⊢
  exact ⟨he.1, h he.2⟩

lemma mem_CNX_linkGraph_iff {G : Finset (X × Finset Y)} {y : Y} {x₁ x₂ : X} {z : Y} :
    z ∈ CNX (linkGraph G y) x₁ x₂ ↔ z ≠ y ∧ ({y, z} : Finset Y) ∈ CN G x₁ x₂ := by
  simp only [CNX, Finset.mem_filter, Finset.mem_univ, true_and, mem_linkGraph_iff, mem_CN_iff]
  constructor
  · rintro ⟨⟨hne, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hne, Finset.card_pair hne.symm, h1, h2⟩
  · rintro ⟨hne, _, h1, h2⟩
    exact ⟨⟨hne, h1⟩, ⟨hne, h2⟩⟩

lemma DY3_card_le (G : Finset (X × Finset Y)) :
    (DY3 G).card ≤ (Fintype.card Y).choose 2 := by
  calc (DY3 G).card
      ≤ ((Finset.univ : Finset Y).powersetCard 2).card := Finset.card_filter_le _ _
    _ = (Fintype.card Y).choose 2 := by simp [Finset.card_powersetCard]

/-- Counting `∑ y : Y, (graphTriples compat (linkGraph F0 y)).card` (`clm:Hn` cost bound). -/
lemma sum_graphTriples_linkGraph_le
    (compat : X → X → Prop)
    (hcompat_symm : ∀ x₁ x₂, compat x₁ x₂ → compat x₂ x₁)
    (d : ℕ)
    (hdeg : ∀ x : X, (compatNeighbors compat x).card ≤ d)
    (F0 F : Finset (X × Finset Y))
    (hsub : F0 ⊆ F) :
    ∑ y : Y, (graphTriples compat (linkGraph F0 y)).card ≤
      Fintype.card X * d ^ 2 + 2 * d * Fintype.card Y * (alphaSet compat F).card := by
  let S : Finset (Σ _ : Y, X × X × X) :=
    (Finset.univ : Finset Y).sigma (fun y => graphTriples compat (linkGraph F0 y))
  have hS_card : S.card = ∑ y : Y, (graphTriples compat (linkGraph F0 y)).card :=
    Finset.card_sigma _ _
  rw [← hS_card]
  let S_star := S.filter (fun p => IsStar2 (CN F0 p.2.1 p.2.2.1))
  let S_nonstar := S.filter (fun p => ¬ IsStar2 (CN F0 p.2.1 p.2.2.1))
  have hS_split : S.card ≤ S_star.card + S_nonstar.card := by
    have hcov : S ⊆ S_star ∪ S_nonstar := by
      intro p hp
      by_cases h : IsStar2 (CN F0 p.2.1 p.2.2.1)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    exact le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  -- Bound `S_star`: projection `p ↦ p.2` is injective into `Chains`!
  let Chains : Finset (X × X × X) :=
    ((Finset.univ : Finset X) ×ˢ ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X))).filter
      (fun t => t.1 ≠ t.2.1 ∧ compat t.1 t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ compat t.2.1 t.2.2)
  have hS_star_le : S_star.card ≤ Fintype.card X * d ^ 2 := by
    have hinj : Set.InjOn (fun p : (Σ _ : Y, X × X × X) => p.2) S_star := by
      intro ⟨y₁, t₁⟩ h1 ⟨y₂, t₂⟩ h2 heq
      dsimp only at heq
      subst heq
      have hstar : IsStar2 (CN F0 t₁.1 t₁.2.1) := (Finset.mem_filter.mp h1).2
      have ht1 : t₁ ∈ graphTriples compat (linkGraph F0 y₁) :=
        (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2
      have ht2 : t₁ ∈ graphTriples compat (linkGraph F0 y₂) :=
        (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2
      have hDX1 : ({t₁.1, t₁.2.1} : Finset X) ∈ DX (linkGraph F0 y₁) :=
        (Finset.mem_filter.mp ht1).2.2.2.2.1
      have hDX2 : ({t₁.1, t₁.2.1} : Finset X) ∈ DX (linkGraph F0 y₂) :=
        (Finset.mem_filter.mp ht2).2.2.2.2.1
      have h2_1 : 2 ≤ (CNX (linkGraph F0 y₁) t₁.1 t₁.2.1).card := (mem_DX_pair_iff.mp hDX1).2
      have h2_2 : 2 ≤ (CNX (linkGraph F0 y₂) t₁.1 t₁.2.1).card := (mem_DX_pair_iff.mp hDX2).2
      obtain ⟨z₁, hz1, z₂, hz2, hne_z⟩ := Finset.one_lt_card.mp (by omega : 1 < (CNX (linkGraph F0 y₁) t₁.1 t₁.2.1).card)
      obtain ⟨w₁, hw1, w₂, hw2, hne_w⟩ := Finset.one_lt_card.mp (by omega : 1 < (CNX (linkGraph F0 y₂) t₁.1 t₁.2.1).card)
      have hz1' := (mem_CNX_linkGraph_iff.mp hz1).2
      have hz2' := (mem_CNX_linkGraph_iff.mp hz2).2
      have hw1' := (mem_CNX_linkGraph_iff.mp hw1).2
      have hw2' := (mem_CNX_linkGraph_iff.mp hw2).2
      rcases hstar with hempty | ⟨v, hv⟩
      · rw [hempty] at hz1'; exact absurd hz1' (Finset.notMem_empty _)
      · have hv_z1 : v ∈ ({y₁, z₁} : Finset Y) := hv _ hz1'
        have hv_z2 : v ∈ ({y₁, z₂} : Finset Y) := hv _ hz2'
        have hv_w1 : v ∈ ({y₂, w₁} : Finset Y) := hv _ hw1'
        have hv_w2 : v ∈ ({y₂, w₂} : Finset Y) := hv _ hw2'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_z1 hv_z2 hv_w1 hv_w2
        have hvy1 : v = y₁ := by
          rcases hv_z1 with h | h
          · exact h
          · rcases hv_z2 with h' | h'
            · exact h'
            · exact absurd (h.symm.trans h') hne_z
        have hvy2 : v = y₂ := by
          rcases hv_w1 with h | h
          · exact h
          · rcases hv_w2 with h' | h'
            · exact h'
            · exact absurd (h.symm.trans h') hne_w
        have hy_eq : y₁ = y₂ := hvy1.symm.trans hvy2
        subst hy_eq; rfl
    have himg : S_star.image (fun p => p.2) ⊆ Chains := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨⟨y, t'⟩, hp, rfl⟩
      have hgt : t' ∈ graphTriples compat (linkGraph F0 y) :=
        (Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1).2
      have h := (Finset.mem_filter.mp hgt).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.2.2.2.2.1, h.2.1, h.2.2.2.2.2.2.1⟩
    calc S_star.card = (S_star.image (fun p => p.2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Chains.card := Finset.card_le_card himg
      _ ≤ Fintype.card X * d ^ 2 := compat_chains_card_le compat hcompat_symm d hdeg
  -- Bound `S_nonstar`: `(y, (x₁, x₂, x₃))` has `(x₁, x₂) ∈ AlphaOrd(F)`, `x₃ ∈ N_compat(x₂)`
  let AlphaOrd : Finset (X × X) :=
    ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset X)).filter
      (fun p => p.1 ≠ p.2 ∧ compat p.1 p.2 ∧ ¬ IsStar2 (CN F p.1 p.2))
  let Ncompat (x₂ : X) : Finset X := compatNeighbors compat x₂
  let B : Finset (Σ _ : Y, X × X × X) :=
    ((Finset.univ : Finset Y) ×ˢ AlphaOrd).biUnion
      (fun p => (Ncompat p.2.2).image (fun x₃ => ⟨p.1, (p.2.1, p.2.2, x₃)⟩))
  have hS_nonstar_sub : S_nonstar ⊆ B := by
    intro ⟨y, x₁, x₂, x₃⟩ hp
    have hns0 : ¬ IsStar2 (CN F0 x₁ x₂) := (Finset.mem_filter.mp hp).2
    have hgt : (x₁, x₂, x₃) ∈ graphTriples compat (linkGraph F0 y) :=
      (Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1).2
    have h := (Finset.mem_filter.mp hgt).2
    have hnsF : ¬ IsStar2 (CN F x₁ x₂) :=
      fun hS => hns0 (isStar2_subset (CN_mono hsub x₁ x₂) hS)
    have hmem_a : (x₁, x₂) ∈ AlphaOrd :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.2.2.2.2.1, hnsF⟩
    have hmem_n : x₃ ∈ Ncompat x₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1.symm, h.2.2.2.2.2.2.1⟩
    exact Finset.mem_biUnion.mpr
      ⟨(y, (x₁, x₂)), Finset.mem_product.mpr ⟨Finset.mem_univ y, hmem_a⟩,
        Finset.mem_image.mpr ⟨x₃, hmem_n, rfl⟩⟩
  have hS_nonstar_le : S_nonstar.card ≤ 2 * d * Fintype.card Y * (alphaSet compat F).card := by
    calc S_nonstar.card ≤ B.card := Finset.card_le_card hS_nonstar_sub
      _ ≤ ∑ p ∈ (Finset.univ : Finset Y) ×ˢ AlphaOrd,
            ((Ncompat p.2.2).image (fun x₃ => (⟨p.1, (p.2.1, p.2.2, x₃)⟩ : Σ _ : Y, X × X × X))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ (Finset.univ : Finset Y) ×ˢ AlphaOrd, (Ncompat p.2.2).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _p ∈ (Finset.univ : Finset Y) ×ˢ AlphaOrd, d :=
          Finset.sum_le_sum (fun p _ => hdeg p.2.2)
      _ = ((Finset.univ : Finset Y) ×ˢ AlphaOrd).card * d := by simp
      _ = (Fintype.card Y * AlphaOrd.card) * d := by simp [Finset.card_product]
      _ ≤ (Fintype.card Y * (2 * (alphaSet compat F).card)) * d :=
          Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ (ordered_alpha_card_le compat F))
      _ = 2 * d * Fintype.card Y * (alphaSet compat F).card := by ring
  omega

/-- Lemma 6.8 (`clm:Hn`): fold `graph_remove_diagonals` over `Y` in `LinearOrder`. -/
theorem y_link_iteration
    (compat : X → X → Prop)
    (hcompat_symm : ∀ x₁ x₂, compat x₁ x₂ → compat x₂ x₁)
    (d : ℕ)
    (hdeg : ∀ x : X, (compatNeighbors compat x).card ≤ d)
    (F0 F : Finset (X × Finset Y))
    (hF0_sub : F0 ⊆ F)
    (hF0_good : IsGood compat F0)
    (E0 : Finset (Finset X))
    (hE0_sub : E0 ⊆ posCodegX F0)
    (hE0_card1 : ∀ q ∈ E0, ∀ u v : X, q = {u, v} → (CN F0 u v).card = 1) :
    ∃ Fn ⊆ F0,
      F0.card - Fn.card ≤
        ((posCodegX F0).card - E0.card) + (DY3 F0).card +
          Fintype.card X * d ^ 2 + 2 * d * Fintype.card Y * (alphaSet compat F).card ∧
      (∀ x₁ x₂ : X, x₁ ≠ x₂ → ¬ compat x₁ x₂ → ({x₁, x₂} : Finset X) ∉ E0 →
        IsStar2 (CN F0 x₁ x₂) → CN Fn x₁ x₂ = ∅) ∧
      (∀ x₁ x₂ : X, x₁ ≠ x₂ → ¬ compat x₁ x₂ → ({x₁, x₂} : Finset X) ∉ E0 →
        ∀ a b c : Y, a < b → b < c → CN F0 x₁ x₂ = {{a, b}, {b, c}, {a, c}} →
        CN Fn x₁ x₂ ⊆ {{b, c}}) := by
  let incompatPosX : Finset (Finset X) :=
    (posCodegX F0).filter (fun q => ∃ x₁ x₂, q = {x₁, x₂} ∧ ¬ compat x₁ x₂)
  let P_X_all : Finset (Finset X) := incompatPosX \ E0
  let P_Y_all : Finset (Finset Y) := DY3 F0
  -- Assignment `gX : Finset X → Option Y`
  let gX (q : Finset X) : Option Y :=
    if hT : IsTriangle2 (CNpair F0 q) then
      some (Classical.choose hT)
    else if hS : ∃ v : Y, ∀ p ∈ CNpair F0 q, v ∈ p then
      some (Classical.choose hS)
    else none
  -- Assignment `gY : Finset Y → Option Y`
  let gY (p : Finset Y) : Option Y :=
    if h : ∃ u v : Y, p = {u, v} ∧ u ≠ v ∧
        ∃ y : Y, ∃ x : X, (x, ({u, y} : Finset Y)) ∈ F0 ∧ (x, ({v, y} : Finset Y)) ∈ F0 then
      let u := Classical.choose h
      let h1 := Classical.choose_spec h
      let v := Classical.choose h1
      let h2 := Classical.choose_spec h1
      some (Classical.choose (hF0_good.y_pair_exceptional u v h2.2.1 h2.2.2))
    else none
  let PX (y : Y) : Finset (Finset X) := P_X_all.filter (fun q => gX q = some y)
  let PY (y : Y) : Finset (Finset Y) := P_Y_all.filter (fun p => gY p = some y)
  -- Properties of `gX` on `P_X_all`
  have hgX_tri : ∀ q ∈ P_X_all, ∀ a b c : Y, a < b → b < c →
      CNpair F0 q = {{a, b}, {b, c}, {a, c}} → gX q = some a := by
    intro q _ a b c hab hbc hCN
    have hT : IsTriangle2 (CNpair F0 q) := ⟨a, b, c, hab, hbc, hCN⟩
    dsimp only [gX]
    rw [dif_pos hT]
    rcases Classical.choose_spec hT with ⟨b', c', hab', hbc', hCN'⟩
    have ⟨ha_eq, _, _⟩ := isTriangle2_unique_verts hab hbc hab' hbc' (hCN.symm.trans hCN')
    rw [ha_eq]
  have hgX_star : ∀ q ∈ P_X_all, ¬ IsTriangle2 (CNpair F0 q) →
      ∃ v : Y, gX q = some v ∧ ∀ p ∈ CNpair F0 q, v ∈ p := by
    intro q hq hnotT
    have hmem_inc := (Finset.mem_sdiff.mp hq).1
    have hmem_pos := (Finset.mem_filter.mp hmem_inc).1
    obtain ⟨x₁, x₂, rfl, hnc⟩ := (Finset.mem_filter.mp hmem_inc).2
    have ⟨hne, hne_cn⟩ := mem_posCodegX_pair_iff.mp hmem_pos
    rw [CNpair_pair] at hnotT ⊢
    rcases hF0_good.incompat_dichotomy x₁ x₂ hne hnc with hS | hT
    · rcases hS with hempty | hcent
      · rw [hempty] at hne_cn; exact absurd hne_cn Finset.not_nonempty_empty
      · dsimp only [gX]
        rw [CNpair_pair, dif_neg hnotT, dif_pos hcent]
        exact ⟨Classical.choose hcent, rfl, Classical.choose_spec hcent⟩
    · exact absurd hT hnotT
  -- Property of `gY` on `P_Y_all`
  have hgY_prop : ∀ p ∈ P_Y_all, ∀ u v : Y, p = {u, v} →
      ∃ w : Y, gY p = some w ∧
        ∀ y : Y, y ≠ u → y ≠ v → y ≠ w →
          ∀ x₁ x₂ : X, x₁ ≠ x₂ →
            (x₁, ({u, y} : Finset Y)) ∈ F0 → (x₁, ({v, y} : Finset Y)) ∈ F0 →
            (x₂, ({u, y} : Finset Y)) ∈ F0 → (x₂, ({v, y} : Finset Y)) ∈ F0 →
            compat x₁ x₂ := by
    intro p hp u v hp_eq
    have hp_f := Finset.mem_filter.mp hp
    have hcard : p.card = 2 := (Finset.mem_powersetCard.mp hp_f.1).2
    have huv : u ≠ v := by intro h; subst h; rw [hp_eq] at hcard; simp at hcard
    obtain ⟨y0, hy0_DY⟩ := hp_f.2
    rw [hp_eq] at hy0_DY
    have h2CN : 2 ≤ (CNY (linkGraph F0 y0) u v).card := (mem_DY_pair_iff.mp hy0_DY).2
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (CNY (linkGraph F0 y0) u v).card)
    have hx0_u : (x0, ({u, y0} : Finset Y)) ∈ F0 := by
      rw [Finset.pair_comm]; exact (mem_linkGraph_iff.mp (Finset.mem_filter.mp hx0).2.1).2
    have hx0_v : (x0, ({v, y0} : Finset Y)) ∈ F0 := by
      rw [Finset.pair_comm]; exact (mem_linkGraph_iff.mp (Finset.mem_filter.mp hx0).2.2).2
    have hex : ∃ u' v' : Y, p = {u', v'} ∧ u' ≠ v' ∧
        ∃ y : Y, ∃ x : X, (x, ({u', y} : Finset Y)) ∈ F0 ∧ (x, ({v', y} : Finset Y)) ∈ F0 :=
      ⟨u, v, hp_eq, huv, y0, x0, hx0_u, hx0_v⟩
    dsimp only [gY]
    rw [dif_pos hex]
    let u' := Classical.choose hex
    let h1 := Classical.choose_spec hex
    let v' := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let w := Classical.choose (hF0_good.y_pair_exceptional u' v' h2.2.1 h2.2.2)
    have hw := Classical.choose_spec (hF0_good.y_pair_exceptional u' v' h2.2.1 h2.2.2)
    have hset_eq : ({u, v} : Finset Y) = {u', v'} := hp_eq.symm.trans h2.1
    have hu_mem : u ∈ ({u', v'} : Finset Y) := hset_eq ▸ by simp
    have hv_mem : v ∈ ({u', v'} : Finset Y) := hset_eq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
    refine ⟨w, rfl, fun y hyu hyv hyw x₁ x₂ hne hx1u hx1v hx2u hx2v => ?_⟩
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
    · exact absurd rfl huv
    · exact hw y hyu hyv hyw x₁ x₂ hne hx1u hx1v hx2u hx2v
    · exact hw y hyv hyu hyw x₁ x₂ hne hx1v hx1u hx2v hx2u
    · exact absurd rfl huv
  -- Fold over suffixes `L` of `(Finset.univ : Finset Y).sort (· ≤ ·)`
  have hfold : ∀ (L : List Y), L.Pairwise (· < ·) →
      (∀ y' : Y, y' ∉ L → ∀ y ∈ L, y' < y) →
      ∀ G : Finset (X × Finset Y), G ⊆ F0 →
        (∀ y' : Y, y' ∉ L → ∀ x₁ x₂ : X, ({x₁, x₂} : Finset X) ∈ PX y' →
          CNX (linkGraph G y') x₁ x₂ = ∅) →
        ∃ G' ⊆ G,
          G.card - G'.card ≤
            ∑ y ∈ L.toFinset, ((PX y).card + (PY y).card + (graphTriples compat (linkGraph F0 y)).card) ∧
          ∀ y' : Y, ∀ x₁ x₂ : X, ({x₁, x₂} : Finset X) ∈ PX y' →
            CNX (linkGraph G' y') x₁ x₂ = ∅ := by
    intro L
    induction L with
    | nil =>
      intro _ _ G _ hinv
      exact ⟨G, Finset.Subset.refl G, by simp, fun y' x₁ x₂ hmem => hinv y' (by simp) x₁ x₂ hmem⟩
    | cons y rest ih =>
      intro hpair hupper G hG_sub hinv
      rw [List.pairwise_cons] at hpair
      rcases hpair with ⟨hy_lt_rest, hpair_rest⟩
      have hy_not_rest : y ∉ rest := fun h => lt_irrefl y (hy_lt_rest y h)
      -- Verify invariants of `graph_remove_diagonals` for `(linkGraph G y, PX y, PY y)`
      have hPX_card : ∀ q ∈ PX y, q.card = 2 := by
        intro q hq
        have hpos := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).1
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpos).1).2
      have hPY_card : ∀ p ∈ PY y, p.card = 2 := by
        intro p hp
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      have hLX : ∀ q ∈ DX (linkGraph G y) \ PX y, IsCompatSet compat q := by
        intro q hq
        rw [Finset.mem_sdiff] at hq
        have hq_card : q.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq.1).1).2
        obtain ⟨x₁, x₂, hne, rfl⟩ := Finset.card_eq_two.mp hq_card
        have h2CN : 2 ≤ (CNX (linkGraph G y) x₁ x₂).card := (mem_DX_pair_iff.mp hq.1).2
        intro u hu v hv huv
        have hu_mem : u ∈ ({x₁, x₂} : Finset X) := hu
        have hv_mem : v ∈ ({x₁, x₂} : Finset X) := hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
        suffices hc : compat x₁ x₂ by
          rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
          · exact absurd rfl huv
          · exact hc
          · exact hcompat_symm _ _ hc
          · exact absurd rfl huv
        by_contra hnc
        obtain ⟨z₁, hz1, z₂, hz2, hne_z⟩ := Finset.one_lt_card.mp (by omega : 1 < (CNX (linkGraph G y) x₁ x₂).card)
        have hz1_G := (mem_CNX_linkGraph_iff.mp hz1).2
        have hz2_G := (mem_CNX_linkGraph_iff.mp hz2).2
        have hne_yz1 : z₁ ≠ y := (mem_CNX_linkGraph_iff.mp hz1).1
        have hne_yz2 : z₂ ≠ y := (mem_CNX_linkGraph_iff.mp hz2).1
        have hpair_ne : ({y, z₁} : Finset Y) ≠ {y, z₂} := by
          intro heq
          exact hne_z ((pair_eq_pair_iff hne_yz1.symm hne_yz2.symm).mp heq)
        have hz1_F0 : ({y, z₁} : Finset Y) ∈ CN F0 x₁ x₂ := CN_mono hG_sub x₁ x₂ hz1_G
        have hz2_F0 : ({y, z₂} : Finset Y) ∈ CN F0 x₁ x₂ := CN_mono hG_sub x₁ x₂ hz2_G
        have h2_F0 : 2 ≤ (CN F0 x₁ x₂).card := by
          have hsub_p : ({({y, z₁} : Finset Y), {y, z₂}} : Finset (Finset Y)) ⊆ CN F0 x₁ x₂ := by
            intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> assumption
          calc 2 = ({({y, z₁} : Finset Y), {y, z₂}} : Finset (Finset Y)).card :=
                  (Finset.card_pair hpair_ne).symm
            _ ≤ (CN F0 x₁ x₂).card := Finset.card_le_card hsub_p
        have hnot_E0 : ({x₁, x₂} : Finset X) ∉ E0 := by
          intro hmem_E0
          have hc1 := hE0_card1 _ hmem_E0 x₁ x₂ rfl
          omega
        have hmem_all : ({x₁, x₂} : Finset X) ∈ P_X_all := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
            ⟨mem_posCodegX_pair_iff.mpr ⟨hne, ⟨_, hz1_F0⟩⟩, x₁, x₂, rfl, hnc⟩, hnot_E0⟩
        have hgy_ne : gX ({x₁, x₂} : Finset X) ≠ some y :=
          fun hgy => hq.2 (Finset.mem_filter.mpr ⟨hmem_all, hgy⟩)
        by_cases hT : IsTriangle2 (CNpair F0 {x₁, x₂})
        · rcases hT with ⟨a, b, c, hab, hbc, hCN_eq⟩
          have hga : gX ({x₁, x₂} : Finset X) = some a := hgX_tri _ hmem_all a b c hab hbc hCN_eq
          have hya : y ≠ a := fun h => hgy_ne (by rw [hga, h])
          rw [CNpair_pair] at hCN_eq
          have hy_in_tri : y = a ∨ y = b ∨ y = c := by
            rw [hCN_eq] at hz1_F0
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1_F0
            have hy1 : y ∈ ({y, z₁} : Finset Y) := by simp
            rcases hz1_F0 with h1 | h1 | h1
            · rw [h1] at hy1; simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
              rcases hy1 with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · rw [h1] at hy1; simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
              rcases hy1 with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            · rw [h1] at hy1; simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
              rcases hy1 with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
          have ha_lt_y : a < y := by
            rcases hy_in_tri with rfl | rfl | rfl
            · exact absurd rfl hya
            · exact hab
            · exact lt_trans hab hbc
          have ha_not_L : a ∉ y :: rest := by
            simp only [List.mem_cons, not_or]
            refine ⟨ne_of_lt ha_lt_y, fun ha_r => ?_⟩
            exact lt_asymm ha_lt_y (hy_lt_rest a ha_r)
          have hq_PXa : ({x₁, x₂} : Finset X) ∈ PX a :=
            Finset.mem_filter.mpr ⟨hmem_all, hga⟩
          have hCNXa_empty : CNX (linkGraph G a) x₁ x₂ = ∅ := hinv a ha_not_L x₁ x₂ hq_PXa
          -- Therefore no edge of `CN G x₁ x₂` contains `a`, leaving at most `{b, c}`!
          have hsub_bc : CN G x₁ x₂ ⊆ {({b, c} : Finset Y)} := by
            intro p hp
            have hp_tri : p ∈ ({{a, b}, {b, c}, {a, c}} : Finset (Finset Y)) :=
              hCN_eq ▸ CN_mono hG_sub x₁ x₂ hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp_tri ⊢
            rcases hp_tri with rfl | rfl | rfl
            · exfalso
              have hb_mem : b ∈ CNX (linkGraph G a) x₁ x₂ :=
                mem_CNX_linkGraph_iff.mpr ⟨ne_of_gt hab, hp⟩
              rw [hCNXa_empty] at hb_mem; exact Finset.notMem_empty _ hb_mem
            · rfl
            · exfalso
              have hc_mem : c ∈ CNX (linkGraph G a) x₁ x₂ :=
                mem_CNX_linkGraph_iff.mpr ⟨ne_of_gt (lt_trans hab hbc), hp⟩
              rw [hCNXa_empty] at hc_mem; exact Finset.notMem_empty _ hc_mem
          have hcard_le1 : (CN G x₁ x₂).card ≤ 1 :=
            le_trans (Finset.card_le_card hsub_bc) (by simp)
          have hcard_ge2 : 2 ≤ (CN G x₁ x₂).card := by
            have hsub_p : ({({y, z₁} : Finset Y), {y, z₂}} : Finset (Finset Y)) ⊆ CN G x₁ x₂ := by
              intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl <;> assumption
            calc 2 = ({({y, z₁} : Finset Y), {y, z₂}} : Finset (Finset Y)).card :=
                    (Finset.card_pair hpair_ne).symm
              _ ≤ (CN G x₁ x₂).card := Finset.card_le_card hsub_p
          omega
        · obtain ⟨v, hgv, hv_all⟩ := hgX_star _ hmem_all hT
          rw [CNpair_pair] at hv_all
          have hv1 : v ∈ ({y, z₁} : Finset Y) := hv_all _ hz1_F0
          have hv2 : v ∈ ({y, z₂} : Finset Y) := hv_all _ hz2_F0
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
          have hvy : v = y := by
            rcases hv1 with h1 | h1
            · exact h1
            · rcases hv2 with h2 | h2
              · exact h2
              · exact absurd (h1.symm.trans h2) hne_z
          exact hgy_ne (by rw [hgv, hvy])
      have hLY : ∀ p ∈ DY (linkGraph G y) \ PY y, ∀ y₁ y₂, p = {y₁, y₂} →
          IsCompatSet compat (CNY (linkGraph G y) y₁ y₂) := by
        intro p hp y₁ y₂ hp_eq x₁ hx1 x₂ hx2 hne
        rw [Finset.mem_sdiff] at hp
        have hp_DY0 : p ∈ DY (linkGraph F0 y) := DY_mono (linkGraph_mono hG_sub y) hp.1
        have hp_all : p ∈ P_Y_all :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp_DY0).1, y, hp_DY0⟩
        obtain ⟨w, hgw, hw_prop⟩ := hgY_prop p hp_all y₁ y₂ hp_eq
        have hy_ne_w : y ≠ w := fun hyw =>
          hp.2 (Finset.mem_filter.mpr ⟨hp_all, by rw [hgw, hyw]⟩)
        have h1_u := mem_linkGraph_iff.mp (Finset.mem_filter.mp hx1).2.1
        have h1_v := mem_linkGraph_iff.mp (Finset.mem_filter.mp hx1).2.2
        have h2_u := mem_linkGraph_iff.mp (Finset.mem_filter.mp hx2).2.1
        have h2_v := mem_linkGraph_iff.mp (Finset.mem_filter.mp hx2).2.2
        exact hw_prop y h1_u.1.symm h1_v.1.symm hy_ne_w x₁ x₂ hne
          (by rw [Finset.pair_comm]; exact hG_sub h1_u.2)
          (by rw [Finset.pair_comm]; exact hG_sub h1_v.2)
          (by rw [Finset.pair_comm]; exact hG_sub h2_u.2)
          (by rw [Finset.pair_comm]; exact hG_sub h2_v.2)
      -- Apply Part 1 (`graph_remove_diagonals`) to `linkGraph G y`
      obtain ⟨H', hH'_sub, hH'_cost, hH'_cd⟩ :=
        graph_remove_diagonals compat hcompat_symm (linkGraph G y) (PX y) (PY y)
          hPX_card hPY_card hLX hLY
      let R : Finset (X × Y) := linkGraph G y \ H'
      let R3 : Finset (X × Finset Y) := R.image (fun e => (e.1, ({y, e.2} : Finset Y)))
      let G1 : Finset (X × Finset Y) := G \ R3
      have hG1_sub : G1 ⊆ G := Finset.sdiff_subset
      have hR_card : R.card = (linkGraph G y).card - H'.card := by
        have := Finset.card_sdiff_add_card_eq_card hH'_sub
        change R.card + H'.card = (linkGraph G y).card at this
        omega
      have hG1_cost : G.card - G1.card ≤ (PX y).card + (PY y).card +
          (graphTriples compat (linkGraph F0 y)).card := by
        have h1 : G.card - G1.card ≤ R3.card := by
          have hcov : G.card ≤ G1.card + R3.card := by
            calc G.card ≤ (G1 ∪ R3).card := Finset.card_le_card (fun e he => by
                    by_cases h : e ∈ R3
                    · exact Finset.mem_union_right _ h
                    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h⟩))
              _ ≤ G1.card + R3.card := Finset.card_union_le _ _
          omega
        have h2 : R3.card ≤ R.card := Finset.card_image_le
        have hT_mono : (graphTriples compat (linkGraph G y)).card ≤
            (graphTriples compat (linkGraph F0 y)).card :=
          Finset.card_le_card (graphTriples_mono (linkGraph_mono hG_sub y))
        omega
      -- `linkGraph G1 y ⊆ H'`
      have hlink_G1_sub : linkGraph G1 y ⊆ H' := by
        intro ⟨x, z⟩ hz
        have hz_G : (x, z) ∈ linkGraph G y := linkGraph_mono hG1_sub y hz
        by_contra hnot
        have hz_R : (x, z) ∈ R := Finset.mem_sdiff.mpr ⟨hz_G, hnot⟩
        have hz_R3 : (x, ({y, z} : Finset Y)) ∈ R3 := Finset.mem_image.mpr ⟨(x, z), hz_R, rfl⟩
        exact (Finset.mem_sdiff.mp (mem_linkGraph_iff.mp hz).2).2 hz_R3
      -- Verify suffix invariant on `rest` for `G1`
      have hupper_rest : ∀ y' : Y, y' ∉ rest → ∀ z ∈ rest, y' < z := by
        intro y' hy' z hz
        by_cases h : y' = y
        · exact h ▸ hy_lt_rest z hz
        · exact hupper y' (by simp [h, hy']) z (List.mem_cons_of_mem y hz)
      have hinv_rest : ∀ y' : Y, y' ∉ rest → ∀ x₁ x₂ : X, ({x₁, x₂} : Finset X) ∈ PX y' →
          CNX (linkGraph G1 y') x₁ x₂ = ∅ := by
        intro y' hy' x₁ x₂ hq_PX
        by_cases h : y' = y
        · subst h
          have hmem_inc := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq_PX).1).1
          obtain ⟨u, v, heq, hnc_uv⟩ := (Finset.mem_filter.mp hmem_inc).2
          have hnc : ¬ compat x₁ x₂ := by
            have hx1 : x₁ ∈ ({u, v} : Finset X) := heq ▸ by simp
            have hx2 : x₂ ∈ ({u, v} : Finset X) := heq ▸ by simp
            have hne : x₁ ≠ x₂ := by
              intro h; subst h; have hc := hPX_card _ hq_PX; simp at hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
            · exact absurd rfl hne
            · exact hnc_uv
            · exact fun hc => hnc_uv (hcompat_symm _ _ hc)
            · exact absurd rfl hne
          exact Finset.subset_empty.mp
            ((hH'_cd x₁ x₂ hq_PX hnc) ▸ CNX_mono hlink_G1_sub x₁ x₂)
        · have hy'_not : y' ∉ y :: rest := by simp [h, hy']
          exact Finset.subset_empty.mp
            ((hinv y' hy'_not x₁ x₂ hq_PX) ▸ CNX_mono (linkGraph_mono hG1_sub y') x₁ x₂)
      obtain ⟨G', hG'_sub, hG'_cost, hG'_end⟩ :=
        ih hpair_rest hupper_rest G1 (Finset.Subset.trans hG1_sub hG_sub) hinv_rest
      have hG'_sub_G : G' ⊆ G := Finset.Subset.trans hG'_sub hG1_sub
      have hc1 : G'.card ≤ G1.card := Finset.card_le_card hG'_sub
      have hc2 : G1.card ≤ G.card := Finset.card_le_card hG1_sub
      have hsum_cons :
          ∑ z ∈ (y :: rest).toFinset,
              ((PX z).card + (PY z).card + (graphTriples compat (linkGraph F0 z)).card) =
            ((PX y).card + (PY y).card + (graphTriples compat (linkGraph F0 y)).card) +
            ∑ z ∈ rest.toFinset,
              ((PX z).card + (PY z).card + (graphTriples compat (linkGraph F0 z)).card) := by
        rw [List.toFinset_cons, Finset.sum_insert (by simp [hy_not_rest])]
      refine ⟨G', hG'_sub_G, by omega, hG'_end⟩
  -- Run the fold on `L0 = (Finset.univ : Finset Y).sort (· ≤ ·)`
  let L0 : List Y := (Finset.univ : Finset Y).sort (· ≤ ·)
  have hL0_mem : ∀ y : Y, y ∈ L0 := fun y => (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ y)
  have hL0_toFinset : L0.toFinset = Finset.univ := by
    ext y; simp [hL0_mem y]
  have hL0_pair : L0.Pairwise (· < ·) := by
    have hle : L0.Pairwise (· ≤ ·) := Finset.pairwise_sort (Finset.univ : Finset Y) (· ≤ ·)
    have hnd : L0.Nodup := Finset.sort_nodup (Finset.univ : Finset Y) (· ≤ ·)
    exact (List.pairwise_iff_get.mpr fun i j hij =>
      lt_of_le_of_ne (List.pairwise_iff_get.mp hle i j hij)
        (List.nodup_iff_injective_get.mp hnd |>.ne (ne_of_lt hij)))
  obtain ⟨Fn, hFn_sub, hFn_cost, hFn_cd⟩ :=
    hfold L0 hL0_pair (fun y' hy' => absurd (hL0_mem y') hy') F0 (Finset.Subset.refl F0)
      (fun y' hy' => absurd (hL0_mem y') hy')
  rw [hL0_toFinset] at hFn_cost
  -- Sum the costs over `Finset.univ`
  have hsum_PX : ∑ y : Y, (PX y).card ≤ (posCodegX F0).card - E0.card := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Y) : Set Y) PX := by
      intro y₁ _ y₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have h1 := (Finset.mem_filter.mp hq1).2
      have h2 := (Finset.mem_filter.mp hq2).2
      exact hne (Option.some.inj (h1.symm.trans h2))
    rw [← Finset.card_biUnion hdisj]
    have hsub_P : (Finset.univ : Finset Y).biUnion PX ⊆ posCodegX F0 \ E0 := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨y, _, hqy⟩
      have hmem := (Finset.mem_filter.mp hqy).1
      rw [Finset.mem_sdiff] at hmem ⊢
      exact ⟨(Finset.mem_filter.mp hmem.1).1, hmem.2⟩
    have hsdiff_card : (posCodegX F0 \ E0).card = (posCodegX F0).card - E0.card := by
      have := Finset.card_sdiff_add_card_eq_card hE0_sub
      omega
    exact hsdiff_card ▸ Finset.card_le_card hsub_P
  have hsum_PY : ∑ y : Y, (PY y).card ≤ (DY3 F0).card := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Y) : Set Y) PY := by
      intro y₁ _ y₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      exact hne (Option.some.inj (h1.symm.trans h2))
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨y, _, hpy⟩
      exact (Finset.mem_filter.mp hpy).1)
  have hsum_T := sum_graphTriples_linkGraph_le compat hcompat_symm d hdeg F0 F hF0_sub
  have hsum_split :
      ∑ y : Y, ((PX y).card + (PY y).card + (graphTriples compat (linkGraph F0 y)).card) =
        (∑ y : Y, (PX y).card) + (∑ y : Y, (PY y).card) +
          ∑ y : Y, (graphTriples compat (linkGraph F0 y)).card := by
    simp [Finset.sum_add_distrib]
  refine ⟨Fn, hFn_sub, by omega, ?_, ?_⟩
  · -- Star case: `CN Fn x₁ x₂ = ∅`
    intro x₁ x₂ hne hnc hnotE0 hStar
    by_cases hne_cn0 : (CN F0 x₁ x₂).Nonempty
    · have hmem_all : ({x₁, x₂} : Finset X) ∈ P_X_all :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_posCodegX_pair_iff.mpr ⟨hne, hne_cn0⟩, x₁, x₂, rfl, hnc⟩, hnotE0⟩
      have hnotT : ¬ IsTriangle2 (CNpair F0 {x₁, x₂}) := by
        rw [CNpair_pair]; exact fun hT => isTriangle2_not_isStar2 hT hStar
      obtain ⟨v, hgv, hv_all⟩ := hgX_star _ hmem_all hnotT
      rw [CNpair_pair] at hv_all
      have hcd0 : CNX (linkGraph Fn v) x₁ x₂ = ∅ :=
        hFn_cd v x₁ x₂ (Finset.mem_filter.mpr ⟨hmem_all, hgv⟩)
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      have hp0 : p ∈ CN F0 x₁ x₂ := CN_mono hFn_sub x₁ x₂ hp
      have hv_p : v ∈ p := hv_all p hp0
      have hp_card : p.card = 2 := (mem_CN_iff.mp hp).1
      obtain ⟨z, hne_vz, hp_eq⟩ : ∃ z : Y, z ≠ v ∧ p = {v, z} := by
        obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hp_card
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_p
        rcases hv_p with rfl | rfl
        · exact ⟨w, huw.symm, rfl⟩
        · exact ⟨u, huw, Finset.pair_comm _ _⟩
      have hz_mem : z ∈ CNX (linkGraph Fn v) x₁ x₂ :=
        mem_CNX_linkGraph_iff.mpr ⟨hne_vz, hp_eq ▸ hp⟩
      rw [hcd0] at hz_mem
      exact Finset.notMem_empty _ hz_mem
    · have hempty : CN F0 x₁ x₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_cn0
      exact Finset.subset_empty.mp (hempty ▸ CN_mono hFn_sub x₁ x₂)
  · -- Triangle case: `CN Fn x₁ x₂ ⊆ {{b, c}}`
    intro x₁ x₂ hne hnc hnotE0 a b c hab hbc hCN_eq
    have hTri : IsTriangle2 (CN F0 x₁ x₂) := ⟨a, b, c, hab, hbc, hCN_eq⟩
    have hmem_all : ({x₁, x₂} : Finset X) ∈ P_X_all :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_posCodegX_pair_iff.mpr ⟨hne, isTriangle2_nonempty hTri⟩, x₁, x₂, rfl, hnc⟩, hnotE0⟩
    have hga : gX ({x₁, x₂} : Finset X) = some a :=
      hgX_tri _ hmem_all a b c hab hbc (by rw [CNpair_pair]; exact hCN_eq)
    have hcd0 : CNX (linkGraph Fn a) x₁ x₂ = ∅ :=
      hFn_cd a x₁ x₂ (Finset.mem_filter.mpr ⟨hmem_all, hga⟩)
    intro p hp
    have hp0 : p ∈ ({{a, b}, {b, c}, {a, c}} : Finset (Finset Y)) :=
      hCN_eq ▸ CN_mono hFn_sub x₁ x₂ hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp0 ⊢
    rcases hp0 with rfl | rfl | rfl
    · exfalso
      have hb_mem : b ∈ CNX (linkGraph Fn a) x₁ x₂ :=
        mem_CNX_linkGraph_iff.mpr ⟨ne_of_gt hab, hp⟩
      rw [hcd0] at hb_mem; exact Finset.notMem_empty _ hb_mem
    · rfl
    · exfalso
      have hc_mem : c ∈ CNX (linkGraph Fn a) x₁ x₂ :=
        mem_CNX_linkGraph_iff.mpr ⟨ne_of_gt (lt_trans hab hbc), hp⟩
      rw [hcd0] at hc_mem; exact Finset.notMem_empty _ hc_mem

/-- Main theorem: Simplified 3-graph deletion lemma (`lem:3-graph-deletion`). -/
theorem bipartite_3graph_deletion
    {X Y : Type*} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]
    (compat : X → X → Prop) [DecidableRel compat]
    (hcompat_symm : ∀ x₁ x₂, compat x₁ x₂ → compat x₂ x₁)
    (d : ℕ)
    (hdeg : ∀ x : X, (Finset.univ.filter (fun x' => x' ≠ x ∧ compat x x')).card ≤ d)
    (F : Finset (X × Finset Y))
    (_hF_card : ∀ e ∈ F, e.2.card = 2)
    (hgood : IsGood compat F) :
    ∃ F' ⊆ F,
      F.card - F'.card ≤
        (Fintype.card X).choose 2 + (Fintype.card Y).choose 2 +
          (100 * (d + 1) ^ 2 + 100) * (Fintype.card X + Fintype.card Y) * ((alphaSet compat F).card + 1) ∧
      ∀ y₁ y₂ : Y, y₁ ≠ y₂ →
        let N := Finset.univ.filter (fun x : X => (x, ({y₁, y₂} : Finset Y)) ∈ F')
        (∀ x₁ ∈ N, ∀ x₂ ∈ N, x₁ ≠ x₂ → compat x₁ x₂) ∨ N.card ≤ 2 := by
  have hdeg' : ∀ x : X, (compatNeighbors compat x).card ≤ d := by
    intro x
    have heq : compatNeighbors compat x = Finset.univ.filter (fun x' => x' ≠ x ∧ compat x x') := by
      ext u; simp [compatNeighbors]
    rw [heq]; exact hdeg x
  -- Part 2: Prepare `β`-triangles
  obtain ⟨F_tilde, hFt_sub, hFt_cost, hFt_ker, hFt_nobridge⟩ :=
    prepare_beta_triangles compat hcompat_symm d hdeg' F hgood
  have hFt_good : IsGood compat F_tilde := isGood_subset hgood hFt_sub
  -- Part 3: Unconditional 3-kernel normalization
  obtain ⟨F0, E0, hF0_sub_Ft, hF0_cost, hE0_sub, hE0_struct, hF0_k3⟩ :=
    normalize_three_kernels compat F_tilde hFt_good hFt_ker
  have hF0_sub_F : F0 ⊆ F := Finset.Subset.trans hF0_sub_Ft hFt_sub
  have hF0_good : IsGood compat F0 := isGood_subset hFt_good hF0_sub_Ft
  have hE0_card1 : ∀ q ∈ E0, ∀ u v : X, q = {u, v} → (CN F0 u v).card = 1 := by
    intro q hq u v hquv
    obtain ⟨_, T, _, hT⟩ := hE0_struct q hq
    obtain ⟨_, _, p, _, hp_eq⟩ := hT u v hquv
    rw [hp_eq, Finset.card_singleton]
  -- Part 4: Ordered `Y`-link iteration
  obtain ⟨Fn, hFn_sub_F0, hFn_cost, hFn_star, hFn_tri⟩ :=
    y_link_iteration compat hcompat_symm d hdeg' F0 F hF0_sub_F hF0_good E0 hE0_sub hE0_card1
  have hFn_sub_Ft : Fn ⊆ F_tilde := Finset.Subset.trans hFn_sub_F0 hF0_sub_Ft
  have hFn_sub_F : Fn ⊆ F := Finset.Subset.trans hFn_sub_F0 hF0_sub_F
  -- Combine deletion costs
  have hcost :
      F.card - Fn.card ≤
        (Fintype.card X).choose 2 + (Fintype.card Y).choose 2 +
          (100 * (d + 1) ^ 2 + 100) * (Fintype.card X + Fintype.card Y) * ((alphaSet compat F).card + 1) := by
    have hc1 : Fn.card ≤ F0.card := Finset.card_le_card hFn_sub_F0
    have hc2 : F0.card ≤ F_tilde.card := Finset.card_le_card hF0_sub_Ft
    have hc3 : F_tilde.card ≤ F.card := Finset.card_le_card hFt_sub
    have hp1 : (posCodegX F0).card ≤ (posCodegX F_tilde).card :=
      Finset.card_le_card (posCodegX_mono hF0_sub_Ft)
    have hp2 : (posCodegX F_tilde).card ≤ (posCodegX F).card :=
      Finset.card_le_card (posCodegX_mono hFt_sub)
    have hE0_le : E0.card ≤ (posCodegX F0).card := Finset.card_le_card hE0_sub
    have hX2 : (posCodegX F).card ≤ (Fintype.card X).choose 2 := posCodegX_card_le F
    have hY2 : (DY3 F0).card ≤ (Fintype.card Y).choose 2 := DY3_card_le F0
    have hpoly :
        18 * Fintype.card X * (alphaSet compat F).card +
        9 * Fintype.card X * d ^ 2 +
        Fintype.card X * d ^ 2 +
        2 * d * Fintype.card Y * (alphaSet compat F).card ≤
        (100 * (d + 1) ^ 2 + 100) * (Fintype.card X + Fintype.card Y) * ((alphaSet compat F).card + 1) := by
      let nx := Fintype.card X
      let ny := Fintype.card Y
      let al := (alphaSet compat F).card
      let C := 100 * (d + 1) ^ 2 + 100
      have hC1 : 18 + 10 * d ^ 2 + 2 * d ≤ C := by dsimp [C]; nlinarith
      have h1 : 18 * nx * al ≤ 18 * ((nx + ny) * (al + 1)) := by nlinarith
      have h2 : 10 * nx * d ^ 2 ≤ (10 * d ^ 2) * ((nx + ny) * (al + 1)) := by
        have hle : nx ≤ (nx + ny) * (al + 1) := by nlinarith
        calc 10 * nx * d ^ 2 = (10 * d ^ 2) * nx := by ring
          _ ≤ (10 * d ^ 2) * ((nx + ny) * (al + 1)) := Nat.mul_le_mul_left _ hle
      have h3 : 2 * d * ny * al ≤ (2 * d) * ((nx + ny) * (al + 1)) := by
        have hle : ny * al ≤ (nx + ny) * (al + 1) := by nlinarith
        calc 2 * d * ny * al = (2 * d) * (ny * al) := by ring
          _ ≤ (2 * d) * ((nx + ny) * (al + 1)) := Nat.mul_le_mul_left _ hle
      have h4 : (18 + 10 * d ^ 2 + 2 * d) * ((nx + ny) * (al + 1)) ≤
          C * ((nx + ny) * (al + 1)) := Nat.mul_le_mul_right _ hC1
      change 18 * nx * al + 9 * nx * d ^ 2 + nx * d ^ 2 + 2 * d * ny * al ≤ C * (nx + ny) * (al + 1)
      have h5 : C * (nx + ny) * (al + 1) = C * ((nx + ny) * (al + 1)) := by ring
      rw [h5]
      linarith
    omega
  -- Helper: any surviving incompatible pair in `N_{Fn}(p)` lies in the kernel of a `β(F_tilde)`-triangle containing `p`
  have hsurv_beta : ∀ {u₁ u₂ : X} {p : Finset Y},
      u₁ ≠ u₂ → ¬ compat u₁ u₂ → p ∈ CN Fn u₁ u₂ →
      ∃ T ∈ betaTriangles compat F_tilde, u₁ ∈ kernel F_tilde T ∧ u₂ ∈ kernel F_tilde T ∧ p ∈ T := by
    intro u₁ u₂ p hne hnc hp
    by_cases hE0 : ({u₁, u₂} : Finset X) ∈ E0
    · obtain ⟨_, T, hT_beta, hT⟩ := hE0_struct _ hE0
      obtain ⟨hu1, hu2, p', hp'_T, hCN_eq⟩ := hT u₁ u₂ rfl
      have hp0 : p ∈ CN F0 u₁ u₂ := CN_mono hFn_sub_F0 u₁ u₂ hp
      rw [hCN_eq, Finset.mem_singleton] at hp0
      exact ⟨T, hT_beta, hu1, hu2, hp0 ▸ hp'_T⟩
    · rcases hF0_good.incompat_dichotomy u₁ u₂ hne hnc with hStar | hTri
      · have hempty := hFn_star u₁ u₂ hne hnc hE0 hStar
        rw [hempty] at hp; exact absurd hp (Finset.notMem_empty _)
      · have hT0 : CN F0 u₁ u₂ ∈ betaTriangles compat F0 :=
          mem_betaTriangles_iff.mpr ⟨u₁, u₂, hne, hnc, hTri, rfl⟩
        have hT_Ft : CN F0 u₁ u₂ ∈ betaTriangles compat F_tilde :=
          betaTriangles_mono hFt_good hF0_sub_Ft hT0
        have hCN_Ft : CN F_tilde u₁ u₂ = CN F0 u₁ u₂ :=
          CN_eq_of_triangle_subset hFt_good hne hnc hTri (CN_mono hF0_sub_Ft u₁ u₂)
        have hu1 : u₁ ∈ kernel F_tilde (CN F0 u₁ u₂) := by
          rw [mem_kernel_iff]; intro q hq; rw [← hCN_Ft, mem_CN_iff] at hq; exact hq.2.1
        have hu2 : u₂ ∈ kernel F_tilde (CN F0 u₁ u₂) := by
          rw [mem_kernel_iff]; intro q hq; rw [← hCN_Ft, mem_CN_iff] at hq; exact hq.2.2
        exact ⟨CN F0 u₁ u₂, hT_Ft, hu1, hu2, CN_mono hFn_sub_F0 u₁ u₂ hp⟩
  refine ⟨Fn, hFn_sub_F, hcost, ?_⟩
  intro y₁ y₂ hy12
  dsimp only
  let N := Finset.univ.filter (fun x : X => (x, ({y₁, y₂} : Finset Y)) ∈ Fn)
  by_cases hcompat : ∀ x₁ ∈ N, ∀ x₂ ∈ N, x₁ ≠ x₂ → compat x₁ x₂
  · exact Or.inl hcompat
  · right
    push Not at hcompat
    rcases hcompat with ⟨u₁, hu1, u₂, hu2, hne_u, hnc_u⟩
    have hp_CN : ({y₁, y₂} : Finset Y) ∈ CN Fn u₁ u₂ :=
      mem_CN_iff.mpr ⟨Finset.card_pair hy12,
        (Finset.mem_filter.mp hu1).2, (Finset.mem_filter.mp hu2).2⟩
    obtain ⟨T, hT_beta, hu1_k, hu2_k, hp_T⟩ := hsurv_beta hne_u hnc_u hp_CN
    -- `equ:Yn-structure`: `N ⊆ kernel F_tilde T`
    have hN_sub : N ⊆ kernel F_tilde T := by
      intro v hv
      by_cases hv1 : v = u₁
      · exact hv1 ▸ hu1_k
      · by_cases hv2 : v = u₂
        · exact hv2 ▸ hu2_k
        · by_cases hc1 : compat v u₁
          · by_cases hc2 : compat v u₂
            · exfalso
              exact hFt_nobridge T hT_beta u₁ hu1_k u₂ hu2_k hne_u v hv1 hv2
                ⟨hcompat_symm _ _ hc1, hc2⟩
            · have hp_v2 : ({y₁, y₂} : Finset Y) ∈ CN Fn v u₂ :=
                mem_CN_iff.mpr ⟨Finset.card_pair hy12,
                  (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hu2).2⟩
              obtain ⟨T', hT'_beta, hv_k', _, hp_T'⟩ := hsurv_beta hv2 hc2 hp_v2
              have hTeq : T = T' := betaTriangles_eq_of_inter hFt_good hT_beta hT'_beta
                ⟨{y₁, y₂}, Finset.mem_inter.mpr ⟨hp_T, hp_T'⟩⟩
              exact hTeq ▸ hv_k'
          · have hp_v1 : ({y₁, y₂} : Finset Y) ∈ CN Fn v u₁ :=
              mem_CN_iff.mpr ⟨Finset.card_pair hy12,
                (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hu1).2⟩
            obtain ⟨T', hT'_beta, hv_k', _, hp_T'⟩ := hsurv_beta hv1 hc1 hp_v1
            have hTeq : T = T' := betaTriangles_eq_of_inter hFt_good hT_beta hT'_beta
              ⟨{y₁, y₂}, Finset.mem_inter.mpr ⟨hp_T, hp_T'⟩⟩
            exact hTeq ▸ hv_k'
    -- Now check `(kernel F_tilde T).card = 2` vs `3`
    rcases (hFt_ker T hT_beta).1 with hk2 | hk3
    · calc N.card ≤ (kernel F_tilde T).card := Finset.card_le_card hN_sub
        _ = 2 := hk2
    · have hTri : IsTriangle2 T :=
        (mem_betaTriangles_iff.mp hT_beta).choose_spec.choose_spec.2.2.1
      rcases hTri with ⟨a, b, c, hab, hbc, hT_eq⟩
      obtain ⟨x, x', x'', hx12, hx23, hk_eq, hnot_ab, hnot_bc, hCN0_xx', hnot_E0⟩ :=
        hF0_k3 T hT_beta hk3 a b c hab hbc hT_eq
      rw [hT_eq] at hp_T
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_T
      rcases hp_T with hp_ab | hp_bc | hp_ac
      · -- Edge `{a, b}`: `x'' ∉ N`
        have hsub2 : N ⊆ {x, x'} := by
          intro v hv
          have hv_k : v ∈ ({x, x', x''} : Finset X) := hk_eq ▸ hN_sub hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_k ⊢
          rcases hv_k with rfl | rfl | hv_eq
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso
            have hmem_F0 : (x'', ({a, b} : Finset Y)) ∈ F0 := by
              rw [← hv_eq, ← hp_ab]; exact hFn_sub_F0 (Finset.mem_filter.mp hv).2
            exact hnot_ab hmem_F0
        calc N.card ≤ ({x, x'} : Finset X).card := Finset.card_le_card hsub2
          _ ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
      · -- Edge `{b, c}`: `x'' ∉ N`
        have hsub2 : N ⊆ {x, x'} := by
          intro v hv
          have hv_k : v ∈ ({x, x', x''} : Finset X) := hk_eq ▸ hN_sub hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_k ⊢
          rcases hv_k with rfl | rfl | hv_eq
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso
            have hmem_F0 : (x'', ({b, c} : Finset Y)) ∈ F0 := by
              rw [← hv_eq, ← hp_bc]; exact hFn_sub_F0 (Finset.mem_filter.mp hv).2
            exact hnot_bc hmem_F0
        calc N.card ≤ ({x, x'} : Finset X).card := Finset.card_le_card hsub2
          _ ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
      · -- Edge `{a, c}`: `x` and `x'` cannot both be in `N`!
        have hnc_xx' : ¬ compat x x' :=
          (hFt_ker T hT_beta).2 x (by rw [hk_eq]; simp) x' (by rw [hk_eq]; simp) (ne_of_lt hx12)
        have hCNn_sub := hFn_tri x x' (ne_of_lt hx12) hnc_xx' hnot_E0 a b c hab hbc (hT_eq ▸ hCN0_xx')
        have hnot_both : ¬ (x ∈ N ∧ x' ∈ N) := by
          rintro ⟨hx_N, hx'_N⟩
          have hac_CN : ({a, c} : Finset Y) ∈ CN Fn x x' :=
            mem_CN_iff.mpr ⟨Finset.card_pair (ne_of_lt (lt_trans hab hbc)),
              hp_ac ▸ (Finset.mem_filter.mp hx_N).2,
              hp_ac ▸ (Finset.mem_filter.mp hx'_N).2⟩
          have hac_bc : ({a, c} : Finset Y) ∈ ({({b, c} : Finset Y)} : Finset (Finset Y)) :=
            hCNn_sub hac_CN
          rw [Finset.mem_singleton] at hac_bc
          exact (pair_ne_of_lt hab hbc).2.2 hac_bc.symm
        by_cases hx_N : x ∈ N
        · have hx'_not : x' ∉ N := fun h => hnot_both ⟨hx_N, h⟩
          have hsub2 : N ⊆ {x, x''} := by
            intro v hv
            have hv_k : v ∈ ({x, x', x''} : Finset X) := hk_eq ▸ hN_sub hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_k ⊢
            rcases hv_k with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hv hx'_not
            · exact Or.inr rfl
          calc N.card ≤ ({x, x''} : Finset X).card := Finset.card_le_card hsub2
            _ ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
        · have hsub2 : N ⊆ {x', x''} := by
            intro v hv
            have hv_k : v ∈ ({x, x', x''} : Finset X) := hk_eq ▸ hN_sub hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_k ⊢
            rcases hv_k with rfl | rfl | rfl
            · exact absurd hv hx_N
            · exact Or.inl rfl
            · exact Or.inr rfl
          calc N.card ≤ ({x', x''} : Finset X).card := Finset.card_le_card hsub2
            _ ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)

end FinalAssembly


end Erdos643Deletion
end Mod_DeletionLemma

end Erdos643
