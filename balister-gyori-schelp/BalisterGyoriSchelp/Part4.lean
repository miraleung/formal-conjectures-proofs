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

public import BalisterGyoriSchelp.Defs
public import Mathlib

/-!
# Balister–Győri–Schelp Conjecture — Part4

Pair lemmas, tree parity steps, and base count parity.
-/

@[expose] public section

namespace Arxiv.«2607.08630»

namespace Part4


section PairLemmas

/-- A class in `V × V^*` over `𝔽₂ s`. -/
abbrev ClassVec (s : ℕ) := 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)

/-- The symmetric bilinear form `⟨(a, β), (c, γ)⟩ = β c + γ a` over `ZMod 2`. -/
def form {s : ℕ} (κ₁ κ₂ : ClassVec s) : ZMod 2 :=
  κ₁.2 κ₂.1 + κ₂.2 κ₁.1

@[local simp]
lemma form_self {s : ℕ} (κ : ClassVec s) : form κ κ = 0 := by
  simp [form, CharTwo.add_self_eq_zero]

lemma form_symm {s : ℕ} (κ₁ κ₂ : ClassVec s) : form κ₁ κ₂ = form κ₂ κ₁ := by
  simp [form, add_comm]

lemma form_add_left {s : ℕ} (κ₁ κ₂ κ₃ : ClassVec s) :
    form (κ₁ + κ₂) κ₃ = form κ₁ κ₃ + form κ₂ κ₃ := by
  simp only [form, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  ring

lemma form_add_right {s : ℕ} (κ₁ κ₂ κ₃ : ClassVec s) :
    form κ₁ (κ₂ + κ₃) = form κ₁ κ₂ + form κ₁ κ₃ := by
  simp only [form, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  ring

lemma form_pure_disp {s : ℕ} (δ a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    form (δ, 0) (a, β) = β δ := by
  simp [form]

/-- Setup for an even flag's adapted dual basis, height function, and label classes. -/
structure FlagData (s M : ℕ) where
  e_s : 𝔽₂ s
  s_last : Fin s
  eDual : Fin s → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)
  d : Fin M → 𝔽₂ s
  h : Fin M → Fin s
  h_le_last : ∀ i, h i ≤ s_last
  h_eq : ∀ i, eDual (h i) (d i) = 1
  h_gt : ∀ i (m : Fin s), h i < m → eDual m (d i) = 0

/-- The class `b i = (e_s + d i, eDual s_last + eDual (h i))` of label `i`. -/
def FlagData.b {s M : ℕ} (F : FlagData s M) (i : Fin M) : ClassVec s :=
  (F.e_s + F.d i, F.eDual F.s_last + F.eDual (F.h i))

lemma lem_pair_vanish {s M : ℕ} (F : FlagData s M) {u v : Fin M} {j : Fin s}
    (hu : F.h u = j) (hv : F.h v = j) :
    ∀ m : Fin s, j ≤ m → F.eDual m (F.d u + F.d v) = 0 := by
  intro m hm
  rw [map_add]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [← hu, F.h_eq u, hu, ← hv, F.h_eq v, CharTwo.add_self_eq_zero]
  · rw [F.h_gt u m (hu ▸ hlt), F.h_gt v m (hv ▸ hlt), add_zero]

lemma lem_pair_sum {s M : ℕ} (F : FlagData s M) {u v : Fin M}
    (huv : F.h u = F.h v) :
    F.b u + F.b v = (F.d u + F.d v, 0) := by
  refine Prod.ext ?_ ?_
  · ext x
    simp only [FlagData.b, Prod.fst_add, Pi.add_apply]
    have h1 : F.e_s x + F.d u x + (F.e_s x + F.d v x) =
        (F.e_s x + F.e_s x) + (F.d u x + F.d v x) := by ring
    rw [h1, CharTwo.add_self_eq_zero, zero_add]
  · refine LinearMap.ext fun v' => ?_
    simp only [FlagData.b, Prod.snd_add, LinearMap.add_apply, LinearMap.zero_apply, huv]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

lemma lem_pair_form_ge {s M : ℕ} (F : FlagData s M) {u v i : Fin M} {j : Fin s}
    (hu : F.h u = j) (hv : F.h v = j) (hi : j ≤ F.h i) :
    form (F.b u + F.b v) (F.b i) = 0 := by
  rw [lem_pair_sum F (hu.trans hv.symm)]
  simp only [FlagData.b, form_pure_disp, LinearMap.add_apply]
  have h1 := lem_pair_vanish F hu hv F.s_last (hi.trans (F.h_le_last i))
  have h2 := lem_pair_vanish F hu hv (F.h i) hi
  rw [h1, h2, add_zero]

lemma lem_pair_form_eq {s M : ℕ} (F : FlagData s M) {u v i i' : Fin M}
    (huv : F.h u = F.h v) (hii' : F.h i = F.h i') :
    form (F.b u + F.b v) (F.b i + F.b i') = 0 := by
  rw [lem_pair_sum F huv, lem_pair_sum F hii', form_pure_disp, LinearMap.zero_apply]

lemma lem_pair_form_self {s M : ℕ} (F : FlagData s M) {u v : Fin M}
    (huv : F.h u = F.h v) :
    form (F.b u) (F.b v) = 0 := by
  have h1 : F.b v = F.b u + (F.b u + F.b v) := by
    refine Prod.ext ?_ ?_
    · ext x; simp only [Prod.fst_add, Pi.add_apply]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · refine LinearMap.ext fun v' => ?_
      simp only [Prod.snd_add, LinearMap.add_apply]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [h1, form_add_right, form_self, zero_add, form_symm]
  exact lem_pair_form_ge F rfl huv.symm le_rfl

end PairLemmas

section Trees

variable {α : Type*} [DecidableEq α]

/-- Inductive node-set characterization of binary trees on `A : Finset α`. -/
inductive IsTree : Finset α → Finset (Finset α) → Prop
  | leaf (x : α) : IsTree {x} {{x}}
  | node {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
      (hdisj : Disjoint A' A'') (hunion : A' ∪ A'' = A) (hcard : A'.card = A''.card)
      (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
      IsTree A (insert A (T' ∪ T''))

lemma IsTree.root_mem {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    A ∈ T := by
  cases hT with
  | leaf x => exact Finset.mem_singleton_self ({x} : Finset α)
  | node _ _ _ _ _ => exact Finset.mem_insert_self _ _

lemma IsTree.subset_and_nonempty {A : Finset α} {T : Finset (Finset α)}
    (hT : IsTree A T) : ∀ C ∈ T, C ⊆ A ∧ C.Nonempty := by
  induction hT with
  | leaf x =>
    intro C hC
    rw [Finset.mem_singleton] at hC
    subst hC
    exact ⟨Finset.Subset.rfl, Finset.singleton_nonempty x⟩
  | node _ hunion _ hT' _ ih1 ih2 =>
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · refine ⟨Finset.Subset.rfl, ?_⟩
      obtain ⟨hsub, hne⟩ := ih1 _ hT'.root_mem
      exact hne.mono (hunion ▸ Finset.subset_union_left)
    · rcases Finset.mem_union.mp hC with hC | hC
      · obtain ⟨hsub, hne⟩ := ih1 C hC
        exact ⟨hsub.trans (hunion ▸ Finset.subset_union_left), hne⟩
      · obtain ⟨hsub, hne⟩ := ih2 C hC
        exact ⟨hsub.trans (hunion ▸ Finset.subset_union_right), hne⟩

lemma IsTree.nonempty {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    A.Nonempty :=
  (hT.subset_and_nonempty A hT.root_mem).2

lemma IsTree.singleton_mem {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ x ∈ A, ({x} : Finset α) ∈ T := by
  induction hT with
  | leaf y =>
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_singleton_self ({x} : Finset α)
  | node _ hunion _ _ _ ih1 ih2 =>
    intro x hx
    rw [← hunion, Finset.mem_union] at hx
    apply Finset.mem_insert_of_mem
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ (ih1 x hx)
    · exact Finset.mem_union_right _ (ih2 x hx)

lemma IsTree.laminar {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ X ∈ T, ∀ Y ∈ T, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y := by
  induction hT with
  | leaf x =>
    intro X hX Y hY
    rw [Finset.mem_singleton] at hX hY
    subst hX hY
    exact Or.inl Finset.Subset.rfl
  | node hdisj hunion _ hT' hT'' ih1 ih2 =>
    intro X hX Y hY
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · refine Or.inr (Or.inl ?_)
      rcases Finset.mem_insert.mp hY with rfl | hY'
      · exact Finset.Subset.rfl
      · rcases Finset.mem_union.mp hY' with hY'' | hY''
        · exact (hT'.subset_and_nonempty Y hY'').1.trans (hunion ▸ Finset.subset_union_left)
        · exact (hT''.subset_and_nonempty Y hY'').1.trans (hunion ▸ Finset.subset_union_right)
    · rcases Finset.mem_insert.mp hY with rfl | hY'
      · refine Or.inl ?_
        rcases Finset.mem_union.mp hX' with hX'' | hX''
        · exact (hT'.subset_and_nonempty X hX'').1.trans (hunion ▸ Finset.subset_union_left)
        · exact (hT''.subset_and_nonempty X hX'').1.trans (hunion ▸ Finset.subset_union_right)
      · rcases Finset.mem_union.mp hX' with hX'' | hX'' <;>
            rcases Finset.mem_union.mp hY' with hY'' | hY''
        · exact ih1 X hX'' Y hY''
        · exact Or.inr (Or.inr (hdisj.mono (hT'.subset_and_nonempty X hX'').1
            (hT''.subset_and_nonempty Y hY'').1))
        · exact Or.inr (Or.inr (hdisj.symm.mono (hT''.subset_and_nonempty X hX'').1
            (hT'.subset_and_nonempty Y hY'').1))
        · exact ih2 X hX'' Y hY''

lemma IsTree.cherry_of_mem {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T)
    (hcard : 2 ≤ A.card) : ∀ x ∈ A, ∃ y ∈ A, y ≠ x ∧ ({x, y} : Finset α) ∈ T := by
  induction hT with
  | leaf x => simp at hcard
  | node hdisj hunion hce hT' hT'' ih1 ih2 =>
    rename_i A A' A'' T' T''
    intro x hx
    have hpos : 0 < A'.card := hT'.nonempty.card_pos
    rcases Nat.lt_or_ge A'.card 2 with hlt | hge
    · have hc1 : A'.card = 1 := by omega
      have hc2 : A''.card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc2
      have hab : a ≠ b := by
        intro heq
        subst heq
        exact Finset.disjoint_left.mp hdisj (ha ▸ Finset.mem_singleton_self a)
          (hb ▸ Finset.mem_singleton_self a)
      have hA : A = ({a, b} : Finset α) := by
        rw [← hunion, ha, hb]; ext z; simp
      rw [← hunion, ha, hb, Finset.mem_union] at hx
      rcases hx with hx | hx
      · rw [Finset.mem_singleton] at hx; subst hx
        refine ⟨b, ?_, hab.symm, ?_⟩
        · rw [hA]; simp
        · rw [← hA]; exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton] at hx; subst hx
        refine ⟨a, ?_, hab, ?_⟩
        · rw [hA]; simp
        · rw [Finset.pair_comm, ← hA]; exact Finset.mem_insert_self _ _
    · have hge2 : 2 ≤ A''.card := hce ▸ hge
      rw [← hunion, Finset.mem_union] at hx
      rcases hx with hx | hx
      · obtain ⟨y, hyA, hyx, hyT⟩ := ih1 hge x hx
        exact ⟨y, hunion ▸ Finset.mem_union_left _ hyA, hyx,
          Finset.mem_insert_of_mem (Finset.mem_union_left _ hyT)⟩
      · obtain ⟨y, hyA, hyx, hyT⟩ := ih2 hge2 x hx
        exact ⟨y, hunion ▸ Finset.mem_union_right _ hyA, hyx,
          Finset.mem_insert_of_mem (Finset.mem_union_right _ hyT)⟩

lemma IsTree.map_equiv {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) (e : α ≃ α) :
    IsTree (A.image e) (T.image (Finset.image e)) := by
  induction hT with
  | leaf x =>
    simpa [Finset.image_singleton] using IsTree.leaf (e x)
  | node hdisj hunion hce hT' hT'' ih1 ih2 =>
    rename_i A A' A'' T' T''
    have hdisj' : Disjoint (A'.image e) (A''.image e) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hz2
      exact Finset.disjoint_left.mp hdisj hx (e.injective heq ▸ hy)
    have hunion' : A'.image e ∪ A''.image e = A.image e := by
      rw [← Finset.image_union, hunion]
    have hcard' : (A'.image e).card = (A''.image e).card := by
      rw [Finset.card_image_of_injective _ e.injective,
        Finset.card_image_of_injective _ e.injective, hce]
    simpa [Finset.image_insert, Finset.image_union] using
      IsTree.node hdisj' hunion' hcard' ih1 ih2

/-- Transposition of `u` and `v` on a tree `T`: applies `Equiv.swap u v` to every node. -/
def swapTree (u v : α) (T : Finset (Finset α)) : Finset (Finset α) :=
  T.image (Finset.image (Equiv.swap u v))

lemma swapTree_involutive (u v : α) (T : Finset (Finset α)) :
    swapTree u v (swapTree u v T) = T := by
  ext C
  simp only [swapTree, Finset.mem_image]
  constructor
  · rintro ⟨D, ⟨E, hE, rfl⟩, rfl⟩
    have heq : (E.image (Equiv.swap u v)).image (Equiv.swap u v) = E := by
      ext x; simp [Finset.mem_image]
    rwa [heq]
  · intro hC
    refine ⟨C.image (Equiv.swap u v), ⟨C, hC, rfl⟩, ?_⟩
    ext x; simp [Finset.mem_image]

lemma swapTree_isTree {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T)
    {u v : α} (hu : u ∈ A) (hv : v ∈ A) :
    IsTree A (swapTree u v T) := by
  have him : A.image (Equiv.swap u v) = A := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases eq_or_ne y u with rfl | hyu
      · simpa using hv
      · rcases eq_or_ne y v with rfl | hyv
        · simpa using hu
        · simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
    · intro hx
      refine ⟨Equiv.swap u v x, ?_, Equiv.swap_apply_self u v x⟩
      rcases eq_or_ne x u with rfl | hxu
      · simpa using hv
      · rcases eq_or_ne x v with rfl | hxv
        · simpa using hu
        · simpa [Equiv.swap_apply_of_ne_of_ne hxu hxv] using hx
  rw [← him]
  exact hT.map_equiv (Equiv.swap u v)

/-- `lem:transposition`: for `u ≠ v` in `A`, `swapTree u v T = T ↔ {u, v} ∈ T`. -/
lemma lem_transposition {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T)
    {u v : α} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    swapTree u v T = T ↔ ({u, v} : Finset α) ∈ T := by
  constructor
  · intro hswap
    by_contra hnot
    have hcard2 : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
    obtain ⟨i, _, hiu, hiT⟩ := hT.cherry_of_mem hcard2 u hu
    have hiv : i ≠ v := by
      intro heq; subst heq; exact hnot hiT
    have hmem_swap : ({v, i} : Finset α) ∈ swapTree u v T := by
      refine Finset.mem_image.mpr ⟨{u, i}, hiT, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy_mem, hy_eq⟩
        rcases hy_mem with rfl | rfl
        · exact Or.inl (by rw [← hy_eq, Equiv.swap_apply_left])
        · exact Or.inr (by rw [← hy_eq, Equiv.swap_apply_of_ne_of_ne hiu hiv])
      · rintro (hx_eq | hx_eq)
        · exact ⟨u, Or.inl rfl, by rw [hx_eq, Equiv.swap_apply_left]⟩
        · exact ⟨i, Or.inr rfl, by rw [hx_eq, Equiv.swap_apply_of_ne_of_ne hiu hiv]⟩
    rw [hswap] at hmem_swap
    rcases hT.laminar {u, i} hiT {v, i} hmem_swap with hsub | hsub | hdisj
    · have h1 : ({u, i} : Finset α).card = 2 := Finset.card_pair hiu.symm
      have h2 : ({v, i} : Finset α).card = 2 := Finset.card_pair hiv.symm
      have heq : ({u, i} : Finset α) = {v, i} := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hu_mem : u ∈ ({v, i} : Finset α) := heq ▸ Finset.mem_insert_self u {i}
      simp [huv, hiu.symm] at hu_mem
    · have h1 : ({u, i} : Finset α).card = 2 := Finset.card_pair hiu.symm
      have h2 : ({v, i} : Finset α).card = 2 := Finset.card_pair hiv.symm
      have heq : ({v, i} : Finset α) = {u, i} := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hv_mem : v ∈ ({u, i} : Finset α) := heq ▸ Finset.mem_insert_self v {i}
      simp [huv.symm, hiv.symm] at hv_mem
    · exact Finset.disjoint_right.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self i))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self i))
  · intro huvT
    have hsub : swapTree u v T ⊆ T := by
      intro D hD
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
      by_cases hCu : C = {u}
      · subst hCu
        simpa [Finset.image_singleton] using hT.singleton_mem v hv
      by_cases hCv : C = {v}
      · subst hCv
        simpa [Finset.image_singleton] using hT.singleton_mem u hu
      have hfix : C.image (Equiv.swap u v) = C := by
        rcases hT.laminar C hC {u, v} huvT with hsub1 | hsub2 | hdisj
        · have hCne := (hT.subset_and_nonempty C hC).2
          have : C = {u, v} := by
            ext x
            constructor
            · exact fun hx => hsub1 hx
            · intro hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · by_contra hnu
                apply hCv
                ext y
                simp only [Finset.mem_singleton]
                exact ⟨fun hy => by
                  have := hsub1 hy
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  exact this.resolve_left (fun h => hnu (h ▸ hy)),
                  fun hy => hy ▸ (hCne.elim fun z hz => by
                    have := hsub1 hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl
                    · exact absurd hz hnu
                    · exact hz)⟩
              · by_contra hnv
                apply hCu
                ext y
                simp only [Finset.mem_singleton]
                exact ⟨fun hy => by
                  have := hsub1 hy
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  exact this.resolve_right (fun h => hnv (h ▸ hy)),
                  fun hy => hy ▸ (hCne.elim fun z hz => by
                    have := hsub1 hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl
                    · exact hz
                    · exact absurd hz hnv)⟩
          subst this
          ext x; simp [or_comm]
        · ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            rcases eq_or_ne y u with rfl | hyu
            · exact hsub2 (by simp)
            · rcases eq_or_ne y v with rfl | hyv
              · exact hsub2 (by simp)
              · simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
          · intro hx
            refine ⟨Equiv.swap u v x, ?_, Equiv.swap_apply_self u v x⟩
            rcases eq_or_ne x u with rfl | hxu
            · exact hsub2 (by simp)
            · rcases eq_or_ne x v with rfl | hxv
              · exact hsub2 (by simp)
              · simpa [Equiv.swap_apply_of_ne_of_ne hxu hxv] using hx
        · ext x
          simp only [Finset.mem_image]
          have hnu : u ∉ C := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self u {v})
          have hnv : v ∉ C :=
            Finset.disjoint_right.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hyu : y ≠ u := fun h => hnu (h ▸ hy)
            have hyv : y ≠ v := fun h => hnv (h ▸ hy)
            simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
          · intro hx
            have hxu : x ≠ u := fun h => hnu (h ▸ hx)
            have hxv : x ≠ v := fun h => hnv (h ▸ hx)
            exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
      rw [hfix]
      exact hC
    have hcard_eq : (swapTree u v T).card = T.card := by
      apply Finset.card_image_of_injective T
      intro C₁ C₂ h
      exact Finset.image_injective (Equiv.swap u v).injective h
    exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge

end Trees

section StepAndParity

/-- Sum of label classes over a subset `S : Finset (Fin M)`. -/
def bSum {s M : ℕ} (F : FlagData s M) (S : Finset (Fin M)) : ClassVec s :=
  ∑ x ∈ S, F.b x

lemma form_sum_right {s M : ℕ} (κ : ClassVec s) (S : Finset (Fin M))
    (g : Fin M → ClassVec s) :
    form κ (∑ x ∈ S, g x) = ∑ x ∈ S, form κ (g x) := by
  induction S using Finset.induction with
  | empty => simp [form]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add_right, ih]

/-- A tree `T` on `Fin M` is good if `form (bSum F C') (bSum F C'') = 0` for every node's
children `C'`, `C''`. -/
def IsGood {s M : ℕ} (F : FlagData s M) (T : Finset (Finset (Fin M))) : Prop :=
  ∀ C ∈ T, ∀ C' ∈ T, ∀ C'' ∈ T,
    C' ∪ C'' = C → Disjoint C' C'' → C'.card = C''.card →
    form (bSum F C') (bSum F C'') = 0

/-- Partition of `Fin M` into `m` equal-height pairs ordered by nondecreasing height. -/
structure HeightPartition {s M : ℕ} (F : FlagData s M) (m : ℕ) where
  P : Fin m → Finset (Fin M)
  card_eq : ∀ r, (P r).card = 2
  disj : Pairwise (fun r₁ r₂ => Disjoint (P r₁) (P r₂))
  cover : ∀ x : Fin M, ∃ r, x ∈ P r
  same_height : ∀ r, ∀ x ∈ P r, ∀ y ∈ P r, F.h x = F.h y
  mono_height : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ x ∈ P r₁, ∀ y ∈ P r₂, F.h x ≤ F.h y

lemma HeightPartition.pair_elems {s M m : ℕ} {F : FlagData s M}
    (HP : HeightPartition F m) (r : Fin m) :
    ∃ u v : Fin M, u ≠ v ∧ HP.P r = {u, v} := by
  obtain ⟨u, v, huv, hP⟩ := Finset.card_eq_two.mp (HP.card_eq r)
  exact ⟨u, v, huv, hP⟩

/-- The set of good trees on `Fin M` in which `P 0, ..., P (ℓ - 1)` are all nodes (cherries). -/
def G {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m) (ℓ : ℕ) :=
  {T : Finset (Finset (Fin M)) //
    IsTree Finset.univ T ∧ IsGood F T ∧ ∀ r : Fin m, r.1 < ℓ → HP.P r ∈ T}

noncomputable scoped instance {s M m : ℕ} (F : FlagData s M)
    (HP : HeightPartition F m) (ℓ : ℕ) :
    Fintype (G F HP ℓ) := by
  unfold G
  exact Fintype.ofFinite _

lemma bSum_swap_eq {s M : ℕ} (F : FlagData s M) {u v : Fin M} (huv : u ≠ v)
    (C : Finset (Fin M)) :
    bSum F (C.image (Equiv.swap u v)) =
      bSum F C + if (u ∈ C) ≠ (v ∈ C) then F.b u + F.b v else 0 := by
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · have him : C.image (Equiv.swap u v) = C := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases eq_or_ne y u with rfl | hyu
        · simpa using hv
        · rcases eq_or_ne y v with rfl | hyv
          · simpa using hu
          · simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
      · intro hx
        refine ⟨Equiv.swap u v x, ?_, Equiv.swap_apply_self u v x⟩
        rcases eq_or_ne x u with rfl | hxu
        · simpa using hv
        · rcases eq_or_ne x v with rfl | hxv
          · simpa using hu
          · simpa [Equiv.swap_apply_of_ne_of_ne hxu hxv] using hx
    simp [him, hu, hv]
  · have hne : (u ∈ C) ≠ (v ∈ C) := by simp [hu, hv]
    simp only [if_pos hne, bSum]
    have heq : C.image (Equiv.swap u v) = insert v (C.erase u) := by
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases eq_or_ne y u with hy_eq | hyu
        · exact Or.inl (by rw [hy_eq, Equiv.swap_apply_left])
        · have hyv : y ≠ v := fun h => hv (h ▸ hy)
          exact Or.inr ⟨by rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hyu,
            by rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hy⟩
      · rintro (hx_eq | ⟨hxu, hxC⟩)
        · exact ⟨u, hu, by rw [hx_eq, Equiv.swap_apply_left]⟩
        · have hxv : x ≠ v := fun h => hv (h ▸ hxC)
          exact ⟨x, hxC, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
    rw [heq, Finset.sum_insert (fun h => hv (Finset.mem_erase.mp h).2)]
    have hsplit := Finset.add_sum_erase C F.b hu
    rw [← hsplit]
    have h2 : F.b u + F.b u = 0 := by ext i <;> simp [CharTwo.add_self_eq_zero]
    calc F.b v + ∑ x ∈ C.erase u, F.b x
        = 0 + (F.b v + ∑ x ∈ C.erase u, F.b x) := (zero_add _).symm
      _ = (F.b u + F.b u) + (F.b v + ∑ x ∈ C.erase u, F.b x) := by rw [h2]
      _ = F.b u + ∑ x ∈ C.erase u, F.b x + (F.b u + F.b v) := by abel
  · have hne : (u ∈ C) ≠ (v ∈ C) := by simp [hu, hv]
    simp only [if_pos hne, bSum]
    have heq : C.image (Equiv.swap u v) = insert u (C.erase v) := by
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases eq_or_ne y v with hy_eq | hyv
        · exact Or.inl (by rw [hy_eq, Equiv.swap_apply_right])
        · have hyu : y ≠ u := fun h => hu (h ▸ hy)
          exact Or.inr ⟨by rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hyv,
            by rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hy⟩
      · rintro (hx_eq | ⟨hxv, hxC⟩)
        · exact ⟨v, hv, by rw [hx_eq, Equiv.swap_apply_right]⟩
        · have hxu : x ≠ u := fun h => hu (h ▸ hxC)
          exact ⟨x, hxC, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
    rw [heq, Finset.sum_insert (fun h => hu (Finset.mem_erase.mp h).2)]
    have hsplit := Finset.add_sum_erase C F.b hv
    rw [← hsplit]
    have h2 : F.b v + F.b v = 0 := by ext i <;> simp [CharTwo.add_self_eq_zero]
    calc F.b u + ∑ x ∈ C.erase v, F.b x
        = 0 + (F.b u + ∑ x ∈ C.erase v, F.b x) := (zero_add _).symm
      _ = (F.b v + F.b v) + (F.b u + ∑ x ∈ C.erase v, F.b x) := by rw [h2]
      _ = F.b v + ∑ x ∈ C.erase v, F.b x + (F.b u + F.b v) := by abel
  · have him : C.image (Equiv.swap u v) = C := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyu : y ≠ u := fun h => hu (h ▸ hy)
        have hyv : y ≠ v := fun h => hv (h ▸ hy)
        simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
      · intro hx
        have hxu : x ≠ u := fun h => hu (h ▸ hx)
        have hxv : x ≠ v := fun h => hv (h ▸ hx)
        exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
    simp [him, hu, hv]

lemma lem_step_claim {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m)
    {ℓ : Fin m} {u v : Fin M} (hP : HP.P ℓ = {u, v})
    {T : Finset (Finset (Fin M))} (hT : IsTree Finset.univ T)
    (hprev : ∀ r : Fin m, r < ℓ → HP.P r ∈ T) :
    ∀ C ∈ T, (2 ≤ C.card ∨ ∃ x, C = {x} ∧ F.h u ≤ F.h x) →
      form (F.b u + F.b v) (bSum F C) = 0 := by
  have huP : u ∈ HP.P ℓ := hP ▸ Finset.mem_insert_self u {v}
  have hvP : v ∈ HP.P ℓ := hP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have huv_h : F.h u = F.h v := HP.same_height ℓ u huP v hvP
  intro C hC hcond
  rcases hcond with hcard2 | ⟨x, rfl, hx⟩
  · have hsplit : C = C.filter (fun x => F.h x < F.h u) ∪
        C.filter (fun x => F.h u ≤ F.h x) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      have := lt_or_ge (F.h x) (F.h u); tauto
    have hdisj : Disjoint (C.filter (fun x => F.h x < F.h u))
        (C.filter (fun x => F.h u ≤ F.h x)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact absurd hx1.2 (not_lt.mpr hx2.2)
    rw [bSum, hsplit, Finset.sum_union hdisj, form_add_right]
    have hhigh : form (F.b u + F.b v)
        (∑ x ∈ C.filter (fun x => F.h u ≤ F.h x), F.b x) = 0 := by
      rw [form_sum_right]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_filter] at hx
      exact lem_pair_form_ge F rfl huv_h.symm hx.2
    rw [hhigh, add_zero]
    let R := Finset.univ.filter (fun r : Fin m => HP.P r ⊆ C.filter (fun x => F.h x < F.h u))
    have hlow_eq : C.filter (fun x => F.h x < F.h u) = R.biUnion HP.P := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, R]
      constructor
      · intro hx
        obtain ⟨hxC, hxu⟩ := hx
        obtain ⟨r, hxr⟩ := HP.cover x
        refine ⟨r, ?_, hxr⟩
        have hrℓ : r < ℓ := by
          by_contra hge
          rw [not_lt] at hge
          exact absurd (HP.mono_height ℓ r hge u huP x hxr) (not_le_of_gt hxu)
        have hrT : HP.P r ∈ T := hprev r hrℓ
        have hPr_sub_C : HP.P r ⊆ C := by
          rcases hT.laminar (HP.P r) hrT C hC with h1 | h2 | h3
          · exact h1
          · have hc := HP.card_eq r
            exact (Finset.eq_of_subset_of_card_le h2 (by omega)) ▸ Finset.Subset.rfl
          · exact absurd hxr (Finset.disjoint_right.mp h3 hxC)
        intro y hy
        rw [Finset.mem_filter]
        exact ⟨hPr_sub_C hy, (HP.same_height r y hy x hxr).symm ▸ hxu⟩
      · rintro ⟨r, hsub, hxr⟩
        exact Finset.mem_filter.mp (hsub hxr)
    rw [hlow_eq, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne), form_sum_right]
    apply Finset.sum_eq_zero
    intro r _
    obtain ⟨a, b, hab, hPr⟩ := HP.pair_elems r
    rw [hPr, Finset.sum_pair hab, lem_pair_form_eq F huv_h
      (HP.same_height r a (hPr ▸ Finset.mem_insert_self a {b})
        b (hPr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))]
  · simp only [bSum, Finset.sum_singleton]
    exact lem_pair_form_ge F rfl huv_h.symm hx

lemma swapTree_good {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m)
    {ℓ : Fin m} {u v : Fin M} (huv : u ≠ v) (hP : HP.P ℓ = {u, v})
    {T : Finset (Finset (Fin M))} (hT : IsTree Finset.univ T) (hgood : IsGood F T)
    (hprev : ∀ r : Fin m, r < ℓ → HP.P r ∈ T) :
    IsGood F (swapTree u v T) := by
  have huP : u ∈ HP.P ℓ := hP ▸ Finset.mem_insert_self u {v}
  have hvP : v ∈ HP.P ℓ := hP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have huv_h : F.h u = F.h v := HP.same_height ℓ u huP v hvP
  intro D hD D' hD' D'' hD'' hunion hdisj hcard
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
  obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hD'
  obtain ⟨C'', hC'', rfl⟩ := Finset.mem_image.mp hD''
  have hinj : Function.Injective (Equiv.swap u v) := (Equiv.swap u v).injective
  have hunionC : C' ∪ C'' = C := by
    apply Finset.image_injective hinj
    rw [Finset.image_union, hunion]
  have hdisjC : Disjoint C' C'' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_image_of_mem _ hx1) (Finset.mem_image_of_mem _ hx2)
  have hcardC : C'.card = C''.card := by
    rw [← Finset.card_image_of_injective C' hinj,
      ← Finset.card_image_of_injective C'' hinj, hcard]
  rw [bSum_swap_eq F huv C', bSum_swap_eq F huv C'']
  rw [form_add_left, form_add_right, form_add_right]
  have h0 : form (bSum F C') (bSum F C'') = 0 := hgood C hC C' hC' C'' hC'' hunionC hdisjC hcardC
  rw [h0, zero_add]
  have h1 : form (bSum F C') (if (u ∈ C'') ≠ (v ∈ C'') then F.b u + F.b v else 0) = 0 := by
    split_ifs with hc
    · rw [form_symm]
      apply lem_step_claim F HP hP hT hprev C' hC'
      rcases Nat.lt_or_ge C'.card 2 with hlt | hge
      · refine Or.inr ?_
        have hC'ne : C'.Nonempty := (hT.subset_and_nonempty C' hC').2
        have hC'1 : C'.card = 1 := by have := hC'ne.card_pos; omega
        have hC''1 : C''.card = 1 := hcardC ▸ hC'1
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hC'1
        refine ⟨x, hx, ?_⟩
        by_contra hlt_h
        rw [not_le] at hlt_h
        obtain ⟨r, hxr⟩ := HP.cover x
        have hrℓ : r < ℓ := by
          by_contra hge_r
          rw [not_lt] at hge_r
          exact absurd (HP.mono_height ℓ r hge_r u huP x hxr) (not_le_of_gt hlt_h)
        have hrT : HP.P r ∈ T := hprev r hrℓ
        have hC2 : C.card = 2 := by
          rw [← hunionC, Finset.card_union_of_disjoint hdisjC, hC'1, hC''1]
        have hxC : x ∈ C :=
          hunionC ▸ Finset.mem_union_left _ (hx ▸ Finset.mem_singleton_self x)
        have hC_eq_Pr : C = HP.P r := by
          rcases hT.laminar C hC (HP.P r) hrT with hsub1 | hsub2 | hdisj_r
          · exact Finset.eq_of_subset_of_card_le hsub1 (by rw [HP.card_eq r, hC2])
          · exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [HP.card_eq r, hC2])).symm
          · exact absurd hxC (Finset.disjoint_right.mp hdisj_r hxr)
        have hdisj_rℓ : Disjoint (HP.P r) (HP.P ℓ) := HP.disj (ne_of_lt hrℓ)
        have hC''_sub : C'' ⊆ HP.P r := by
          rw [← hC_eq_Pr, ← hunionC]
          exact Finset.subset_union_right
        have hu_not : u ∉ C'' := fun huC'' =>
          Finset.disjoint_left.mp hdisj_rℓ (hC''_sub huC'') huP
        have hv_not : v ∉ C'' := fun hvC'' =>
          Finset.disjoint_left.mp hdisj_rℓ (hC''_sub hvC'') hvP
        exact hc (by simp [hu_not, hv_not])
      · exact Or.inl hge
    · simp [form]
  have h2 : form (if (u ∈ C') ≠ (v ∈ C') then F.b u + F.b v else 0) (bSum F C'') = 0 := by
    split_ifs with hc
    · apply lem_step_claim F HP hP hT hprev C'' hC''
      rcases Nat.lt_or_ge C''.card 2 with hlt | hge
      · refine Or.inr ?_
        have hC''ne : C''.Nonempty := (hT.subset_and_nonempty C'' hC'').2
        have hC''1 : C''.card = 1 := by have := hC''ne.card_pos; omega
        have hC'1 : C'.card = 1 := hcardC.symm ▸ hC''1
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hC''1
        refine ⟨x, hx, ?_⟩
        by_contra hlt_h
        rw [not_le] at hlt_h
        obtain ⟨r, hxr⟩ := HP.cover x
        have hrℓ : r < ℓ := by
          by_contra hge_r
          rw [not_lt] at hge_r
          exact absurd (HP.mono_height ℓ r hge_r u huP x hxr) (not_le_of_gt hlt_h)
        have hrT : HP.P r ∈ T := hprev r hrℓ
        have hC2 : C.card = 2 := by
          rw [← hunionC, Finset.card_union_of_disjoint hdisjC, hC'1, hC''1]
        have hxC : x ∈ C :=
          hunionC ▸ Finset.mem_union_right _ (hx ▸ Finset.mem_singleton_self x)
        have hC_eq_Pr : C = HP.P r := by
          rcases hT.laminar C hC (HP.P r) hrT with hsub1 | hsub2 | hdisj_r
          · exact Finset.eq_of_subset_of_card_le hsub1 (by rw [HP.card_eq r, hC2])
          · exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [HP.card_eq r, hC2])).symm
          · exact absurd hxC (Finset.disjoint_right.mp hdisj_r hxr)
        have hdisj_rℓ : Disjoint (HP.P r) (HP.P ℓ) := HP.disj (ne_of_lt hrℓ)
        have hC'_sub : C' ⊆ HP.P r := by
          rw [← hC_eq_Pr, ← hunionC]
          exact Finset.subset_union_left
        have hu_not : u ∉ C' := fun huC' =>
          Finset.disjoint_left.mp hdisj_rℓ (hC'_sub huC') huP
        have hv_not : v ∉ C' := fun hvC' =>
          Finset.disjoint_left.mp hdisj_rℓ (hC'_sub hvC') hvP
        exact hc (by simp [hu_not, hv_not])
      · exact Or.inl hge
    · simp [form]
  have h3 : form (if (u ∈ C') ≠ (v ∈ C') then F.b u + F.b v else 0)
      (if (u ∈ C'') ≠ (v ∈ C'') then F.b u + F.b v else 0) = 0 := by
    split_ifs
    · exact form_self _
    · simp [form]
    · simp [form]
    · simp [form]
  rw [h1, h2, h3, add_zero, add_zero]

lemma involution_card_mod_two {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : ∀ x, f (f x) = x) :
    Fintype.card α ≡ Fintype.card {x : α // f x = x} [MOD 2] := by
  have hmain : ∀ S : Finset α, (∀ x ∈ S, f x ∈ S) →
      S.card ≡ (S.filter (fun x => f x = x)).card [MOD 2] := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hclosed
      by_cases hfix : ∀ x ∈ S, f x = x
      · have heq : S.filter (fun x => f x = x) = S := Finset.filter_true_of_mem hfix
        rw [heq]
      · push Not at hfix
        obtain ⟨x, hxS, hfx⟩ := hfix
        have hfxS : f x ∈ S := hclosed x hxS
        let S' := (S.erase x).erase (f x)
        have hS'_sub : S' ⊂ S := by
          rw [Finset.ssubset_iff_of_subset
            ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))]
          exact ⟨x, hxS, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl⟩
        have hS'_closed : ∀ y ∈ S', f y ∈ S' := by
          intro y hy
          have hy' := Finset.mem_erase.mp hy
          have hy'' := Finset.mem_erase.mp hy'.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed y hy''.2⟩⟩
          · intro hfy
            apply hy''.1
            rw [← hf y, hfy, hf x]
          · intro hfy
            apply hy'.1
            rw [← hf y, hfy]
        have ih' := ih S' hS'_sub hS'_closed
        have hcard_S : S.card = S'.card + 2 := by
          have hfx_mem : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx, hfxS⟩
          have h1 := Finset.card_erase_add_one hxS
          have h2 := Finset.card_erase_add_one hfx_mem
          change S'.card + 1 = (S.erase x).card at h2
          omega
        have hfilt_eq : S'.filter (fun y => f y = y) = S.filter (fun y => f y = y) := by
          ext y
          simp only [Finset.mem_filter, S', Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, _, hyS⟩, hfy⟩
            exact ⟨hyS, hfy⟩
          · rintro ⟨hyS, hfy⟩
            refine ⟨⟨?_, ?_, hyS⟩, hfy⟩
            · intro h; subst h; exact hfx ((hf x).symm.trans hfy).symm
            · intro h; subst h; exact hfx hfy
        rw [hcard_S, ← hfilt_eq]
        exact (Nat.ModEq.add_right 2 ih').trans (by simp [Nat.ModEq])
  have h1 := hmain Finset.univ (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, ← Fintype.card_subtype] at h1
  exact h1

/-- `lem:step`: `Fintype.card (G F HP ℓ.1) ≡ Fintype.card (G F HP (ℓ.1 + 1)) [MOD 2]`. -/
theorem lem_step {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m) (ℓ : Fin m) :
    Fintype.card (G F HP ℓ.1) ≡ Fintype.card (G F HP (ℓ.1 + 1)) [MOD 2] := by
  classical
  obtain ⟨u, v, huv, hP⟩ := HP.pair_elems ℓ
  let φ : G F HP ℓ.1 → G F HP ℓ.1 := fun ⟨T, hT, hgood, hprev⟩ =>
    ⟨swapTree u v T, swapTree_isTree hT (Finset.mem_univ u) (Finset.mem_univ v),
      swapTree_good F HP huv hP hT hgood (fun r hr => hprev r hr),
      fun r hr => by
        have hr' : r < ℓ := Fin.lt_def.mpr hr
        have hPr := hprev r hr
        have hdisj : Disjoint (HP.P r) (HP.P ℓ) := HP.disj (ne_of_lt hr')
        have hu_not : u ∉ HP.P r := fun h =>
          Finset.disjoint_left.mp hdisj h (hP ▸ Finset.mem_insert_self u {v})
        have hv_not : v ∉ HP.P r := fun h =>
          Finset.disjoint_left.mp hdisj h
            (hP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        have him : (HP.P r).image (Equiv.swap u v) = HP.P r := by
          ext x; simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hyu : y ≠ u := fun h => hu_not (h ▸ hy)
            have hyv : y ≠ v := fun h => hv_not (h ▸ hy)
            simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
          · intro hx
            have hxu : x ≠ u := fun h => hu_not (h ▸ hx)
            have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
            exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
        exact him ▸ Finset.mem_image_of_mem _ hPr⟩
  have hφ : ∀ x, φ (φ x) = x := fun ⟨T, hT, hgood, hprev⟩ => by
    apply Subtype.ext
    exact swapTree_involutive u v T
  have hmod := involution_card_mod_two φ hφ
  have heq_card :
      Fintype.card {x : G F HP ℓ.1 // φ x = x} = Fintype.card (G F HP (ℓ.1 + 1)) := by
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨⟨T, hT, hgood, hprev⟩, hfix⟩ =>
          ⟨T, hT, hgood, fun r hr => by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
            · exact hprev r hlt
            · have hrℓ : r = ℓ := Fin.ext heq
              subst hrℓ
              have hswap : swapTree u v T = T := congrArg Subtype.val hfix
              exact hP ▸
                (lem_transposition hT (Finset.mem_univ u) (Finset.mem_univ v) huv).mp hswap⟩
        invFun := fun ⟨T, hT, hgood, hprev⟩ =>
          ⟨⟨T, hT, hgood, fun r hr => hprev r (Nat.lt_succ_of_lt hr)⟩, by
            apply Subtype.ext
            exact (lem_transposition hT (Finset.mem_univ u) (Finset.mem_univ v) huv).mpr
              (hP ▸ hprev ℓ (Nat.lt_succ_self ℓ.1))⟩
        left_inv := fun ⟨⟨T, hT, hgood, hprev⟩, hfix⟩ => rfl
        right_inv := fun ⟨T, hT, hgood, hprev⟩ => rfl }
  rwa [heq_card] at hmod

end StepAndParity

section BaseCountAndParity

open scoped Nat

noncomputable scoped instance instFintypeTreeSubtype {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) : Fintype {T : Finset (Finset α) // IsTree A T} := by
  classical
  infer_instance

noncomputable scoped instance instFintypeGoodTreeSubtype {s M : ℕ} (F : FlagData s M) :
    Fintype {T : Finset (Finset (Fin M)) // IsTree Finset.univ T ∧ IsGood F T} := by
  classical
  infer_instance

lemma lem_last_good {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m)
    {T : Finset (Finset (Fin M))} (hT : IsTree Finset.univ T)
    (hall : ∀ r : Fin m, HP.P r ∈ T) :
    IsGood F T := by
  intro C hC C' hC' C'' hC'' hunion hdisj hcard
  rcases Nat.lt_or_ge C'.card 2 with hlt | hge
  · have hC'ne : C'.Nonempty := (hT.subset_and_nonempty C' hC').2
    have hC'1 : C'.card = 1 := by have := hC'ne.card_pos; omega
    have hC''1 : C''.card = 1 := hcard ▸ hC'1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hC'1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hC''1
    have hxy : x ≠ y := fun heq => Finset.disjoint_left.mp hdisj
      (hx ▸ Finset.mem_singleton_self x) (heq ▸ hy ▸ Finset.mem_singleton_self y)
    have hC2 : C.card = 2 := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hC'1, hC''1]
    obtain ⟨r, hxr⟩ := HP.cover x
    have hxC : x ∈ C := hunion ▸ Finset.mem_union_left _ (hx ▸ Finset.mem_singleton_self x)
    have hC_eq : C = HP.P r := by
      rcases hT.laminar C hC (HP.P r) (hall r) with h1 | h2 | h3
      · exact Finset.eq_of_subset_of_card_le h1 (by rw [HP.card_eq r, hC2])
      · exact (Finset.eq_of_subset_of_card_le h2 (by rw [HP.card_eq r, hC2])).symm
      · exact absurd hxC (Finset.disjoint_right.mp h3 hxr)
    have hyr : y ∈ HP.P r := by
      rw [← hC_eq, ← hunion]
      exact Finset.mem_union_right _ (hy ▸ Finset.mem_singleton_self y)
    rw [hx, hy, bSum, bSum, Finset.sum_singleton, Finset.sum_singleton]
    exact lem_pair_form_self F (HP.same_height r x hxr y hyr)
  · have hsnd_zero : ∀ S ∈ T, 2 ≤ S.card → (bSum F S).2 = 0 := by
      intro S hS hS2
      let R := Finset.univ.filter (fun r : Fin m => HP.P r ⊆ S)
      have hS_eq : S = R.biUnion HP.P := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, R]
        constructor
        · intro hxS
          obtain ⟨r, hxr⟩ := HP.cover x
          refine ⟨r, ?_, hxr⟩
          rcases hT.laminar (HP.P r) (hall r) S hS with h1 | h2 | h3
          · exact h1
          · exact (Finset.eq_of_subset_of_card_le h2
              (by rw [HP.card_eq r]; exact hS2)).symm ▸ Finset.Subset.rfl
          · exact absurd hxr (Finset.disjoint_right.mp h3 hxS)
        · rintro ⟨r, hsub, hxr⟩
          exact hsub hxr
      rw [bSum, hS_eq, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne), Prod.snd_sum]
      apply Finset.sum_eq_zero
      intro r _
      obtain ⟨a, b, hab, hPr⟩ := HP.pair_elems r
      rw [hPr, Finset.sum_pair hab]
      have hsum := lem_pair_sum F (HP.same_height r a (hPr ▸ Finset.mem_insert_self a {b})
        b (hPr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      exact congrArg Prod.snd hsum
    have hC'0 := hsnd_zero C' hC' hge
    have hC''0 := hsnd_zero C'' hC'' (hcard ▸ hge)
    simp only [form, hC'0, hC''0, LinearMap.zero_apply, add_zero]

noncomputable def HeightPartition.proj {s M m : ℕ} {F : FlagData s M}
    (HP : HeightPartition F m) (x : Fin M) : Fin m :=
  Classical.choose (HP.cover x)

lemma HeightPartition.mem_proj {s M m : ℕ} {F : FlagData s M}
    (HP : HeightPartition F m) (x : Fin M) :
    x ∈ HP.P (HP.proj x) :=
  Classical.choose_spec (HP.cover x)

lemma HeightPartition.mem_iff_proj {s M m : ℕ} {F : FlagData s M}
    (HP : HeightPartition F m) (x : Fin M) (r : Fin m) :
    x ∈ HP.P r ↔ r = HP.proj x := by
  constructor
  · intro hxr
    by_contra hne
    exact Finset.disjoint_left.mp (HP.disj hne) hxr (HP.mem_proj x)
  · rintro rfl
    exact HP.mem_proj x

lemma contractTree_aux {s M m : ℕ} {F : FlagData s M} (HP : HeightPartition F m)
    {A : Finset (Fin M)} {T : Finset (Finset (Fin M))} (hT : IsTree A T)
    (hA2 : 2 ≤ A.card)
    (hsat : ∀ C ∈ T, 2 ≤ C.card → ∀ r : Fin m, HP.P r ⊆ C ∨ Disjoint (HP.P r) C) :
    IsTree (A.image HP.proj)
      ((T.filter (fun C => 2 ≤ C.card)).image (Finset.image HP.proj)) := by
  induction hT with
  | leaf x => simp at hA2
  | node hdisj hunion hce hT' hT'' ih1 ih2 =>
    rename_i A A' A'' T' T''
    have hpos : 0 < A'.card := hT'.nonempty.card_pos
    rcases Nat.lt_or_ge A'.card 2 with hlt | hge
    · have hc1 : A'.card = 1 := by omega
      have hc2 : A''.card = 1 := by omega
      have hA_eq2 : A.card = 2 := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]
      obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hA_Pr : A = HP.P (HP.proj x) := by
        rcases hsat A (Finset.mem_insert_self _ _) hA2 (HP.proj x) with h1 | h2
        · exact (Finset.eq_of_subset_of_card_le h1
            (by rw [HP.card_eq, hA_eq2])).symm
        · exact absurd (HP.mem_proj x) (Finset.disjoint_right.mp h2 hxA)
      have him_A : A.image HP.proj = {HP.proj x} := by
        ext r; simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨y, hyA, rfl⟩
          rw [hA_Pr, HP.mem_iff_proj] at hyA
          exact hyA.symm
        · rintro rfl
          exact ⟨x, hxA, rfl⟩
      have hfilt : (insert A (T' ∪ T'')).filter (fun C => 2 ≤ C.card) = {A} := by
        ext C; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hC | hC, hC2⟩
          · rfl
          · have := Finset.card_le_card (hT'.subset_and_nonempty C hC).1
            omega
          · have := Finset.card_le_card (hT''.subset_and_nonempty C hC).1
            omega
        · rintro rfl
          exact ⟨Or.inl rfl, hA2⟩
      rw [hfilt, Finset.image_singleton, him_A]
      exact IsTree.leaf (HP.proj x)
    · have hge2 : 2 ≤ A''.card := hce ▸ hge
      have hsat1 : ∀ C ∈ T', 2 ≤ C.card → ∀ r, HP.P r ⊆ C ∨ Disjoint (HP.P r) C :=
        fun C hC hC2 r => hsat C (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC)) hC2 r
      have hsat2 : ∀ C ∈ T'', 2 ≤ C.card → ∀ r, HP.P r ⊆ C ∨ Disjoint (HP.P r) C :=
        fun C hC hC2 r => hsat C (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC)) hC2 r
      have ih1' := ih1 hge hsat1
      have ih2' := ih2 hge2 hsat2
      have hdisj_im : Disjoint (A'.image HP.proj) (A''.image HP.proj) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        obtain ⟨x, hxA', rfl⟩ := Finset.mem_image.mp hr1
        obtain ⟨y, hyA'', heq⟩ := Finset.mem_image.mp hr2
        have hPr_sub1 : HP.P (HP.proj x) ⊆ A' := by
          rcases hsat1 A' hT'.root_mem hge (HP.proj x) with h1 | h2
          · exact h1
          · exact absurd (HP.mem_proj x) (Finset.disjoint_right.mp h2 hxA')
        have hPr_sub2 : HP.P (HP.proj x) ⊆ A'' := by
          rcases hsat2 A'' hT''.root_mem hge2 (HP.proj x) with h1 | h2
          · exact h1
          · exact absurd (heq ▸ HP.mem_proj y) (Finset.disjoint_right.mp h2 hyA'')
        exact Finset.disjoint_left.mp hdisj (hPr_sub1 (HP.mem_proj x)) (hPr_sub2 (HP.mem_proj x))
      have hunion_im : A'.image HP.proj ∪ A''.image HP.proj = A.image HP.proj := by
        rw [← Finset.image_union, hunion]
      have hcard_im : (A'.image HP.proj).card = (A''.image HP.proj).card := by
        have hsat_card : ∀ (B : Finset (Fin M)),
            (∀ r : Fin m, HP.P r ⊆ B ∨ Disjoint (HP.P r) B) →
            B.card = 2 * (B.image HP.proj).card := by
          intro B hB
          have hB_eq : B = (B.image HP.proj).biUnion HP.P := by
            ext x; simp only [Finset.mem_biUnion, Finset.mem_image]
            constructor
            · intro hxB
              exact ⟨HP.proj x, ⟨x, hxB, rfl⟩, HP.mem_proj x⟩
            · rintro ⟨r, ⟨y, hyB, rfl⟩, hxr⟩
              rcases hB (HP.proj y) with h1 | h2
              · exact h1 hxr
              · exact absurd (HP.mem_proj y) (Finset.disjoint_right.mp h2 hyB)
          conv_lhs => rw [hB_eq]
          rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne)]
          simp [HP.card_eq, mul_comm]
        have hc1 := hsat_card A' (hsat1 A' hT'.root_mem hge)
        have hc2 := hsat_card A'' (hsat2 A'' hT''.root_mem hge2)
        omega
      have hfilt_eq :
          (insert A (T' ∪ T'')).filter (fun C => 2 ≤ C.card) =
            insert A (T'.filter (fun C => 2 ≤ C.card) ∪
              T''.filter (fun C => 2 ≤ C.card)) := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | h | h, hc⟩ <;> tauto
        · rintro (rfl | ⟨h, hc⟩ | ⟨h, hc⟩)
          · exact ⟨Or.inl rfl, hA2⟩
          · exact ⟨Or.inr (Or.inl h), hc⟩
          · exact ⟨Or.inr (Or.inr h), hc⟩
      rw [hfilt_eq, Finset.image_insert, Finset.image_union]
      exact IsTree.node hdisj_im hunion_im hcard_im ih1' ih2'

lemma expandTree_aux {s M m : ℕ} {F : FlagData s M} (HP : HeightPartition F m)
    {S : Finset (Fin m)} {T₀ : Finset (Finset (Fin m))} (hT₀ : IsTree S T₀) :
    IsTree (S.biUnion HP.P)
      ((T₀.image (fun U => U.biUnion HP.P)) ∪
        (S.biUnion HP.P).image (fun x => ({x} : Finset (Fin M)))) := by
  induction hT₀ with
  | leaf r =>
    obtain ⟨u, v, huv, hPr⟩ := HP.pair_elems r
    have hdisj : Disjoint ({u} : Finset (Fin M)) {v} := Finset.disjoint_singleton.mpr huv
    have htree := IsTree.node hdisj rfl (by simp) (IsTree.leaf u) (IsTree.leaf v)
    have h1 : ({r} : Finset (Fin m)).biUnion HP.P = {u, v} := by simp [hPr]
    have h2 : ({{r}} : Finset (Finset (Fin m))).image (fun U => U.biUnion HP.P) ∪
        ({u, v} : Finset (Fin M)).image (fun x => ({x} : Finset (Fin M))) =
        insert {u, v} ({{u}} ∪ {{v}}) := by
      rw [Finset.image_singleton, Finset.singleton_biUnion, hPr]
      ext C
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_insert,
        or_and_right, exists_or, exists_eq_left]
      tauto
    rw [h1, h2]
    exact htree
  | node hdisj hunion hce hT' hT'' ih1 ih2 =>
    rename_i S S' S'' T' T''
    have hdisj' : Disjoint (S'.biUnion HP.P) (S''.biUnion HP.P) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨r₁, hr₁, hxr₁⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨r₂, hr₂, hxr₂⟩ := Finset.mem_biUnion.mp hx2
      have heq : r₁ = r₂ := by
        rw [HP.mem_iff_proj] at hxr₁ hxr₂
        exact hxr₁.trans hxr₂.symm
      subst heq
      exact Finset.disjoint_left.mp hdisj hr₁ hr₂
    have hunion' : S'.biUnion HP.P ∪ S''.biUnion HP.P = S.biUnion HP.P := by
      rw [← Finset.union_biUnion, hunion]
    have hcard' : (S'.biUnion HP.P).card = (S''.biUnion HP.P).card := by
      rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne),
        Finset.card_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne)]
      simp [HP.card_eq, hce]
    have hset : (insert S (T' ∪ T'')).image (fun U => U.biUnion HP.P) ∪
        (S.biUnion HP.P).image (fun x => ({x} : Finset (Fin M))) =
        insert (S.biUnion HP.P)
          ((T'.image (fun U => U.biUnion HP.P) ∪
            (S'.biUnion HP.P).image (fun x => ({x} : Finset (Fin M)))) ∪
          (T''.image (fun U => U.biUnion HP.P) ∪
            (S''.biUnion HP.P).image (fun x => ({x} : Finset (Fin M))))) := by
      rw [Finset.image_insert, Finset.image_union, ← hunion']
      ext C
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, or_and_right, exists_or]
      aesop
    rw [hset]
    exact IsTree.node hdisj' hunion' hcard' ih1 ih2

lemma G_last_card_eq {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m)
    (hm : 1 ≤ m) :
    Fintype.card (G F HP m) =
      Fintype.card {T₀ : Finset (Finset (Fin m)) //
        IsTree (Finset.univ : Finset (Fin m)) T₀} := by
  classical
  have hM_eq : M = 2 * m := by
    have huniv : (Finset.univ : Finset (Fin M)) = Finset.univ.biUnion HP.P := by
      ext x; simp [HP.cover x]
    have hc := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin,
      Finset.card_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne)] at hc
    simp [HP.card_eq] at hc
    linarith
  have hM2 : 2 ≤ (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fin, hM_eq]; omega
  have him_univ : (Finset.univ : Finset (Fin M)).image HP.proj = Finset.univ := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    obtain ⟨u, _, _, hPr⟩ := HP.pair_elems r
    exact ⟨u, ((HP.mem_iff_proj u r).mp (hPr ▸ Finset.mem_insert_self u _)).symm⟩
  have hbi_univ : (Finset.univ : Finset (Fin m)).biUnion HP.P = Finset.univ := by
    ext x; simp [HP.cover x]
  apply Fintype.card_congr
  refine
    { toFun := fun ⟨T, hT, _, hall⟩ =>
        ⟨(T.filter (fun C => 2 ≤ C.card)).image (Finset.image HP.proj), by
          rw [← him_univ]
          apply contractTree_aux HP hT hM2
          intro C hC hC2 r
          rcases hT.laminar (HP.P r) (hall r r.isLt) C hC with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inl ((Finset.eq_of_subset_of_card_le h2
              (by rw [HP.card_eq r]; exact hC2)).symm ▸ Finset.Subset.rfl)
          · exact Or.inr h3⟩
      invFun := fun ⟨T₀, hT₀⟩ =>
        ⟨(T₀.image (fun U => U.biUnion HP.P)) ∪
          Finset.univ.image (fun x : Fin M => ({x} : Finset (Fin M))),
          by
            have h := expandTree_aux HP hT₀
            rwa [hbi_univ] at h,
          lem_last_good F HP
            (by have h := expandTree_aux HP hT₀; rwa [hbi_univ] at h)
            (fun r => Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨{r}, hT₀.singleton_mem r (Finset.mem_univ r), by simp⟩)),
          fun r _ => Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨{r}, hT₀.singleton_mem r (Finset.mem_univ r), by simp⟩)⟩
      left_inv := fun ⟨T, hT, hgood, hall⟩ => by
        apply Subtype.ext
        ext C
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (⟨S, ⟨D, ⟨hDT, hD2⟩, rfl⟩, rfl⟩ | ⟨x, _, rfl⟩)
          · have hD_eq : (D.image HP.proj).biUnion HP.P = D := by
              ext y
              simp only [Finset.mem_biUnion, Finset.mem_image]
              constructor
              · rintro ⟨r, ⟨z, hzD, rfl⟩, hyr⟩
                rcases hT.laminar (HP.P (HP.proj z)) (hall (HP.proj z) (HP.proj z).isLt)
                    D hDT with h1 | h2 | h3
                · exact h1 hyr
                · have hc := HP.card_eq (HP.proj z)
                  exact (Finset.eq_of_subset_of_card_le h2 (by omega)) ▸ hyr
                · exact absurd (HP.mem_proj z) (Finset.disjoint_right.mp h3 hzD)
              · intro hyD
                exact ⟨HP.proj y, ⟨y, hyD, rfl⟩, HP.mem_proj y⟩
            rwa [hD_eq]
          · exact hT.singleton_mem x (Finset.mem_univ x)
        · intro hCT
          rcases Nat.lt_or_ge C.card 2 with hlt | hge
          · have hCne := (hT.subset_and_nonempty C hCT).2
            have hC1 : C.card = 1 := by have := hCne.card_pos; omega
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hC1
            exact Or.inr ⟨x, Finset.mem_univ x, rfl⟩
          · refine Or.inl ⟨C.image HP.proj, ⟨C, ⟨hCT, hge⟩, rfl⟩, ?_⟩
            ext y
            simp only [Finset.mem_biUnion, Finset.mem_image]
            constructor
            · rintro ⟨r, ⟨z, hzC, rfl⟩, hyr⟩
              rcases hT.laminar (HP.P (HP.proj z)) (hall (HP.proj z) (HP.proj z).isLt)
                  C hCT with h1 | h2 | h3
              · exact h1 hyr
              · have hc := HP.card_eq (HP.proj z)
                exact (Finset.eq_of_subset_of_card_le h2 (by omega)) ▸ hyr
              · exact absurd (HP.mem_proj z) (Finset.disjoint_right.mp h3 hzC)
            · intro hyC
              exact ⟨HP.proj y, ⟨y, hyC, rfl⟩, HP.mem_proj y⟩
      right_inv := fun ⟨T₀, hT₀⟩ => by
        apply Subtype.ext
        ext U
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨C, ⟨(⟨V, hVT₀, rfl⟩ | ⟨x, _, rfl⟩), hC2⟩, rfl⟩
          · have hV_eq : (V.biUnion HP.P).image HP.proj = V := by
              ext r
              simp only [Finset.mem_image, Finset.mem_biUnion]
              constructor
              · rintro ⟨y, ⟨r', hr'V, hyr'⟩, rfl⟩
                rw [HP.mem_iff_proj] at hyr'
                exact hyr' ▸ hr'V
              · intro hrV
                obtain ⟨u, _, _, hPr⟩ := HP.pair_elems r
                exact ⟨u, ⟨r, hrV, hPr ▸ Finset.mem_insert_self u _⟩,
                  (HP.mem_iff_proj u r).mp (hPr ▸ Finset.mem_insert_self u _) |>.symm⟩
            rwa [hV_eq]
          · simp at hC2
        · intro hUT₀
          have hUne := (hT₀.subset_and_nonempty U hUT₀).2
          have hU2 : 2 ≤ (U.biUnion HP.P).card := by
            rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne)]
            obtain ⟨r, hrU⟩ := hUne
            have h1 := Finset.single_le_sum (f := fun u => (HP.P u).card)
              (fun _ _ => Nat.zero_le _) hrU
            rw [HP.card_eq r] at h1
            exact h1
          refine ⟨U.biUnion HP.P, ⟨Or.inl ⟨U, hUT₀, rfl⟩, hU2⟩, ?_⟩
          ext r
          simp only [Finset.mem_image, Finset.mem_biUnion]
          constructor
          · rintro ⟨y, ⟨r', hr'U, hyr'⟩, rfl⟩
            rw [HP.mem_iff_proj] at hyr'
            exact hyr' ▸ hr'U
          · intro hrU
            obtain ⟨u, _, _, hPr⟩ := HP.pair_elems r
            exact ⟨u, ⟨r, hrU, hPr ▸ Finset.mem_insert_self u _⟩,
              (HP.mem_iff_proj u r).mp (hPr ▸ Finset.mem_insert_self u _) |>.symm⟩ }

lemma IsTree.eq_singleton_of_card_one {α : Type*} [DecidableEq α]
    {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) (hA : A.card = 1) :
    T = {A} := by
  cases hT with
  | leaf x => rfl
  | node hdisj hunion hce hT' hT'' =>
    have h1 := hT'.nonempty.card_pos
    have h2 := hunion ▸ Finset.card_union_of_disjoint hdisj
    omega

lemma IsTree.children_unique {α : Type*} [DecidableEq α]
    {A A₁' A₁'' A₂' A₂'' : Finset α} {T₁' T₁'' T₂' T₂'' : Finset (Finset α)}
    (h1 : IsTree A₁' T₁') (h2 : IsTree A₁'' T₁'')
    (h3 : IsTree A₂' T₂') (h4 : IsTree A₂'' T₂'')
    (hd1 : Disjoint A₁' A₁'') (hu1 : A₁' ∪ A₁'' = A) (hc1 : A₁'.card = A₁''.card)
    (hd2 : Disjoint A₂' A₂'') (hu2 : A₂' ∪ A₂'' = A) (hc2 : A₂'.card = A₂''.card)
    (heq : insert A (T₁' ∪ T₁'') = insert A (T₂' ∪ T₂'')) :
    (A₂' = A₁' ∧ T₂' = T₁' ∧ T₂'' = T₁'') ∨
      (A₂' = A₁'' ∧ T₂' = T₁'' ∧ T₂'' = T₁') := by
  have hA2'_mem : A₂' ∈ insert A (T₁' ∪ T₁'') := by
    rw [heq]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h3.root_mem)
  have hA2'_lt : A₂'.card < A.card := by
    have hpos := h4.nonempty.card_pos
    rw [← hu2, Finset.card_union_of_disjoint hd2, ← hc2]
    omega
  have hA2'_ne : A₂' ≠ A := fun h => by rw [h] at hA2'_lt; exact lt_irrefl _ hA2'_lt
  rw [Finset.mem_insert, Finset.mem_union] at hA2'_mem
  rcases hA2'_mem with h | h | h
  · exact absurd h hA2'_ne
  · have hsub : A₂' ⊆ A₁' := (h1.subset_and_nonempty A₂' h).1
    have hc_eq : A₂'.card = A₁'.card := by
      have hu1' := hu1 ▸ Finset.card_union_of_disjoint hd1
      have hu2' := hu2 ▸ Finset.card_union_of_disjoint hd2
      omega
    have hA_eq : A₂' = A₁' := Finset.eq_of_subset_of_card_le hsub hc_eq.ge
    have hA_eq'' : A₂'' = A₁'':= by
      have hd1' : A₁'' = A \ A₁' := by
        rw [← hu1, Finset.union_sdiff_cancel_left hd1]
      have hd2' : A₂'' = A \ A₂' := by
        rw [← hu2, Finset.union_sdiff_cancel_left hd2]
      rw [hd1', hd2', hA_eq]
    have hT_eq' : T₂' = T₁' := by
      ext X
      constructor
      · intro hX
        have hX_mem : X ∈ insert A (T₁' ∪ T₁'') := by
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hX)
        have hX_sub : X ⊆ A₁' := hA_eq ▸ (h3.subset_and_nonempty X hX).1
        have hX_ne := (h3.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hA_eq]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · exact hX1
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd (hX_sub hzX) (Finset.disjoint_right.mp hd1
              ((h2.subset_and_nonempty X hX2).1 hzX))
      · intro hX
        have hX_mem : X ∈ insert A (T₂' ∪ T₂'') := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hX)
        have hX_sub : X ⊆ A₂' := hA_eq.symm ▸ (h1.subset_and_nonempty X hX).1
        have hX_ne := (h1.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub) hA2'_lt
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · exact hX1
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd (hX_sub hzX) (Finset.disjoint_right.mp hd2
              ((h4.subset_and_nonempty X hX2).1 hzX))
    have hT_eq'' : T₂'' = T₁'' := by
      ext X
      constructor
      · intro hX
        have hX_mem : X ∈ insert A (T₁' ∪ T₁'') := by
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hX)
        have hX_sub : X ⊆ A₁'' := hA_eq'' ▸ (h4.subset_and_nonempty X hX).1
        have hX_ne := (h4.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hA_eq'', ← hc2]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd ((h1.subset_and_nonempty X hX1).1 hzX) (Finset.disjoint_right.mp hd1
              (hX_sub hzX))
          · exact hX2
      · intro hX
        have hX_mem : X ∈ insert A (T₂' ∪ T₂'') := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hX)
        have hX_sub : X ⊆ A₂'' := hA_eq''.symm ▸ (h2.subset_and_nonempty X hX).1
        have hX_ne := (h2.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hc2]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd ((h3.subset_and_nonempty X hX1).1 hzX) (Finset.disjoint_right.mp hd2
              (hX_sub hzX))
          · exact hX2
    exact Or.inl ⟨hA_eq, hT_eq', hT_eq''⟩
  · have hsub : A₂' ⊆ A₁'' := (h2.subset_and_nonempty A₂' h).1
    have hc_eq : A₂'.card = A₁''.card := by
      have hu1' := hu1 ▸ Finset.card_union_of_disjoint hd1
      have hu2' := hu2 ▸ Finset.card_union_of_disjoint hd2
      omega
    have hA_eq : A₂' = A₁'' := Finset.eq_of_subset_of_card_le hsub hc_eq.ge
    have hA_eq'' : A₂'' = A₁' := by
      have hd1' : A₁' = A \ A₁'' := by
        rw [← hu1, Finset.union_sdiff_cancel_right hd1]
      have hd2' : A₂'' = A \ A₂' := by
        rw [← hu2, Finset.union_sdiff_cancel_left hd2]
      rw [hd1', hd2', hA_eq]
    have hT_eq' : T₂' = T₁'' := by
      ext X
      constructor
      · intro hX
        have hX_mem : X ∈ insert A (T₁' ∪ T₁'') := by
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hX)
        have hX_sub : X ⊆ A₁'' := hA_eq ▸ (h3.subset_and_nonempty X hX).1
        have hX_ne := (h3.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hA_eq]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd ((h1.subset_and_nonempty X hX1).1 hzX) (Finset.disjoint_right.mp hd1
              (hX_sub hzX))
          · exact hX2
      · intro hX
        have hX_mem : X ∈ insert A (T₂' ∪ T₂'') := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hX)
        have hX_sub : X ⊆ A₂' := hA_eq.symm ▸ (h2.subset_and_nonempty X hX).1
        have hX_ne := (h2.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub) hA2'_lt
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · exact hX1
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd (hX_sub hzX) (Finset.disjoint_right.mp hd2
              ((h4.subset_and_nonempty X hX2).1 hzX))
    have hT_eq'' : T₂'' = T₁' := by
      ext X
      constructor
      · intro hX
        have hX_mem : X ∈ insert A (T₁' ∪ T₁'') := by
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hX)
        have hX_sub : X ⊆ A₁' := hA_eq'' ▸ (h4.subset_and_nonempty X hX).1
        have hX_ne := (h4.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hA_eq'', ← hc2]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · exact hX1
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd (hX_sub hzX) (Finset.disjoint_right.mp hd1
              ((h2.subset_and_nonempty X hX2).1 hzX))
      · intro hX
        have hX_mem : X ∈ insert A (T₂' ∪ T₂'') := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hX)
        have hX_sub : X ⊆ A₂'' := hA_eq''.symm ▸ (h1.subset_and_nonempty X hX).1
        have hX_ne := (h1.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hc2]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd ((h3.subset_and_nonempty X hX1).1 hzX) (Finset.disjoint_right.mp hd2
              (hX_sub hzX))
          · exact hX2
    exact Or.inr ⟨hA_eq, hT_eq', hT_eq''⟩

lemma tree_count_pow_two {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ k : ℕ, ∀ A : Finset α, A.card = 2 ^ k →
      2 ^ (2 ^ k - 1) * Fintype.card {T : Finset (Finset α) // IsTree A T} = (2 ^ k)! := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hA
    simp only [pow_zero, Nat.sub_self, Nat.factorial_one, one_mul]
    have hcard1 : Fintype.card {T : Finset (Finset α) // IsTree A T} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨{A}, ?_⟩, fun ⟨T, hT⟩ => Subtype.ext (hT.eq_singleton_of_card_one hA)⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
      exact IsTree.leaf x
    exact hcard1
  | succ k ih =>
    intro A hA
    let m := 2 ^ k
    have hm_pos : 0 < m := pow_pos (by omega) k
    let Trees (B : Finset α) : Finset (Finset (Finset α)) :=
      (B.powerset).powerset.filter (fun T => IsTree B T)
    have hTrees_card : ∀ B : Finset α,
        (Trees B).card = Fintype.card {T : Finset (Finset α) // IsTree B T} := by
      intro B
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨T, hT⟩ => ⟨T, (Finset.mem_filter.mp hT).2⟩
          invFun := fun ⟨T, hT⟩ => ⟨T, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (fun C hC =>
              Finset.mem_powerset.mpr (hT.subset_and_nonempty C hC).1), hT⟩⟩
          left_inv := fun ⟨T, _⟩ => rfl
          right_inv := fun ⟨T, _⟩ => rfl }
    let Triples : Finset (Finset α × Finset (Finset α) × Finset (Finset α)) :=
      (A.powersetCard m).biUnion (fun B =>
        (Trees B).biUnion (fun T' =>
          (Trees (A \ B)).image (fun T'' => (B, T', T''))))
    have hTriples_card : Triples.card =
        ∑ B ∈ A.powersetCard m, (Trees B).card * (Trees (A \ B)).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro B _
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (fun T' _ => Finset.card_image_of_injective _
            (fun x y h => by injection h with _ h'; injection h')),
            Finset.sum_const, smul_eq_mul, mul_comm]
        · intro T₁ _ T₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
          injection heq with _ heq'
          injection heq' with heq'' _
          exact hne heq''.symm
      · intro B₁ _ B₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨T₁, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
        obtain ⟨T₂, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1'
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2'
        injection heq with heq' _
        exact hne heq'.symm
    let mkTree : Finset α × Finset (Finset α) × Finset (Finset α) → Finset (Finset α) :=
      fun p => insert A (p.2.1 ∪ p.2.2)
    have hfiber : Triples.card = 2 * (Trees A).card := by
      have hmaps : ∀ p ∈ Triples, mkTree p ∈ Trees A := by
        intro p hp
        obtain ⟨B, hB, hp1⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨T', hT', hp2⟩ := Finset.mem_biUnion.mp hp1
        obtain ⟨T'', hT'', rfl⟩ := Finset.mem_image.mp hp2
        rw [Finset.mem_powersetCard] at hB
        have hT't : IsTree B T' := (Finset.mem_filter.mp hT').2
        have hT''t : IsTree (A \ B) T'' := (Finset.mem_filter.mp hT'').2
        have hcard'' : B.card = (A \ B).card := by
          have := Finset.card_sdiff_add_card_eq_card hB.1
          rw [hA, pow_succ, hB.2] at this
          omega
        have htree := IsTree.node disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hB.1)
          hcard'' hT't hT''t
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C hC =>
          Finset.mem_powerset.mpr (htree.subset_and_nonempty C hC).1), htree⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hconst : ∀ T ∈ Trees A, (Triples.filter (fun p => mkTree p = T)).card = 2 := by
        intro T hT
        have hTt : IsTree A T := (Finset.mem_filter.mp hT).2
        cases hTt with
        | leaf x =>
          rw [Finset.card_singleton, pow_succ] at hA
          omega
        | node hdisj hunion hce hT' hT'' =>
          rename_i A' A'' T' T''
          have hA'm : A'.card = m := by
            have := hunion ▸ Finset.card_union_of_disjoint hdisj
            rw [hA, pow_succ, hce] at this
            omega
          have hA''m : A''.card = m := hce ▸ hA'm
          have hne_pair : (A', T', T'') ≠ (A'', T'', T') := by
            intro heq
            have hAeq : A' = A'' := (Prod.ext_iff.mp heq).1
            obtain ⟨x, hx⟩ := hT'.nonempty
            exact Finset.disjoint_left.mp hdisj hx (hAeq ▸ hx)
          have hfilt_eq : Triples.filter (fun p => mkTree p = insert A (T' ∪ T'')) =
              {(A', T', T''), (A'', T'', T')} := by
            ext ⟨B, S', S''⟩
            dsimp only [Triples]
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨B', ⟨hB'sub, hB'card⟩, S₁, hS₁, S₂, hS₂, hEq⟩, hmk⟩
              rcases hEq with ⟨rfl, rfl, rfl⟩
              have hS₁t : IsTree B' S₁ := (Finset.mem_filter.mp hS₁).2
              have hS₂t : IsTree (A \ B') S₂ := (Finset.mem_filter.mp hS₂).2
              have hcard'' : B'.card = (A \ B').card := by
                have := Finset.card_sdiff_add_card_eq_card hB'sub
                rw [hA, pow_succ, hB'card] at this
                omega
              rcases IsTree.children_unique hT' hT'' hS₁t hS₂t hdisj hunion hce
                  disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hB'sub) hcard''
                  hmk.symm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h1, h2, h3⟩
              · exact Or.inr ⟨h1, h2, h3⟩
            · rintro (⟨hB, hS', hS''⟩ | ⟨hB, hS', hS''⟩)
              · rw [hB, hS', hS'']
                refine ⟨⟨A', ⟨hunion ▸ Finset.subset_union_left, hA'm⟩, T',
                  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C hC =>
                    Finset.mem_powerset.mpr (hT'.subset_and_nonempty C hC).1), hT'⟩,
                  T'', ?_, ⟨rfl, rfl, rfl⟩⟩, rfl⟩
                have hA''_eq : A \ A' = A'' := by
                  rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
                rw [hA''_eq]
                exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C hC =>
                  Finset.mem_powerset.mpr (hT''.subset_and_nonempty C hC).1), hT''⟩
              · rw [hB, hS', hS'']
                refine ⟨⟨A'', ⟨hunion ▸ Finset.subset_union_right, hA''m⟩, T'',
                  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C hC =>
                    Finset.mem_powerset.mpr (hT''.subset_and_nonempty C hC).1), hT''⟩,
                  T', ?_, ⟨rfl, rfl, rfl⟩⟩, ?_⟩
                · have hA'_eq : A \ A'' = A' := by
                    rw [← hunion, Finset.union_sdiff_cancel_right hdisj]
                  rw [hA'_eq]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C hC =>
                    Finset.mem_powerset.mpr (hT'.subset_and_nonempty C hC).1), hT'⟩
                · simp [mkTree, Finset.union_comm]
          rw [hfilt_eq, Finset.card_pair hne_pair]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hTrees_card A]
    have hmul : 2 ^ (2 ^ (k + 1) - 1) * (Trees A).card =
        2 ^ (2 * (m - 1)) * (2 * (Trees A).card) := by
      have hexp : 2 ^ (k + 1) - 1 = 2 * (m - 1) + 1 := by
        rw [pow_succ]; omega
      rw [hexp, pow_add, pow_one]
      ring
    rw [hmul, ← hfiber, hTriples_card]
    have hterm : ∀ B ∈ A.powersetCard m,
        2 ^ (2 * (m - 1)) * ((Trees B).card * (Trees (A \ B)).card) = (m !) ^ 2 := by
      intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hB' : (A \ B).card = m := by
        have := Finset.card_sdiff_add_card_eq_card hB.1
        rw [hA, pow_succ, hB.2] at this
        omega
      have ih1 := ih B hB.2
      have ih2 := ih (A \ B) hB'
      rw [← hTrees_card B] at ih1
      rw [← hTrees_card (A \ B)] at ih2
      calc 2 ^ (2 * (m - 1)) * ((Trees B).card * (Trees (A \ B)).card)
          = (2 ^ (m - 1) * (Trees B).card) * (2 ^ (m - 1) * (Trees (A \ B)).card) := by
            rw [two_mul, pow_add]; ring
        _ = m ! * m ! := by rw [ih1, ih2]
        _ = (m !) ^ 2 := (sq (m !)).symm
    rw [Finset.mul_sum]
    calc ∑ B ∈ A.powersetCard m, 2 ^ (2 * (m - 1)) * ((Trees B).card * (Trees (A \ B)).card)
        = ∑ _B ∈ A.powersetCard m, (m !) ^ 2 := Finset.sum_congr rfl hterm
      _ = (A.powersetCard m).card * (m !) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose (2 * m) m * (m !) ^ 2 := by
        rw [Finset.card_powersetCard, hA, pow_succ, mul_comm m 2]
      _ = (2 * m)! := by
        rw [sq, ← mul_assoc,
          ← Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)]
        have hsub : 2 * m - m = m := by omega
        rw [hsub]
      _ = (2 ^ (k + 1))! := by rw [pow_succ, mul_comm m 2]

lemma odd_tree_count_pow_two (k : ℕ) :
    Odd (Fintype.card {T : Finset (Finset (Fin (2 ^ k))) //
      IsTree (Finset.univ : Finset (Fin (2 ^ k))) T}) := by
  let c := Fintype.card {T : Finset (Finset (Fin (2 ^ k))) //
    IsTree (Finset.univ : Finset (Fin (2 ^ k))) T}
  have hmul : 2 ^ (2 ^ k - 1) * c = (2 ^ k)! :=
    tree_count_pow_two k (Finset.univ : Finset (Fin (2 ^ k))) (by simp)
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hmul
    exact (Nat.factorial_ne_zero (2 ^ k)) hmul.symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval := congrArg (padicValNat 2) hmul
  rw [padicValNat.mul (pow_ne_zero _ (by decide)) hc_ne,
    padicValNat.pow (a := 2) (n := 2 ^ k - 1),
    padicValNat.self (by decide), mul_one] at hval
  have hfac : padicValNat 2 ((2 ^ k)!) = 2 ^ k - 1 := by
    rw [padicValNat_factorial (p := 2) (n := 2 ^ k) (b := k + 1)
      (by rw [Nat.log_pow (by decide) k]; exact Nat.lt_succ_self k)]
    have hsum : ∑ i ∈ Finset.Ico 1 (k + 1), 2 ^ k / 2 ^ i =
        ∑ j ∈ Finset.range k, 2 ^ j := by
      have hterm : ∀ i ∈ Finset.Ico 1 (k + 1), 2 ^ k / 2 ^ i = 2 ^ (k - i) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        exact Nat.pow_div (by omega : i ≤ k) (by decide : 0 < 2)
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_Ico] at hi₁ hi₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; rfl
    rw [hsum, Nat.geomSum_eq (by omega) k]
    simp
  have hvc : padicValNat 2 c = 0 := by omega
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hdvd
  have hle : 1 ≤ padicValNat 2 c :=
    (padicValNat_dvd_iff_le hc_ne).mp (by simpa using hdvd)
  omega

/-- `lem:last`: `Fintype.card (G F HP m) = (m)! / 2^(m-1)` and is odd when `m = 2^k`. -/
theorem lem_last {s M k : ℕ} (F : FlagData s M) (HP : HeightPartition F (2 ^ k)) :
    Odd (Fintype.card (G F HP (2 ^ k))) := by
  rw [G_last_card_eq F HP (pow_pos Nat.two_pos k)]
  exact odd_tree_count_pow_two k

/-- `prop:parity`: for `m = 2^k`, the number of good trees on `Fin M` is odd. -/
theorem prop_parity {s M k : ℕ} (F : FlagData s M) (HP : HeightPartition F (2 ^ k)) :
    Odd (Fintype.card {T : Finset (Finset (Fin M)) // IsTree Finset.univ T ∧ IsGood F T}) := by
  have hstep : ∀ ℓ : ℕ, ℓ ≤ 2 ^ k →
      Fintype.card (G F HP ℓ) ≡ Fintype.card (G F HP (2 ^ k)) [MOD 2] := by
    intro ℓ hℓ
    have hd : ∀ d : ℕ, ℓ + d ≤ 2 ^ k →
        Fintype.card (G F HP ℓ) ≡ Fintype.card (G F HP (ℓ + d)) [MOD 2] := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hld
        have h1 := ih (by omega)
        have h2 := lem_step F HP ⟨ℓ + d, by omega⟩
        exact h1.trans h2
    have hres := hd (2 ^ k - ℓ) (by omega)
    rwa [Nat.add_sub_of_le hℓ] at hres
  have h0 := hstep 0 (Nat.zero_le _)
  have hodd := lem_last F HP
  have hodd0 : Odd (Fintype.card (G F HP 0)) := by
    rw [Nat.odd_iff] at hodd ⊢
    change Fintype.card (G F HP 0) % 2 = Fintype.card (G F HP (2 ^ k)) % 2 at h0
    exact h0.trans hodd
  have heq : Fintype.card (G F HP 0) =
      Fintype.card {T : Finset (Finset (Fin M)) // IsTree Finset.univ T ∧ IsGood F T} := by
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨T, hT, hgood, _⟩ => ⟨T, hT, hgood⟩
        invFun := fun ⟨T, hT, hgood⟩ =>
          ⟨T, hT, hgood, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  rwa [← heq]

end BaseCountAndParity


end Part4

end Arxiv.«2607.08630»
