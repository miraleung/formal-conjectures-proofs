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

@[expose] public section

open Set
open scoped Cardinal

namespace Problem336Internal

/-- Every assignment of open neighborhoods admits a closed discrete set of centers
whose assigned neighborhoods cover the space. -/
def IsDSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x, IsOpen (N x) ∧ x ∈ N x) →
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = univ

namespace Problem336

open Filter Topology

/- ## Part 1: Hereditarily countable sets `HC : Type` -/

inductive CTree : Type
  | node : (ℕ → Option CTree) → CTree

inductive CTree.Sub : CTree → CTree → Prop
  | mk {f : ℕ → Option CTree} (n : ℕ) {x : CTree} (h : f n = some x) : CTree.Sub x (.node f)

theorem CTree.Sub.wf : WellFounded CTree.Sub := by
  refine ⟨fun t => ?_⟩
  refine @CTree.rec
    (fun t => Acc CTree.Sub t)
    (fun o => match o with | none => True | some t => Acc CTree.Sub t)
    (fun f ih => ⟨_, fun y hy => by
      cases hy with
      | mk n h =>
        have := ih n
        rw [h] at this
        exact this⟩)
    trivial
    (fun _ ha => ha)
    t

def CTree.Equiv : CTree → CTree → Prop :=
  WellFounded.fix CTree.Sub.wf fun a ih b =>
    match a, b with
    | .node f, .node g =>
      (∀ n x (h : f n = some x), ∃ m y, g m = some y ∧ ih x (CTree.Sub.mk n h) y) ∧
      (∀ m y, g m = some y → ∃ n x, ∃ (h : f n = some x), ih x (CTree.Sub.mk n h) y)

theorem CTree.Equiv_def {f g : ℕ → Option CTree} :
    CTree.Equiv (.node f) (.node g) ↔
      (∀ n x, f n = some x → ∃ m y, g m = some y ∧ CTree.Equiv x y) ∧
      (∀ m y, g m = some y → ∃ n x, f n = some x ∧ CTree.Equiv x y) := by
  rw [CTree.Equiv, WellFounded.fix_eq]
  simp only [exists_prop]

theorem CTree.Equiv.refl (x : CTree) : CTree.Equiv x x := by
  induction x using CTree.Sub.wf.induction with
  | h x ih =>
    cases x with
    | node f =>
      rw [CTree.Equiv_def]
      exact ⟨fun n a h => ⟨n, a, h, ih a (CTree.Sub.mk n h)⟩,
             fun n a h => ⟨n, a, h, ih a (CTree.Sub.mk n h)⟩⟩

theorem CTree.Equiv.symm {x y : CTree} (h : CTree.Equiv x y) : CTree.Equiv y x := by
  induction x using CTree.Sub.wf.induction generalizing y with
  | h x ih =>
    cases x with
    | node f =>
      cases y with
      | node g =>
        rw [CTree.Equiv_def] at h ⊢
        exact ⟨fun m b hm => let ⟨n, a, hn, ha⟩ := h.2 m b hm; ⟨n, a, hn, ih a (CTree.Sub.mk n hn) ha⟩,
               fun n a hn => let ⟨m, b, hm, hb⟩ := h.1 n a hn; ⟨m, b, hm, ih a (CTree.Sub.mk n hn) hb⟩⟩

theorem CTree.Equiv.trans {x y z : CTree} (h1 : CTree.Equiv x y) (h2 : CTree.Equiv y z) :
    CTree.Equiv x z := by
  induction x using CTree.Sub.wf.induction generalizing y z with
  | h x ih =>
    cases x with
    | node f =>
      cases y with
      | node g =>
        cases z with
        | node k =>
          rw [CTree.Equiv_def] at h1 h2 ⊢
          refine ⟨fun n a hn => ?_, fun p c hp => ?_⟩
          · obtain ⟨m, b, hm, hab⟩ := h1.1 n a hn
            obtain ⟨p, c, hp, hbc⟩ := h2.1 m b hm
            exact ⟨p, c, hp, ih a (CTree.Sub.mk n hn) hab hbc⟩
          · obtain ⟨m, b, hm, hbc⟩ := h2.2 p c hp
            obtain ⟨n, a, hn, hab⟩ := h1.2 m b hm
            exact ⟨n, a, hn, ih a (CTree.Sub.mk n hn) hab hbc⟩

instance CTree.setoid : Setoid CTree where
  r := CTree.Equiv
  iseqv := ⟨CTree.Equiv.refl, CTree.Equiv.symm, CTree.Equiv.trans⟩

abbrev HC : Type := Quotient CTree.setoid

def CTree.Mem (x y : CTree) : Prop :=
  match y with
  | .node g => ∃ m y', g m = some y' ∧ CTree.Equiv x y'

theorem CTree.Mem.congr {x₁ x₂ y₁ y₂ : CTree}
    (hx : CTree.Equiv x₁ x₂) (hy : CTree.Equiv y₁ y₂) :
    CTree.Mem x₁ y₁ ↔ CTree.Mem x₂ y₂ := by
  cases y₁ with
  | node f =>
    cases y₂ with
    | node g =>
      rw [CTree.Equiv_def] at hy
      constructor
      · rintro ⟨n, a, hn, hxa⟩
        obtain ⟨m, b, hm, hab⟩ := hy.1 n a hn
        exact ⟨m, b, hm, hx.symm.trans (hxa.trans hab)⟩
      · rintro ⟨m, b, hm, hxb⟩
        obtain ⟨n, a, hn, hab⟩ := hy.2 m b hm
        exact ⟨n, a, hn, hx.trans (hxb.trans hab.symm)⟩

instance : Membership HC HC where
  mem y x := Quotient.lift₂ CTree.Mem (fun _ _ _ _ hx hy => propext (CTree.Mem.congr hx hy)) x y

instance : HasSubset HC where
  Subset x y := ∀ z, z ∈ x → z ∈ y

theorem HC.mem_mk_iff {x y : CTree} :
    (⟦x⟧ : HC) ∈ (⟦y⟧ : HC) ↔ CTree.Mem x y := Iff.rfl

theorem HC.ext {x y : HC} : x = y ↔ ∀ z, z ∈ x ↔ z ∈ y := by
  constructor
  · rintro rfl _; exact Iff.rfl
  · induction x using Quotient.ind with
    | _ x =>
      induction y using Quotient.ind with
      | _ y =>
        intro h
        apply Quotient.sound
        cases x with
        | node f =>
          cases y with
          | node g =>
            change CTree.Equiv (.node f) (.node g)
            rw [CTree.Equiv_def]
            constructor
            · intro n a hn
              have ha : (⟦a⟧ : HC) ∈ (⟦.node f⟧ : HC) := ⟨n, a, hn, CTree.Equiv.refl a⟩
              exact (h ⟦a⟧).1 ha
            · intro m b hm
              have hb : (⟦b⟧ : HC) ∈ (⟦.node g⟧ : HC) := ⟨m, b, hm, CTree.Equiv.refl b⟩
              obtain ⟨n, a, hn, hba⟩ := (h ⟦b⟧).2 hb
              exact ⟨n, a, hn, hba.symm⟩

theorem HC.mem_countable (x : HC) : {y : HC | y ∈ x}.Countable := by
  induction x using Quotient.ind with
  | _ x =>
    cases x with
    | node f =>
      have hsub : {y : HC | y ∈ (⟦.node f⟧ : HC)} ⊆
          Set.range (fun n : {n : ℕ // (f n).isSome} => (⟦(f n.1).get n.2⟧ : HC)) := by
        intro y hy
        induction y using Quotient.ind with
        | _ y =>
          obtain ⟨m, y', hm, hyy'⟩ := hy
          have his : (f m).isSome := by simp [hm]
          refine ⟨⟨m, his⟩, Quotient.sound ?_⟩
          have hget : (f m).get his = y' := Option.some.inj (by rw [Option.some_get, hm])
          rw [hget]
          exact hyy'.symm
      exact (Set.countable_range _).mono hsub

noncomputable def HC.mk (S : Set HC) (hS : S.Countable) : HC := by
  classical
  by_cases h : S.Nonempty
  · have : Countable S := hS.to_subtype
    have : Nonempty S := h.to_subtype
    let f : ℕ → S := Classical.choose (exists_surjective_nat S)
    exact ⟦CTree.node (fun n => some (Quotient.out (f n).1))⟧
  · exact ⟦CTree.node (fun _ => none)⟧

theorem HC.mem_mk {S : Set HC} {hS : S.Countable} {y : HC} :
    y ∈ HC.mk S hS ↔ y ∈ S := by
  classical
  by_cases h : S.Nonempty
  · simp only [HC.mk, h, ↓reduceDIte]
    have : Countable S := hS.to_subtype
    have : Nonempty S := h.to_subtype
    let f : ℕ → S := Classical.choose (exists_surjective_nat S)
    have hf : Function.Surjective f := Classical.choose_spec (exists_surjective_nat S)
    induction y using Quotient.ind with
    | _ y =>
      constructor
      · rintro ⟨m, y', hm, hyy'⟩
        simp only [Option.some.injEq] at hm
        subst hm
        have heq : (⟦y⟧ : HC) = (f m).1 :=
          (Quotient.sound hyy').trans (Quotient.out_eq (f m).1)
        rw [heq]
        exact (f m).2
      · intro hy
        obtain ⟨m, hm⟩ := hf ⟨⟦y⟧, hy⟩
        refine ⟨m, Quotient.out (f m).1, rfl, ?_⟩
        change y ≈ Quotient.out (f m).1
        apply Quotient.exact
        rw [Quotient.out_eq, hm]
  · simp only [HC.mk, h, ↓reduceDIte]
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    constructor
    · induction y using Quotient.ind with
      | _ y => rintro ⟨_, _, hnone, _⟩; simp at hnone
    · intro hy; exact False.elim hy

/- ## Cantor cube embedding and `T3Space` + clopen basis -/


theorem CTree.not_mem_of_equiv : ∀ b a : CTree, CTree.Equiv a b → ¬ CTree.Mem a b := by
  intro b
  induction b using CTree.Sub.wf.induction with
  | h b ih =>
    intro a hab hmem
    cases b with
    | node g =>
      obtain ⟨m, y', hm, hay'⟩ := hmem
      have hy'b : CTree.Equiv y' (.node g) := hay'.symm.trans hab
      have hm' : CTree.Mem y' (.node g) := ⟨m, y', hm, CTree.Equiv.refl y'⟩
      rw [CTree.Mem.congr (CTree.Equiv.refl y') hy'b.symm] at hm'
      exact ih y' (CTree.Sub.mk m hm) y' (CTree.Equiv.refl y') hm'

theorem HC.mem_irrefl (x : HC) : x ∉ x := by
  induction x using Quotient.ind with
  | _ a => exact CTree.not_mem_of_equiv a a (CTree.Equiv.refl a)


section DeltaSystem

/-- Finite Δ-system (sunflower) lemma for uncountable families of `Finset α` of uniform
cardinality `n`. -/
theorem deltaSystem_uniform {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (S : Set (Finset α)), ¬ S.Countable → (∀ s ∈ S, s.card = n) →
      ∃ J ⊆ S, ¬ J.Countable ∧ ∃ R : Finset α, ∀ a ∈ J, ∀ b ∈ J, a ≠ b → a ∩ b = R
  | 0, S, hS, hcard => by
    refine ⟨S, Subset.rfl, hS, ∅, fun a ha b hb _ => ?_⟩
    rw [Finset.card_eq_zero.mp (hcard a ha), Finset.card_eq_zero.mp (hcard b hb), Finset.inter_empty]
  | n + 1, S, hS, hcard => by
    by_cases hfreq : ∃ x : α, ¬ ({s ∈ S | x ∈ s}).Countable
    · obtain ⟨x, hx⟩ := hfreq
      set S' : Set (Finset α) := {s ∈ S | x ∈ s}
      set T : Set (Finset α) := (fun s : Finset α => s.erase x) '' S'
      have hinj : S'.InjOn (fun s => s.erase x) := by
        intro a ha b hb hab
        dsimp only at hab; rw [← Finset.insert_erase ha.2, ← Finset.insert_erase hb.2, hab]
      have hT_uncount : ¬ T.Countable := by
        intro hTc
        apply hx
        refine (hTc.image (fun t => insert x t)).mono ?_
        intro s hs
        exact ⟨s.erase x, mem_image_of_mem _ hs, Finset.insert_erase hs.2⟩
      have hT_card : ∀ t ∈ T, t.card = n := by
        rintro t ⟨s, hs, rfl⟩
        have h1 := Finset.card_erase_add_one hs.2
        have h2 := hcard s hs.1; dsimp only
        omega
      obtain ⟨J₀, hJ₀T, hJ₀_uncount, R₀, hR₀⟩ := deltaSystem_uniform n T hT_uncount hT_card
      refine ⟨{s ∈ S' | s.erase x ∈ J₀}, fun s hs => hs.1.1, ?_, insert x R₀, ?_⟩
      · intro hJc
        apply hJ₀_uncount
        have hsub : J₀ ⊆ (fun s => s.erase x) '' {s ∈ S' | s.erase x ∈ J₀} := by
          intro t ht
          obtain ⟨s, hs, rfl⟩ := hJ₀T ht
          exact ⟨s, ⟨hs, ht⟩, rfl⟩
        exact (hJc.image _).mono hsub
      · intro a ha b hb hab
        have ha' : a.erase x ∈ J₀ := ha.2
        have hb' : b.erase x ∈ J₀ := hb.2
        have hab' : a.erase x ≠ b.erase x := fun h => hab (hinj ha.1 hb.1 h)
        have hinter := hR₀ _ ha' _ hb' hab'
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        by_cases hyx : y = x
        · subst hyx
          simp [ha.1.2, hb.1.2]
        · have : y ∈ R₀ ↔ y ∈ a.erase x ∩ b.erase x := by rw [hinter]
          simp [this, Finset.mem_erase, hyx]
    · push Not at hfreq
      let P : Set (Set (Finset α)) := {J | J ⊆ S ∧ J.Pairwise Disjoint}
      have hzorn : ∃ J, Maximal (· ∈ P) J := by
        refine zorn_subset P fun C hCP hC => ⟨⋃₀ C, ⟨?_, ?_⟩, fun _ => subset_sUnion_of_mem⟩
        · exact sUnion_subset fun J hJ => (hCP hJ).1
        · rintro a ⟨J₁, hJ₁, ha⟩ b ⟨J₂, hJ₂, hb⟩ hab
          rcases hC.total hJ₁ hJ₂ with h12 | h21
          · exact (hCP hJ₂).2 (h12 ha) hb hab
          · exact (hCP hJ₁).2 ha (h21 hb) hab
      obtain ⟨J, ⟨⟨hJS, hJdisj⟩, hJmax⟩⟩ := hzorn
      by_cases hJc : J.Countable
      · exfalso
        let U : Set α := ⋃ s ∈ J, (s : Set α)
        have hU : U.Countable := hJc.biUnion fun s _ => s.finite_toSet.countable
        let bad : Set (Finset α) := ⋃ x ∈ U, {s ∈ S | x ∈ s}
        have hbad : bad.Countable := hU.biUnion fun x _ => hfreq x
        have hne : (S \ bad).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
          exact hS (hbad.mono hemp)
        obtain ⟨s₀, hs₀S, hs₀bad⟩ := hne
        have hs₀_disj : ∀ t ∈ J, Disjoint s₀ t := by
          intro t ht
          rw [Finset.disjoint_left]
          intro x hxs₀ hxt
          apply hs₀bad
          exact mem_biUnion (mem_biUnion ht hxt) ⟨hs₀S, hxs₀⟩
        have hs₀_not_mem : s₀ ∉ J := by
          intro hs₀J
          have hcard0 : s₀.card = n + 1 := hcard s₀ hs₀S
          have hne0 : s₀.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x, hx⟩ := hne0
          exact (Finset.disjoint_left.mp (hs₀_disj s₀ hs₀J) hx) hx
        have hJ' : insert s₀ J ∈ P := by
          refine ⟨insert_subset_iff.mpr ⟨hs₀S, hJS⟩, ?_⟩
          rw [pairwise_insert]
          exact ⟨hJdisj, fun t ht _ => ⟨hs₀_disj t ht, (hs₀_disj t ht).symm⟩⟩
        have hsub := hJmax hJ' (subset_insert s₀ J)
        exact hs₀_not_mem (hsub (mem_insert s₀ J))
      · refine ⟨J, hJS, hJc, ∅, fun a ha b hb hab => ?_⟩
        exact Finset.disjoint_iff_inter_eq_empty.mp (hJdisj ha hb hab)

/-- Finite Δ-system (sunflower) lemma for uncountable sets of `Finset α`. -/
theorem deltaSystem_set {α : Type*} [DecidableEq α] {S : Set (Finset α)} (hS : ¬ S.Countable) :
    ∃ J ⊆ S, ¬ J.Countable ∧ ∃ R : Finset α, ∀ a ∈ J, ∀ b ∈ J, a ≠ b → a ∩ b = R := by
  have hex : ∃ n : ℕ, ¬ ({s ∈ S | s.card = n}).Countable := by
    by_contra h
    push Not at h
    apply hS
    have hsub : S ⊆ ⋃ n : ℕ, {s ∈ S | s.card = n} := fun s hs =>
      mem_iUnion.mpr ⟨s.card, hs, rfl⟩
    exact (countable_iUnion h).mono hsub
  obtain ⟨n, hn⟩ := hex
  obtain ⟨J, hJsub, hJuncount, R, hR⟩ := deltaSystem_uniform n {s ∈ S | s.card = n} hn (fun _ hs => hs.2)
  exact ⟨J, hJsub.trans (fun _ hs => hs.1), hJuncount, R, hR⟩

/-- Finite Δ-system (sunflower) lemma for uncountable indexed families `F : ι → Finset α`. -/
theorem deltaSystem_family {α ι : Type*} [DecidableEq α] [Uncountable ι] (F : ι → Finset α) :
    ∃ J : Set ι, ¬ J.Countable ∧ ∃ R : Finset α, ∀ a ∈ J, ∀ b ∈ J, a ≠ b → F a ∩ F b = R := by
  by_cases hrange : (range F).Countable
  · have hfib : ∃ s ∈ range F, ¬ (F ⁻¹' {s}).Countable := by
      by_contra h
      push Not at h
      have huniv : (univ : Set ι).Countable := by
        have heq : (univ : Set ι) = ⋃ s ∈ range F, F ⁻¹' {s} := by
          ext i
          simp
        rw [heq]
        exact hrange.biUnion h
      exact not_countable (countable_univ_iff.mp huniv)
    obtain ⟨s, _, hs⟩ := hfib
    refine ⟨F ⁻¹' {s}, hs, s, fun a ha b hb _ => ?_⟩
    rw [mem_preimage, mem_singleton_iff] at ha hb
    rw [ha, hb, Finset.inter_self]
  · obtain ⟨K, hKsub, hKuncount, R, hR⟩ := deltaSystem_set hrange
    have hKex : ∀ s : K, ∃ i : ι, F i = s.1 := fun s => hKsub s.2
    choose g hg_eq using hKex
    let J : Set ι := range g
    refine ⟨J, ?_, R, ?_⟩
    · intro hJc
      apply hKuncount
      have : K ⊆ F '' J := by
        rintro s hs
        exact ⟨g ⟨s, hs⟩, mem_range_self _, hg_eq ⟨s, hs⟩⟩
      exact (hJc.image F).mono this
    · rintro _ ⟨⟨a, ha⟩, rfl⟩ _ ⟨⟨b, hb⟩, rfl⟩ hab
      have hne : a ≠ b := fun h => hab (by subst h; rfl)
      rw [hg_eq ⟨a, ha⟩, hg_eq ⟨b, hb⟩]
      exact hR a ha b hb hne

end DeltaSystem

theorem lindelofSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LindelofSpace X] (e : X ≃ₜ Y) : LindelofSpace Y :=
  e.symm.isClosedEmbedding.LindelofSpace

theorem isDSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : IsDSpace X) : IsDSpace Y := by
  intro N hN
  let N' : X → Set X := fun x => e ⁻¹' N (e x)
  have hN' : ∀ x, IsOpen (N' x) ∧ x ∈ N' x := fun x =>
    ⟨(hN (e x)).1.preimage e.continuous, (hN (e x)).2⟩
  obtain ⟨D, hDclosed, hDdisc, hDcov⟩ := hX N' hN'
  refine ⟨e '' D, e.isClosed_image.mpr hDclosed, ?_, ?_⟩
  · rw [isDiscrete_iff_forall_mem_exists_isOpen]
    rintro _ ⟨x, hxD, rfl⟩
    obtain ⟨U, hUopen, hUx⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hDdisc x hxD
    refine ⟨e.symm ⁻¹' U, hUopen.preimage e.symm.continuous, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨hyU, z, hzD, rfl⟩
      have : z ∈ U ∩ D := ⟨by simpa using hyU, hzD⟩
      rw [hUx, mem_singleton_iff] at this
      subst this; rfl
    · rintro rfl
      have hxU : x ∈ U := (hUx ▸ mem_singleton x).1
      exact ⟨by simpa using hxU, x, hxD, rfl⟩
  · ext y
    simp only [mem_univ, iff_true, mem_iUnion]
    have hy : e.symm y ∈ ⋃ x ∈ D, N' x := hDcov ▸ mem_univ _
    obtain ⟨x, hxD, hxN⟩ := mem_iUnion₂.mp hy
    refine ⟨e x, mem_image_of_mem e hxD, ?_⟩
    simpa [N'] using hxN

theorem not_isDSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : ¬ IsDSpace X) : ¬ IsDSpace Y :=
  fun hY => hX (isDSpace_of_homeomorph e.symm hY)


class HCData (HC : Type*) where
  toSet : HC → Set HC
  toSet_injective : Function.Injective toSet
  toSet_countable : ∀ x : HC, (toSet x).Countable
  mem_irrefl : ∀ x : HC, x ∉ toSet x
  countable_exists : ∀ s : Set HC, s.Countable → ∃ y : HC, toSet y = s

section HCTopology

variable {HC : Type*} [HCData HC]

lemma HCData.subset_exists (x : HC) (s : Set HC) (hs : s ⊆ HCData.toSet x) :
    ∃ y : HC, HCData.toSet y = s :=
  HCData.countable_exists s ((HCData.toSet_countable x).mono hs)

noncomputable def hcEmbed (x : HC) : HC → Bool :=
  fun z => by classical exact decide (z ∈ HCData.toSet x)

lemma hcEmbed_injective : Function.Injective (hcEmbed (HC := HC)) := by
  intro x y h
  apply HCData.toSet_injective
  ext z
  have hz := congr_fun h z
  classical
  simpa [hcEmbed] using hz

noncomputable instance instTopologicalSpaceHC : TopologicalSpace HC :=
  TopologicalSpace.induced hcEmbed Pi.topologicalSpace

lemma isInducing_hcEmbed : IsInducing (hcEmbed (HC := HC)) := ⟨rfl⟩

def basicClopen (F0 F1 : Finset HC) : Set HC :=
  {x | (∀ a ∈ F0, a ∉ HCData.toSet x) ∧ (∀ a ∈ F1, a ∈ HCData.toSet x)}

lemma isOpen_basicClopen (F0 F1 : Finset HC) : IsOpen (basicClopen F0 F1) := by
  have h1 : IsOpen {x : HC | ∀ a ∈ F0, a ∉ HCData.toSet x} := by
    have : {x : HC | ∀ a ∈ F0, a ∉ HCData.toSet x} =
        ⋂ a ∈ F0, ((fun f : HC → Bool => f a) ∘ hcEmbed) ⁻¹' ({false} : Set Bool) := by
      ext x
      classical
      simp [hcEmbed]
    rw [this]
    refine isOpen_biInter_finset fun a _ => ?_
    exact (isOpen_discrete ({false} : Set Bool)).preimage
      ((continuous_apply a).comp isInducing_hcEmbed.continuous)
  have h2 : IsOpen {x : HC | ∀ a ∈ F1, a ∈ HCData.toSet x} := by
    have : {x : HC | ∀ a ∈ F1, a ∈ HCData.toSet x} =
        ⋂ a ∈ F1, ((fun f : HC → Bool => f a) ∘ hcEmbed) ⁻¹' ({true} : Set Bool) := by
      ext x
      classical
      simp [hcEmbed]
    rw [this]
    refine isOpen_biInter_finset fun a _ => ?_
    exact (isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply a).comp isInducing_hcEmbed.continuous)
  exact h1.inter h2

lemma exists_basicClopen_subset {x : HC} {U : Set HC} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ F0 F1 : Finset HC, x ∈ basicClopen F0 F1 ∧ basicClopen F0 F1 ⊆ U := by
  have hmem : U ∈ 𝓝 x := hU.mem_nhds hx
  rw [isInducing_hcEmbed.nhds_eq_comap, Filter.mem_comap] at hmem
  rcases hmem with ⟨V, hV, hVU⟩
  rw [nhds_pi, Filter.mem_pi] at hV
  rcases hV with ⟨I, hI_fin, t, ht, hIt⟩
  classical
  let s : Finset HC := hI_fin.toFinset
  let F0 : Finset HC := s.filter (fun a => a ∉ HCData.toSet x)
  let F1 : Finset HC := s.filter (fun a => a ∈ HCData.toSet x)
  refine ⟨F0, F1, ?_, ?_⟩
  · simp [basicClopen, F0, F1]
  · intro y hy
    apply hVU
    apply hIt
    intro a haI
    have has : a ∈ s := hI_fin.mem_toFinset.mpr haI
    have heq : hcEmbed y a = hcEmbed x a := by
      by_cases hax : a ∈ HCData.toSet x
      · have haF1 : a ∈ F1 := Finset.mem_filter.mpr ⟨has, hax⟩
        have hay : a ∈ HCData.toSet y := hy.2 a haF1
        simp [hcEmbed, hax, hay]
      · have haF0 : a ∈ F0 := Finset.mem_filter.mpr ⟨has, hax⟩
        have hay : a ∉ HCData.toSet y := hy.1 a haF0
        simp [hcEmbed, hax, hay]
    rw [heq]
    exact mem_of_mem_nhds (ht a)

lemma isCompact_powerset (x : HC) : IsCompact {y : HC | HCData.toSet y ⊆ HCData.toSet x} := by
  let S : Set HC := {y : HC | HCData.toSet y ⊆ HCData.toSet x}
  let K : Set (HC → Bool) := {f | ∀ z, f z = true → z ∈ HCData.toSet x}
  have hK_closed : IsClosed K := by
    have : K = ⋂ z : {z : HC // z ∉ HCData.toSet x},
        (fun f : HC → Bool => f z.1) ⁻¹' ({false} : Set Bool) := by
      ext f
      simp only [K, mem_iInter, mem_preimage, mem_singleton_iff, mem_ofPred_eq, Subtype.forall]
      constructor
      · intro h z hz
        cases hfz : f z <;> simp_all
      · intro h z hfz
        by_contra hzx
        exact Bool.false_ne_true ((h z hzx).symm.trans hfz)
    rw [this]
    refine isClosed_iInter fun z => ?_
    exact (isClosed_discrete ({false} : Set Bool)).preimage (continuous_apply z.1)
  have hK_compact : IsCompact K := hK_closed.isCompact
  have himg : hcEmbed '' S = K := by
    ext f
    simp only [mem_image, S, K, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩ z hfz
      classical
      exact hy (of_decide_eq_true hfz)
    · intro hf
      obtain ⟨y, hy⟩ := HCData.subset_exists x {z | f z = true} hf
      refine ⟨y, ?_, ?_⟩
      · rw [hy]; exact hf
      · ext z
        classical
        simp [hcEmbed, hy]
  change IsCompact S
  rw [isInducing_hcEmbed.isCompact_iff, himg]
  exact hK_compact

lemma tendsto_hc_iff (u : ℕ → HC) (y : HC) :
    Tendsto u atTop (𝓝 y) ↔
      ∀ z : HC, ∀ᶠ k in atTop, (z ∈ HCData.toSet (u k) ↔ z ∈ HCData.toSet y) := by
  rw [isInducing_hcEmbed.tendsto_nhds_iff, tendsto_pi_nhds]
  refine forall_congr' fun z => ?_
  rw [nhds_discrete, tendsto_pure]
  classical
  simp [hcEmbed]

lemma countable_of_isClosed_isDiscrete {X : Type*} [TopologicalSpace X] [LindelofSpace X]
    {D : Set X} (hD_closed : IsClosed D) (hD_disc : IsDiscrete D) : D.Countable := by
  classical
  rw [isDiscrete_iff_forall_mem_exists_isOpen] at hD_disc
  choose U hU_open hU_inter using hD_disc
  let N : X → Set X := fun x => if hx : x ∈ D then U x hx else Dᶜ
  have hN_nhds : ∀ x, N x ∈ 𝓝 x := by
    intro x
    by_cases hx : x ∈ D
    · simp only [N, hx, ↓reduceDIte]
      refine (hU_open x hx).mem_nhds ?_
      have : x ∈ U x hx ∩ D := by rw [hU_inter x hx]; rfl
      exact this.1
    · simp only [N, hx, ↓reduceDIte]
      exact hD_closed.isOpen_compl.mem_nhds hx
  obtain ⟨t, ht_count, ht_cov⟩ := LindelofSpace.elim_nhds_subcover N hN_nhds
  refine ht_count.mono ?_
  intro x hxD
  have hx_univ : x ∈ ⋃ y ∈ t, N y := ht_cov ▸ mem_univ x
  rw [mem_iUnion₂] at hx_univ
  rcases hx_univ with ⟨y, hyt, hxy⟩
  by_cases hyD : y ∈ D
  · simp only [N, hyD, ↓reduceDIte] at hxy
    have : x ∈ U y hyD ∩ D := ⟨hxy, hxD⟩
    rw [hU_inter y hyD, mem_singleton_iff] at this
    rwa [this]
  · simp only [N, hyD, ↓reduceDIte] at hxy
    exact absurd hxD hxy

lemma isClosed_subset_of_isClosed_isDiscrete {X : Type*} [TopologicalSpace X]
    {D S : Set X} (hD_closed : IsClosed D) (hD_disc : IsDiscrete D) (hSD : S ⊆ D) :
    IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hxS
  by_cases hxD : x ∈ D
  · rw [isDiscrete_iff_forall_mem_exists_isOpen] at hD_disc
    obtain ⟨U, hU_open, hU_inter⟩ := hD_disc x hxD
    refine ⟨U, ?_, hU_open, ?_⟩
    · intro y hyU hyS
      have hy_eq : y = x := by
        have : y ∈ U ∩ D := ⟨hyU, hSD hyS⟩
        rwa [hU_inter, mem_singleton_iff] at this
      exact hxS (hy_eq ▸ hyS)
    · have : x ∈ U ∩ D := by rw [hU_inter]; rfl
      exact this.1
  · exact ⟨Dᶜ, fun y hyD hyS => hyD (hSD hyS), hD_closed.isOpen_compl, hxD⟩

lemma not_tendsto_of_isClosed_isDiscrete {X : Type*} [TopologicalSpace X]
    {D : Set X} (hD_closed : IsClosed D) (hD_disc : IsDiscrete D)
    {u : ℕ → X} (hu_inj : Function.Injective u) (hu_mem : ∀ k, u k ∈ D)
    {y : X} (hy : Tendsto u atTop (𝓝 y)) : False := by
  have hyD : y ∈ D := hD_closed.mem_of_tendsto hy (Eventually.of_forall hu_mem)
  rw [isDiscrete_iff_forall_mem_exists_isOpen] at hD_disc
  obtain ⟨U, hU_open, hU_inter⟩ := hD_disc y hyD
  have hU_nhds : U ∈ 𝓝 y := hU_open.mem_nhds (by
    have : y ∈ U ∩ D := by rw [hU_inter]; rfl
    exact this.1)
  have hev : ∀ᶠ k in atTop, u k ∈ U := hy.eventually hU_nhds
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have h0 : u N = y := by
    have : u N ∈ U ∩ D := ⟨hN N le_rfl, hu_mem N⟩
    rwa [hU_inter, mem_singleton_iff] at this
  have h1 : u (N + 1) = y := by
    have : u (N + 1) ∈ U ∩ D := ⟨hN (N + 1) (Nat.le_succ N), hu_mem (N + 1)⟩
    rwa [hU_inter, mem_singleton_iff] at this
  exact absurd (hu_inj (h0.trans h1.symm)) (Nat.ne_of_lt (Nat.lt_succ_self N))

theorem lem_nonD {HC : Type*} [HCData HC] (X : Set HC) [LindelofSpace X]
    (hclosed_disc : ∀ c : Set HC, c ⊆ X → c.Countable →
      IsClosed ((Subtype.val ⁻¹' c) : Set X) → IsDiscrete ((Subtype.val ⁻¹' c) : Set X) →
      ∃ x ∈ X, HCData.toSet x = c) :
    ¬ IsDSpace X := by
  intro hD
  let N : X → Set X := fun a => {x : X | a.1 ∉ HCData.toSet x.1}
  have hN : ∀ a : X, IsOpen (N a) ∧ a ∈ N a := by
    intro a
    refine ⟨?_, HCData.mem_irrefl a.1⟩
    have : N a = Subtype.val ⁻¹' basicClopen {a.1} ∅ := by
      ext x
      simp [N, basicClopen]
    rw [this]
    exact (isOpen_basicClopen {a.1} ∅).preimage continuous_subtype_val
  obtain ⟨D, hD_closed, hD_disc, hD_cov⟩ := hD N hN
  have hD_count : D.Countable := countable_of_isClosed_isDiscrete hD_closed hD_disc
  let c : Set HC := Subtype.val '' D
  have hc_sub : c ⊆ X := Subtype.coe_image_subset X D
  have hc_count : c.Countable := hD_count.image Subtype.val
  have hc_pre : (Subtype.val ⁻¹' c : Set X) = D := Subtype.val_injective.preimage_image D
  obtain ⟨x, hxX, hxc⟩ := hclosed_disc c hc_sub hc_count (hc_pre ▸ hD_closed) (hc_pre ▸ hD_disc)
  have hx_cov : (⟨x, hxX⟩ : X) ∈ ⋃ a ∈ D, N a := hD_cov ▸ mem_univ _
  rw [mem_iUnion₂] at hx_cov
  rcases hx_cov with ⟨a, haD, haN⟩
  exact haN (hxc ▸ mem_image_of_mem Subtype.val haD)

end HCTopology

section OrdinalUtils

noncomputable def omega1 : Ordinal.{0} := Ordinal.omega 1

lemma countable_Iio_of_lt_omega1 {α : Ordinal.{0}} (hα : α < omega1) :
    (Set.Iio α).Countable := by
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal]
  rw [omega1, ← Cardinal.ord_aleph, Cardinal.lt_ord, ← Cardinal.succ_aleph0] at hα
  have hle : α.card ≤ Cardinal.aleph0 := Order.lt_succ_iff.mp hα
  rw [← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]
  exact hle

lemma iSup_lt_omega1 {K : Set (Set.Iio omega1)} (hK : K.Countable) :
    ∃ β : Set.Iio omega1, ∀ α ∈ K, α.1 < β.1 := by
  classical
  have : Countable K := hK
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat K
  let g : ℕ → Ordinal.{0} := fun n =>
    if h : ∃ α : K, f α = n then (Classical.choose h).1.1 else 0
  let s : Ordinal.{0} := ⨆ n : ℕ, g n
  have hg_lt : ∀ n, g n < omega1 := by
    intro n
    dsimp only [g]
    split_ifs with h
    · exact (Classical.choose h).1.2
    · rw [omega1, ← Cardinal.ord_aleph, Cardinal.lt_ord]
      simp
  have hs : s < omega1 := by
    rw [omega1, ← Cardinal.ord_aleph]
    apply Ordinal.iSup_lt_of_lt_cof
    · rw [Cardinal.ord_aleph]
      have hcof : (Ordinal.omega 1).cof = Cardinal.aleph 1 := by
        simp [Cardinal.isRegular_aleph_one.cof_omega_eq]
      rw [hcof]
      simp
    · intro n
      have := hg_lt n
      rwa [omega1, ← Cardinal.ord_aleph] at this
  have hs1 : s + 1 < omega1 := by
    rw [omega1, ← Cardinal.ord_aleph, Cardinal.lt_ord] at hs ⊢
    rw [Ordinal.card_add, Ordinal.card_one]
    rw [← Cardinal.succ_aleph0] at hs ⊢
    have hs_le : s.card ≤ Cardinal.aleph0 := Order.lt_succ_iff.mp hs
    have h1_lt : s.card + 1 ≤ Cardinal.aleph0 :=
      (add_le_add hs_le le_rfl).trans (by rw [Cardinal.add_eq_left le_rfl Cardinal.one_le_aleph0])
    exact h1_lt.trans_lt (Order.lt_succ _)
  refine ⟨⟨s + 1, hs1⟩, fun α hα => ?_⟩
  have hle : α.1 ≤ s := by
    have h_eq : g (f ⟨α, hα⟩) = (Classical.choose (⟨⟨α, hα⟩, rfl⟩ : ∃ β : K, f β = f ⟨α, hα⟩)).1.1 := by
      dsimp only [g]
      split_ifs with h
      · rfl
      · exact absurd ⟨⟨α, hα⟩, rfl⟩ h
    have h_choose : Classical.choose (⟨⟨α, hα⟩, rfl⟩ : ∃ β : K, f β = f ⟨α, hα⟩) = ⟨α, hα⟩ :=
      hf (Classical.choose_spec (⟨⟨α, hα⟩, rfl⟩ : ∃ β : K, f β = f ⟨α, hα⟩))
    have h_eq' : α.1 = g (f ⟨α, hα⟩) := by rw [h_eq, h_choose]
    rw [h_eq']
    exact le_ciSup Ordinal.bddAbove_of_small (f ⟨α, hα⟩)
  exact hle.trans_lt (Order.lt_succ s)

end OrdinalUtils

section Criterion

open Classical in
theorem lem_criterion {HC : Type*} [HCData HC]
    (delta_system : ∀ (F : Set.Iio omega1 → Finset HC),
      ∃ J : Set (Set.Iio omega1), ¬ J.Countable ∧
        ∃ R : Finset HC, ∀ a ∈ J, ∀ b ∈ J, a ≠ b → F a ∩ F b = R)
    (X : Set HC)
    (hsub : ∀ x ∈ X, ∀ y : HC, HCData.toSet y ⊆ HCData.toSet x → y ∈ X)
    (hcrit : ∀ F : Set (Finset HC), ¬ F.Countable →
      F.PairwiseDisjoint (fun s : Finset HC => (s : Set HC)) →
      ∃ F' ⊆ F, F'.Countable ∧ ∀ x ∈ X, ∃ s ∈ F', Disjoint (HCData.toSet x) (s : Set HC)) :
    LindelofSpace X := by
  classical
  refine ⟨isLindelof_iff_countable_subcover.mpr fun {ι} U hU_open hU_cov => ?_⟩
  by_contra h_no_sub
  let B : Set (Finset HC × Finset HC) :=
    {p | ∃ i : ι, (Subtype.val ⁻¹' basicClopen p.1 p.2 : Set X) ⊆ U i}
  have hB_cov : ∀ x : X, ∃ p ∈ B, x.1 ∈ basicClopen p.1 p.2 := by
    intro x
    have hx_cov : x ∈ ⋃ i, U i := hU_cov (mem_univ x)
    rw [mem_iUnion] at hx_cov
    rcases hx_cov with ⟨i, hxi⟩
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hU_open i)
    have hxV : x.1 ∈ V := by rw [← mem_preimage, hV_eq]; exact hxi
    obtain ⟨F0, F1, hxF, hFV⟩ := exists_basicClopen_subset hV_open hxV
    refine ⟨(F0, F1), ⟨i, ?_⟩, hxF⟩
    intro y hy
    rw [← hV_eq]
    exact hFV hy
  have hB_no_count : ∀ B' ⊆ B, B'.Countable →
      ∃ x : X, ∀ p ∈ B', x.1 ∉ basicClopen p.1 p.2 := by
    intro B' hB'B hB'c
    by_contra hcov
    push Not at hcov
    choose i_of hi_of using fun p : B' => hB'B p.2
    let t : Set ι := Set.range i_of
    have ht_count : t.Countable := by
      have : Countable B' := hB'c
      exact Set.countable_range i_of
    apply h_no_sub
    refine ⟨t, ht_count, fun x _ => ?_⟩
    obtain ⟨p, hpB', hxp⟩ := hcov x
    rw [mem_iUnion₂]
    refine ⟨i_of ⟨p, hpB'⟩, ⟨⟨p, hpB'⟩, rfl⟩, ?_⟩
    exact hi_of ⟨p, hpB'⟩ hxp
  let stepX_ex : ∀ (α : Ordinal.{0}) (rec : ∀ β < α, Finset B), α < omega1 →
      ∃ x : X, ∀ p ∈ (⋃ (β : Set.Iio α), (rec β.1 β.2 : Set B)),
        x.1 ∉ basicClopen p.1.1 p.1.2 := by
    intro α rec hα
    let prev : Set B := ⋃ (β : Set.Iio α), (rec β.1 β.2 : Set B)
    have hprev_count : (Subtype.val '' prev).Countable := by
      have hI : (Set.Iio α).Countable := countable_Iio_of_lt_omega1 hα
      have : Countable (Set.Iio α) := hI
      have hprev : prev.Countable := Set.countable_iUnion fun β => (rec β.1 β.2).countable_toSet
      exact hprev.image Subtype.val
    obtain ⟨x, hx⟩ := hB_no_count (Subtype.val '' prev)
      (by rintro q ⟨p, _, rfl⟩; exact p.2) hprev_count
    exact ⟨x, fun p hp hxp => hx p.1 ⟨p, hp, rfl⟩ hxp⟩
  let stepU_ex : ∀ (α : Ordinal.{0}) (rec : ∀ β < α, Finset B) (hα : α < omega1),
      ∃ U_α : Finset B, {y : HC | HCData.toSet y ⊆ HCData.toSet (Classical.choose (stepX_ex α rec hα)).1} ⊆
        ⋃ p ∈ U_α, basicClopen p.1.1 p.1.2 := by
    intro α rec hα
    let x_α : X := Classical.choose (stepX_ex α rec hα)
    let S_α : Set HC := {y : HC | HCData.toSet y ⊆ HCData.toSet x_α.1}
    have hS_cov : S_α ⊆ ⋃ p : B, basicClopen p.1.1 p.1.2 := by
      intro y hy
      have hyX : y ∈ X := hsub x_α.1 x_α.2 y hy
      obtain ⟨p, hpB, hyp⟩ := hB_cov ⟨y, hyX⟩
      exact mem_iUnion.mpr ⟨⟨p, hpB⟩, hyp⟩
    exact (isCompact_powerset x_α.1).elim_finite_subcover
      (fun p : B => basicClopen p.1.1 p.1.2)
      (fun p => isOpen_basicClopen p.1.1 p.1.2) hS_cov
  let stepBody : (α : Ordinal.{0}) → (∀ β < α, Finset B) → Finset B := fun α rec =>
    if hα : α < omega1 then Classical.choose (stepU_ex α rec hα) else ∅
  let stepFn : Ordinal.{0} → Finset B := Ordinal.lt_wf.fix stepBody
  have stepFn_eq : ∀ α < omega1,
      let prev : Set B := ⋃ (β : Set.Iio α), (stepFn β.1 : Set B)
      ∃ (x_α : X), (∀ p ∈ prev, x_α.1 ∉ basicClopen p.1.1 p.1.2) ∧
        {y : HC | HCData.toSet y ⊆ HCData.toSet x_α.1} ⊆
          ⋃ p ∈ stepFn α, basicClopen p.1.1 p.1.2 := by
    intro α hα
    have hfix : stepFn α = stepBody α (fun β _ => stepFn β) :=
      WellFounded.fix_eq Ordinal.lt_wf stepBody α
    dsimp only [stepBody] at hfix
    rw [dite_eq_left hα] at hfix
    refine ⟨Classical.choose (stepX_ex α (fun β _ => stepFn β) hα),
      Classical.choose_spec (stepX_ex α (fun β _ => stepFn β) hα), ?_⟩
    rw [hfix]
    exact Classical.choose_spec (stepU_ex α (fun β _ => stepFn β) hα)
  choose x_step hx_not_prev hx_cov_S using fun α : Set.Iio omega1 => stepFn_eq α.1 α.2
  let F_step : Set.Iio omega1 → Finset HC := fun α =>
    (stepFn α.1).biUnion fun p => p.1.1.filter (fun z => z ∉ HCData.toSet (x_step α).1)
  have hdisj_self : ∀ α : Set.Iio omega1,
      Disjoint (HCData.toSet (x_step α).1) (F_step α : Set HC) := by
    intro α
    rw [Set.disjoint_left]
    intro a ha_x ha_F
    simp only [F_step, Finset.coe_biUnion, Finset.mem_coe, mem_iUnion, Finset.mem_filter] at ha_F
    rcases ha_F with ⟨p, _, _, ha_not⟩
    exact ha_not ha_x
  have hmeet_lt : ∀ α β : Set.Iio omega1, α.1 < β.1 →
      (HCData.toSet (x_step β).1 ∩ (F_step α : Set HC)).Nonempty := by
    intro α β hαβ
    obtain ⟨z, hz_eq⟩ := HCData.subset_exists (x_step α).1
      (HCData.toSet (x_step α).1 ∩ HCData.toSet (x_step β).1) inter_subset_left
    have hz_sub : HCData.toSet z ⊆ HCData.toSet (x_step α).1 := by
      rw [hz_eq]; exact inter_subset_left
    have hz_cov := hx_cov_S α hz_sub
    rw [mem_iUnion₂] at hz_cov
    rcases hz_cov with ⟨p, hp_mem, hzp⟩
    have hnot_β : (x_step β).1 ∉ basicClopen p.1.1 p.1.2 := by
      apply hx_not_prev β
      exact mem_iUnion.mpr ⟨⟨α.1, hαβ⟩, hp_mem⟩
    have hp2_β : ∀ a ∈ p.1.2, a ∈ HCData.toSet (x_step β).1 := by
      intro a ha
      have haz : a ∈ HCData.toSet z := hzp.2 a ha
      rw [hz_eq] at haz
      exact haz.2
    have hnot_p1 : ¬ ∀ a ∈ p.1.1, a ∉ HCData.toSet (x_step β).1 := by
      intro h
      exact hnot_β ⟨h, hp2_β⟩
    push Not at hnot_p1
    rcases hnot_p1 with ⟨a, ha_p1, ha_β⟩
    have ha_not_α : a ∉ HCData.toSet (x_step α).1 := by
      intro ha_α
      have ha_z : a ∈ HCData.toSet z := by rw [hz_eq]; exact ⟨ha_α, ha_β⟩
      exact hzp.1 a ha_p1 ha_z
    refine ⟨a, ha_β, ?_⟩
    simp only [F_step, Finset.coe_biUnion, Finset.mem_coe, mem_iUnion, Finset.mem_filter]
    exact ⟨p, hp_mem, ha_p1, ha_not_α⟩
  have hF_inj : Function.Injective F_step := by
    intro α β h
    by_contra hne
    rcases lt_trichotomy α.1 β.1 with hlt | heq | hgt
    · obtain ⟨a, ha_β, ha_F⟩ := hmeet_lt α β hlt
      rw [h] at ha_F
      exact (Set.disjoint_left.mp (hdisj_self β)) ha_β ha_F
    · exact hne (Subtype.ext heq)
    · obtain ⟨a, ha_α, ha_F⟩ := hmeet_lt β α hgt
      rw [← h] at ha_F
      exact (Set.disjoint_left.mp (hdisj_self α)) ha_α ha_F
  obtain ⟨J, hJ_unc, R, hR⟩ := delta_system F_step
  let J' : Set (Set.Iio omega1) := J \ {α | F_step α = R}
  have hJ'_unc : ¬ J'.Countable := by
    intro hJ'c
    apply hJ_unc
    have hsub_singleton : ({α : Set.Iio omega1 | F_step α = R}).Subsingleton :=
      fun a ha b hb => hF_inj (ha.trans hb.symm)
    exact (hJ'c.union hsub_singleton.countable).mono (fun α hα => by
      by_cases h : F_step α = R
      · exact Or.inr h
      · exact Or.inl ⟨hα, h⟩)
  let G : Set (Finset HC) := (fun α => F_step α \ R) '' J'
  have hG_inj : Set.InjOn (fun α => F_step α \ R) J' := by
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have h1 : F_step a \ R = (F_step a \ R) ∩ (F_step b \ R) := by
      rw [← hab, Finset.inter_self]
    have h2 : (F_step a \ R) ∩ (F_step b \ R) = ∅ := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hza, hzR⟩, ⟨hzb, _⟩⟩
      have hz_inter : z ∈ F_step a ∩ F_step b := Finset.mem_inter.mpr ⟨hza, hzb⟩
      rw [hR a ha.1 b hb.1 hne] at hz_inter
      exact hzR hz_inter
    have h_emp : F_step a \ R = ∅ := h1.trans h2
    have hR_sub : R ⊆ F_step a := by
      rw [← hR a ha.1 b hb.1 hne]
      exact Finset.inter_subset_left
    have ha_eq : F_step a = R := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h_emp) hR_sub
    exact ha.2 ha_eq
  have hG_unc : ¬ G.Countable := by
    intro hGc
    apply hJ'_unc
    have : Countable G := hGc
    have hinj : Function.Injective (fun a : J' => (⟨F_step a.1 \ R, mem_image_of_mem _ a.2⟩ : G)) := by
      intro a b hab
      exact Subtype.ext (hG_inj a.2 b.2 (congr_arg Subtype.val hab))
    exact hinj.countable
  have hG_disj : G.PairwiseDisjoint (fun s : Finset HC => (s : Set HC)) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    have hab : a ≠ b := fun h => hne (by rw [h])
    dsimp only [Function.onFun]
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro z hza hzb
    simp only [Finset.mem_sdiff] at hza hzb
    have hz_inter : z ∈ F_step a ∩ F_step b := Finset.mem_inter.mpr ⟨hza.1, hzb.1⟩
    rw [hR a ha.1 b hb.1 hab] at hz_inter
    exact hza.2 hz_inter
  obtain ⟨G', hG'G, hG'c, hG'_spec⟩ := hcrit G hG_unc hG_disj
  let K : Set (Set.Iio omega1) := J' ∩ (fun α => F_step α \ R) ⁻¹' G'
  have hK_count : K.Countable := by
    have : Countable G' := hG'c
    have hinj : Function.Injective (fun a : K => (⟨F_step a.1 \ R, a.2.2⟩ : G')) := by
      intro a b hab
      exact Subtype.ext (hG_inj a.2.1 b.2.1 (congr_arg Subtype.val hab))
    exact hinj.countable
  obtain ⟨γ, hγ⟩ := iSup_lt_omega1 hK_count
  have h_le_γ_count : ({β : Set.Iio omega1 | β.1 < γ.1}).Countable := by
    have hI : (Set.Iio γ.1).Countable := countable_Iio_of_lt_omega1 γ.2
    have : ({β : Set.Iio omega1 | β.1 < γ.1}) = Subtype.val ⁻¹' Set.Iio γ.1 := rfl
    rw [this]
    exact hI.preimage Subtype.val_injective
  have hβ_ex : ∃ β ∈ J, γ.1 ≤ β.1 := by
    by_contra h
    push Not at h
    exact hJ_unc (h_le_γ_count.mono h)
  obtain ⟨β, hβJ, hγβ⟩ := hβ_ex
  have hR_sub_β : R ⊆ F_step β := by
    have h_not_sub : ¬ J ⊆ {β} := fun h => hJ_unc (Set.countable_singleton β |>.mono h)
    rw [Set.not_subset] at h_not_sub
    obtain ⟨δ, hδJ, hδne⟩ := h_not_sub
    rw [← hR β hβJ δ hδJ (Ne.symm hδne)]
    exact Finset.inter_subset_left
  have hdisj_R : Disjoint (HCData.toSet (x_step β).1) (R : Set HC) :=
    (hdisj_self β).mono_right (Finset.coe_subset.mpr hR_sub_β)
  obtain ⟨s, hsG', hs_disj⟩ := hG'_spec (x_step β).1 (x_step β).2
  obtain ⟨α, hαJ', rfl⟩ := hG'G hsG'
  have hαK : α ∈ K := ⟨hαJ', hsG'⟩
  have hαβ : α.1 < β.1 := (hγ α hαK).trans_le hγβ
  obtain ⟨a, ha_β, ha_F⟩ := hmeet_lt α β hαβ
  by_cases haR : a ∈ R
  · exact (Set.disjoint_left.mp hdisj_R) ha_β haR
  · exact (Set.disjoint_left.mp hs_disj) ha_β (Finset.mem_sdiff.mpr ⟨ha_F, haR⟩)

end Criterion

section Tuples

private structure TupleStep {HC : Type*} [HCData HC] (n : ℕ) (T : Set (Fin n → HC)) where
  C : Set HC
  chosen : Set (Fin n → HC)
  C_count : C.Countable
  chosen_count : chosen.Countable
  chosen_sub : chosen ⊆ T

private noncomputable def tupleNext {HC : Type*} [HCData HC] {n : ℕ} {T : Set (Fin n → HC)}
    (st : TupleStep n T) : TupleStep n T := by
  classical
  let Idx := Σ (a : {a : Finset HC // (a : Set HC) ⊆ st.C}), (Fin n → Finset a.1)
  let P (p : Idx) : Prop :=
    ∃ t ∈ T \ st.chosen, ∀ i,
      HCData.toSet (t i) ∩ (p.1.1 : Set HC) = (Subtype.val '' (p.2 i : Set p.1.1))
  let new_chosen : Set (Fin n → HC) :=
    {t | ∃ p : {p : Idx // P p}, t = Classical.choose p.2}
  have hA_count : Countable {a : Finset HC // (a : Set HC) ⊆ st.C} := by
    have : Countable st.C := st.C_count
    let embed : {a : Finset HC // (a : Set HC) ⊆ st.C} → Finset st.C := fun a =>
      a.1.subtype (· ∈ st.C)
    refine Function.Injective.countable (f := embed) ?_
    intro a b hab
    apply Subtype.ext
    ext x
    constructor
    · intro hxa
      have hxC : x ∈ st.C := a.2 hxa
      have h1 : (⟨x, hxC⟩ : st.C) ∈ embed a := Finset.mem_subtype.mpr hxa
      rw [hab, Finset.mem_subtype] at h1
      exact h1
    · intro hxb
      have hxC : x ∈ st.C := b.2 hxb
      have h1 : (⟨x, hxC⟩ : st.C) ∈ embed b := Finset.mem_subtype.mpr hxb
      rw [← hab, Finset.mem_subtype] at h1
      exact h1
  have hIdx_count : Countable Idx := inferInstance
  have hnew_chosen_count : new_chosen.Countable := by
    have : Countable {p : Idx // P p} := inferInstance
    have h_eq : new_chosen = Set.range (fun p : {p : Idx // P p} => Classical.choose p.2) := by
      ext t
      simp only [new_chosen, mem_ofPred_eq, mem_range, Subtype.exists]
      exact exists_congr fun p => exists_congr fun _ => eq_comm
    rw [h_eq]
    exact Set.countable_range _
  have hnew_chosen_sub : new_chosen ⊆ T := by
    rintro t ⟨p, rfl⟩
    exact (Classical.choose_spec p.2).1.1
  let new_C : Set HC := st.C ∪ ⋃ t ∈ new_chosen, ⋃ i : Fin n, HCData.toSet (t i)
  have hnew_C_count : new_C.Countable := by
    refine st.C_count.union (hnew_chosen_count.biUnion fun t _ => ?_)
    exact Set.countable_iUnion fun i => HCData.toSet_countable (t i)
  exact ⟨new_C, st.chosen ∪ new_chosen, hnew_C_count, st.chosen_count.union hnew_chosen_count,
    union_subset st.chosen_sub hnew_chosen_sub⟩

theorem lem_tuples {HC : Type*} [HCData HC] (n : ℕ) (_hn : 0 < n)
    (X : Fin n → Set HC)
    (hsub : ∀ i x, x ∈ X i → ∀ y : HC, HCData.toSet y ⊆ HCData.toSet x → y ∈ X i)
    (T : Set (Fin n → HC)) (hT_sub : T ⊆ Set.pi Set.univ (fun i => X i))
    (hT_unc : ¬ T.Countable) :
    ∃ t : ℕ → (Fin n → HC), Function.Injective t ∧ (∀ k, t k ∈ T) ∧
      ∃ y ∈ Set.pi Set.univ (fun i => X i), Tendsto t atTop (𝓝 y) := by
  classical
  let init : TupleStep n T := ⟨∅, ∅, countable_empty, countable_empty, empty_subset T⟩
  let seq : ℕ → TupleStep n T := Nat.rec init (fun _ st => tupleNext st)
  have hC_mono : Monotone (fun k => (seq k).C) := by
    apply monotone_nat_of_le_succ
    intro k
    exact subset_union_left
  have hchosen_mono : Monotone (fun k => (seq k).chosen) := by
    apply monotone_nat_of_le_succ
    intro k
    exact subset_union_left
  let C_all : Set HC := ⋃ k : ℕ, (seq k).C
  let chosen_all : Set (Fin n → HC) := ⋃ k : ℕ, (seq k).chosen
  have hC_all_count : C_all.Countable := Set.countable_iUnion fun k => (seq k).C_count
  have hchosen_all_count : chosen_all.Countable := Set.countable_iUnion fun k => (seq k).chosen_count
  have h_not_all : ∃ t_lim ∈ T, t_lim ∉ chosen_all := by
    by_contra h
    push Not at h
    exact hT_unc (hchosen_all_count.mono h)
  obtain ⟨t_lim, ht_lim_T, ht_lim_not⟩ := h_not_all
  have hb_ex : ∃ b : ℕ → Finset HC, Monotone b ∧ (∀ k, (b k : Set HC) ⊆ C_all) ∧
      C_all ⊆ ⋃ k : ℕ, (b k : Set HC) := by
    by_cases hne : C_all.Nonempty
    · obtain ⟨e, he⟩ := hC_all_count.exists_eq_range hne
      refine ⟨fun k => (Finset.range k).image e, ?_, ?_, ?_⟩
      · intro j k hjk x hx
        simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
        rcases hx with ⟨m, hm, rfl⟩
        exact ⟨m, hm.trans_le hjk, rfl⟩
      · intro k x hx
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx
        rcases hx with ⟨m, _, rfl⟩
        rw [he]
        exact mem_range_self m
      · intro x hx
        rw [he] at hx
        rcases hx with ⟨m, rfl⟩
        simp only [mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
        exact ⟨m + 1, m, Nat.lt_succ_self m, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨fun _ => ∅, fun _ _ _ => le_rfl, fun _ => by simp, ?_⟩
      rw [hne]; exact empty_subset _
  obtain ⟨b, hb_mono, hb_sub, hb_cov⟩ := hb_ex
  have hex_step : ∀ k, ∃ m, (b k : Set HC) ⊆ (seq m).C := by
    intro k
    have hsub_union : (b k : Set HC) ⊆ ⋃ m : ℕ, (seq m).C := hb_sub k
    have : ∀ x ∈ b k, ∃ m, x ∈ (seq m).C := fun x hx => mem_iUnion.mp (hsub_union hx)
    choose m_of hm_of using this
    let M := (b k).attach.sup fun x => m_of x.1 x.2
    refine ⟨M, fun x hx => ?_⟩
    exact hC_mono (Finset.le_sup (f := fun y : {x // x ∈ b k} => m_of y.1 y.2)
      (Finset.mem_attach _ ⟨x, hx⟩)) (hm_of x hx)
  let m : ℕ → ℕ := Nat.rec (Classical.choose (hex_step 0))
    (fun k mk => max (mk + 1) (Classical.choose (hex_step (k + 1))))
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self (m k)).trans_le (le_max_left _ _)
  have hm_sub : ∀ k, (b k : Set HC) ⊆ (seq (m k)).C := by
    intro k
    cases k with
    | zero => exact Classical.choose_spec (hex_step 0)
    | succ k =>
      exact (Classical.choose_spec (hex_step (k + 1))).trans (hC_mono (le_max_right _ _))
  have ht_k_ex : ∀ k, ∃ t ∈ (seq (m k + 1)).chosen \ (seq (m k)).chosen,
      (∀ i, HCData.toSet (t i) ∩ (b k : Set HC) = HCData.toSet (t_lim i) ∩ (b k : Set HC)) ∧
      (∀ i, HCData.toSet (t i) ⊆ (seq (m k + 1)).C) := by
    intro k
    let a : {a : Finset HC // (a : Set HC) ⊆ (seq (m k)).C} := ⟨b k, hm_sub k⟩
    let f : Fin n → Finset a.1 := fun i =>
      a.1.attach.filter (fun z => z.1 ∈ HCData.toSet (t_lim i))
    let p : Σ (a : {a : Finset HC // (a : Set HC) ⊆ (seq (m k)).C}), (Fin n → Finset a.1) :=
      ⟨a, f⟩
    have hp : ∃ t ∈ T \ (seq (m k)).chosen, ∀ i,
        HCData.toSet (t i) ∩ (p.1.1 : Set HC) = (Subtype.val '' (p.2 i : Set p.1.1)) := by
      refine ⟨t_lim, ⟨ht_lim_T, fun h => ht_lim_not (mem_iUnion.mpr ⟨m k, h⟩)⟩, fun i => ?_⟩
      ext z
      simp only [mem_inter_iff, Finset.mem_coe, mem_image, Subtype.exists, f, p, a]
      constructor
      · rintro ⟨hz_t, hz_b⟩
        refine ⟨z, hz_b, ?_, rfl⟩
        simp [Finset.mem_filter, hz_t]
      · rintro ⟨z, hz_b, hz_f, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hz_f
        exact ⟨hz_f, hz_b⟩
    let t_ch := Classical.choose hp
    have ht_spec := Classical.choose_spec hp
    have ht_in_new : t_ch ∈ (seq (m k + 1)).chosen := by
      change t_ch ∈ (tupleNext (seq (m k))).chosen
      exact Or.inr ⟨⟨p, hp⟩, rfl⟩
    refine ⟨t_ch, ⟨ht_in_new, ht_spec.1.2⟩, fun i => ?_, fun i z hz => ?_⟩
    · rw [ht_spec.2 i]
      ext z
      simp only [mem_inter_iff, Finset.mem_coe, mem_image, Subtype.exists, f, p, a]
      constructor
      · rintro ⟨z, hz_b, hz_f, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hz_f
        exact ⟨hz_f, hz_b⟩
      · rintro ⟨hz_t, hz_b⟩
        refine ⟨z, hz_b, ?_, rfl⟩
        simp [Finset.mem_filter, hz_t]
    · change z ∈ (tupleNext (seq (m k))).C
      exact Or.inr (mem_iUnion₂.mpr ⟨t_ch, ⟨⟨p, hp⟩, rfl⟩, mem_iUnion.mpr ⟨i, hz⟩⟩)
  choose t ht_mem ht_agree ht_C using ht_k_ex
  have ht_inj : Function.Injective t := by
    intro j k hjk
    by_contra hne
    rcases lt_trichotomy j k with hlt | heq | hgt
    · have hmj_le : m j + 1 ≤ m k := hm_strict hlt
      have ht_j_in : t j ∈ (seq (m k)).chosen := hchosen_mono hmj_le (ht_mem j).1
      rw [hjk] at ht_j_in
      exact (ht_mem k).2 ht_j_in
    · exact hne heq
    · have hmk_le : m k + 1 ≤ m j := hm_strict hgt
      have ht_k_in : t k ∈ (seq (m j)).chosen := hchosen_mono hmk_le (ht_mem k).1
      rw [← hjk] at ht_k_in
      exact (ht_mem j).2 ht_k_in
  have ht_T : ∀ k, t k ∈ T := fun k => (seq (m k + 1)).chosen_sub (ht_mem k).1
  let y : Fin n → HC := fun i =>
    Classical.choose (HCData.subset_exists (t_lim i) (HCData.toSet (t_lim i) ∩ C_all) inter_subset_left)
  have hy_eq : ∀ i, HCData.toSet (y i) = HCData.toSet (t_lim i) ∩ C_all := fun i =>
    Classical.choose_spec (HCData.subset_exists (t_lim i) (HCData.toSet (t_lim i) ∩ C_all) inter_subset_left)
  have hy_mem : y ∈ Set.pi Set.univ (fun i => X i) := by
    intro i _
    refine hsub i (t_lim i) (hT_sub ht_lim_T i (mem_univ i)) (y i) ?_
    rw [hy_eq i]
    exact inter_subset_left
  refine ⟨t, ht_inj, ht_T, y, hy_mem, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_hc_iff]
  intro z
  by_cases hzC : z ∈ C_all
  · have hz_cov := hb_cov hzC
    rw [mem_iUnion] at hz_cov
    rcases hz_cov with ⟨k0, hk0⟩
    rw [eventually_atTop]
    refine ⟨k0, fun k hk => ?_⟩
    have hzk : z ∈ (b k : Set HC) := hb_mono hk hk0
    have h_eq := congr_arg (fun s => z ∈ s) (ht_agree k i)
    simp only [mem_inter_iff, hzk, and_true] at h_eq
    rw [h_eq, hy_eq i, mem_inter_iff]
    simp [hzC]
  · refine Eventually.of_forall fun k => ?_
    have hz_not_tk : z ∉ HCData.toSet (t k i) := fun h =>
      hzC (mem_iUnion.mpr ⟨m k + 1, ht_C k i h⟩)
    have hz_not_y : z ∉ HCData.toSet (y i) := by
      rw [hy_eq i]; exact fun h => hzC h.2
    simp [hz_not_tk, hz_not_y]

end Tuples

section CDAndL

def CD {HC : Type*} [HCData HC] (X : Set HC) : Set HC :=
  {c : HC | HCData.toSet c ⊆ X ∧
    IsClosed ((Subtype.val ⁻¹' HCData.toSet c) : Set X) ∧
    IsDiscrete ((Subtype.val ⁻¹' HCData.toSet c) : Set X)}

lemma CD_sub {HC : Type*} [HCData HC] {X : Set HC} :
    ∀ c ∈ CD X, ∀ y : HC, HCData.toSet y ⊆ HCData.toSet c → y ∈ CD X := by
  rintro c ⟨hcX, hc_closed, hc_disc⟩ y hyc
  exact ⟨hyc.trans hcX,
    isClosed_subset_of_isClosed_isDiscrete hc_closed hc_disc (preimage_mono hyc),
    hc_disc.mono (preimage_mono hyc)⟩

lemma exists_seq_in_family_for_CD {HC : Type*} [HCData HC]
    (X : Set HC) (hsub : ∀ x ∈ X, ∀ y : HC, HCData.toSet y ⊆ HCData.toSet x → y ∈ X)
    (F : Set (Finset HC)) (hF_unc : ¬ F.Countable)
    (hF_disj : F.PairwiseDisjoint (fun s : Finset HC => (s : Set HC))) :
    ∃ g : ℕ → Finset HC, (∀ k, g k ∈ F) ∧
      ∃ (n : ℕ) (y : Fin n → HC), (∀ i, y i ∈ X) ∧
        ∀ (Y : Set HC), Y ⊆ X → (∀ i, y i ∈ Y) → ∀ c ∈ CD Y,
          ∃ k, Disjoint (HCData.toSet c) (g k : Set HC) := by
  classical
  by_cases h_emp : ∃ s ∈ F, Disjoint (s : Set HC) X
  · obtain ⟨s, hsF, hs_disj⟩ := h_emp
    refine ⟨fun _ => s, fun _ => hsF, 0, Fin.elim0, fun i => i.elim0, fun Y hYX _ c hcY => ?_⟩
    exact ⟨0, (hs_disj.symm.mono_left (hcY.1.trans hYX))⟩
  · push Not at h_emp
    have h_inter_ne : ∀ s ∈ F, ((s : Set HC) ∩ X).Nonempty := by
      intro s hs
      have hnd := h_emp s hs
      rwa [Set.not_disjoint_iff_nonempty_inter] at hnd
    let filt : Finset HC → Finset HC := fun s => s.filter (· ∈ X)
    have hfilt_inj : Set.InjOn filt F := by
      intro s1 hs1 s2 hs2 heq
      by_contra hne
      have hne_inter : (filt s1 : Set HC).Nonempty := by
        obtain ⟨a, has1, haX⟩ := h_inter_ne s1 hs1
        exact ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨has1, haX⟩)⟩
      obtain ⟨a, ha⟩ := hne_inter
      have ha1 : a ∈ s1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
      have ha2 : a ∈ s2 := by
        rw [heq] at ha
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
      exact (Set.disjoint_left.mp (hF_disj hs1 hs2 hne)) ha1 ha2
    let F_X : Set (Finset HC) := filt '' F
    have hFX_unc : ¬ F_X.Countable := by
      intro h
      apply hF_unc
      have : Countable F_X := h
      have hinj : Function.Injective (fun s : F => (⟨filt s.1, mem_image_of_mem _ s.2⟩ : F_X)) := by
        intro a b hab
        exact Subtype.ext (hfilt_inj a.2 b.2 (congr_arg Subtype.val hab))
      exact hinj.countable
    have hFX_disj : F_X.PairwiseDisjoint (fun s : Finset HC => (s : Set HC)) := by
      rintro _ ⟨s1, hs1, rfl⟩ _ ⟨s2, hs2, rfl⟩ hne
      have hs_ne : s1 ≠ s2 := fun h => hne (by rw [h])
      exact (hF_disj hs1 hs2 hs_ne).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hFX_union : F_X = ⋃ n : ℕ, {s ∈ F_X | s.card = n} := by
      ext s
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hs => ⟨s.card, hs, rfl⟩, fun ⟨_, hs, _⟩ => hs⟩
    have hn_ex : ∃ n : ℕ, ¬ ({s ∈ F_X | s.card = n}).Countable := by
      by_contra h
      push Not at h
      exact hFX_unc (hFX_union ▸ Set.countable_iUnion h)
    obtain ⟨n, hn_unc⟩ := hn_ex
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      apply hn_unc
      have hsub_emp : {s ∈ F_X | s.card = n} ⊆ {∅} := by
        intro s hs
        rw [mem_singleton_iff, ← Finset.card_eq_zero, ← hn0]
        exact hs.2
      exact (Set.countable_singleton ∅).mono hsub_emp
    let F_n : Set (Finset HC) := {s ∈ F_X | s.card = n}
    let enum : ∀ s : Finset HC, s.card = n → (Fin n → HC) := fun s hs i =>
      (s.equivFin.symm (Fin.cast hs.symm i)).1
    have henum_range : ∀ s (hs : s.card = n), Set.range (enum s hs) = (s : Set HC) := by
      intro s hs
      ext x
      simp only [enum, mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm (Fin.cast hs.symm i)).2
      · intro hxs
        refine ⟨Fin.cast hs (s.equivFin ⟨x, hxs⟩), ?_⟩
        simp
    have henum_mem : ∀ s ∈ F_n, ∀ (hs : s.card = n) i, enum s hs i ∈ X := by
      rintro s ⟨⟨g, _, rfl⟩, _⟩ hs i
      have hmem : enum (filt g) hs i ∈ (filt g : Set HC) := by
        rw [← henum_range (filt g) hs]
        exact mem_range_self i
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
    let T : Set (Fin n → HC) := {t | ∃ s ∈ F_n, ∃ hs : s.card = n, t = enum s hs}
    have hT_sub : T ⊆ Set.pi Set.univ (fun _ => X) := by
      rintro t ⟨s, hsF, hs, rfl⟩ i _
      exact henum_mem s hsF hs i
    have hT_unc : ¬ T.Countable := by
      intro hTc
      apply hn_unc
      let toT : F_n → T := fun s => ⟨enum s.1 s.2.2, s.1, s.2, s.2.2, rfl⟩
      have htoT_inj : Function.Injective toT := by
        rintro ⟨s1, hs1⟩ ⟨s2, hs2⟩ heq
        apply Subtype.ext
        have heq' : enum s1 hs1.2 = enum s2 hs2.2 := congr_arg Subtype.val heq
        have hr : (s1 : Set HC) = (s2 : Set HC) := by
          rw [← henum_range s1 hs1.2, ← henum_range s2 hs2.2, heq']
        exact Finset.coe_injective hr
      have : Countable T := hTc
      exact htoT_inj.countable
    obtain ⟨t, ht_inj, ht_T, y, hy_mem, ht_tend⟩ :=
      lem_tuples n hn_pos (fun _ => X) (fun _ => hsub) T hT_sub hT_unc
    have hs_ex : ∀ k, ∃ s ∈ F_n, ∃ hs : s.card = n, t k = enum s hs := fun k => ht_T k
    choose s_k hs_k_mem hs_k_card ht_k_eq using hs_ex
    have hg_ex : ∀ k, ∃ g ∈ F, filt g = s_k k := fun k => (hs_k_mem k).1
    choose g hg_F hg_filt using hg_ex
    refine ⟨g, hg_F, n, y, fun i => hy_mem i (mem_univ i), fun Y hYX hyY c hcY => ?_⟩
    by_contra h_all_meet
    push Not at h_all_meet
    have h_meet_sk : ∀ k, ∃ i : Fin n, t k i ∈ HCData.toSet c := by
      intro k
      obtain ⟨a, ha_c, ha_gk⟩ := Set.not_disjoint_iff.mp (h_all_meet k)
      have haX : a ∈ X := hYX (hcY.1 ha_c)
      have ha_sk : a ∈ (s_k k : Set HC) := by
        rw [← hg_filt k]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨ha_gk, haX⟩)
      rw [← henum_range (s_k k) (hs_k_card k), ← ht_k_eq k] at ha_sk
      rcases ha_sk with ⟨i, rfl⟩
      exact ⟨i, ha_c⟩
    choose idx hidx using h_meet_sk
    have hinf_i : ∃ i : Fin n, Set.Infinite {k : ℕ | idx k = i} := by
      by_contra h
      push Not at h
      have hfin : (Set.univ : Set ℕ).Finite := by
        have : (Set.univ : Set ℕ) = ⋃ i : Fin n, {k : ℕ | idx k = i} := by
          ext k; simp
        rw [this]
        exact Set.finite_iUnion h
      exact Set.infinite_univ hfin
    obtain ⟨i, hi_inf⟩ := hinf_i
    let k_seq : ℕ → ℕ := Nat.nth (fun k => idx k = i)
    have hk_strict : StrictMono k_seq := Nat.nth_strictMono hi_inf
    have hk_mem : ∀ m, idx (k_seq m) = i := Nat.nth_mem_of_infinite hi_inf
    let u : ℕ → Y := fun m => ⟨t (k_seq m) i, hcY.1 (hk_mem m ▸ hidx (k_seq m))⟩
    have hu_mem : ∀ m, u m ∈ (Subtype.val ⁻¹' HCData.toSet c : Set Y) :=
      fun m => show t (k_seq m) i ∈ HCData.toSet c from hk_mem m ▸ hidx (k_seq m)
    have hu_inj : Function.Injective u := by
      intro m1 m2 hm
      by_contra hne
      have hk_ne : k_seq m1 ≠ k_seq m2 := hk_strict.injective.ne hne
      have hs_ne : s_k (k_seq m1) ≠ s_k (k_seq m2) := by
        intro h_eq
        have h1 : t (k_seq m1) ∈ T := ht_T (k_seq m1)
        have h2 : t (k_seq m2) ∈ T := ht_T (k_seq m2)
        have hm1 : t (k_seq m1) i ∈ (s_k (k_seq m1) : Set HC) := by
          rw [← henum_range (s_k (k_seq m1)) (hs_k_card (k_seq m1)), ← ht_k_eq (k_seq m1)]
          exact mem_range_self i
        have hm2 : t (k_seq m2) i ∈ (s_k (k_seq m2) : Set HC) := by
          rw [← henum_range (s_k (k_seq m2)) (hs_k_card (k_seq m2)), ← ht_k_eq (k_seq m2)]
          exact mem_range_self i
        have h_val : t (k_seq m1) i = t (k_seq m2) i := congr_arg Subtype.val hm
        rw [← h_val] at hm2
        rw [h_eq] at hm1
        -- Wait: s_k (k_seq m1) = s_k (k_seq m2) implies enum s_k ... = enum s_k ...?
        -- Actually if s_k (k_seq m1) = s_k (k_seq m2), since hs_k_card is the same n, enum s_k is the same!
        have ht_eq : t (k_seq m1) = t (k_seq m2) := by
          rw [ht_k_eq (k_seq m1), ht_k_eq (k_seq m2)]
          generalize hs_k_card (k_seq m1) = c1
          generalize hs_k_card (k_seq m2) = c2
          generalize s_k (k_seq m1) = s1 at c1 h_eq
          subst h_eq
          rfl
        exact hk_ne (ht_inj ht_eq)
      have hdisj_s : Disjoint (s_k (k_seq m1) : Set HC) (s_k (k_seq m2) : Set HC) :=
        hFX_disj (hs_k_mem (k_seq m1)).1 (hs_k_mem (k_seq m2)).1 hs_ne
      have hm1 : t (k_seq m1) i ∈ (s_k (k_seq m1) : Set HC) := by
        rw [← henum_range (s_k (k_seq m1)) (hs_k_card (k_seq m1)), ← ht_k_eq (k_seq m1)]
        exact mem_range_self i
      have hm2 : t (k_seq m2) i ∈ (s_k (k_seq m2) : Set HC) := by
        rw [← henum_range (s_k (k_seq m2)) (hs_k_card (k_seq m2)), ← ht_k_eq (k_seq m2)]
        exact mem_range_self i
      have h_val : t (k_seq m1) i = t (k_seq m2) i := congr_arg Subtype.val hm
      rw [← h_val] at hm2
      exact (Set.disjoint_left.mp hdisj_s) hm1 hm2
    have hu_tend : Tendsto u atTop (𝓝 (⟨y i, hyY i⟩ : Y)) := by
      rw [tendsto_subtype_rng]
      exact ((continuous_apply i).continuousAt.tendsto.comp ht_tend).comp hk_strict.tendsto_atTop
    exact not_tendsto_of_isClosed_isDiscrete hcY.2.1 hcY.2.2 hu_inj hu_mem hu_tend

open Classical in
theorem lem_cd {HC : Type*} [HCData HC]
    (delta_system : ∀ (F : Set.Iio omega1 → Finset HC),
      ∃ J : Set (Set.Iio omega1), ¬ J.Countable ∧
        ∃ R : Finset HC, ∀ a ∈ J, ∀ b ∈ J, a ≠ b → F a ∩ F b = R)
    (X : Set HC) (hsub : ∀ x ∈ X, ∀ y : HC, HCData.toSet y ⊆ HCData.toSet x → y ∈ X) :
    LindelofSpace (CD X) := by
  refine lem_criterion delta_system (CD X) CD_sub fun F hF_unc hF_disj => ?_
  obtain ⟨g, hg_F, _, y, hy_X, hg_spec⟩ := exists_seq_in_family_for_CD X hsub F hF_unc hF_disj
  refine ⟨Set.range g, Set.range_subset_iff.mpr hg_F, Set.countable_range g, fun c hc => ?_⟩
  obtain ⟨k, hk⟩ := hg_spec X Subset.rfl hy_X c hc
  exact ⟨g k, mem_range_self k, hk⟩

noncomputable def L {HC : Type*} [HCData HC] : Ordinal.{0} → Set HC :=
  Ordinal.lt_wf.fix fun α rec => ⋃ β : Set.Iio α, CD (rec β.1 β.2)

lemma L_eq {HC : Type*} [HCData HC] (α : Ordinal.{0}) :
    (L α : Set HC) = ⋃ β : Set.Iio α, CD (L β.1) :=
  WellFounded.fix_eq Ordinal.lt_wf (fun α rec => ⋃ β : Set.Iio α, CD (rec β.1 β.2)) α

lemma L_mono {HC : Type*} [HCData HC] {α β : Ordinal.{0}} (h : α ≤ β) :
    (L α : Set HC) ⊆ L β := by
  intro x hx
  rw [L_eq] at hx ⊢
  rw [mem_iUnion] at hx ⊢
  rcases hx with ⟨⟨γ, hγ⟩, hxγ⟩
  exact ⟨⟨γ, hγ.trans_le h⟩, hxγ⟩

lemma L_sub {HC : Type*} [HCData HC] (α : Ordinal.{0}) :
    ∀ x ∈ (L α : Set HC), ∀ y : HC, HCData.toSet y ⊆ HCData.toSet x → y ∈ L α := by
  intro x hx y hyx
  rw [L_eq] at hx ⊢
  rw [mem_iUnion] at hx ⊢
  rcases hx with ⟨β, hxβ⟩
  exact ⟨β, CD_sub x hxβ y hyx⟩

lemma lindelofSpace_iUnion_of_countable {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Countable ι] (S : ι → Set X) (hS : ∀ i, LindelofSpace (S i)) :
    LindelofSpace (⋃ i, S i : Set X) := by
  refine ⟨isLindelof_iff_countable_subcover.mpr fun {κ} U hU_open hU_cov => ?_⟩
  have h_sub : ∀ i : ι, ∃ t : Set κ, t.Countable ∧
      ∀ x : S i, (⟨x.1, mem_iUnion.mpr ⟨i, x.2⟩⟩ : ⋃ j, S j) ∈ ⋃ k ∈ t, U k := by
    intro i
    let incl : S i → ⋃ j, S j := fun x => ⟨x.1, mem_iUnion.mpr ⟨i, x.2⟩⟩
    have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
    have := hS i
    obtain ⟨t, ht_count, ht_cov⟩ := isLindelof_iff_countable_subcover.mp (hS i).isLindelof_univ
      (fun k => incl ⁻¹' U k) (fun k => (hU_open k).preimage hincl_cont)
      (fun x _ => by
        have hx : incl x ∈ ⋃ k, U k := hU_cov (mem_univ _)
        simpa [mem_iUnion] using hx)
    refine ⟨t, ht_count, fun x => ?_⟩
    have := ht_cov (mem_univ x)
    simpa [mem_iUnion] using this
  choose t ht_count ht_cov using h_sub
  refine ⟨⋃ i, t i, Set.countable_iUnion ht_count, fun x _ => ?_⟩
  rcases x.2 with ⟨S_i, ⟨i, rfl⟩, hxi⟩
  have hx := ht_cov i ⟨x.1, hxi⟩
  rw [mem_iUnion₂] at hx ⊢
  rcases hx with ⟨k, hkt, hxk⟩
  exact ⟨k, mem_iUnion.mpr ⟨i, hkt⟩, hxk⟩

open Classical in
lemma L_lindelof_lt {HC : Type*} [HCData HC]
    (delta_system : ∀ (F : Set.Iio omega1 → Finset HC),
      ∃ J : Set (Set.Iio omega1), ¬ J.Countable ∧
        ∃ R : Finset HC, ∀ a ∈ J, ∀ b ∈ J, a ≠ b → F a ∩ F b = R)
    (α : Ordinal.{0}) (hα : α < omega1) :
    LindelofSpace (L α : Set HC) := by
  rw [L_eq]
  have : Countable (Set.Iio α) := countable_Iio_of_lt_omega1 hα
  exact lindelofSpace_iUnion_of_countable (fun β : Set.Iio α => CD (L β.1))
    (fun β => lem_cd delta_system (L β.1) (L_sub β.1))

open Classical in
theorem L_omega1_lindelof {HC : Type*} [HCData HC]
    (delta_system : ∀ (F : Set.Iio omega1 → Finset HC),
      ∃ J : Set (Set.Iio omega1), ¬ J.Countable ∧
        ∃ R : Finset HC, ∀ a ∈ J, ∀ b ∈ J, a ≠ b → F a ∩ F b = R) :
    LindelofSpace (L omega1 : Set HC) := by
  refine lem_criterion delta_system (L omega1) (L_sub omega1) fun F hF_unc hF_disj => ?_
  obtain ⟨g, hg_F, n, y, hy_L, hg_spec⟩ :=
    exists_seq_in_family_for_CD (L omega1) (L_sub omega1) F hF_unc hF_disj
  have hy_ex : ∀ i : Fin n, ∃ β : Set.Iio omega1, y i ∈ CD (L β.1) := by
    intro i
    have hyi := hy_L i
    rw [L_eq] at hyi
    simpa [mem_iUnion] using hyi
  choose β_of hβ_of using hy_ex
  obtain ⟨α, hα_gt⟩ := iSup_lt_omega1 (Set.countable_range β_of)
  have hy_Lα : ∀ i : Fin n, y i ∈ (L α.1 : Set HC) := by
    intro i
    rw [L_eq]
    exact mem_iUnion.mpr ⟨⟨(β_of i).1, hα_gt (β_of i) (mem_range_self i)⟩, hβ_of i⟩
  have hLα_cov : ∀ x ∈ (L α.1 : Set HC), ∃ s ∈ F, Disjoint (HCData.toSet x) (s : Set HC) := by
    intro x _
    by_contra h_all
    push Not at h_all
    have h_inj_F : ∀ s : F, ∃ a : HC, a ∈ (s.1 : Set HC) ∩ HCData.toSet x := by
      intro s
      have hnd := h_all s.1 s.2
      rw [Set.not_disjoint_iff] at hnd
      obtain ⟨a, ha_x, ha_s⟩ := hnd
      exact ⟨a, ha_s, ha_x⟩
    choose a_of ha_of using h_inj_F
    have hinj : Function.Injective (fun s : F => (⟨a_of s, (ha_of s).2⟩ : HCData.toSet x)) := by
      intro s1 s2 heq
      by_contra hne
      have h1 : a_of s1 ∈ (s1.1 : Set HC) := (ha_of s1).1
      have h2 : a_of s2 ∈ (s2.1 : Set HC) := (ha_of s2).1
      have hval : a_of s1 = a_of s2 := congr_arg Subtype.val heq
      rw [← hval] at h2
      exact (Set.disjoint_left.mp (hF_disj s1.2 s2.2 (fun h => hne (Subtype.ext h)))) h1 h2
    have : Countable (HCData.toSet x) := HCData.toSet_countable x
    exact hF_unc hinj.countable
  have : LindelofSpace (L α.1 : Set HC) := L_lindelof_lt delta_system α.1 α.2
  obtain ⟨F', hF'_count, hF'_cov⟩ :=
    isLindelof_iff_countable_subcover.mp (L_lindelof_lt delta_system α.1 α.2).isLindelof_univ
      (fun s : F => (Subtype.val ⁻¹' basicClopen s.1 ∅ : Set (L α.1)))
      (fun s => (isOpen_basicClopen s.1 ∅).preimage continuous_subtype_val)
      (fun x _ => by
        obtain ⟨s, hsF, hs_disj⟩ := hLα_cov x.1 x.2
        refine mem_iUnion.mpr ⟨⟨s, hsF⟩, ?_⟩
        simp only [mem_preimage, basicClopen, Finset.notMem_empty, false_implies, implies_true,
          and_true]
        exact fun a ha => Set.disjoint_right.mp hs_disj ha)
  let F_sub : Set (Finset HC) := Subtype.val '' F'
  refine ⟨F_sub ∪ Set.range g,
    union_subset (Subtype.coe_image_subset F F') (Set.range_subset_iff.mpr hg_F),
    (hF'_count.image Subtype.val).union (Set.countable_range g), fun x hx => ?_⟩
  by_cases hxα : x ∈ (L α.1 : Set HC)
  · have hcov := hF'_cov (mem_univ ⟨x, hxα⟩)
    rw [mem_iUnion₂] at hcov
    rcases hcov with ⟨s, hsF', hxs⟩
    refine ⟨s.1, Or.inl (mem_image_of_mem Subtype.val hsF'), ?_⟩
    rw [Set.disjoint_right]
    intro a ha
    exact hxs.1 a ha
  · rw [L_eq] at hx
    rw [mem_iUnion] at hx
    rcases hx with ⟨β, hxβ⟩
    have hαβ : α.1 ≤ β.1 := by
      by_contra hlt
      push Not at hlt
      apply hxα
      rw [L_eq]
      exact mem_iUnion.mpr ⟨⟨β.1, hlt⟩, hxβ⟩
    have hLβ_sub : (L β.1 : Set HC) ⊆ L omega1 := L_mono β.2.le
    have hy_Lβ : ∀ i, y i ∈ (L β.1 : Set HC) := fun i => L_mono hαβ (hy_Lα i)
    obtain ⟨k, hk⟩ := hg_spec (L β.1) hLβ_sub hy_Lβ x hxβ
    exact ⟨g k, Or.inr (mem_range_self k), hk⟩

open Classical in
theorem L_omega1_not_isDSpace {HC : Type*} [HCData HC]
    (delta_system : ∀ (F : Set.Iio omega1 → Finset HC),
      ∃ J : Set (Set.Iio omega1), ¬ J.Countable ∧
        ∃ R : Finset HC, ∀ a ∈ J, ∀ b ∈ J, a ≠ b → F a ∩ F b = R) :
    ¬ IsDSpace (L omega1 : Set HC) := by
  have : LindelofSpace (L omega1 : Set HC) := L_omega1_lindelof delta_system
  refine lem_nonD (L omega1) fun c hc_sub hc_count hc_closed hc_disc => ?_
  have hβ_ex : ∀ x : c, ∃ β : Set.Iio omega1, x.1 ∈ CD (L β.1) := by
    intro x
    have hx := hc_sub x.2
    rw [L_eq] at hx
    simpa [mem_iUnion] using hx
  choose β_of hβ_of using hβ_ex
  have : Countable c := hc_count
  obtain ⟨α, hα_gt⟩ := iSup_lt_omega1 (Set.countable_range β_of)
  have hc_sub_α : c ⊆ L α.1 := by
    intro x hx
    rw [L_eq]
    exact mem_iUnion.mpr ⟨⟨(β_of ⟨x, hx⟩).1, hα_gt (β_of ⟨x, hx⟩) (mem_range_self _)⟩,
      hβ_of ⟨x, hx⟩⟩
  obtain ⟨z, hz⟩ := HCData.countable_exists c hc_count
  have hLα_sub : (L α.1 : Set HC) ⊆ L omega1 := L_mono α.2.le
  let incl : (L α.1 : Set HC) → (L omega1 : Set HC) := fun x => ⟨x.1, hLα_sub x.2⟩
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  have hz_closed : IsClosed ((Subtype.val ⁻¹' HCData.toSet z) : Set (L α.1)) := by
    rw [hz]
    exact hc_closed.preimage hincl_cont
  have hz_disc : IsDiscrete ((Subtype.val ⁻¹' HCData.toSet z) : Set (L α.1)) := by
    rw [hz]
    rw [isDiscrete_iff_forall_mem_exists_isOpen] at hc_disc ⊢
    intro x hx
    obtain ⟨U, hU_open, hU_inter⟩ := hc_disc (incl x) hx
    refine ⟨incl ⁻¹' U, hU_open.preimage hincl_cont, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hyU, hyc⟩
      have h_eq : incl y = incl x := by
        have : incl y ∈ U ∩ Subtype.val ⁻¹' c := ⟨hyU, hyc⟩
        rwa [hU_inter, mem_singleton_iff] at this
      exact Subtype.ext (congr_arg (fun z : L omega1 => z.1) h_eq)
    · rintro rfl
      have : incl y ∈ U ∩ Subtype.val ⁻¹' c := by rw [hU_inter]; rfl
      exact this
  have hz_CD : z ∈ CD (L α.1) := ⟨hz ▸ hc_sub_α, hz_closed, hz_disc⟩
  refine ⟨z, ?_, hz⟩
  rw [L_eq]
  exact mem_iUnion.mpr ⟨α, hz_CD⟩

end CDAndL


noncomputable instance : HCData HC where
  toSet x := {y : HC | y ∈ x}
  toSet_injective := by
    intro x y h
    rw [HC.ext]
    intro z
    exact Set.ext_iff.mp h z
  toSet_countable := HC.mem_countable
  mem_irrefl := HC.mem_irrefl
  countable_exists s hs := ⟨HC.mk s hs, by ext y; exact HC.mem_mk⟩

instance : T3Space HC := by
  have : T0Space HC := Topology.IsEmbedding.t0Space ⟨isInducing_hcEmbed, hcEmbed_injective⟩
  have : RegularSpace HC := isInducing_hcEmbed.regularSpace
  infer_instance

theorem delta_system_omega1 (F : Set.Iio omega1 → Finset HC) :
    ∃ J : Set (Set.Iio omega1), ¬ J.Countable ∧
      ∃ R : Finset HC, ∀ a ∈ J, ∀ b ∈ J, a ≠ b →
        @Inter.inter (Finset HC) (@Finset.instInter HC (fun a b => Classical.propDecidable (a = b)))
          (F a) (F b) = R := by
  have hunc : Uncountable (Set.Iio omega1) := by
    rw [← not_countable_iff, Set.countable_coe_iff]
    intro hc
    have hle := hc.le_aleph0
    rw [Cardinal.mk_Iio_ordinal, omega1, Ordinal.card_omega] at hle
    rw [← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_aleph_one hle
  let _ : DecidableEq HC := fun a b => Classical.propDecidable (a = b)
  exact deltaSystem_family F


end Problem336

theorem problem_336_proof :
    ¬ ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → LindelofSpace X → IsDSpace X := by
  intro h
  have hT3 : T3Space (ULift (Problem336.L Problem336.omega1 : Set Problem336.HC)) := inferInstance
  have : LindelofSpace (Problem336.L Problem336.omega1 : Set Problem336.HC) :=
    Problem336.L_omega1_lindelof Problem336.delta_system_omega1
  have hL : LindelofSpace (ULift (Problem336.L Problem336.omega1 : Set Problem336.HC)) :=
    Problem336.lindelofSpace_of_homeomorph Homeomorph.ulift.symm
  have hD := h (ULift (Problem336.L Problem336.omega1 : Set Problem336.HC)) inferInstance hT3 hL
  exact Problem336.not_isDSpace_of_homeomorph Homeomorph.ulift.symm
    (Problem336.L_omega1_not_isDSpace Problem336.delta_system_omega1) hD

end Problem336Internal
