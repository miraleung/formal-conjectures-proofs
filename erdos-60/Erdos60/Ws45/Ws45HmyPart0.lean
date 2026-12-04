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
public import Erdos60.Ws45.Ws45Base

/-!
# HMY Stability Theorem (Part 1): Preliminaries, Max-Degree Reduction, and Section 5.1

Formalizes the preliminary hypergraph/projective-plane lemmas (HMY Section 2),
the reduction of HMY Theorem 3.1 to `Δ(G) = q + 1` (HMY Section 4, Claims 4.1–4.5),
and the initiatory `1`-intersecting hypergraph bound (HMY Section 5.1, Claims 5.1–5.8)
from He–Ma–Yang (arXiv:1912.00986v4).
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

section HmyPrelims

/-- A `(q + 1)`-uniform `1`-intersecting hypergraph on vertex type `V`. -/
def OneIntersecting {V : Type*} [DecidableEq V] (q : ℕ) (H : Finset (Finset V)) : Prop :=
  (∀ h ∈ H, h.card = q + 1) ∧
  (∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → (h1 ∩ h2).card = 1)

/-- Degree of a vertex `x` in a hypergraph `H`. -/
def hypDeg {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (x : V) : ℕ :=
  (H.filter fun h => x ∈ h).card

lemma hypDeg_le_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {H : Finset (Finset V)} (hH : OneIntersecting q H)
    (hV : Fintype.card V = q ^ 2 + q + 1) (hq : 1 ≤ q) (x : V) :
    hypDeg H x ≤ q + 1 := by
  let Hx := H.filter fun h => x ∈ h
  have hdisj : (Hx : Set (Finset V)).PairwiseDisjoint fun h => h.erase x := by
    intro h1 hh1 h2 hh2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Hx, mem_coe, mem_filter] at hh1 hh2
    simp only [mem_erase] at hy1 hy2
    have h12 := hH.2 h1 hh1.1 h2 hh2.1 hne
    have hsub : ({x, y} : Finset V) ⊆ h1 ∩ h2 := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hh1.2, hh2.2⟩
      · exact mem_inter.mpr ⟨hy1.2, hy2.2⟩
    have h2le : 2 ≤ (h1 ∩ h2).card := by
      calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hy1.1.symm).symm
        _ ≤ (h1 ∩ h2).card := Finset.card_le_card hsub
    omega
  have hsum : (Hx.biUnion fun h => h.erase x).card = Hx.card * q := by
    rw [Finset.card_biUnion hdisj]
    have hcard : ∀ h ∈ Hx, (h.erase x).card = q := fun h hh => by
      simp only [Hx, mem_filter] at hh
      rw [Finset.card_erase_of_mem hh.2, hH.1 h hh.1]
      omega
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
  have hsubV : Hx.biUnion (fun h => h.erase x) ⊆ Finset.univ.erase x := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨h, _, hyh⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyh).1, Finset.mem_univ y⟩
  have hle : Hx.card * q ≤ q ^ 2 + q := by
    calc Hx.card * q = (Hx.biUnion fun h => h.erase x).card := hsum.symm
      _ ≤ (Finset.univ.erase x).card := Finset.card_le_card hsubV
      _ = q ^ 2 + q := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hV]
          omega
  have hle' : Hx.card * q ≤ (q + 1) * q := by
    calc Hx.card * q ≤ q ^ 2 + q := hle
      _ = (q + 1) * q := by ring
  exact Nat.le_of_mul_le_mul_right hle' hq

/-- HMY Lemma 2.5 (single-edge step): if `H` is a `(q + 1)`-uniform `1`-intersecting hypergraph
on `q² + q + 1` vertices, `f` is a `(q + 1)`-set not in `H`, and there exist `q` edges
`h₁, ..., h_q ∈ H` such that `f ∪ ⋃ i, h i = univ` and `f ∩ ⋂ i, h i = {u}`, then
`insert f H` is `1`-intersecting. -/
lemma hmy_lemma_2_5_step {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {H : Finset (Finset V)} (hH : OneIntersecting q H)
    {f : Finset V} (hf_card : f.card = q + 1) (hf_nmem : f ∉ H)
    (hs : Fin q → Finset V) (hs_mem : ∀ i, hs i ∈ H)
    (hcover : f ∪ Finset.univ.biUnion hs = Finset.univ)
    (u : V) (hu_f : u ∈ f) (hu_hs : ∀ i, u ∈ hs i)
    (hinter : ∀ x, x ∈ f → (∀ i, x ∈ hs i) → x = u) :
    OneIntersecting q (insert f H) := by
  have hs_inj : Function.Injective hs := by
    intro i j hij
    by_contra hne
    -- If hs i = hs j for i ≠ j, then f ∪ ⋃ hs has size ≤ q + 1 + (q - 1) * q < q² + q + 1
    have hsub_u : ∀ k, (hs k).erase u ⊆ Finset.univ := fun _ _ _ => Finset.mem_univ _
    have hcard_le : (f ∪ Finset.univ.biUnion hs).card ≤
        f.card + ((Finset.univ.erase j).biUnion (fun k => (hs k).erase u)).card := by
      have h1 : f ∪ Finset.univ.biUnion hs ⊆
          f ∪ (Finset.univ.erase j).biUnion (fun k => (hs k).erase u) := by
        intro x hx
        simp only [mem_union, mem_biUnion, mem_univ, true_and] at hx ⊢
        rcases hx with hxf | ⟨k, hxk⟩
        · exact Or.inl hxf
        · by_cases hxu : x = u
          · subst hxu; exact Or.inl hu_f
          · right
            by_cases hkj : k = j
            · subst hkj
              exact ⟨i, mem_erase.mpr ⟨hne, mem_univ _⟩, mem_erase.mpr ⟨hxu, hij ▸ hxk⟩⟩
            · exact ⟨k, mem_erase.mpr ⟨hkj, mem_univ _⟩, mem_erase.mpr ⟨hxu, hxk⟩⟩
      calc (f ∪ Finset.univ.biUnion hs).card
          ≤ (f ∪ (Finset.univ.erase j).biUnion (fun k => (hs k).erase u)).card :=
            Finset.card_le_card h1
        _ ≤ f.card + ((Finset.univ.erase j).biUnion (fun k => (hs k).erase u)).card :=
            Finset.card_union_le _ _
    have hbi_le : ((Finset.univ.erase j).biUnion (fun k => (hs k).erase u)).card ≤
        (q - 1) * q := by
      calc ((Finset.univ.erase j).biUnion (fun k => (hs k).erase u)).card
          ≤ ∑ k ∈ Finset.univ.erase j, ((hs k).erase u).card := Finset.card_biUnion_le
        _ = ∑ _k ∈ Finset.univ.erase j, q := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.card_erase_of_mem (hu_hs k), hH.1 (hs k) (hs_mem k)]
            omega
        _ = (q - 1) * q := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcover, Finset.card_univ, hV, hf_card] at hcard_le
    cases q with
    | zero => omega
    | succ q' =>
      have h1 : (q' + 1 - 1) * (q' + 1) = q' * (q' + 1) := by
        have hq' : q' + 1 - 1 = q' := by omega
        rw [hq']
      rw [h1] at hbi_le
      nlinarith
  have hpart : ∀ x : V, x ≠ u →
      (x ∈ f.erase u ∨ ∃ i : Fin q, x ∈ (hs i).erase u) ∧
      ¬ (x ∈ f.erase u ∧ ∃ i : Fin q, x ∈ (hs i).erase u) ∧
      (∀ i j : Fin q, x ∈ (hs i).erase u → x ∈ (hs j).erase u → i = j) := by
    -- Actually, by counting: f.erase u and (hs i).erase u all have size q,
    -- total (q + 1) * q = |V \ {u}|
    -- First, (hs i).erase u are pairwise disjoint!
    have hhs_disj : ∀ i j : Fin q, i ≠ j →
        Disjoint ((hs i).erase u) ((hs j).erase u) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [mem_erase] at hxi hxj
      have h12 := hH.2 (hs i) (hs_mem i) (hs j) (hs_mem j) (hs_inj.ne hij)
      have hsub : ({u, x} : Finset V) ⊆ hs i ∩ hs j := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hu_hs i, hu_hs j⟩
        · exact mem_inter.mpr ⟨hxi.2, hxj.2⟩
      have h2le : 2 ≤ (hs i ∩ hs j).card := by
        calc 2 = ({u, x} : Finset V).card := (Finset.card_pair hxi.1.symm).symm
          _ ≤ (hs i ∩ hs j).card := Finset.card_le_card hsub
      omega
    -- Also (Finset.univ.biUnion fun i => (hs i).erase u) has size q * q = q^2
    have hbi_card : (Finset.univ.biUnion fun i : Fin q => (hs i).erase u).card = q * q := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hhs_disj i j hij)]
      have hc : ∀ i : Fin q, ((hs i).erase u).card = q := fun i => by
        rw [Finset.card_erase_of_mem (hu_hs i), hH.1 (hs i) (hs_mem i)]
        omega
      rw [Finset.sum_congr rfl (fun i _ => hc i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    -- And (f.erase u) ∪ biUnion = univ.erase u, which has size q^2 + q
    have hunion_eq : f.erase u ∪ (Finset.univ.biUnion fun i : Fin q => (hs i).erase u) =
        Finset.univ.erase u := by
      ext x
      simp only [mem_union, mem_erase, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro (⟨hxu, _⟩ | ⟨i, hxu, _⟩) <;> exact ⟨hxu, trivial⟩
      · rintro ⟨hxu, _⟩
        have hx := hcover ▸ Finset.mem_univ x
        simp only [mem_union, mem_biUnion, mem_univ, true_and] at hx
        rcases hx with hxf | ⟨i, hxi⟩
        · exact Or.inl ⟨hxu, hxf⟩
        · exact Or.inr ⟨i, hxu, hxi⟩
    have hf_disj : Disjoint (f.erase u) (Finset.univ.biUnion fun i : Fin q => (hs i).erase u) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      have hcard_u := Finset.card_union_add_card_inter
        (f.erase u) (Finset.univ.biUnion fun i : Fin q => (hs i).erase u)
      rw [hunion_eq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hV,
        Finset.card_erase_of_mem hu_f, hf_card, hbi_card] at hcard_u
      have h0 : (f.erase u ∩ Finset.univ.biUnion fun i : Fin q => (hs i).erase u).card = 0 := by
        have hq2 : q ^ 2 = q * q := by ring
        omega
      exact Finset.card_eq_zero.mp h0
    intro x hxu
    have hmem := hunion_eq ▸ Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [mem_union, mem_biUnion, mem_univ, true_and] at hmem; exact hmem
    · rintro ⟨h1, i, h2⟩
      exact Finset.disjoint_left.mp hf_disj h1 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h2⟩)
    · intro i j hxi hxj
      by_contra hij
      exact Finset.disjoint_left.mp (hhs_disj i j hij) hxi hxj
  constructor
  · intro h hh
    rcases mem_insert.mp hh with rfl | hh
    · exact hf_card
    · exact hH.1 h hh
  · intro h1 hh1 h2 hh2 hne
    -- Suffices to show (h ∩ f).card = 1 for all h ∈ H
    suffices hkey : ∀ h ∈ H, (h ∩ f).card = 1 by
      rcases mem_insert.mp hh1 with rfl | hh1' <;> rcases mem_insert.mp hh2 with rfl | hh2'
      · exact absurd rfl hne
      · rw [Finset.inter_comm]; exact hkey h2 hh2'
      · exact hkey h1 hh1'
      · exact hH.2 h1 hh1' h2 hh2' hne
    intro h hh
    by_cases h_is_hs : ∃ i : Fin q, h = hs i
    · obtain ⟨i, rfl⟩ := h_is_hs
      have hinter_eq : hs i ∩ f = {u} := by
        ext x
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hx1, hx2⟩
          by_contra hxu
          exact (hpart x hxu).2.1 ⟨mem_erase.mpr ⟨hxu, hx2⟩, i, mem_erase.mpr ⟨hxu, hx1⟩⟩
        · rintro rfl
          exact ⟨hu_hs i, hu_f⟩
      rw [hinter_eq, Finset.card_singleton]
    · push Not at h_is_hs
      by_cases hu_h : u ∈ h
      · have hinter_eq : h ∩ f = {u} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hxh, hxf⟩
            by_contra hxu
            -- x ∈ f.erase u, so x ∉ (hs i).erase u for all i
            have hdisj_i : ∀ i : Fin q, x ∉ hs i := by
              intro i hxi
              exact (hpart x hxu).2.1 ⟨mem_erase.mpr ⟨hxu, hxf⟩, i, mem_erase.mpr ⟨hxu, hxi⟩⟩
            -- Also for each i, h ∩ hs i = {u} since u ∈ h ∩ hs i and h ≠ hs i!
            -- Wait: we want to contradict h ≠ f!
            -- Wait: why does u ∈ h and x ∈ h ∩ f \ {u} give contradiction?
            -- Because h has q + 1 elements, u ∈ h, and h meets each hs i ONLY at u!
            -- So h \ {u} is disjoint from every (hs i).erase u, hence h \ {u} ⊆ f \ {u}, so h = f!
            have hsub_f : h ⊆ f := by
              intro y hy
              by_cases hyu : y = u
              · exact hyu ▸ hu_f
              · rcases (hpart y hyu).1 with hyf | ⟨i, hyi⟩
                · exact (mem_erase.mp hyf).2
                · have h12 := hH.2 h hh (hs i) (hs_mem i) (h_is_hs i)
                  have hsub2 : ({u, y} : Finset V) ⊆ h ∩ hs i := by
                    intro z hz
                    simp only [mem_insert, mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact mem_inter.mpr ⟨hu_h, hu_hs i⟩
                    · exact mem_inter.mpr ⟨hy, (mem_erase.mp hyi).2⟩
                  have h2le : 2 ≤ (h ∩ hs i).card := by
                    calc 2 = ({u, y} : Finset V).card := (Finset.card_pair (Ne.symm hyu)).symm
                      _ ≤ (h ∩ hs i).card := Finset.card_le_card hsub2
                  omega
            have heq : h = f := Finset.eq_of_subset_of_card_le hsub_f (by
              rw [hf_card, hH.1 h hh])
            exact hf_nmem (heq ▸ hh)
          · rintro rfl
            exact ⟨hu_h, hu_f⟩
        rw [hinter_eq, Finset.card_singleton]
      · -- u ∉ h: each hs i meets h in 1 point (in (hs i).erase u), and these q points are distinct
        -- and disjoint from f.erase u. Since |h| = q + 1, the remaining 1 point of h MUST be in f!
        have h_each : ∀ i : Fin q, ∃ y : V, y ∈ h ∩ (hs i).erase u := by
          intro i
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hH.2 h hh (hs i) (hs_mem i) (h_is_hs i))
          have hym : y ∈ h ∩ hs i := by rw [hy]; simp
          simp only [mem_inter] at hym
          have hyu : y ≠ u := fun hyeq => hu_h (hyeq ▸ hym.1)
          exact ⟨y, mem_inter.mpr ⟨hym.1, mem_erase.mpr ⟨hyu, hym.2⟩⟩⟩
        choose g hg using h_each
        have hg_inj : Function.Injective g := by
          intro i j hij
          have hi := (mem_inter.mp (hg i)).2
          have hj := (mem_inter.mp (hg j)).2
          rw [hij] at hi
          have hne : g j ≠ u := (mem_erase.mp hj).1
          exact (hpart (g j) hne).2.2 i j hi hj
        let S_hs := Finset.univ.image g
        have hS_sub : S_hs ⊆ h := by
          intro y hy
          rcases mem_image.mp hy with ⟨i, _, rfl⟩
          exact (mem_inter.mp (hg i)).1
        have hS_card : S_hs.card = q := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
        have hdiff_card : (h \ S_hs).card = 1 := by
          rw [Finset.card_sdiff_of_subset hS_sub, hH.1 h hh, hS_card]
          omega
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hz_mem : z ∈ h \ S_hs := by rw [hz_eq]; simp
        have hzh : z ∈ h := (mem_sdiff.mp hz_mem).1
        have hznS : z ∉ S_hs := (mem_sdiff.mp hz_mem).2
        have hzu : z ≠ u := fun hzeq => hu_h (hzeq ▸ hzh)
        have hzf : z ∈ f := by
          rcases (hpart z hzu).1 with hzf | ⟨i, hzi⟩
          · exact (mem_erase.mp hzf).2
          · exfalso
            have h12 := hH.2 h hh (hs i) (hs_mem i) (h_is_hs i)
            have hzi_mem : z ∈ h ∩ hs i := mem_inter.mpr ⟨hzh, (mem_erase.mp hzi).2⟩
            have hgi_mem : g i ∈ h ∩ hs i :=
              mem_inter.mpr ⟨(mem_inter.mp (hg i)).1, (mem_erase.mp (mem_inter.mp (hg i)).2).2⟩
            have hzg : z = g i := by
              by_contra hne
              have := Finset.one_lt_card.mpr ⟨z, hzi_mem, g i, hgi_mem, hne⟩
              omega
            exact hznS (hzg ▸ mem_image_of_mem g (Finset.mem_univ i))
        have hinter_eq : h ∩ f = {z} := by
          ext w
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hwh, hwf⟩
            have hwu : w ≠ u := fun hweq => hu_h (hweq ▸ hwh)
            have hwnS : w ∉ S_hs := by
              intro hwS
              rcases mem_image.mp hwS with ⟨i, _, rfl⟩
              exact (hpart (g i) (mem_erase.mp (mem_inter.mp (hg i)).2).1).2.1
                ⟨mem_erase.mpr ⟨hwu, hwf⟩, i, (mem_inter.mp (hg i)).2⟩
            have hw_sdiff : w ∈ h \ S_hs := mem_sdiff.mpr ⟨hwh, hwnS⟩
            rw [hz_eq, mem_singleton] at hw_sdiff
            exact hw_sdiff
          · rintro rfl
            exact ⟨hzh, hzf⟩
        rw [hinter_eq, Finset.card_singleton]

/-- HMY Lemma 2.5 (full family version): adding a `(q + 1)`-uniform family `F` to `H` preserves
`1`-intersecting. -/
lemma hmy_lemma_2_5 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {H F : Finset (Finset V)} (hH : OneIntersecting q H)
    (hF_card : ∀ f ∈ F, f.card = q + 1)
    (hF_cover : ∀ f ∈ F, ∃ (hs : Fin q → Finset V) (u : V),
      (∀ i, hs i ∈ H) ∧ f ∪ Finset.univ.biUnion hs = Finset.univ ∧
      u ∈ f ∧ (∀ i, u ∈ hs i) ∧ (∀ x, x ∈ f → (∀ i, x ∈ hs i) → x = u)) :
    OneIntersecting q (H ∪ F) := by
  induction F using Finset.induction_on with
  | empty => simpa using hH
  | @insert f F' hfn ih =>
    have hH' := ih (fun g hg => hF_card g (mem_insert_of_mem hg))
      (fun g hg => hF_cover g (mem_insert_of_mem hg))
    by_cases hf_mem : f ∈ H ∪ F'
    · have : H ∪ insert f F' = H ∪ F' := by
        ext g; simp only [mem_union, mem_insert]; constructor
        · rintro (hg | rfl | hg) <;> [exact Or.inl hg; exact mem_union.mp hf_mem; exact Or.inr hg]
        · rintro (hg | hg); exact Or.inl hg; exact Or.inr (Or.inr hg)
      rw [this]; exact hH'
    · have : H ∪ insert f F' = insert f (H ∪ F') := by
        ext g; simp only [mem_union, mem_insert]; tauto
      rw [this]
      obtain ⟨hs, u, hhs, hcov, huf, huhs, hint⟩ := hF_cover f (mem_insert_self f F')
      exact hmy_lemma_2_5_step hq hV hH' (hF_card f (mem_insert_self f F')) hf_mem
        hs (fun i => mem_union_left F' (hhs i)) hcov u huf huhs hint

/-- HMY Lemma 2.12 (Füredi 1996, Corollary 5.2): if `q` is even, `G` is `C₄`-free on `q² + q + 1`
vertices with `Δ(G) ≤ q + 1`, then every vertex of degree `q + 1` has a neighbor of degree `≤ q`,
and `|{v : d(v) ≤ q}| ≥ q + 1`. -/
lemma hmy_lemma_2_12 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1) :
    (∀ v : V, G.degree v = q + 1 → ∃ u ∈ G.neighborFinset v, G.degree u ≤ q) ∧
    q + 1 ≤ (Finset.univ.filter fun v : V => G.degree v ≤ q).card := by
  have h1 : ∀ v : V, G.degree v = q + 1 → ∃ u ∈ G.neighborFinset v, G.degree u ≤ q := by
    intro v hv
    by_contra hno
    push Not at hno
    have hdeg : ∀ u ∈ G.neighborFinset v, G.degree u = q + 1 := fun u hu =>
      le_antisymm (hmax u) (hno u hu)
    let Nv := G.neighborFinset v
    have hdisj : (Nv : Set V).PairwiseDisjoint fun u => (G.neighborFinset u).erase v := by
      intro u1 hu1 u2 hu2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [mem_erase, mem_neighborFinset] at hw1 hw2
      have hmem1 : v ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu1).symm,
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu2).symm⟩
      have hmem2 : w ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hw1.2, (mem_neighborFinset _ _ _).mpr hw2.2⟩
      have hvw : v ≠ w := hw1.1.symm
      have := Finset.one_lt_card.mpr ⟨v, hmem1, w, hmem2, hvw⟩
      have := hfree u1 u2 hne
      omega
    have hbi_card : (Nv.biUnion fun u => (G.neighborFinset u).erase v).card = (q + 1) * q := by
      rw [Finset.card_biUnion hdisj]
      have hc : ∀ u ∈ Nv, ((G.neighborFinset u).erase v).card = q := fun u hu => by
        have hvu : v ∈ G.neighborFinset u :=
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu).symm
        rw [Finset.card_erase_of_mem hvu, card_neighborFinset_eq_degree, hdeg u hu]
        omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_neighborFinset_eq_degree, hv, smul_eq_mul]
    have hbi_sub : Nv.biUnion (fun u => (G.neighborFinset u).erase v) ⊆ Finset.univ.erase v := by
      intro w hw
      rcases mem_biUnion.mp hw with ⟨u, _, hwu⟩
      exact mem_erase.mpr ⟨(mem_erase.mp hwu).1, mem_univ w⟩
    have hbi_eq : Nv.biUnion (fun u => (G.neighborFinset u).erase v) = Finset.univ.erase v := by
      refine Finset.eq_of_subset_of_card_le hbi_sub ?_
      rw [hbi_card, Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, hV]
      have : (q + 1) * q = q ^ 2 + q := by ring
      omega
    -- Every u ∈ Nv is in univ.erase v, so u is in (G.neighborFinset w).erase v for a unique w ∈ Nv
    let H : SimpleGraph Nv := G.induce (Nv : Set V)
    have hHdeg : ∀ u : Nv, H.degree u = 1 := by
      intro ⟨u, hu⟩
      have hu_mem : u ∈ Nv.biUnion (fun w => (G.neighborFinset w).erase v) := by
        rw [hbi_eq]
        exact mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset _ _ _).mp hu)).symm, mem_univ u⟩
      rcases mem_biUnion.mp hu_mem with ⟨w, hw, huw⟩
      have hwu : w ≠ u := fun heq => by
        subst heq
        exact G.loopless.irrefl w ((mem_neighborFinset _ _ _).mp (mem_erase.mp huw).2)
      have hnf : H.neighborFinset ⟨u, hu⟩ = {⟨w, hw⟩} := by
        ext ⟨w', hw'⟩
        simp only [mem_neighborFinset, mem_singleton, Subtype.mk.injEq, H, SimpleGraph.induce_adj]
        constructor
        · intro huw'
          have hu1 : u ∈ (G.neighborFinset w).erase v := huw
          have hu2 : u ∈ (G.neighborFinset w').erase v :=
            mem_erase.mpr
              ⟨(G.ne_of_adj ((mem_neighborFinset _ _ _).mp hu)).symm, (mem_neighborFinset _ _
                _).mpr huw'.symm⟩
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hw hw' (Ne.symm hne)) hu1 hu2
        · rintro rfl
          exact ((mem_neighborFinset _ _ _).mp (mem_erase.mp huw).2).symm
      rw [← card_neighborFinset_eq_degree, hnf, card_singleton]
    have hhs := H.sum_degrees_eq_twice_card_edges
    have hsum : ∑ u : Nv, H.degree u = q + 1 := by
      simp_rw [hHdeg]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        G.card_neighborFinset_eq_degree, hv, smul_eq_mul, mul_one]
    rw [hsum] at hhs
    obtain ⟨m, rfl⟩ := hq
    omega
  refine ⟨h1, ?_⟩
  let S := Finset.univ.filter fun v : V => G.degree v ≤ q
  let R := Finset.univ.filter fun v : V => G.degree v = q + 1
  by_contra hlt
  push Not at hlt
  have hS_le : S.card ≤ q := by dsimp only [S] at *; omega
  have hpart : S.card + R.card = q ^ 2 + q + 1 := by
    rw [← hV, ← Finset.card_univ]
    have hdisj : Disjoint S R := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [S, R, mem_filter] at hv1 hv2
      omega
    have hunion : S ∪ R = Finset.univ := by
      ext v
      simp only [S, R, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := hmax v
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hR_ge : q ^ 2 + 1 ≤ R.card := by omega
  -- Every v ∈ R has ≥ 1 neighbor in S
  have hR_le : R.card ≤ ∑ v ∈ R, (S.filter fun u => G.Adj v u).card := by
    calc R.card = ∑ _v ∈ R, 1 := by simp
      _ ≤ ∑ v ∈ R, (S.filter fun u => G.Adj v u).card := by
        refine Finset.sum_le_sum fun v hv => ?_
        obtain ⟨u, hu, huS⟩ := h1 v (mem_filter.mp hv).2
        exact Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ u, huS⟩,
          (mem_neighborFinset _ _ _).mp hu⟩⟩
  have hswap : (∑ v ∈ R, (S.filter fun u => G.Adj v u).card) =
      ∑ u ∈ S, (R.filter fun v => G.Adj u v).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [adj_comm]
  have hS_hi : (∑ u ∈ S, (R.filter fun v => G.Adj u v).card) ≤ S.card * q := by
    calc (∑ u ∈ S, (R.filter fun v => G.Adj u v).card)
        ≤ ∑ _u ∈ S, q := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hsub : R.filter (fun v => G.Adj u v) ⊆ G.neighborFinset u := fun v hv =>
            (mem_neighborFinset _ _ _).mpr (mem_filter.mp hv).2
          calc (R.filter fun v => G.Adj u v).card
              ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
            _ = G.degree u := card_neighborFinset_eq_degree G u
            _ ≤ q := (mem_filter.mp hu).2
      _ = S.card * q := by simp
  have : q ^ 2 + 1 ≤ S.card * q := by linarith
  nlinarith

/-- A projective plane of order `q` on vertex type `V`. -/
def IsProjPlane {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (P : Finset (Finset V)) : Prop :=
  OneIntersecting q P ∧ P.card = q ^ 2 + q + 1 ∧
  (∀ x : V, hypDeg P x = q + 1) ∧
  (∀ x y : V, x ≠ y → ∃! l : Finset V, l ∈ P ∧ x ∈ l ∧ y ∈ l)

/-- Any `(q+1)`-uniform `1`-intersecting hypergraph on `q² + q + 1` vertices with `q² + q + 1`
edges is a projective plane of order `q`. -/
lemma oneIntersecting_full_isProjPlane {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {P : Finset (Finset V)} (hP : OneIntersecting q P) (hcard : P.card = q ^ 2 + q + 1) :
    IsProjPlane q P := by
  have hsum_deg : ∑ x : V, hypDeg P x = (q + 1) * (q ^ 2 + q + 1) := by
    have h1 : ∑ x : V, hypDeg P x = ∑ x : V, ∑ h ∈ P, if x ∈ h then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hypDeg, Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ h ∈ P, ∑ x : V, (if x ∈ h then 1 else 0) = q + 1 := fun h hh => by
      simp [Finset.sum_ite_mem, hP.1 h hh]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hcard, mul_comm]
  have hdeg_eq : ∀ x : V, hypDeg P x = q + 1 := by
    by_contra hno
    push Not at hno
    obtain ⟨x0, hx0⟩ := hno
    have hle : ∀ x : V, hypDeg P x ≤ q + 1 := hypDeg_le_add_one hP hV hq
    have hlt : hypDeg P x0 < q + 1 := lt_of_le_of_ne (hle x0) hx0
    have hsum_lt : ∑ x : V, hypDeg P x < ∑ _x : V, (q + 1) :=
      Finset.sum_lt_sum (fun x _ => hle x) ⟨x0, mem_univ x0, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, hV, smul_eq_mul, mul_comm] at hsum_lt
    omega
  refine ⟨hP, hcard, hdeg_eq, fun x y hxy => ?_⟩
  let Px := P.filter fun h => x ∈ h
  have hdisj : (Px : Set (Finset V)).PairwiseDisjoint fun h => h.erase x := by
    intro h1 hh1 h2 hh2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Px, mem_coe, mem_filter] at hh1 hh2
    simp only [mem_erase] at hz1 hz2
    have h12 := hP.2 h1 hh1.1 h2 hh2.1 hne
    have hsub : ({x, z} : Finset V) ⊆ h1 ∩ h2 := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hh1.2, hh2.2⟩
      · exact mem_inter.mpr ⟨hz1.2, hz2.2⟩
    have h2le : 2 ≤ (h1 ∩ h2).card :=
      le_trans (by rw [Finset.card_pair hz1.1.symm]) (Finset.card_le_card hsub)
    omega
  have hbi_card : (Px.biUnion fun h => h.erase x).card = (q + 1) * q := by
    rw [Finset.card_biUnion hdisj]
    have hc : ∀ h ∈ Px, (h.erase x).card = q := fun h hh => by
      rw [Finset.card_erase_of_mem (mem_filter.mp hh).2, hP.1 h (mem_filter.mp hh).1]; omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const]
    change Px.card * q = (q + 1) * q
    have : Px.card = q + 1 := hdeg_eq x
    rw [this]
  have hbi_sub : Px.biUnion (fun h => h.erase x) ⊆ Finset.univ.erase x := by
    intro z hz
    rcases mem_biUnion.mp hz with ⟨h, _, hzh⟩
    exact mem_erase.mpr ⟨(mem_erase.mp hzh).1, mem_univ z⟩
  have hbi_eq : Px.biUnion (fun h => h.erase x) = Finset.univ.erase x := by
    refine Finset.eq_of_subset_of_card_le hbi_sub ?_
    rw [hbi_card, Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, hV]
    have : (q + 1) * q = q ^ 2 + q := by ring
    omega
  have hy_mem : y ∈ Px.biUnion (fun h => h.erase x) := by
    rw [hbi_eq]; exact mem_erase.mpr ⟨hxy.symm, mem_univ y⟩
  rcases mem_biUnion.mp hy_mem with ⟨l, hl, hyl⟩
  refine ⟨l, ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2, (mem_erase.mp hyl).2⟩, ?_⟩
  rintro l' ⟨hl', hxl', hyl'⟩
  by_contra hne
  have h12 := hP.2 l (mem_filter.mp hl).1 l' hl' (Ne.symm hne)
  have hsub : ({x, y} : Finset V) ⊆ l ∩ l' := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.mpr ⟨(mem_filter.mp hl).2, hxl'⟩
    · exact mem_inter.mpr ⟨(mem_erase.mp hyl).2, hyl'⟩
  have h2le : 2 ≤ (l ∩ l').card :=
    le_trans (by rw [Finset.card_pair hxy]) (Finset.card_le_card hsub)
  omega

/-- Embedding step for `|H| ≥ q²`: if `q² ≤ |H| < q² + q + 1`, we can add one `(q+1)`-edge. -/
lemma oneIntersecting_extend_step {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {H : Finset (Finset V)} (hH : OneIntersecting q H)
    (hlo : q ^ 2 ≤ H.card) (hhi : H.card < q ^ 2 + q + 1) :
    ∃ f : Finset V, f ∉ H ∧ OneIntersecting q (insert f H) := by
  have hle : ∀ v : V, hypDeg H v ≤ q + 1 := hypDeg_le_add_one hH hV hq
  have hsum_deg : ∑ v : V, hypDeg H v = (q + 1) * H.card := by
    have h1 : ∑ v : V, hypDeg H v = ∑ v : V, ∑ h ∈ H, if v ∈ h then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [hypDeg, Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ h ∈ H, ∑ v : V, (if v ∈ h then 1 else 0) = q + 1 := fun h hh => by
      simp [Finset.sum_ite_mem, hH.1 h hh]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  let S_lt := Finset.univ.filter fun v : V => hypDeg H v < q + 1
  have hS_ne : S_lt.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ v : V, hypDeg H v = q + 1 := fun v => by
      have : v ∉ S_lt := hemp ▸ Finset.notMem_empty v
      simp only [S_lt, mem_filter, mem_univ, true_and, not_lt] at this
      exact le_antisymm (hle v) this
    have : ∑ v : V, hypDeg H v = (q + 1) * (q ^ 2 + q + 1) := by
      simp_rw [hall]; rw [Finset.sum_const, Finset.card_univ, hV, smul_eq_mul, mul_comm]
    rw [hsum_deg] at this
    have : H.card = q ^ 2 + q + 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega
  obtain ⟨x, hxS, hx_max⟩ := Finset.exists_max_image S_lt (hypDeg H) hS_ne
  have hdx_lt : hypDeg H x < q + 1 := (mem_filter.mp hxS).2
  by_cases hdx_eq : hypDeg H x = q
  · let Hx := H.filter fun h => x ∈ h
    have hHx_card : Hx.card = q := hdx_eq
    obtain ⟨e⟩ := Fintype.truncEquivFin Hx
    have hHx_fintype : Fintype.card Hx = q := by rw [Fintype.card_coe, hHx_card]
    have he_inj : Function.Injective (fun i : Fin q => (e.symm (i.cast hHx_fintype.symm)).1) := by
      intro i j hij
      have := Subtype.ext hij
      have := e.symm.injective this
      exact Fin.ext (by simpa using congrArg Fin.val this)
    let hs : Fin q → Finset V := fun i => (e.symm (i.cast hHx_fintype.symm)).1
    have hhs_mem : ∀ i, hs i ∈ H := fun i =>
      (mem_filter.mp (e.symm (i.cast hHx_fintype.symm)).2).1
    have hx_hs : ∀ i, x ∈ hs i := fun i =>
      (mem_filter.mp (e.symm (i.cast hHx_fintype.symm)).2).2
    let U := Finset.univ \ Finset.univ.biUnion hs
    let f := insert x U
    have hdisj_hs : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
        fun i => (hs i).erase x := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hzi hzj
      simp only [mem_erase] at hzi hzj
      have h12 := hH.2 (hs i) (hhs_mem i) (hs j) (hhs_mem j) (he_inj.ne hij)
      have hsub : ({x, z} : Finset V) ⊆ hs i ∩ hs j := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨hx_hs i, hx_hs j⟩
        · exact mem_inter.mpr ⟨hzi.2, hzj.2⟩
      have h2le : 2 ≤ (hs i ∩ hs j).card :=
        le_trans (by rw [Finset.card_pair hzi.1.symm]) (Finset.card_le_card hsub)
      omega
    have hbi_eq : Finset.univ.biUnion hs =
        insert x (Finset.univ.biUnion fun i => (hs i).erase x) := by
      ext z; simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_erase]
      constructor
      · rintro ⟨i, hzi⟩
        by_cases hzx : z = x
        · exact Or.inl hzx
        · exact Or.inr ⟨i, hzx, hzi⟩
      · rintro (rfl | ⟨i, _, hzi⟩)
        · exact ⟨⟨0, hq⟩, hx_hs ⟨0, hq⟩⟩
        · exact ⟨i, hzi⟩
    have hbi_card : (Finset.univ.biUnion hs).card = q ^ 2 + 1 := by
      rw [hbi_eq, Finset.card_insert_of_notMem (by simp), Finset.card_biUnion hdisj_hs]
      have hc : ∀ i : Fin q, ((hs i).erase x).card = q := fun i => by
        rw [Finset.card_erase_of_mem (hx_hs i), hH.1 (hs i) (hhs_mem i)]; omega
      rw [Finset.sum_congr rfl (fun i _ => hc i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
    have hU_card : U.card = q := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hbi_card]
      omega
    have hxU : x ∉ U := by
      intro h
      have := (mem_sdiff.mp h).2
      exact this (mem_biUnion.mpr ⟨⟨0, hq⟩, mem_univ _, hx_hs ⟨0, hq⟩⟩)
    have hf_card : f.card = q + 1 := by
      rw [Finset.card_insert_of_notMem hxU, hU_card]
    have hf_nmem : f ∉ H := by
      intro hfH
      have hfx : f ∈ Hx := mem_filter.mpr ⟨hfH, mem_insert_self x U⟩
      obtain ⟨i, hi⟩ := (e.symm.surjective ⟨f, hfx⟩)
      have hfeq : hs (i.cast hHx_fintype) = f := by
        simpa [hs] using congrArg Subtype.val hi
      have hsub : f ⊆ Finset.univ.biUnion hs := by
        intro z hz
        rw [← hfeq] at hz
        exact mem_biUnion.mpr ⟨i.cast hHx_fintype, mem_univ _, hz⟩
      have hU_empty : U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact (mem_sdiff.mp hz).2 (hsub (mem_insert_of_mem hz))
      rw [hU_empty, Finset.card_empty] at hU_card
      omega
    have hcov : f ∪ Finset.univ.biUnion hs = Finset.univ := by
      ext z; simp only [mem_union, mem_univ, iff_true, f, mem_insert, U, mem_sdiff]
      by_cases hz : z ∈ Finset.univ.biUnion hs
      · exact Or.inr hz
      · exact Or.inl (Or.inr ⟨trivial, hz⟩)
    have hint : ∀ z, z ∈ f → (∀ i, z ∈ hs i) → z = x := by
      intro z hzf hzhs
      rcases mem_insert.mp hzf with rfl | hzU
      · rfl
      · exfalso
        exact (mem_sdiff.mp hzU).2 (mem_biUnion.mpr ⟨⟨0, hq⟩, mem_univ _, hzhs ⟨0, hq⟩⟩)
    exact ⟨f, hf_nmem, hmy_lemma_2_5_step hq hV hH hf_card hf_nmem hs hhs_mem hcov x
      (mem_insert_self x U) hx_hs hint⟩
  · -- hypDeg H x ≤ q - 1: contradiction by counting covered pairs in U(x)!
    exfalso
    let dx := hypDeg H x
    have hdx_le : dx ≤ q - 1 := by omega
    let r := q + 1 - dx
    have hr2 : 2 ≤ r := by omega
    let Hx := H.filter fun h => x ∈ h
    let Hnx := H.filter fun h => x ∉ h
    let U := Finset.univ.erase x \ Hx.biUnion id
    have hHx_disj : (Hx : Set (Finset V)).PairwiseDisjoint fun h => h.erase x := by
      intro h1 hh1 h2 hh2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Hx, mem_coe, mem_filter] at hh1 hh2
      simp only [mem_erase] at hz1 hz2
      have h12 := hH.2 h1 hh1.1 h2 hh2.1 hne
      have hsub : ({x, z} : Finset V) ⊆ h1 ∩ h2 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨hh1.2, hh2.2⟩
        · exact mem_inter.mpr ⟨hz1.2, hz2.2⟩
      have h2le : 2 ≤ (h1 ∩ h2).card :=
        le_trans (by rw [Finset.card_pair hz1.1.symm]) (Finset.card_le_card hsub)
      omega
    have hbi_eq : Hx.biUnion id \ {x} = Hx.biUnion fun h => h.erase x := by
      ext z; simp only [mem_sdiff, mem_biUnion, id_eq, mem_singleton, mem_erase]
      constructor
      · rintro ⟨⟨h, hh, hzh⟩, hzx⟩; exact ⟨h, hh, hzx, hzh⟩
      · rintro ⟨h, hh, hzx, hzh⟩; exact ⟨⟨h, hh, hzh⟩, hzx⟩
    have hbi_card : (Hx.biUnion (fun h => h.erase x)).card = dx * q := by
      rw [Finset.card_biUnion hHx_disj]
      have hc : ∀ h ∈ Hx, (h.erase x).card = q := fun h hh => by
        rw [Finset.card_erase_of_mem (mem_filter.mp hh).2, hH.1 h (mem_filter.mp hh).1]; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
      rfl
    have hU_eq : U = Finset.univ.erase x \ Hx.biUnion (fun h => h.erase x) := by
      ext z; simp only [U, mem_sdiff, mem_erase, mem_biUnion, id_eq]
      constructor
      · rintro ⟨⟨hzx, hzu⟩, hnot⟩
        exact ⟨⟨hzx, hzu⟩, fun ⟨a, ha, _, hza⟩ => hnot ⟨a, ha, hza⟩⟩
      · rintro ⟨⟨hzx, hzu⟩, hnot⟩
        exact ⟨⟨hzx, hzu⟩, fun ⟨a, ha, hza⟩ => hnot ⟨a, ha, hzx, hza⟩⟩
    have hbi_sub : Hx.biUnion (fun h => h.erase x) ⊆ Finset.univ.erase x := by
      intro z hz
      rcases mem_biUnion.mp hz with ⟨h, _, hzh⟩
      exact mem_erase.mpr ⟨(mem_erase.mp hzh).1, mem_univ z⟩
    have hU_card : U.card = q * r := by
      rw [hU_eq, Finset.card_sdiff_of_subset hbi_sub, Finset.card_erase_of_mem (mem_univ x),
        Finset.card_univ, hV, hbi_card]
      have hle_prod : dx * q ≤ q ^ 2 + q := by nlinarith
      have hsub_eq : q ^ 2 + q + 1 - 1 - dx * q = q * (q + 1 - dx) := by
        have hq2 : q ^ 2 + q + 1 - 1 = q ^ 2 + q := by omega
        rw [hq2]
        zify [hle_prod, show dx ≤ q + 1 by omega]
        ring
      rw [hsub_eq]
    have hU_deg : ∀ y ∈ U, hypDeg H y ≤ dx := by
      intro y hy
      have hyx : y ≠ x := (mem_erase.mp (mem_sdiff.mp hy).1).1
      have hyn : ∀ h ∈ H, ¬(x ∈ h ∧ y ∈ h) := fun h hh ⟨hxh, hyh⟩ =>
        (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨h, mem_filter.mpr ⟨hh, hxh⟩, hyh⟩)
      have hy_lt : hypDeg H y < q + 1 := by
        by_contra hge
        have hyeq : hypDeg H y = q + 1 := le_antisymm (hle y) (by omega)
        let Hy := H.filter fun h => y ∈ h
        have hHy_disj : (Hy : Set (Finset V)).PairwiseDisjoint fun h => h.erase y := by
          intro h1 hh1 h2 hh2 hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [Hy, mem_coe, mem_filter] at hh1 hh2; simp only [mem_erase] at hz1 hz2
          have h12 := hH.2 h1 hh1.1 h2 hh2.1 hne
          have hsub : ({y, z} : Finset V) ⊆ h1 ∩ h2 := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_inter.mpr ⟨hh1.2, hh2.2⟩
            · exact mem_inter.mpr ⟨hz1.2, hz2.2⟩
          have : 2 ≤ (h1 ∩ h2).card :=
            le_trans (by rw [Finset.card_pair hz1.1.symm]) (Finset.card_le_card hsub)
          omega
        have hbi_y : (Hy.biUnion fun h => h.erase y).card = (q + 1) * q := by
          rw [Finset.card_biUnion hHy_disj]
          have hc : ∀ h ∈ Hy, (h.erase y).card = q := fun h hh => by
            rw [Finset.card_erase_of_mem (mem_filter.mp hh).2, hH.1 h (mem_filter.mp hh).1]; omega
          rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
          change hypDeg H y * q = (q + 1) * q; rw [hyeq]
        have hbi_y_sub : Hy.biUnion (fun h => h.erase y) ⊆ Finset.univ.erase y := by
          intro z hz; rcases mem_biUnion.mp hz with ⟨h, _, hzh⟩
          exact mem_erase.mpr ⟨(mem_erase.mp hzh).1, mem_univ z⟩
        have hbi_y_eq : Hy.biUnion (fun h => h.erase y) = Finset.univ.erase y := by
          refine Finset.eq_of_subset_of_card_le hbi_y_sub ?_
          rw [hbi_y, Finset.card_erase_of_mem (mem_univ y), Finset.card_univ, hV]
          have : (q + 1) * q = q ^ 2 + q := by ring
          omega
        have hx_mem : x ∈ Hy.biUnion (fun h => h.erase y) := by
          rw [hbi_y_eq]; exact mem_erase.mpr ⟨hyx.symm, mem_univ x⟩
        rcases mem_biUnion.mp hx_mem with ⟨h, hh, hxh⟩
        exact hyn h (mem_filter.mp hh).1 ⟨(mem_erase.mp hxh).2, (mem_filter.mp hh).2⟩
      exact hx_max y (mem_filter.mpr ⟨mem_univ y, hy_lt⟩)
    have hh_U : ∀ h ∈ Hnx, (h ∩ U).card = r := by
      intro h hh
      have hhH : h ∈ H := (mem_filter.mp hh).1
      have hxn : x ∉ h := (mem_filter.mp hh).2
      have hcov_card : (h ∩ Hx.biUnion id).card = dx := by
        have hinj : ∀ h1 ∈ Hx, ∃! z : V, z ∈ h ∩ h1 := fun h1 hh1 => by
          have hne : h ≠ h1 := fun heq => hxn (heq ▸ (mem_filter.mp hh1).2)
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hH.2 h hhH h1 (mem_filter.mp hh1).1 hne)
          exact ⟨z, by rw [hz]; simp, fun w hw => by rw [hz, mem_singleton] at hw; exact hw⟩
        have heq_set : h ∩ Hx.biUnion id =
            Hx.biUnion fun h1 => h ∩ h1 := by
          ext z; simp only [mem_inter, mem_biUnion, id_eq]; tauto
        rw [heq_set, Finset.card_biUnion]
        · have hc : ∀ h1 ∈ Hx, (h ∩ h1).card = 1 := fun h1 hh1 =>
            hH.2 h hhH h1 (mem_filter.mp hh1).1 (fun heq => hxn (heq ▸ (mem_filter.mp hh1).2))
          rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
          rfl
        · intro h1 hh1 h2 hh2 hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_inter] at hz1 hz2
          have hzx : z ≠ x := fun heq => hxn (heq ▸ hz1.1)
          have h12 := hH.2 h1 (mem_filter.mp hh1).1 h2 (mem_filter.mp hh2).1 hne
          have hsub : ({x, z} : Finset V) ⊆ h1 ∩ h2 := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp hh1).2, (mem_filter.mp hh2).2⟩
            · exact mem_inter.mpr ⟨hz1.2, hz2.2⟩
          have : 2 ≤ (h1 ∩ h2).card :=
            le_trans (by rw [Finset.card_pair hzx.symm]) (Finset.card_le_card hsub)
          omega
      have hinter_eq : h ∩ U = h \ (h ∩ Hx.biUnion id) := by
        ext z; simp only [mem_inter, mem_sdiff, U, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨hzh, hzx, hzn⟩; exact ⟨hzh, fun h1 => hzn h1.2⟩
        · rintro ⟨hzh, hzn⟩
          exact ⟨hzh, fun heq => hxn (heq ▸ hzh), fun h1 => hzn ⟨hzh, h1⟩⟩
      rw [hinter_eq, Finset.card_sdiff_of_subset Finset.inter_subset_left, hH.1 h hhH, hcov_card]
    have hHnx_card : Hnx.card = H.card - dx := by
      have hpart := card_filter_add_card_filter_not' H (fun h => x ∈ h)
      have : H.filter (fun h => ¬ x ∈ h) = Hnx := rfl
      rw [this] at hpart
      change dx + Hnx.card = H.card at hpart
      omega
    have hsum1 : ∑ h ∈ Hnx, (h ∩ U).card * ((h ∩ U).card - 1) = (H.card - dx) * r * (r - 1) := by
      have hc : ∀ h ∈ Hnx, (h ∩ U).card * ((h ∩ U).card - 1) = r * (r - 1) := fun h hh => by
        rw [hh_U h hh]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hHnx_card, mul_assoc]
    have hsum2 : ∑ h ∈ Hnx, (h ∩ U).card * ((h ∩ U).card - 1) =
        ∑ y ∈ U, (Hnx.filter fun h => y ∈ h).card * (r - 1) := by
      have hterm : ∀ h ∈ Hnx, (h ∩ U).card * ((h ∩ U).card - 1) =
          ∑ y ∈ U, if y ∈ h then r - 1 else 0 := fun h hh => by
        rw [hh_U h hh, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have hfeq : (U.filter fun y => y ∈ h) = h ∩ U := by ext y; simp [and_comm]
        rw [hfeq, hh_U h hh]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hsum_le : (H.card - dx) * r * (r - 1) ≤ U.card * dx * (r - 1) := by
      rw [← hsum1, hsum2]
      calc ∑ y ∈ U, (Hnx.filter fun h => y ∈ h).card * (r - 1)
          ≤ ∑ y ∈ U, dx * (r - 1) := by
            refine Finset.sum_le_sum fun y hy => Nat.mul_le_mul_right _ ?_
            have hsub : Hnx.filter (fun h => y ∈ h) ⊆ H.filter (fun h => y ∈ h) :=
              fun h hh => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hh).1).1,
                (mem_filter.mp hh).2⟩
            exact le_trans (Finset.card_le_card hsub) (hU_deg y hy)
        _ = U.card * dx * (r - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    have hcancel : H.card - dx ≤ q * dx := by
      have hr1 : 1 ≤ r - 1 := by omega
      have hr_pos : 0 < r * (r - 1) := by nlinarith
      have h1 : (H.card - dx) * (r * (r - 1)) ≤ (q * dx) * (r * (r - 1)) := by
        rw [hU_card] at hsum_le
        have h_assoc : q * r * dx * (r - 1) = q * dx * (r * (r - 1)) := by ring
        rw [h_assoc] at hsum_le
        linarith
      exact Nat.le_of_mul_le_mul_right h1 hr_pos
    have hH_le : H.card ≤ dx + q * dx := by omega
    have hdx_lt_q : dx + 1 ≤ q := by omega
    nlinarith

/-- HMY Theorem 2.1 (for `|H| ≥ q²`): any `(q+1)`-uniform `1`-intersecting hypergraph on
`q² + q + 1` vertices with at least `q²` edges embeds into a projective plane of order `q`. -/
lemma hmy_thm_2_1 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {H : Finset (Finset V)} (hH : OneIntersecting q H) (hcard : q ^ 2 ≤ H.card) :
    ∃ P : Finset (Finset V), H ⊆ P ∧ IsProjPlane q P := by
  have hle_max : H.card ≤ q ^ 2 + q + 1 := by
    by_contra hgt
    push Not at hgt
    -- Wait: sum of hypDeg ≤ (q+1)*(q^2+q+1)
    have hsum : ∑ v : V, hypDeg H v = (q + 1) * H.card := by
      have h1 : ∑ v : V, hypDeg H v = ∑ v : V, ∑ h ∈ H, if v ∈ h then 1 else 0 :=
        Finset.sum_congr rfl fun v _ => by simp only [hypDeg, Finset.card_filter]
      rw [h1, Finset.sum_comm]
      have h2 : ∀ h ∈ H, ∑ v : V, (if v ∈ h then 1 else 0) = q + 1 := fun h hh => by
        simp [Finset.sum_ite_mem, hH.1 h hh]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_le : ∑ v : V, hypDeg H v ≤ (q + 1) * (q ^ 2 + q + 1) := by
      calc ∑ v : V, hypDeg H v ≤ ∑ _v : V, (q + 1) :=
            Finset.sum_le_sum fun v _ => hypDeg_le_add_one hH hV hq v
        _ = (q + 1) * (q ^ 2 + q + 1) := by
            rw [Finset.sum_const, Finset.card_univ, hV, smul_eq_mul, mul_comm]
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q ^ 2 + q + 1 - H.card = k := ⟨_, rfl⟩
  induction k generalizing H with
  | zero =>
    have hfull : H.card = q ^ 2 + q + 1 := by omega
    exact ⟨H, Finset.Subset.refl _, oneIntersecting_full_isProjPlane hq hV hH hfull⟩
  | succ k ih =>
    have hlt : H.card < q ^ 2 + q + 1 := by omega
    obtain ⟨f, hfn, hHf⟩ := oneIntersecting_extend_step hq hV hH hcard hlt
    have hcard' : (insert f H).card = H.card + 1 := Finset.card_insert_of_notMem hfn
    obtain ⟨P, hsub, hP⟩ := ih hHf (by omega) (by omega) (by omega)
    exact ⟨P, le_trans (Finset.subset_insert f H) hsub, hP⟩

/-- HMY Lemma 2.4 (Füredi, Lemma 3.7): if a bijection `l : V → P` between points and lines
of a projective plane `P` of order `q ≥ 7` is symmetric on `U` with `|U| ≥ q² - q + 3`, then
it is symmetric everywhere. -/
private lemma hq_le6_aux (q : ℕ) (h : 3 * (q - 3) ≤ 2 * q - 3) : q ≤ 6 := by omega

private lemma hmy_lemma_2_4_tail {q k w0 w1 s0 s1 : ℕ}
    (hq : 7 ≤ q) (hk2 : 2 ≤ k) (hk_le : k ≤ q - 2) (hk_not_mid : ¬(3 ≤ k ∧ k ≤ q - 3))
    (hw_le : w0 + w1 ≤ 2 * q - 3) (h_a_split : s0 + s1 = k + w1)
    (hs0_le : s0 ≤ k * w0) (h_prod : 2 * (k * (q - k)) ≤ 2 * w1 - s1) : False := by
  have hk2_or : k = 2 ∨ k = q - 2 := by omega
  have h_2k2 : 4 * (q - 2) ≤ 2 * w1 - s1 := by
    have h_k2 : 2 * (q - 2) ≤ k * (q - k) := by
      rcases hk2_or with rfl | rfl
      · exact le_rfl
      · rw [show q - (q - 2) = 2 by omega, mul_comm]
    have h_mul : 4 * (q - 2) ≤ 2 * (k * (q - k)) := by
      have : 4 * (q - 2) = 2 * (2 * (q - 2)) := by ring
      rw [this]; exact Nat.mul_le_mul_left 2 h_k2
    exact le_trans h_mul h_prod
  have hW1_ge : 2 * q - 4 ≤ w1 := by
    have h1 : 4 * (q - 2) ≤ 2 * w1 := le_trans h_2k2 (Nat.sub_le _ _)
    omega
  have hW0_le : w0 ≤ 1 := by omega
  have haW1_le : s1 ≤ 2 := by omega
  have haW0_ge : k + w1 - 2 ≤ s0 := by omega
  have : k + w1 - 2 ≤ k := by
    have : k * w0 ≤ k * 1 := Nat.mul_le_mul_left k hW0_le
    omega
  omega

lemma hmy_lemma_2_4 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 7 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {P : Finset (Finset V)} (hP : IsProjPlane q P)
    (l : V → Finset V) (hl_mem : ∀ v : V, l v ∈ P) (hl_inj : Function.Injective l)
    (U : Finset V) (hU_card : q ^ 2 - q + 3 ≤ U.card)
    (hsym : ∀ u ∈ U, ∀ v : V, u ∈ l v ↔ v ∈ l u) :
    ∀ x y : V, x ∈ l y ↔ y ∈ l x := by
  have hP_image : Finset.univ.image l = P := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro h hh
      rcases mem_image.mp hh with ⟨v, _, rfl⟩
      exact hl_mem v
    · rw [Finset.card_image_of_injective _ hl_inj, Finset.card_univ, hV, hP.2.1]
  have hbij : ∀ h ∈ P, ∃! v : V, l v = h := fun h hh => by
    have hh' : h ∈ Finset.univ.image l := hP_image ▸ hh
    rcases mem_image.mp hh' with ⟨v, _, rfl⟩
    exact ⟨v, rfl, fun w hw => hl_inj hw⟩
  have hdeg_rev : ∀ y : V, (Finset.univ.filter fun x : V => y ∈ l x).card = q + 1 := by
    intro y
    have himg : (Finset.univ.filter fun x : V => y ∈ l x).image l =
        P.filter fun h => y ∈ h := by
      ext h; simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hyx, rfl⟩; exact ⟨hl_mem x, hyx⟩
      · rintro ⟨hhP, hyh⟩
        obtain ⟨x, hx, _⟩ := hbij h hhP
        exact ⟨x, hx ▸ hyh, hx⟩
    rw [← Finset.card_image_of_injective _ hl_inj, himg]
    exact hP.2.2.1 y
  by_contra hnot
  obtain ⟨x0, y, hxy_ne⟩ : ∃ x0 y : V, ¬ (x0 ∈ l y ↔ y ∈ l x0) := by
    by_contra h; exact hnot (fun x y => by by_contra hc; exact h ⟨x, y, hc⟩)
  let W := Finset.univ \ U
  have hW_card : W.card ≤ 2 * q - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV]
    omega
  -- Pick y ∈ W where (l y ≠ l⁻¹ y)
  have hyW : y ∈ W := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hyU
    exact hxy_ne (hsym y hyU x0).symm
  let Py := W.filter fun x => y ∈ l x ∧ x ∉ l y
  let Ny := W.filter fun x => x ∈ l y ∧ y ∉ l x
  have hPN_eq : Py.card = Ny.card := by
    have hsub1 : (Finset.univ.filter fun x : V => y ∈ l x) \
        (Finset.univ.filter fun x : V => y ∈ l x ∧ x ∈ l y) = Py := by
      ext x; simp only [mem_sdiff, mem_filter, mem_univ, true_and, Py, W]
      constructor
      · rintro ⟨hyx, hnot⟩
        have hxn : x ∉ l y := fun h => hnot ⟨hyx, h⟩
        have hxU : x ∉ U := fun hxU => hxn ((hsym x hxU y).mpr hyx)
        exact ⟨hxU, hyx, hxn⟩
      · rintro ⟨_, hyx, hxn⟩; exact ⟨hyx, fun h => hxn h.2⟩
    have hsub2 : (Finset.univ.filter fun x : V => x ∈ l y) \
        (Finset.univ.filter fun x : V => y ∈ l x ∧ x ∈ l y) = Ny := by
      ext x; simp only [mem_sdiff, mem_filter, mem_univ, true_and, Ny, W]
      constructor
      · rintro ⟨hxy, hnot⟩
        have hyn : y ∉ l x := fun h => hnot ⟨h, hxy⟩
        have hxU : x ∉ U := fun hxU => hyn ((hsym x hxU y).mp hxy)
        exact ⟨hxU, hxy, hyn⟩
      · rintro ⟨_, hxy, hyn⟩; exact ⟨hxy, fun h => hyn h.1⟩
    have hle1 : (Finset.univ.filter fun x : V => y ∈ l x ∧ x ∈ l y) ⊆
        Finset.univ.filter fun x : V => y ∈ l x := fun x hx =>
      mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
    have hle2 : (Finset.univ.filter fun x : V => y ∈ l x ∧ x ∈ l y) ⊆
        Finset.univ.filter fun x : V => x ∈ l y := fun x hx =>
      mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.2⟩
    have hc1 : (Finset.univ.filter fun x : V => y ∈ l x).card = q + 1 := hdeg_rev y
    have hc2 : (Finset.univ.filter fun x : V => x ∈ l y).card = q + 1 := by
      rw [← hP.1.1 (l y) (hl_mem y)]
      congr 1; ext x; simp
    rw [← hsub1, ← hsub2, Finset.card_sdiff_of_subset hle1, Finset.card_sdiff_of_subset hle2,
      hc1, hc2]
  have hy_in_PN : Py.Nonempty ∨ Ny.Nonempty := by
    by_cases h1 : x0 ∈ l y
    · have h2 : y ∉ l x0 := fun h => hxy_ne (iff_of_true h1 h)
      have hx0U : x0 ∉ U := fun hxU => h2 ((hsym x0 hxU y).mp h1)
      exact Or.inr ⟨x0, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x0, hx0U⟩, h1, h2⟩⟩
    · have h2 : y ∈ l x0 := by by_contra h; exact hxy_ne (iff_of_false h1 h)
      have hx0U : x0 ∉ U := fun hxU => h1 ((hsym x0 hxU y).mpr h2)
      exact Or.inl ⟨x0, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x0, hx0U⟩, h2, h1⟩⟩
  let k := Ny.card
  have hk_pos : 1 ≤ k := by
    rcases hy_in_PN with hPne | hNne
    · dsimp only [k]; rw [← hPN_eq]; exact Finset.card_pos.mpr hPne
    · exact Finset.card_pos.mpr hNne
  have hy_nP : y ∉ Py := fun h => (mem_filter.mp h).2.2 (mem_filter.mp h).2.1
  have hy_nN : y ∉ Ny := fun h => (mem_filter.mp h).2.2 (mem_filter.mp h).2.1
  have hPN_disj : Disjoint Py Ny := by
    rw [Finset.disjoint_left]; intro x hxP hxN
    exact (mem_filter.mp hxP).2.2 (mem_filter.mp hxN).2.1
  have hk_bound : 2 * k + 1 ≤ W.card := by
    have hsub : insert y (Py ∪ Ny) ⊆ W := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hyW
      · rcases mem_union.mp hx with hx | hx
        · exact (mem_filter.mp hx).1
        · exact (mem_filter.mp hx).1
    have hynU : y ∉ Py ∪ Ny := fun h => by
      rcases mem_union.mp h with h | h <;> [exact hy_nP h; exact hy_nN h]
    calc 2 * k + 1 = Py.card + Ny.card + 1 := by omega
      _ = (insert y (Py ∪ Ny)).card := by
          rw [Finset.card_insert_of_notMem hynU, Finset.card_union_of_disjoint hPN_disj]
      _ ≤ W.card := Finset.card_le_card hsub
  have hk_le : k ≤ q - 2 := by omega
  -- Define v : V → ℤ and z : V → ℤ
  let v : V → ℤ := fun x => (if y ∈ l x then 1 else 0) - (if x ∈ l y then 1 else 0)
  have hv_eq : ∀ x : V, v x = (if x ∈ Py then 1 else 0) - (if x ∈ Ny then 1 else 0) := by
    intro x
    by_cases hxU : x ∈ U
    · have h1 : y ∈ l x ↔ x ∈ l y := (hsym x hxU y).symm
      have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 hxU
      have hP : x ∉ Py := fun h => hxW (mem_filter.mp h).1
      have hN : x ∉ Ny := fun h => hxW (mem_filter.mp h).1
      simp [v, h1, hP, hN]
    · have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_univ x, hxU⟩
      by_cases h1 : y ∈ l x <;> by_cases h2 : x ∈ l y <;>
        simp [v, Py, Ny, hxW, h1, h2]
  have hv_sum : ∑ x : V, v x = 0 := by
    have h1 : ∑ x : V, (if y ∈ l x then (1 : ℤ) else 0) = (q : ℤ) + 1 := by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc := hdeg_rev y
      exact_mod_cast hc
    have h2 : ∑ x : V, (if x ∈ l y then (1 : ℤ) else 0) = (q : ℤ) + 1 := by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : (Finset.univ.filter fun x : V => x ∈ l y).card = q + 1 := by
        rw [← hP.1.1 (l y) (hl_mem y)]; congr 1; ext x; simp
      exact_mod_cast hc
    simp_rw [v, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hv_sq : ∑ x : V, (v x) ^ 2 = 2 * (k : ℤ) := by
    have hterm : ∀ x : V, (v x) ^ 2 = (if x ∈ Py then 1 else 0) + (if x ∈ Ny then 1 else 0) := by
      intro x; rw [hv_eq x]
      by_cases h1 : x ∈ Py <;> by_cases h2 : x ∈ Ny
      · exfalso; exact Finset.disjoint_left.mp hPN_disj h1 h2
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have hP_c : (Finset.univ.filter fun x : V => x ∈ Py).card = k := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]; exact hPN_eq
    have hN_c : (Finset.univ.filter fun x : V => x ∈ Ny).card = k := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hP_c, hN_c]; ring
  let z : V → ℤ := fun u => ∑ x : V, (if x ∈ l u then (1 : ℤ) else 0) * v x
  have hz_U : ∀ u ∈ U, z u = 0 := by
    intro u hu
    have huy : u ≠ y := fun heq => (mem_sdiff.mp hyW).2 (heq ▸ hu)
    have h1 : ∑ x : V, (if x ∈ l u then (1 : ℤ) else 0) * (if y ∈ l x then 1 else 0) = 1 := by
      have hterm : ∀ x : V, (if x ∈ l u then (1 : ℤ) else 0) * (if y ∈ l x then 1 else 0) =
          if u ∈ l x ∧ y ∈ l x then 1 else 0 := fun x => by
        simp only [hsym u hu x]
        by_cases hu1 : u ∈ l x <;> by_cases hy1 : y ∈ l x <;> simp [hy1]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      obtain ⟨l0, ⟨hl0P, hul0, hyl0⟩, hl0_uniq⟩ := hP.2.2.2 u y huy
      obtain ⟨x0, hx0, hx0_uniq⟩ := hbij l0 hl0P
      have hfilt : (Finset.univ.filter fun x : V => u ∈ l x ∧ y ∈ l x) = {x0} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨hux, hyx⟩
          exact hl_inj (hx0 ▸ (hl0_uniq (l x) ⟨hl_mem x, hux, hyx⟩))
        · rintro rfl; exact ⟨hx0.symm ▸ hul0, hx0.symm ▸ hyl0⟩
      rw [hfilt, Finset.card_singleton]; norm_num
    have h2 : ∑ x : V, (if x ∈ l u then (1 : ℤ) else 0) * (if x ∈ l y then 1 else 0) = 1 := by
      have hterm : ∀ x : V, (if x ∈ l u then (1 : ℤ) else 0) * (if x ∈ l y then 1 else 0) =
          if x ∈ l u ∩ l y then 1 else 0 := fun x => by
        by_cases hu1 : x ∈ l u <;> by_cases hy1 : x ∈ l y <;> simp [hu1, hy1]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hinter := hP.1.2 (l u) (hl_mem u) (l y) (hl_mem y) (hl_inj.ne huy)
      have hfilt : (Finset.univ.filter fun x : V => x ∈ l u ∩ l y) = l u ∩ l y := by
        ext x; simp
      rw [hfilt, hinter]; norm_num
    have hz_eq : z u = (∑ x : V, (if x ∈ l u then (1 : ℤ) else 0) * (if y ∈ l x then 1 else 0)) -
        (∑ x : V, (if x ∈ l u then (1 : ℤ) else 0) * (if x ∈ l y then 1 else 0)) := by
      simp only [z, v, mul_sub, Finset.sum_sub_distrib]
    rw [hz_eq, h1, h2, sub_self]
  have hz_sq_all : ∑ u : V, (z u) ^ 2 = 2 * (q : ℤ) * (k : ℤ) := by
    have hsq : ∀ u : V, (z u) ^ 2 = ∑ x1 : V, ∑ x2 : V,
        (if x1 ∈ l u ∧ x2 ∈ l u then (1 : ℤ) else 0) * (v x1 * v x2) := fun u => by
      simp only [z, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
      by_cases h1 : x1 ∈ l u <;> by_cases h2 : x2 ∈ l u <;> simp [h1, h2]; ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap : (∑ x1 : V, ∑ u : V, ∑ x2 : V,
        (if x1 ∈ l u ∧ x2 ∈ l u then (1 : ℤ) else 0) * (v x1 * v x2)) =
        ∑ x1 : V, ∑ x2 : V, (∑ u : V, if x1 ∈ l u ∧ x2 ∈ l u then (1 : ℤ) else 0) *
          (v x1 * v x2) := by
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [← Finset.sum_mul]
    rw [hswap]
    have hinner : ∀ x1 x2 : V,
        (∑ u : V, if x1 ∈ l u ∧ x2 ∈ l u then (1 : ℤ) else 0) =
          (if x1 = x2 then (q : ℤ) else 0) + 1 := fun x1 x2 => by
      by_cases h12 : x1 = x2
      · subst h12
        simp only [and_self, reduceIte]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc := hdeg_rev x1
        have hq1 : (Finset.univ.filter fun u : V => x1 ∈ l u).card = q + 1 := hc
        exact_mod_cast hq1
      · simp only [h12, reduceIte, zero_add]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        obtain ⟨l0, ⟨hl0P, hx1l0, hx2l0⟩, hl0_uniq⟩ := hP.2.2.2 x1 x2 h12
        obtain ⟨u0, hu0, _⟩ := hbij l0 hl0P
        have hfilt : (Finset.univ.filter fun u : V => x1 ∈ l u ∧ x2 ∈ l u) = {u0} := by
          ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩; exact hl_inj (hu0 ▸ hl0_uniq (l u) ⟨hl_mem u, h1, h2⟩)
          · rintro rfl; exact ⟨hu0.symm ▸ hx1l0, hu0.symm ▸ hx2l0⟩
        rw [hfilt, Finset.card_singleton]; norm_num
    have hcalc : (∑ x1 : V, ∑ x2 : V,
        ((if x1 = x2 then (q : ℤ) else 0) + 1) * (v x1 * v x2)) =
        (q : ℤ) * (∑ x : V, (v x) ^ 2) + (∑ x : V, v x) ^ 2 := by
      have hterm : ∀ x1 x2 : V, ((if x1 = x2 then (q : ℤ) else 0) + 1) * (v x1 * v x2) =
          (if x1 = x2 then (q : ℤ) * (v x1) ^ 2 else 0) + v x1 * v x2 := fun x1 x2 => by
        by_cases h12 : x1 = x2
        · subst h12; simp; ring
        · simp [h12]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, reduceIte,
        ← Finset.mul_sum, sq, Finset.sum_mul]
    calc ∑ x1 : V, ∑ x2 : V, (∑ u : V, if x1 ∈ l u ∧ x2 ∈ l u then (1 : ℤ) else 0) *
          (v x1 * v x2)
        = ∑ x1 : V, ∑ x2 : V, ((if x1 = x2 then (q : ℤ) else 0) + 1) * (v x1 * v x2) := by
          refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
          rw [hinner x1 x2]
      _ = (q : ℤ) * (∑ x : V, (v x) ^ 2) + (∑ x : V, v x) ^ 2 := hcalc
      _ = 2 * (q : ℤ) * (k : ℤ) := by rw [hv_sq, hv_sum]; ring
  have hz_sq_W : ∑ w ∈ W, (z w) ^ 2 = 2 * (q : ℤ) * (k : ℤ) := by
    rw [← hz_sq_all]
    rw [← Finset.sum_sdiff (Finset.subset_univ U)]
    have h0 : ∑ u ∈ U, (z u) ^ 2 = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [hz_U u hu]; simp
    rw [h0, add_zero]
  let a : V → ℕ := fun w => (l w ∩ Py).card
  let b : V → ℕ := fun w => (l w ∩ Ny).card
  have hz_ab : ∀ w : V, z w = (a w : ℤ) - (b w : ℤ) := fun w => by
    have hterm : ∀ x : V, (if x ∈ l w then (1 : ℤ) else 0) * v x =
        (if x ∈ l w ∩ Py then 1 else 0) - (if x ∈ l w ∩ Ny then 1 else 0) := fun x => by
      rw [hv_eq x]
      by_cases h1 : x ∈ l w <;> by_cases h2 : x ∈ Py <;> by_cases h3 : x ∈ Ny <;>
        simp [h1, h2, h3]
    simp_rw [z, hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  have hz_sum_W : ∑ w ∈ W, z w = 0 := by
    have h_all : ∑ w : V, z w = 0 := by
      simp_rw [z]
      rw [Finset.sum_comm]
      have hterm : ∀ x : V, (∑ w : V, (if x ∈ l w then (1 : ℤ) else 0) * v x) =
          ((q : ℤ) + 1) * v x := fun x => by
        simp only [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        have hc : (Finset.univ.filter fun w : V => x ∈ l w).card = q + 1 := hdeg_rev x
        rw [show ((Finset.univ.filter fun w : V => x ∈ l w).card : ℤ) = (q : ℤ) + 1 by
          exact_mod_cast hc]
      simp_rw [hterm, ← Finset.mul_sum, hv_sum, mul_zero]
    rw [← Finset.sum_sdiff (Finset.subset_univ U)] at h_all
    have h0 : ∑ u ∈ U, z u = 0 := Finset.sum_eq_zero fun u hu => hz_U u hu
    rw [h0, add_zero] at h_all
    exact h_all
  have ha_y : a y = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact (mem_filter.mp (mem_inter.mp hx).2).2.2 (mem_inter.mp hx).1
  have hb_y : b y = k := by
    have heq : l y ∩ Ny = Ny := by
      ext x; simp only [mem_inter, Ny, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩
    dsimp [b]; rw [heq]
  have hb_le1 : ∀ w ∈ W.erase y, b w ≤ 1 := fun w hw => by
    have hne : w ≠ y := (mem_erase.mp hw).1
    have h12 := hP.1.2 (l w) (hl_mem w) (l y) (hl_mem y) (hl_inj.ne hne)
    have hsub : l w ∩ Ny ⊆ l w ∩ l y :=
      Finset.inter_subset_inter Finset.Subset.rfl fun x hx => (mem_filter.mp hx).2.1
    exact le_trans (Finset.card_le_card hsub) (by rw [h12])
  have ha_le_k : ∀ w : V, a w ≤ k := fun w => by
    calc a w ≤ Py.card := Finset.card_le_card Finset.inter_subset_right
      _ = k := hPN_eq
  by_cases hk1 : k = 1
  · have hz_le1 : ∀ w ∈ W, (z w) ^ 2 ≤ 1 := fun w _ => by
      have ha1 : a w ≤ 1 := hk1 ▸ ha_le_k w
      have hb1 : b w ≤ 1 := by
        calc b w ≤ Ny.card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := hk1
      rw [hz_ab w]
      interval_cases (a w) <;> interval_cases (b w) <;> norm_num
    have hsum_le : ∑ w ∈ W, (z w) ^ 2 ≤ (W.card : ℤ) := by
      calc ∑ w ∈ W, (z w) ^ 2 ≤ ∑ _w ∈ W, (1 : ℤ) := Finset.sum_le_sum hz_le1
        _ = (W.card : ℤ) := by simp
    rw [hz_sq_W, hk1] at hsum_le
    omega
  · have hk2 : 2 ≤ k := by omega
    have hsum_pair : ∑ w ∈ W.erase y, a w * (a w - 1) ≤ k * (k - 1) := by
      have h1 : ∀ w ∈ W.erase y, a w * (a w - 1) =
          ((l w ∩ Py).offDiag).card := fun w _ => by
        rw [Finset.offDiag_card]; dsimp [a]
        cases (l w ∩ Py).card with
        | zero => simp
        | succ n =>
          have hsub : (n + 1) * (n + 1) - (n + 1) = (n + 1) * n := by
            zify [show n + 1 ≤ (n + 1) * (n + 1) by nlinarith]; ring
          exact hsub.symm
      rw [Finset.sum_congr rfl h1]
      have hdisj : ((W.erase y) : Set V).PairwiseDisjoint fun w => (l w ∩ Py).offDiag := by
        intro w1 _ w2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_offDiag, mem_inter] at hp1 hp2
        have h12 := hP.1.2 (l w1) (hl_mem w1) (l w2) (hl_mem w2) (hl_inj.ne hne)
        have hsub : ({p.1, p.2} : Finset V) ⊆ l w1 ∩ l w2 := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact mem_inter.mpr ⟨hp1.1.1, hp2.1.1⟩
          · exact mem_inter.mpr ⟨hp1.2.1.1, hp2.2.1.1⟩
        have : 2 ≤ (l w1 ∩ l w2).card :=
          le_trans (by rw [Finset.card_pair hp1.2.2]) (Finset.card_le_card hsub)
        omega
      rw [← Finset.card_biUnion hdisj]
      have hsub : (W.erase y).biUnion (fun w => (l w ∩ Py).offDiag) ⊆ Py.offDiag := by
        intro p hp
        rcases mem_biUnion.mp hp with ⟨w, _, hpw⟩
        simp only [Finset.mem_offDiag, mem_inter] at hpw ⊢
        exact ⟨hpw.1.2, hpw.2.1.2, hpw.2.2⟩
      calc ((W.erase y).biUnion fun w => (l w ∩ Py).offDiag).card
          ≤ Py.offDiag.card := Finset.card_le_card hsub
        _ = k * (k - 1) := by
            rw [Finset.offDiag_card, hPN_eq]
            dsimp only [k]
            cases Ny.card with
            | zero => simp
            | succ n =>
              have hsub : (n + 1) * (n + 1) - (n + 1) = (n + 1) * n := by
                zify [show n + 1 ≤ (n + 1) * (n + 1) by nlinarith]; ring
              exact hsub
    let W0 := (W.erase y).filter fun w => b w = 0
    let W1 := (W.erase y).filter fun w => b w = 1
    have hW_part : W0.card + W1.card = (W.erase y).card := by
      have hdisj : Disjoint W0 W1 := by
        rw [Finset.disjoint_left]; intro w h0 h1
        have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
      have hunion : W0 ∪ W1 = W.erase y := by
        ext w; simp only [mem_union, W0, W1, mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hw; have hb := hb_le1 w hw
          by_cases h0 : b w = 0
          · exact Or.inl ⟨hw, h0⟩
          · exact Or.inr ⟨hw, by omega⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hsum_ab : ∑ w ∈ W.erase y, a w = k + W1.card := by
      have hzy : z y = -(k : ℤ) := by rw [hz_ab y, ha_y, hb_y]; simp
      have h0 : z y + ∑ w ∈ W.erase y, z w = 0 := by
        rw [Finset.add_sum_erase W z hyW]; exact hz_sum_W
      have h1 : (∑ w ∈ W.erase y, (a w : ℤ)) = (k : ℤ) + ∑ w ∈ W.erase y, (b w : ℤ) := by
        have hzw : ∑ w ∈ W.erase y, z w =
            (∑ w ∈ W.erase y, (a w : ℤ)) - ∑ w ∈ W.erase y, (b w : ℤ) := by
          simp_rw [hz_ab, Finset.sum_sub_distrib]
        linarith
      have h2 : ∑ w ∈ W.erase y, b w = W1.card := by
        rw [← Finset.sum_filter_add_sum_filter_not (W.erase y) (fun w => b w = 1)]
        have h_eq1 : ∑ w ∈ (W.erase y).filter (fun w => b w = 1), b w = W1.card := by
          have : ∀ w ∈ (W.erase y).filter (fun w => b w = 1), b w = 1 := fun w hw =>
            (mem_filter.mp hw).2
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
        have h_eq0 : ∑ w ∈ (W.erase y).filter (fun w => ¬ b w = 1), b w = 0 :=
          Finset.sum_eq_zero fun w hw => by
            have := hb_le1 w (mem_filter.mp hw).1
            have := (mem_filter.mp hw).2
            omega
        rw [h_eq1, h_eq0, add_zero]
      have h3 : ∑ w ∈ W.erase y, a w = k + ∑ w ∈ W.erase y, b w := by exact_mod_cast h1
      rw [h3, h2]
    have hz_sq_erase : ∑ w ∈ W.erase y, (z w) ^ 2 ≤
        ((k * (k - 1) + ∑ w ∈ W0, a w + W1.card : ℕ) : ℤ) := by
      have hterm : ∀ w ∈ W.erase y, (z w) ^ 2 ≤
          ((a w * (a w - 1) + (if b w = 0 then a w else 1) : ℕ) : ℤ) := fun w hw => by
        rw [hz_ab w]
        have hb := hb_le1 w hw
        rcases Nat.eq_zero_or_pos (a w) with ha0 | ha1
        · rw [ha0]; rcases Nat.eq_zero_or_pos (b w) with hb0 | hb1
          · rw [hb0]; norm_num
          · have : b w = 1 := by omega
            rw [this]; norm_num
        · rcases Nat.eq_zero_or_pos (b w) with hb0 | hb1
          · rw [hb0]
            have hsq_eq : ((a w * (a w - 1) + a w : ℕ) : ℤ) = (a w : ℤ) ^ 2 := by
              have hnat : a w * (a w - 1) + a w = a w * a w := by
                cases h_aw : a w with
                | zero => simp
                | succ m => simp; ring
              rw [hnat]; push_cast; ring
            simp only [ite_true, sub_zero, Nat.cast_zero]
            rw [hsq_eq]
          · have : b w = 1 := by omega
            rw [this]
            have hsub_z : ((a w - 1 : ℕ) : ℤ) = (a w : ℤ) - 1 := by
              rw [Nat.cast_sub ha1]; simp
            have hsq_le : ((a w : ℤ) - 1) ^ 2 ≤ ((a w * (a w - 1) + 1 : ℕ) : ℤ) := by
              have h_eq : ((a w * (a w - 1) + 1 : ℕ) : ℤ) = (a w : ℤ) * ((a w : ℤ) - 1) + 1 := by
                push_cast [hsub_z]; ring
              rw [h_eq]
              have : (a w : ℤ) ≥ 1 := by exact_mod_cast ha1
              nlinarith
            simpa using hsq_le
      calc ∑ w ∈ W.erase y, (z w) ^ 2
          ≤ ∑ w ∈ W.erase y, ((a w * (a w - 1) + (if b w = 0 then a w else 1) : ℕ) : ℤ) :=
            Finset.sum_le_sum hterm
        _ = ((∑ w ∈ W.erase y, a w * (a w - 1) +
              ∑ w ∈ W.erase y, (if b w = 0 then a w else 1) : ℕ) : ℤ) := by
            push_cast; simp [Finset.sum_add_distrib]
        _ ≤ ((k * (k - 1) + ∑ w ∈ W0, a w + W1.card : ℕ) : ℤ) := by
            norm_cast
            have h_if : ∑ w ∈ W.erase y, (if b w = 0 then a w else 1) =
                ∑ w ∈ W0, a w + W1.card := by
              rw [← Finset.sum_filter_add_sum_filter_not (W.erase y) (fun w => b w = 0)]
              have h1 : ∑ w ∈ W0, (if b w = 0 then a w else 1) = ∑ w ∈ W0, a w :=
                Finset.sum_congr rfl fun w hw => ite_eq_left (mem_filter.mp hw).2
              have h2 : ∑ w ∈ (W.erase y).filter (fun w => ¬ b w = 0),
                  (if b w = 0 then a w else 1) = W1.card := by
                have hf : (W.erase y).filter (fun w => ¬ b w = 0) = W1 := by
                  ext w; simp only [mem_filter, W1]; constructor
                  · rintro ⟨hw, hne⟩; exact ⟨hw, by have := hb_le1 w hw; omega⟩
                  · rintro ⟨hw, h1⟩; exact ⟨hw, by omega⟩
                rw [hf]
                have hc : ∀ w ∈ W1, (if b w = 0 then a w else 1) = 1 := fun w hw =>
                  ite_eq_right (by have := (mem_filter.mp hw).2; omega)
                rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
              rw [show (W.erase y).filter (fun w => b w = 0) = W0 by rfl, h1, h2]
            omega
    have h_a_split : ∑ w ∈ W0, a w + ∑ w ∈ W1, a w = k + W1.card := by
      have hf0 : (W.erase y).filter (fun w => b w = 0) = W0 := rfl
      have hf : (W.erase y).filter (fun w => ¬ b w = 0) = W1 := by
        ext w; simp only [mem_filter, W1]; constructor
        · rintro ⟨hw, hne⟩; exact ⟨hw, by have := hb_le1 w hw; omega⟩
        · rintro ⟨hw, h1⟩; exact ⟨hw, by omega⟩
      rw [← hsum_ab, ← Finset.sum_filter_add_sum_filter_not (W.erase y) (fun w => b w = 0),
        hf0, hf]
    have h_zy_sq : (z y) ^ 2 = (k : ℤ) ^ 2 := by rw [hz_ab y, ha_y, hb_y]; simp
    have h_total : 2 * (q : ℤ) * (k : ℤ) ≤
        2 * (k : ℤ) ^ 2 + 2 * (W1.card : ℤ) - (∑ w ∈ W1, (a w : ℤ)) := by
      have hsplit : ∑ w ∈ W, (z w) ^ 2 = (z y) ^ 2 + ∑ w ∈ W.erase y, (z w) ^ 2 :=
        (Finset.add_sum_erase W (fun w => (z w) ^ 2) hyW).symm
      have h1 : (k : ℤ) * ((k - 1 : ℕ) : ℤ) = (k : ℤ) ^ 2 - (k : ℤ) := by
        zify [show 1 ≤ k by omega]; ring
      rw [hz_sq_W, h_zy_sq] at hsplit
      have h2 := hz_sq_erase
      have h3 : (∑ w ∈ W0, (a w : ℤ)) + (∑ w ∈ W1, (a w : ℤ)) = (k : ℤ) + (W1.card : ℤ) := by
        exact_mod_cast h_a_split
      push_cast at h2
      rw [h1] at h2
      linarith
    have hW_erase_card : (W.erase y).card ≤ 2 * q - 3 := by
      rw [Finset.card_erase_of_mem hyW]; omega
    have hW1_le : W1.card ≤ 2 * q - 3 := by omega
    have h_prod : 2 * k * (q - k) ≤ 2 * W1.card - ∑ w ∈ W1, a w := by
      have h_nat : (2 * (k : ℤ) * ((q : ℤ) - (k : ℤ))) ≤
          2 * (W1.card : ℤ) - (∑ w ∈ W1, (a w : ℤ)) := by linarith
      have hpos_z : (0 : ℤ) ≤ 2 * (k : ℤ) * ((q : ℤ) - (k : ℤ)) := by
        have h1 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
        have h2 : (0 : ℤ) ≤ (q : ℤ) - (k : ℤ) := by
          have : k ≤ q := by omega
          omega
        exact mul_nonneg (mul_nonneg (by norm_num) h1) h2
      have h_le_sum : ∑ w ∈ W1, a w ≤ 2 * W1.card := by
        have h_z : (0 : ℤ) ≤ 2 * (W1.card : ℤ) - (∑ w ∈ W1, (a w : ℤ)) :=
          le_trans hpos_z h_nat
        have h_z2 : (∑ w ∈ W1, (a w : ℤ)) ≤ 2 * (W1.card : ℤ) := by linarith
        exact_mod_cast h_z2
      have h_lhs : ((2 * k * (q - k) : ℕ) : ℤ) = 2 * (k : ℤ) * ((q : ℤ) - (k : ℤ)) := by
        zify [show k ≤ q by omega]
      have h_rhs : ((2 * W1.card - ∑ w ∈ W1, a w : ℕ) : ℤ) =
          2 * (W1.card : ℤ) - (∑ w ∈ W1, (a w : ℤ)) := by
        zify [h_le_sum]
      exact_mod_cast (h_lhs ▸ h_rhs ▸ h_nat)
    have h_prod_le : k * (q - k) ≤ 2 * q - 3 := by
      have h_prod' : 2 * (k * (q - k)) ≤ 2 * W1.card - ∑ w ∈ W1, a w := by
        rw [← mul_assoc]; exact h_prod
      have : 2 * (k * (q - k)) ≤ 2 * (2 * q - 3) := by omega
      omega
    have hk_quad : ∀ a b : ℕ, 3 ≤ a → a ≤ b - 3 → 3 * (b - 3) ≤ a * (b - a) := by
      intro a b ha hab
      have h1 : (a - 3) * (b - 3 - a) ≥ 0 := Nat.zero_le _
      have h2 : a * (b - a) = 3 * (b - 3) + (a - 3) * (b - 3 - a) := by
        have hba : a ≤ b := by omega
        have hb3 : 3 ≤ b := by omega
        zify [hba, hb3, ha, show a ≤ b - 3 from hab]
        ring
      omega
    by_cases hk_mid : 3 ≤ k ∧ k ≤ q - 3
    · have hle1 : 3 * (q - 3) ≤ k * (q - k) := hk_quad k q hk_mid.1 hk_mid.2
      have hle2 : 3 * (q - 3) ≤ 2 * q - 3 := le_trans hle1 h_prod_le
      have h_q6 := hq_le6_aux q hle2
      omega
    · have haW0_le : ∑ w ∈ W0, a w ≤ k * W0.card := by
        calc ∑ w ∈ W0, a w ≤ ∑ _w ∈ W0, k := Finset.sum_le_sum fun w _ => ha_le_k w
          _ = k * W0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hw_le : W0.card + W1.card ≤ 2 * q - 3 := by omega
      have h_prod' : 2 * (k * (q - k)) ≤ 2 * W1.card - ∑ w ∈ W1, a w := by
        rw [← mul_assoc]; exact h_prod
      exact hmy_lemma_2_4_tail hq hk2 hk_le hk_mid hw_le h_a_split haW0_le h_prod'

end HmyPrelims

section HmySection4

/-- Theorem 3.2 statement (stability for `Δ(G) ≤ q + 1`). -/
def HmyThm32Stmt : Prop :=
  ∀ (ε : ℚ), 0 < ε → ε < 1 →
    ∃ Q0 : ℕ, ∀ (q : ℕ), Q0 ≤ q → Even q →
      ∀ (G : SimpleGraph (Fin (q ^ 2 + q + 1))) [DecidableRel G.Adj],
        C4Free G →
        (∀ v, G.degree v ≤ q + 1) →
        (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ) →
        ∃ (P : PolarityGraph q (Fin (q ^ 2 + q + 1))), G ≤ P.graph

/-- Deficiency `f(v) = max(q + 1 - d(v), 0)` as a natural number. -/
def hmyDef {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) : ℕ :=
  q + 1 - G.degree v

lemma hmyDef_add_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) (h : G.degree v ≤ q + 1) :
    hmyDef G q v + G.degree v = q + 1 := by
  unfold hmyDef; omega

/-- Proposition 2.11 (part 1): if `G` is `C₄`-free on `q² + q + 1` vertices and `d(v) = q + 2`,
then `∑_{u ∈ N(v)} f(u) ≥ q`. -/
lemma hmy_prop_2_11_high {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hV : Fintype.card V = q ^ 2 + q + 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    {v : V} (hv : G.degree v = q + 2) :
    q ≤ ∑ u ∈ G.neighborFinset v, hmyDef G q u := by
  have hdisj : ((G.neighborFinset v : Finset V) : Set V).PairwiseDisjoint
      fun u => (G.neighborFinset u).erase v := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [mem_erase, mem_neighborFinset] at hw1 hw2
    have h1 : v ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu1).symm,
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu2).symm⟩
    have h2 : w ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hw1.2, (mem_neighborFinset _ _ _).mpr hw2.2⟩
    have := Finset.one_lt_card.mpr ⟨v, h1, w, h2, hw1.1.symm⟩
    have := hfree u1 u2 hne
    omega
  have hsub : (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v) ⊆
      Finset.univ.erase v := by
    intro w hw
    rcases mem_biUnion.mp hw with ⟨u, _, hwu⟩
    exact mem_erase.mpr ⟨(mem_erase.mp hwu).1, mem_univ w⟩
  have hsum_deg : ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ q ^ 2 + q := by
    have hcard_eq :
        ∀ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card = G.degree u - 1 :=
      fun u hu => by
        have hvu : v ∈ G.neighborFinset u :=
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu).symm
        rw [card_erase_of_mem hvu, card_neighborFinset_eq_degree]
    calc ∑ u ∈ G.neighborFinset v, (G.degree u - 1)
        = ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card :=
            Finset.sum_congr rfl (fun u hu => (hcard_eq u hu).symm)
      _ = ((G.neighborFinset v).biUnion fun u => (G.neighborFinset u).erase v).card :=
            (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = q ^ 2 + q := by
            rw [card_erase_of_mem (mem_univ v), card_univ, hV]
            omega
  have hterm : ∀ u ∈ G.neighborFinset v,
      (q : ℤ) - ((G.degree u : ℤ) - 1) ≤ (hmyDef G q u : ℤ) := fun u _ => by
    unfold hmyDef; omega
  have hsum_z : (∑ u ∈ G.neighborFinset v, ((q : ℤ) - ((G.degree u : ℤ) - 1))) ≤
      ∑ u ∈ G.neighborFinset v, (hmyDef G q u : ℤ) := Finset.sum_le_sum hterm
  have hsum_deg_z : ∑ u ∈ G.neighborFinset v, ((G.degree u : ℤ) - 1) ≤ (q : ℤ) ^ 2 + q := by
    have : ∀ u ∈ G.neighborFinset v, ((G.degree u - 1 : ℕ) : ℤ) = (G.degree u : ℤ) - 1 :=
      fun u hu => by
        have h1 : 1 ≤ G.degree u := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _
            _).mp hu).symm⟩
        omega
    rw [← Finset.sum_congr rfl this]
    exact_mod_cast hsum_deg
  have hconst : ∑ _u ∈ G.neighborFinset v, (q : ℤ) = ((q : ℤ) + 2) * q := by
    rw [Finset.sum_const, card_neighborFinset_eq_degree, hv, nsmul_eq_mul]
    push_cast; ring
  rw [Finset.sum_sub_distrib, hconst] at hsum_z
  zify
  linarith

/-- Proposition 2.11 (part 2): if `Δ(G) ≤ q + 2`, then
`∑ v, f(v) = (q + 1) * |V| - 2 * e(G) + |S_{q+2}|`. -/
lemma hmy_prop_2_11_sum {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : ∀ v : V, G.degree v ≤ q + 2) :
    (∑ v : V, hmyDef G q v : ℤ) =
      ((q : ℤ) + 1) * (Fintype.card V : ℤ) - 2 * (G.edgeFinset.card : ℤ) +
        ((Finset.univ.filter fun v : V => G.degree v = q + 2).card : ℤ) := by
  have hterm : ∀ v : V, (hmyDef G q v : ℤ) =
      (q : ℤ) + 1 - (G.degree v : ℤ) + (if G.degree v = q + 2 then 1 else 0) := fun v => by
    have := hmax v
    unfold hmyDef
    split_ifs <;> omega
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hhs : (∑ v : V, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hfilt : (∑ v : V, if G.degree v = q + 2 then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun v : V => G.degree v = q + 2).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hhs, hfilt]
  ring

/-- Helper: in a `C₄`-free graph, `∑_{v ∈ S} (|N(v) \ C|).choose 2 ≤ (|V \ C|).choose 2` for any
`S, C : Finset V`. -/
lemma sum_choose_two_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G) (S C : Finset V) :
    ∑ v ∈ S, ((G.neighborFinset v \ C).card).choose 2 ≤
      ((Finset.univ \ C).card).choose 2 := by
  let P2 := ((Finset.univ \ C).powersetCard 2).filter fun s =>
    ∃ v ∈ S, s ⊆ G.neighborFinset v
  have hle_VC : P2.card ≤ ((Finset.univ \ C).card).choose 2 := by
    calc P2.card ≤ ((Finset.univ \ C).powersetCard 2).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = ((Finset.univ \ C).card).choose 2 := Finset.card_powersetCard 2 _
  have hsum_eq : ∑ v ∈ S, ((G.neighborFinset v \ C).card).choose 2 = P2.card := by
    let Bv := fun v : V => (G.neighborFinset v \ C).powersetCard 2
    have hcard_bv : ∀ v ∈ S, (Bv v).card = ((G.neighborFinset v \ C).card).choose 2 :=
      fun v _ => Finset.card_powersetCard 2 _
    have hdisj : (S : Set V).PairwiseDisjoint Bv := by
      intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Bv, mem_powersetCard] at hp1 hp2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp1.2
      have ha1 : a ∈ G.neighborFinset v1 := (mem_sdiff.mp (hp1.1 (by simp))).1
      have hb1 : b ∈ G.neighborFinset v1 := (mem_sdiff.mp (hp1.1 (by simp))).1
      have ha2 : a ∈ G.neighborFinset v2 := (mem_sdiff.mp (hp2.1 (by simp))).1
      have hb2 : b ∈ G.neighborFinset v2 := (mem_sdiff.mp (hp2.1 (by simp))).1
      have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v1 ∩ G.neighborFinset v2 := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
      have h2 := Finset.one_lt_card.mpr ⟨a, hsub (by simp), b, hsub (by simp), hab⟩
      have := hfree v1 v2 hne
      omega
    have hbi_eq : S.biUnion Bv = P2 := by
      ext s
      simp only [mem_biUnion, Bv, mem_powersetCard, P2, mem_filter]
      constructor
      · rintro ⟨v, hvS, hs_sub, hs_card⟩
        refine ⟨⟨fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp (hs_sub hx)).2⟩,
          hs_card⟩, v, hvS, fun x hx => (mem_sdiff.mp (hs_sub hx)).1⟩
      · rintro ⟨⟨hs_sub, hs_card⟩, v, hvS, hv_sub⟩
        exact ⟨v, hvS, fun x hx => mem_sdiff.mpr ⟨hv_sub hx, (mem_sdiff.mp (hs_sub hx)).2⟩,
          hs_card⟩
    rw [← hbi_eq, Finset.card_biUnion hdisj]
    exact (Finset.sum_congr rfl hcard_bv).symm
  exact hsum_eq ▸ hle_VC

/-- HMY Claim 4.1: for large `q` (`(1 - c) * q ≥ 10`), `Δ(G) ≤ q + 2`. -/
lemma hmy_claim_4_1 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) (hq_big : 10 ≤ (1 - c) * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (he : (EqNum q : ℚ) - c * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ)) :
    ∀ v : V, G.degree v ≤ q + 2 := by
  have hq10 : 10 ≤ q := by
    have : (1 - c) * (q : ℚ) < (q : ℚ) := by nlinarith
    exact_mod_cast (by linarith : (10 : ℚ) ≤ q)
  by_contra hno
  push Not at hno
  obtain ⟨v1, hv1⟩ := hno
  set Δ := G.degree v1
  have hΔ_lo : q + 3 ≤ Δ := hv1
  have hΔ_hi : Δ ≤ q ^ 2 + q := by
    have hlt := G.degree_lt_card_verts v1
    rw [hV] at hlt
    omega
  let S := Finset.univ.erase v1
  let C := G.neighborFinset v1
  have hT_hi : ∑ v ∈ S, ((G.neighborFinset v \ C).card).choose 2 ≤
      ((Finset.univ \ C).card).choose 2 := sum_choose_two_sdiff_le G hfree S C
  have hVC : (Finset.univ \ C).card = q ^ 2 + q + 1 - Δ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hV,
      card_neighborFinset_eq_degree]
  have hsum_lo : ∀ v ∈ S, G.degree v - 1 ≤ (G.neighborFinset v \ C).card := by
    intro v hv
    have hvn : v ≠ v1 := (Finset.mem_erase.mp hv).1
    have hinter : (G.neighborFinset v ∩ C).card ≤ 1 := hfree v v1 hvn
    have hsub := Finset.card_sdiff_add_card_inter (G.neighborFinset v) C
    rw [card_neighborFinset_eq_degree] at hsub
    omega
  have h2e : (q : ℚ) * ((q : ℚ) + 1) ^ 2 - c * (q : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := by
    have h2Eq : (2 * EqNum q : ℚ) = (q : ℚ) * ((q : ℚ) + 1) ^ 2 := by
      exact_mod_cast two_mul_EqNum hq_even
    linarith
  have hsum_deg_S : (∑ v ∈ S, (G.degree v - 1 : ℤ)) ≥
      ((q : ℤ) ^ 2 + q) * (q - 1) + ((q : ℤ) ^ 2 + 2 - Δ) := by
    have hS_deg : (∑ v ∈ S, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) - Δ := by
      have hhs : (∑ v : V, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v1)] at hhs
      change (Δ : ℤ) + ∑ v ∈ S, (G.degree v : ℤ) = 2 * (G.edgeFinset.card : ℤ) at hhs
      omega
    have h2e_z : (q : ℚ) * ((q : ℚ) + 1) ^ 2 - c * (q : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := h2e
    have hcq : c * (q : ℚ) ≤ (q : ℚ) - 10 := by linarith
    have h2e_int : (q : ℤ) * ((q : ℤ) + 1) ^ 2 - ((q : ℤ) - 10) ≤
        2 * (G.edgeFinset.card : ℤ) := by
      exact_mod_cast (by linarith :
        ((q : ℚ) * ((q : ℚ) + 1) ^ 2 - ((q : ℚ) - 10)) ≤ 2 * (G.edgeFinset.card : ℚ))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v1),
      Finset.card_univ, hV, nsmul_eq_mul, mul_one, hS_deg]
    push_cast
    linarith
  have hconv := sum_choose_two_ge S (fun v => (G.neighborFinset v \ C).card) (q - 1)
  have hS_card : S.card = q ^ 2 + q := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v1), Finset.card_univ, hV]; omega
  have hsum_card_lo : ∑ v ∈ S, (G.degree v - 1) ≤
      ∑ v ∈ S, (G.neighborFinset v \ C).card := Finset.sum_le_sum hsum_lo
  have h2choose_vc : 2 * ((Finset.univ \ C).card).choose 2 =
      (Finset.univ \ C).card * ((Finset.univ \ C).card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _))
  have h_ineq : 2 * (q - 1) * (∑ v ∈ S, (G.degree v - 1)) ≤
      (Finset.univ \ C).card * ((Finset.univ \ C).card - 1) + S.card * ((q - 1) * q) := by
    have hq_sub : q - 1 + 1 = q := by omega
    rw [hq_sub] at hconv
    calc 2 * (q - 1) * (∑ v ∈ S, (G.degree v - 1))
        ≤ 2 * (q - 1) * (∑ v ∈ S, (G.neighborFinset v \ C).card) :=
          Nat.mul_le_mul_left _ hsum_card_lo
      _ ≤ 2 * (∑ v ∈ S, ((G.neighborFinset v \ C).card).choose 2) + S.card * ((q - 1) * q) := hconv
      _ ≤ 2 * ((Finset.univ \ C).card).choose 2 + S.card * ((q - 1) * q) := by
          omega
      _ = (Finset.univ \ C).card * ((Finset.univ \ C).card - 1) + S.card * ((q - 1) * q) := by
          rw [h2choose_vc]
  rw [hVC, hS_card] at h_ineq
  zify [show 1 ≤ q by omega, show Δ ≤ q ^ 2 + q + 1 by omega,
    show 1 ≤ q ^ 2 + q + 1 - Δ by omega] at h_ineq
  have hsum_cast_le : ∑ v ∈ S, ((G.degree v : ℤ) - 1) ≤ ∑ v ∈ S, ((G.degree v - 1 : ℕ) : ℤ) :=
    Finset.sum_le_sum fun v _ => by omega
  have hmul_cast_le : 2 * ((q : ℤ) - 1) * ∑ v ∈ S, ((G.degree v : ℤ) - 1) ≤
      2 * ((q : ℤ) - 1) * ∑ v ∈ S, ((G.degree v - 1 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left hsum_cast_le (by omega)
  have h_quad : (Δ : ℤ) ^ 2 - (2 * (q : ℤ) ^ 2 + 3) * (Δ : ℤ) +
      (2 * (q : ℤ) ^ 3 + 5 * (q : ℤ) ^ 2 - 5 * (q : ℤ) + 4) ≥ 0 := by
    have h_low : 2 * ((q : ℤ) - 1) * ((q ^ 2 + q) * (q - 1) + (q ^ 2 + 2 - Δ)) ≤
        2 * ((q : ℤ) - 1) * ∑ v ∈ S, ((G.degree v : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hsum_deg_S (by omega)
    nlinarith
  have h_fact : ((Δ : ℤ) - ((q : ℤ) + 3)) * ((Δ : ℤ) - ((q : ℤ) ^ 2 + (q : ℤ))) ≤ 0 := by
    have h1 : (0 : ℤ) ≤ (Δ : ℤ) - ((q : ℤ) + 3) := by
      have : (q : ℤ) + 3 ≤ (Δ : ℤ) := by exact_mod_cast hΔ_lo
      linarith
    have h2 : (Δ : ℤ) - ((q : ℤ) ^ 2 + (q : ℤ)) ≤ 0 := by
      have : (Δ : ℤ) ≤ (q : ℤ) ^ 2 + (q : ℤ) := by exact_mod_cast hΔ_hi
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  nlinarith

/-- HMY Claim 4.2: for large `q`, any two vertices of degree `q + 2` have a common neighbor. -/
lemma hmy_claim_4_2 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) (hq_big : 20 ≤ (1 - c) * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (he : (EqNum q : ℚ) - c * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ))
    {v1 v2 : V} (hv1 : G.degree v1 = q + 2) (hv2 : G.degree v2 = q + 2) (hne : v1 ≠ v2) :
    (G.neighborFinset v1 ∩ G.neighborFinset v2).Nonempty := by
  have hq20 : 20 ≤ q := by
    have : (1 - c) * (q : ℚ) < (q : ℚ) := by nlinarith
    exact_mod_cast (by linarith : (20 : ℚ) ≤ q)
  by_contra hno
  rw [Finset.not_nonempty_iff_eq_empty] at hno
  let S := (Finset.univ.erase v1).erase v2
  let C := G.neighborFinset v1 ∪ G.neighborFinset v2
  have hT_hi := sum_choose_two_sdiff_le G hfree S C
  have hC_card : C.card = 2 * (q + 2) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hno),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hv1, hv2]
    ring
  have hVC : (Finset.univ \ C).card = q ^ 2 + q + 1 - 2 * (q + 2) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hV, hC_card]
  have hS_card : S.card = q ^ 2 + q - 1 := by
    have hv2S : v2 ∈ Finset.univ.erase v1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v2⟩
    rw [Finset.card_erase_of_mem hv2S, Finset.card_erase_of_mem (Finset.mem_univ v1),
      Finset.card_univ, hV]
    omega
  have hsum_lo : ∀ v ∈ S, G.degree v - 2 ≤ (G.neighborFinset v \ C).card := by
    intro v hv
    have hv2ne : v ≠ v2 := (Finset.mem_erase.mp hv).1
    have hv1ne : v ≠ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have h1 : (G.neighborFinset v ∩ G.neighborFinset v1).card ≤ 1 := hfree v v1 hv1ne
    have h2 : (G.neighborFinset v ∩ G.neighborFinset v2).card ≤ 1 := hfree v v2 hv2ne
    have hsub : G.neighborFinset v ∩ C =
        (G.neighborFinset v ∩ G.neighborFinset v1) ∪ (G.neighborFinset v ∩ G.neighborFinset v2) :=
      Finset.inter_union_distrib_left _ _ _
    have hcard_inter : (G.neighborFinset v ∩ C).card ≤ 2 := by
      rw [hsub]
      calc ((G.neighborFinset v ∩ G.neighborFinset v1) ∪
              (G.neighborFinset v ∩ G.neighborFinset v2)).card
          ≤ (G.neighborFinset v ∩ G.neighborFinset v1).card +
            (G.neighborFinset v ∩ G.neighborFinset v2).card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    have h_eq := Finset.card_sdiff_add_card_inter (G.neighborFinset v) C
    rw [card_neighborFinset_eq_degree] at h_eq
    omega
  have h2e : (q : ℚ) * ((q : ℚ) + 1) ^ 2 - c * (q : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := by
    have h2Eq : (2 * EqNum q : ℚ) = (q : ℚ) * ((q : ℚ) + 1) ^ 2 := by
      exact_mod_cast two_mul_EqNum hq_even
    linarith
  have hS_deg : (∑ v ∈ S, ((G.neighborFinset v \ C).card : ℚ)) ≥
      (q : ℚ) ^ 3 - (3 + c) * (q : ℚ) - 2 := by
    have hS_sum : (∑ v ∈ S, (G.degree v : ℚ)) =
        2 * (G.edgeFinset.card : ℚ) - 2 * ((q : ℚ) + 2) := by
      have hhs : (∑ v : V, (G.degree v : ℚ)) = 2 * (G.edgeFinset.card : ℚ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      have hv2S : v2 ∈ Finset.univ.erase v1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v2⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v1),
        ← Finset.add_sum_erase _ _ hv2S] at hhs
      change (G.degree v1 : ℚ) + ((G.degree v2 : ℚ) + ∑ v ∈ S, (G.degree v : ℚ)) =
        2 * (G.edgeFinset.card : ℚ) at hhs
      rw [hv1, hv2] at hhs
      push_cast at hhs
      linarith
    have h1 : ∑ v ∈ S, ((G.degree v : ℚ) - 2) ≤
        ∑ v ∈ S, ((G.neighborFinset v \ C).card : ℚ) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hle := hsum_lo v hv
      have : (G.degree v : ℚ) - 2 ≤ ((G.degree v - 2 : ℕ) : ℚ) := by
        by_cases h2 : 2 ≤ G.degree v
        · rw [Nat.cast_sub h2]; norm_num
        · push Not at h2
          have : G.degree v - 2 = 0 := by omega
          rw [this]; simp
          linarith [show (G.degree v : ℚ) ≤ 1 by exact_mod_cast (by omega : G.degree v ≤ 1)]
      exact le_trans this (by exact_mod_cast hle)
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS_card, nsmul_eq_mul, hS_sum] at h1
    push_cast [show 1 ≤ q ^ 2 + q by omega] at h1
    linarith
  have hconv := sum_choose_two_ge S (fun v => (G.neighborFinset v \ C).card) (q - 1)
  have h2choose_vc : 2 * ((Finset.univ \ C).card).choose 2 =
      (Finset.univ \ C).card * ((Finset.univ \ C).card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _))
  have h_ineq : (2 * ((q : ℚ) - 1)) * (∑ v ∈ S, ((G.neighborFinset v \ C).card : ℚ)) ≤
      ((Finset.univ \ C).card : ℚ) * (((Finset.univ \ C).card : ℚ) - 1) +
        (S.card : ℚ) * (((q : ℚ) - 1) * (q : ℚ)) := by
    have hq_sub : q - 1 + 1 = q := by omega
    rw [hq_sub] at hconv
    have h1 : 2 * (q - 1) * (∑ v ∈ S, (G.neighborFinset v \ C).card) ≤
        (Finset.univ \ C).card * ((Finset.univ \ C).card - 1) + S.card * ((q - 1) * q) := by
      omega
    have h1_q : ((2 * (q - 1) * (∑ v ∈ S, (G.neighborFinset v \ C).card) : ℕ) : ℚ) ≤
        (((Finset.univ \ C).card * ((Finset.univ \ C).card - 1) +
          S.card * ((q - 1) * q) : ℕ) : ℚ) :=
      by exact_mod_cast h1
    have hVC_pos : 1 ≤ (Finset.univ \ C).card := by
      rw [hVC]
      have : 2 * (q + 2) + 1 ≤ q ^ 2 + q + 1 := by nlinarith
      omega
    push_cast at h1_q
    rw [Nat.cast_sub hVC_pos, Nat.cast_sub (show 1 ≤ q by omega)] at h1_q
    exact h1_q
  rw [hVC, hS_card] at h_ineq
  push_cast [show 2 * (q + 2) ≤ q ^ 2 + q + 1 by nlinarith,
    show 1 ≤ q ^ 2 + q by nlinarith] at h_ineq
  have h_mul : (2 * ((q : ℚ) - 1)) * ((q : ℚ) ^ 3 - (3 + c) * (q : ℚ) - 2) ≤
      (2 * ((q : ℚ) - 1)) * (∑ v ∈ S, ((G.neighborFinset v \ C).card : ℚ)) :=
    mul_le_mul_of_nonneg_left hS_deg (by linarith [show (20 : ℚ) ≤ q by exact_mod_cast hq20])
  have h_diff : (2 - 2 * c) * (q : ℚ) ^ 2 - (6 - 2 * c) * (q : ℚ) - 8 ≤ 0 := by nlinarith
  have hq_pos : (0 : ℚ) ≤ q := by positivity
  have h1 : (2 - 2 * c) * (q : ℚ) ^ 2 ≥ 20 * (q : ℚ) * 2 := by
    have : 2 * (1 - c) * (q : ℚ) ≥ 40 := by linarith
    nlinarith
  nlinarith

private lemma hmy_claim_4_3_alg {q d sumAB sAB sVC sv4C : ℕ} {c : ℚ}
    (hq_even : Even q) (hq100 : 100 ≤ q) (hc0 : 0 < c) (hq_big : 100 ≤ (1 - c) * (q : ℚ))
    (hd_gt : q < 2 * d) (hsVC_eq : sVC = q ^ 2 - 2 * q - 3)
    (hsAB_eq : sAB = q ^ 2 + q - 3) (hsv4_ge : d - 6 ≤ sv4C) (hsv4_1 : 1 ≤ sv4C)
    (h_ineq : 2 * (q - 2) * sumAB + sv4C * (sv4C - 1) ≤
      sVC * (sVC - 1) + sAB * ((q - 2) * (q - 1)))
    (hsum_lo : (q : ℚ) ^ 3 - (q : ℚ) ^ 2 - (5 + c) * (q : ℚ) + (d : ℚ) - 3 ≤ (sumAB : ℚ)) :
    False := by
  have hq_ge : 2 ≤ q := by omega
  have hq_ge1 : 1 ≤ q := by omega
  have hq_2q : 2 * q ≤ q ^ 2 := by nlinarith
  have hq_3 : 3 ≤ q ^ 2 - 2 * q := by zify [hq_2q]; nlinarith
  have hvc_ge : 1 ≤ sVC := by
    have h4 : 2 * q + 4 ≤ q ^ 2 := by nlinarith
    rw [hsVC_eq]
    zify [hq_2q, hq_3]
    linarith
  have h_ineq_q : (2 * ((q : ℚ) - 2)) * (sumAB : ℚ) +
      (sv4C : ℚ) * ((sv4C : ℚ) - 1) ≤
      (sVC : ℚ) * ((sVC : ℚ) - 1) +
        (sAB : ℚ) * (((q : ℚ) - 2) * ((q : ℚ) - 1)) := by
    have h_nat : ((2 * (q - 2) * sumAB + sv4C * (sv4C - 1) : ℕ) : ℚ) ≤
        ((sVC * (sVC - 1) + sAB * ((q - 2) * (q - 1)) : ℕ) : ℚ) := by exact_mod_cast h_ineq
    push_cast [hq_ge, hq_ge1, hvc_ge, hsv4_1] at h_nat
    exact h_nat
  rw [hsVC_eq, hsAB_eq] at h_ineq_q
  push_cast [hq_2q, hq_3, show 3 ≤ q ^ 2 + q by nlinarith] at h_ineq_q
  have hd_q : (q : ℚ) / 2 + 1 ≤ (d : ℚ) := by
    have h2dvd : 2 ∣ q := even_iff_two_dvd.mp hq_even
    obtain ⟨m, rfl⟩ := h2dvd
    have : m + 1 ≤ d := by omega
    push_cast
    linarith [show (m : ℚ) + 1 ≤ (d : ℚ) by exact_mod_cast this]
  have hv4_q : (d : ℚ) - 6 ≤ (sv4C : ℚ) := by
    have h1 : ((d - 6 : ℕ) : ℚ) ≤ (sv4C : ℚ) := by exact_mod_cast hsv4_ge
    have h2 : (d : ℚ) - 6 ≤ ((d - 6 : ℕ) : ℚ) := by
      by_cases h6 : 6 ≤ d
      · rw [Nat.cast_sub h6]; norm_num
      · push Not at h6
        rw [Nat.sub_eq_zero_of_le (by omega : d ≤ 6)]
        simp; exact_mod_cast (by omega : d ≤ 6)
    linarith
  have hv4_quad : ((q : ℚ) / 2 - 5) * ((q : ℚ) / 2 - 6) ≤
      (sv4C : ℚ) * ((sv4C : ℚ) - 1) := by
    have h1 : (q : ℚ) / 2 - 5 ≤ (sv4C : ℚ) := by linarith
    have h2 : (0 : ℚ) ≤ (q : ℚ) / 2 - 6 := by
      have : (100 : ℚ) ≤ q := by exact_mod_cast hq100
      linarith
    nlinarith
  have hsum_mul : (2 * ((q : ℚ) - 2)) * ((q : ℚ) ^ 3 - (q : ℚ) ^ 2 - (5 + c) * (q : ℚ) +
      (q : ℚ) / 2 - 2) ≤ (2 * ((q : ℚ) - 2)) * (sumAB : ℚ) := by
    have hsum_lo' : (q : ℚ) ^ 3 - (q : ℚ) ^ 2 - (5 + c) * (q : ℚ) + (q : ℚ) / 2 - 2 ≤
        (sumAB : ℚ) := by linarith
    refine mul_le_mul_of_nonneg_left hsum_lo' (by
      have : (100 : ℚ) ≤ q := by exact_mod_cast hq100
      linarith)
  have h_final : (9 / 4 - 2 * c) * (q : ℚ) ^ 2 - (47 / 2 - 4 * c) * (q : ℚ) + 22 ≤ 0 := by
    nlinarith
  have hq_q : (100 : ℚ) ≤ q := by exact_mod_cast hq100
  have hcq : 2 * c * (q : ℚ) ^ 2 ≤ 2 * (q : ℚ) ^ 2 - 200 * (q : ℚ) := by nlinarith
  have hcq2 : (0 : ℚ) ≤ 4 * c * (q : ℚ) := by positivity
  nlinarith

/-- HMY Claim 4.3: for large `q`, any common neighbor of three distinct vertices of degree `q + 2`
has degree at most `q / 2`. -/
lemma hmy_claim_4_3 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) (hq_big : 100 ≤ (1 - c) * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (he : (EqNum q : ℚ) - c * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ))
    {v1 v2 v3 v4 : V} (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hv1 : G.degree v1 = q + 2) (hv2 : G.degree v2 = q + 2) (hv3 : G.degree v3 = q + 2)
    (ha1 : G.Adj v1 v4) (ha2 : G.Adj v2 v4) (ha3 : G.Adj v3 v4) :
    2 * G.degree v4 ≤ q := by
  have hq100 : 100 ≤ q := by
    have : (1 - c) * (q : ℚ) < (q : ℚ) := by nlinarith
    exact_mod_cast (by linarith : (100 : ℚ) ≤ q)
  by_contra hno
  push Not at hno
  set d := G.degree v4
  have hd_lo : q / 2 + 1 ≤ d := by omega
  let A := ((G.neighborFinset v4).erase v1).erase v2 |>.erase v3
  let B := Finset.univ \ insert v4 (G.neighborFinset v4)
  let C := G.neighborFinset v1 ∪ G.neighborFinset v2 ∪ G.neighborFinset v3
  have hv1N4 : v1 ∈ G.neighborFinset v4 := (mem_neighborFinset _ _ _).mpr ha1.symm
  have hv2N4 : v2 ∈ G.neighborFinset v4 := (mem_neighborFinset _ _ _).mpr ha2.symm
  have hv3N4 : v3 ∈ G.neighborFinset v4 := (mem_neighborFinset _ _ _).mpr ha3.symm
  have hA_card : A.card = d - 3 := by
    have hv2' : v2 ∈ (G.neighborFinset v4).erase v1 := mem_erase.mpr ⟨h12.symm, hv2N4⟩
    have hv3' : v3 ∈ ((G.neighborFinset v4).erase v1).erase v2 :=
      mem_erase.mpr ⟨h23.symm, mem_erase.mpr ⟨h13.symm, hv3N4⟩⟩
    rw [card_erase_of_mem hv3', card_erase_of_mem hv2', card_erase_of_mem hv1N4,
      card_neighborFinset_eq_degree]
    rfl
  have hB_card : B.card = q ^ 2 + q - d := by
    have hv4n : v4 ∉ G.neighborFinset v4 := G.notMem_neighborFinset_self v4
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
      Finset.card_insert_of_notMem hv4n, card_neighborFinset_eq_degree]
    omega
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have hxN4 : x ∈ G.neighborFinset v4 :=
      (mem_erase.mp (mem_erase.mp (mem_erase.mp hxA).2).2).2
    exact (mem_sdiff.mp hxB).2 (mem_insert_of_mem hxN4)
  have hdisj_v4 : v4 ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with hA | hB
    · have : v4 ∈ G.neighborFinset v4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hA).2).2).2
      exact G.notMem_neighborFinset_self v4 this
    · exact (mem_sdiff.mp hB).2 (mem_insert_self v4 _)
  have hAB_card : (A ∪ B).card = q ^ 2 + q - 3 := by
    have hd_hi : d ≤ q ^ 2 + q := by have := G.degree_lt_card_verts v4; omega
    rw [Finset.card_union_of_disjoint hdisj_AB, hA_card, hB_card]
    omega
  -- Size of C: v4 is in all three N(vi), and N(vi) \ {v4} are pairwise disjoint
  have hC_card : C.card = 3 * q + 4 := by
    have hdisj12 : (G.neighborFinset v1 \ {v4}) ∩ (G.neighborFinset v2 \ {v4}) = ∅ := by
      ext x; simp only [mem_inter, mem_sdiff, mem_singleton, mem_neighborFinset, notMem_empty,
        iff_false, not_and]
      intro ⟨hx1, hxn4⟩ hx2 _
      have hm1 : v4 ∈ G.neighborFinset v1 ∩ G.neighborFinset v2 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ha1, (mem_neighborFinset _ _ _).mpr ha2⟩
      have hm2 : x ∈ G.neighborFinset v1 ∩ G.neighborFinset v2 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hx1, (mem_neighborFinset _ _ _).mpr hx2⟩
      have := Finset.one_lt_card.mpr ⟨v4, hm1, x, hm2, Ne.symm hxn4⟩
      have := hfree v1 v2 h12
      omega
    have hdisj13 : (G.neighborFinset v1 \ {v4}) ∩ (G.neighborFinset v3 \ {v4}) = ∅ := by
      ext x; simp only [mem_inter, mem_sdiff, mem_singleton, mem_neighborFinset, notMem_empty,
        iff_false, not_and]
      intro ⟨hx1, hxn4⟩ hx3 _
      have hm1 : v4 ∈ G.neighborFinset v1 ∩ G.neighborFinset v3 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ha1, (mem_neighborFinset _ _ _).mpr ha3⟩
      have hm2 : x ∈ G.neighborFinset v1 ∩ G.neighborFinset v3 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hx1, (mem_neighborFinset _ _ _).mpr hx3⟩
      have := Finset.one_lt_card.mpr ⟨v4, hm1, x, hm2, Ne.symm hxn4⟩
      have := hfree v1 v3 h13
      omega
    have hdisj23 : (G.neighborFinset v2 \ {v4}) ∩ (G.neighborFinset v3 \ {v4}) = ∅ := by
      ext x; simp only [mem_inter, mem_sdiff, mem_singleton, mem_neighborFinset, notMem_empty,
        iff_false, not_and]
      intro ⟨hx2, hxn4⟩ hx3 _
      have hm1 : v4 ∈ G.neighborFinset v2 ∩ G.neighborFinset v3 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ha2, (mem_neighborFinset _ _ _).mpr ha3⟩
      have hm2 : x ∈ G.neighborFinset v2 ∩ G.neighborFinset v3 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hx2, (mem_neighborFinset _ _ _).mpr hx3⟩
      have := Finset.one_lt_card.mpr ⟨v4, hm1, x, hm2, Ne.symm hxn4⟩
      have := hfree v2 v3 h23
      omega
    have hC_eq : C = insert v4 ((G.neighborFinset v1 \ {v4}) ∪
        (G.neighborFinset v2 \ {v4}) ∪ (G.neighborFinset v3 \ {v4})) := by
      ext x
      simp only [C, mem_union, mem_insert, mem_sdiff, mem_singleton, mem_neighborFinset]
      constructor
      · rintro ((h | h) | h) <;> by_cases hx4 : x = v4 <;>
          [exact Or.inl hx4; exact Or.inr (Or.inl (Or.inl ⟨h, hx4⟩));
           exact Or.inl hx4; exact Or.inr (Or.inl (Or.inr ⟨h, hx4⟩));
           exact Or.inl hx4; exact Or.inr (Or.inr ⟨h, hx4⟩)]
      · rintro (rfl | ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩))
        · exact Or.inl (Or.inl ha1)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    rw [hC_eq, Finset.card_insert_of_notMem (by simp)]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · have hc1' : (G.neighborFinset v1 \ {v4}).card = q + 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((mem_neighborFinset _ _ _).mpr ha1)), card_neighborFinset_eq_degree, hv1, card_singleton]
        omega
      have hc2' : (G.neighborFinset v2 \ {v4}).card = q + 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((mem_neighborFinset _ _ _).mpr ha2)), card_neighborFinset_eq_degree, hv2, card_singleton]
        omega
      have hc3' : (G.neighborFinset v3 \ {v4}).card = q + 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((mem_neighborFinset _ _ _).mpr ha3)), card_neighborFinset_eq_degree, hv3, card_singleton]
        omega
      rw [hc1', hc2', hc3']; ring
    · exact Finset.disjoint_iff_inter_eq_empty.mpr hdisj12
    · rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_iff_inter_eq_empty.mpr hdisj13,
        Finset.disjoint_iff_inter_eq_empty.mpr hdisj23⟩
  have hVC : (Finset.univ \ C).card = q ^ 2 - 2 * q - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hV, hC_card]
    omega
  have hT_hi := sum_choose_two_sdiff_le G hfree (insert v4 (A ∪ B)) C
  rw [Finset.sum_insert hdisj_v4] at hT_hi
  have hv4_sdiff : d - 6 ≤ (G.neighborFinset v4 \ C).card := by
    have hc1 : (G.neighborFinset v4 ∩ G.neighborFinset v1).card ≤ 1 :=
      hfree v4 v1 (fun h => by subst h; exact G.loopless.irrefl _ ha1)
    have hc2 : (G.neighborFinset v4 ∩ G.neighborFinset v2).card ≤ 1 :=
      hfree v4 v2 (fun h => by subst h; exact G.loopless.irrefl _ ha2)
    have hc3 : (G.neighborFinset v4 ∩ G.neighborFinset v3).card ≤ 1 :=
      hfree v4 v3 (fun h => by subst h; exact G.loopless.irrefl _ ha3)
    have hsub : G.neighborFinset v4 ∩ C ⊆
        (G.neighborFinset v4 ∩ G.neighborFinset v1) ∪
        (G.neighborFinset v4 ∩ G.neighborFinset v2) ∪
        (G.neighborFinset v4 ∩ G.neighborFinset v3) := by
      intro x hx
      simp only [mem_inter, C, mem_union] at hx ⊢
      rcases hx.2 with (h | h) | h
      · exact Or.inl (Or.inl ⟨hx.1, h⟩)
      · exact Or.inl (Or.inr ⟨hx.1, h⟩)
      · exact Or.inr ⟨hx.1, h⟩
    have hle3 : (G.neighborFinset v4 ∩ C).card ≤ 3 := by
      calc (G.neighborFinset v4 ∩ C).card
          ≤ ((G.neighborFinset v4 ∩ G.neighborFinset v1) ∪
              (G.neighborFinset v4 ∩ G.neighborFinset v2) ∪
              (G.neighborFinset v4 ∩ G.neighborFinset v3)).card := Finset.card_le_card hsub
        _ ≤ _ := le_trans (Finset.card_union_le _ _)
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ ≤ 3 := by omega
    have heq := Finset.card_sdiff_add_card_inter (G.neighborFinset v4) C
    rw [card_neighborFinset_eq_degree] at heq
    omega
  have hA_sdiff : ∀ v ∈ A, G.degree v - 1 ≤ (G.neighborFinset v \ C).card := by
    intro v hv
    have hvN4 : v ∈ G.neighborFinset v4 :=
      (mem_erase.mp (mem_erase.mp (mem_erase.mp hv).2).2).2
    have hv1n : v ≠ v1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hv).2).2).1
    have hv2n : v ≠ v2 := (mem_erase.mp (mem_erase.mp hv).2).1
    have hv3n : v ≠ v3 := (mem_erase.mp hv).1
    -- Actually `mem_erase` order on A = ((N4.erase v1).erase v2).erase v3:
    -- hv : v ∈ ((N4.erase v1).erase v2).erase v3 -> v ≠ v3 ∧ v ≠ v2 ∧ v ≠ v1 ∧ v ∈ N4
    have h1 : G.neighborFinset v ∩ G.neighborFinset v1 ⊆ {v4} := by
      intro w hw
      have hvw : w ∈ G.neighborFinset v ∩ G.neighborFinset v1 := hw
      have hv4m : v4 ∈ G.neighborFinset v ∩ G.neighborFinset v1 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hvN4).symm,
          (mem_neighborFinset _ _ _).mpr ha1⟩
      by_contra hwn
      have := Finset.one_lt_card.mpr ⟨w, hvw, v4, hv4m, mem_singleton.not.mp hwn⟩
      have := hfree v v1 (by
        intro heq; subst heq
        exact (mem_erase.mp (mem_erase.mp (mem_erase.mp hv).2).2).1 rfl)
      omega
    have h2 : G.neighborFinset v ∩ G.neighborFinset v2 ⊆ {v4} := by
      intro w hw
      have hv4m : v4 ∈ G.neighborFinset v ∩ G.neighborFinset v2 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hvN4).symm,
          (mem_neighborFinset _ _ _).mpr ha2⟩
      by_contra hwn
      have := Finset.one_lt_card.mpr ⟨w, hw, v4, hv4m, mem_singleton.not.mp hwn⟩
      have := hfree v v2 hv2n
      omega
    have h3 : G.neighborFinset v ∩ G.neighborFinset v3 ⊆ {v4} := by
      intro w hw
      have hv4m : v4 ∈ G.neighborFinset v ∩ G.neighborFinset v3 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hvN4).symm,
          (mem_neighborFinset _ _ _).mpr ha3⟩
      by_contra hwn
      have := Finset.one_lt_card.mpr ⟨w, hw, v4, hv4m, mem_singleton.not.mp hwn⟩
      have := hfree v v3 (mem_erase.mp hv).1
      omega
    have hsub : G.neighborFinset v ∩ C ⊆ {v4} := by
      intro w hw
      simp only [mem_inter, C, mem_union] at hw
      rcases hw.2 with (h | h) | h
      · exact h1 (mem_inter.mpr ⟨hw.1, h⟩)
      · exact h2 (mem_inter.mpr ⟨hw.1, h⟩)
      · exact h3 (mem_inter.mpr ⟨hw.1, h⟩)
    have hle1 : (G.neighborFinset v ∩ C).card ≤ 1 :=
      le_trans (Finset.card_le_card hsub) (by simp)
    have heq := Finset.card_sdiff_add_card_inter (G.neighborFinset v) C
    rw [card_neighborFinset_eq_degree] at heq
    omega
  have hB_sdiff : ∀ u ∈ B, G.degree u - 3 ≤ (G.neighborFinset u \ C).card := by
    intro u hu
    have hu1 : u ≠ v1 := fun h => by subst h; exact (mem_sdiff.mp hu).2 (mem_insert_of_mem hv1N4)
    have hu2 : u ≠ v2 := fun h => by subst h; exact (mem_sdiff.mp hu).2 (mem_insert_of_mem hv2N4)
    have hu3 : u ≠ v3 := fun h => by subst h; exact (mem_sdiff.mp hu).2 (mem_insert_of_mem hv3N4)
    have h1 := hfree u v1 hu1
    have h2 := hfree u v2 hu2
    have h3 := hfree u v3 hu3
    have hsub : G.neighborFinset u ∩ C ⊆
        (G.neighborFinset u ∩ G.neighborFinset v1) ∪
        (G.neighborFinset u ∩ G.neighborFinset v2) ∪
        (G.neighborFinset u ∩ G.neighborFinset v3) := by
      intro x hx
      simp only [mem_inter, C, mem_union] at hx ⊢
      rcases hx.2 with (h | h) | h
      · exact Or.inl (Or.inl ⟨hx.1, h⟩)
      · exact Or.inl (Or.inr ⟨hx.1, h⟩)
      · exact Or.inr ⟨hx.1, h⟩
    have hle3 : (G.neighborFinset u ∩ C).card ≤ 3 := by
      calc (G.neighborFinset u ∩ C).card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := le_trans (Finset.card_union_le _ _)
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ ≤ 3 := by omega
    have heq := Finset.card_sdiff_add_card_inter (G.neighborFinset u) C
    rw [card_neighborFinset_eq_degree] at heq
    omega
  -- Sum of |N(v) \ C| over A ∪ B
  have hAB_sum_lo : (q : ℚ) ^ 3 - (q : ℚ) ^ 2 - (5 + c) * (q : ℚ) + (d : ℚ) - 3 ≤
      ∑ v ∈ A ∪ B, ((G.neighborFinset v \ C).card : ℚ) := by
    have hAB_deg : (∑ v ∈ A ∪ B, (G.degree v : ℚ)) =
        2 * (G.edgeFinset.card : ℚ) - 3 * ((q : ℚ) + 2) - (d : ℚ) := by
      have hhs : (∑ v : V, (G.degree v : ℚ)) = 2 * (G.edgeFinset.card : ℚ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      -- A ∪ B = univ \ {v1, v2, v3, v4}
      have huniv_eq : insert v4 (insert v3 (insert v2 (insert v1 (A ∪ B)))) = Finset.univ := by
        ext x
        simp only [mem_insert, mem_union, mem_univ, iff_true]
        by_cases hx4 : x = v4; · exact Or.inl hx4
        by_cases hx3 : x = v3; · exact Or.inr (Or.inl hx3)
        by_cases hx2 : x = v2; · exact Or.inr (Or.inr (Or.inl hx2))
        by_cases hx1 : x = v1; · exact Or.inr (Or.inr (Or.inr (Or.inl hx1)))
        right; right; right; right
        by_cases hxN4 : x ∈ G.neighborFinset v4
        · exact Or.inl (mem_erase.mpr ⟨hx3, mem_erase.mpr ⟨hx2, mem_erase.mpr ⟨hx1, hxN4⟩⟩⟩)
        · exact Or.inr (mem_sdiff.mpr ⟨mem_univ x, by simp [hx4, hxN4]⟩)
      have hv1n : v1 ∉ A ∪ B := by
        intro h; rcases mem_union.mp h with h | h
        · exact (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
        · exact (mem_sdiff.mp h).2 (mem_insert_of_mem hv1N4)
      have hv2n : v2 ∉ insert v1 (A ∪ B) := by
        simp only [mem_insert, h12.symm, false_or]
        intro h; rcases mem_union.mp h with h | h
        · exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
        · exact (mem_sdiff.mp h).2 (mem_insert_of_mem hv2N4)
      have hv3n : v3 ∉ insert v2 (insert v1 (A ∪ B)) := by
        simp only [mem_insert, h23.symm, h13.symm, false_or]
        intro h; rcases mem_union.mp h with h | h
        · exact (mem_erase.mp h).1 rfl
        · exact (mem_sdiff.mp h).2 (mem_insert_of_mem hv3N4)
      have hv4n : v4 ∉ insert v3 (insert v2 (insert v1 (A ∪ B))) := by
        have h14 : v4 ≠ v1 := fun h => by subst h; exact G.loopless.irrefl _ ha1
        have h24 : v4 ≠ v2 := fun h => by subst h; exact G.loopless.irrefl _ ha2
        have h34 : v4 ≠ v3 := fun h => by subst h; exact G.loopless.irrefl _ ha3
        simp only [mem_insert, h14, h24, h34, false_or]
        exact hdisj_v4
      rw [← huniv_eq, Finset.sum_insert hv4n, Finset.sum_insert hv3n, Finset.sum_insert hv2n,
        Finset.sum_insert hv1n, hv1, hv2, hv3] at hhs
      push_cast at hhs
      linarith
    have hA_lo : ∑ v ∈ A, ((G.degree v : ℚ) - 1) ≤
        ∑ v ∈ A, ((G.neighborFinset v \ C).card : ℚ) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hle := hA_sdiff v hv
      by_cases h1 : 1 ≤ G.degree v
      · have : ((G.degree v - 1 : ℕ) : ℚ) = (G.degree v : ℚ) - 1 := by
          rw [Nat.cast_sub h1]; norm_num
        rw [← this]; exact_mod_cast hle
      · push Not at h1
        have : G.degree v = 0 := by omega
        rw [this]
        have : (0 : ℚ) ≤ ((G.neighborFinset v \ C).card : ℚ) := Nat.cast_nonneg _
        norm_num
        linarith
    have hB_lo : ∑ u ∈ B, ((G.degree u : ℚ) - 3) ≤
        ∑ u ∈ B, ((G.neighborFinset u \ C).card : ℚ) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hle := hB_sdiff u hu
      by_cases h3 : 3 ≤ G.degree u
      · have : ((G.degree u - 3 : ℕ) : ℚ) = (G.degree u : ℚ) - 3 := by
          rw [Nat.cast_sub h3]; norm_num
        rw [← this]; exact_mod_cast hle
      · push Not at h3
        have : (G.degree u : ℚ) - 3 ≤ 0 := by
          have : (G.degree u : ℚ) ≤ 2 := by exact_mod_cast (by omega : G.degree u ≤ 2)
          linarith
        linarith [show (0 : ℚ) ≤ ((G.neighborFinset u \ C).card : ℚ) by positivity]
    rw [Finset.sum_union hdisj_AB]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hA_card, nsmul_eq_mul, mul_one] at hA_lo
    rw [Finset.sum_sub_distrib, Finset.sum_const, hB_card, nsmul_eq_mul] at hB_lo
    rw [Finset.sum_union hdisj_AB] at hAB_deg
    have h2e : (q : ℚ) * ((q : ℚ) + 1) ^ 2 - c * (q : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := by
      have h2Eq : (2 * EqNum q : ℚ) = (q : ℚ) * ((q : ℚ) + 1) ^ 2 := by
        exact_mod_cast two_mul_EqNum hq_even
      linarith
    push_cast [show 3 ≤ d by omega, show d ≤ q ^ 2 + q by
      have hlt := G.degree_lt_card_verts v4; rw [hV] at hlt; omega] at hA_lo hB_lo
    linarith
  have hconv := sum_choose_two_ge (A ∪ B) (fun v => (G.neighborFinset v \ C).card) (q - 2)
  have h2choose_vc : 2 * ((Finset.univ \ C).card).choose 2 =
      (Finset.univ \ C).card * ((Finset.univ \ C).card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _))
  have h2choose_v4 : 2 * ((G.neighborFinset v4 \ C).card).choose 2 =
      (G.neighborFinset v4 \ C).card * ((G.neighborFinset v4 \ C).card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _))
  have h_ineq : 2 * (q - 2) * (∑ v ∈ A ∪ B, (G.neighborFinset v \ C).card) +
      (G.neighborFinset v4 \ C).card * ((G.neighborFinset v4 \ C).card - 1) ≤
      (Finset.univ \ C).card * ((Finset.univ \ C).card - 1) +
        (A ∪ B).card * ((q - 2) * (q - 1)) := by
    have hq_sub : q - 2 + 1 = q - 1 := by omega
    rw [hq_sub] at hconv
    omega
  exact hmy_claim_4_3_alg hq_even hq100 hc0 hq_big hno hVC hAB_card hv4_sdiff (by omega) h_ineq
    (by push_cast; exact hAB_sum_lo)


end HmySection4

end Erdos60Ws45
