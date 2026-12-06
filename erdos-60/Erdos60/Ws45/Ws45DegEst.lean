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
# Degree and Deficiency Estimates for Erdős Problem 60 (WS45)

Formalizes Section 2 of Howe–Huffman–Kohlmeyer–Kruer (`hexagon:2611.00751v1`) (Lemma 2.3 and all degree/deficiency estimates):
- Attachment lemma (2.4): `|T| - |D| ≤ 2`,
- Minimum degree bound `d(v) > a + c q / 2` from `HmyStabilityStmt`,
- Upper degree bound `D₀ ≤ q + 3`,
- `Z₀` sum identity and `‖A x‖² ≤ O(q) ‖x‖²` for `x ⊥ 1`,
- `|H*| = O(1)`, `F_+ ≤ 2 q + O(1)`, `max d(v) ≤ q + 2`, and `min d(v) ≥ (1/2 - o(1)) q`.
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

section Attachment

private lemma card_le_card_connectedComponent_add_card_edges_aux
    {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      Fintype.card V ≤ Fintype.card G.ConnectedComponent + m := by
  intro m
  induction m with
  | zero =>
    intro G _ hm
    rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty] at hm
    subst hm
    have hbij : Function.Bijective (⊥ : SimpleGraph V).connectedComponentMk := by
      constructor
      · intro x y hxy
        have hr : (⊥ : SimpleGraph V).Reachable x y :=
          SimpleGraph.ConnectedComponent.exact hxy
        rcases hr with ⟨w⟩
        cases w with
        | nil => rfl
        | cons h _ => exact absurd h (by simp)
      · intro c
        exact c.exists_rep
    rw [Fintype.card_of_bijective hbij]
    omega
  | succ m ih =>
    intro G _ hm
    classical
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have huv_adj : G.Adj u v := G.mem_edgeFinset.mp he
      have huv_ne : u ≠ v := huv_adj.ne
      let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
      have hG'le : G' ≤ G := fun _ _ h => h.1
      have hG'card : G'.edgeFinset.card = m := by
        have hdel : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
          ext e'
          induction e' using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.mem_edgeFinset]
            change (G.Adj a b ∧ ¬ (SimpleGraph.fromEdgeSet {s(u, v)}).Adj a b) ↔
              s(a, b) ≠ s(u, v) ∧ G.Adj a b
            rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
            constructor
            · rintro ⟨hab, hnot⟩
              exact ⟨fun h => hnot ⟨h, G.ne_of_adj hab⟩, hab⟩
            · rintro ⟨hne', hab⟩
              exact ⟨hab, fun h => hne' h.1⟩
        rw [hdel, Finset.card_erase_of_mem he, hm]
        omega
      have hih := ih G' hG'card
      let φ : G'.ConnectedComponent → G.ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map ⟨id, fun h => hG'le h⟩
      let f : G'.ConnectedComponent → Option G.ConnectedComponent :=
        fun c => if c = G'.connectedComponentMk v then none else some (φ c)
      have hreach_split : ∀ {x y : V} (p : G.Walk x y),
          G'.Reachable x y ∨
            ((G'.Reachable x u ∨ G'.Reachable x v) ∧
             (G'.Reachable y u ∨ G'.Reachable y v)) := by
        intro x y p
        induction p with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons x z y hxz p ihp =>
          by_cases hxe : s(x, z) = s(u, v)
          · rw [Sym2.eq_iff] at hxe
            rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases ihp with hzy | ⟨_, hy⟩
              · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr hzy.symm⟩
              · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), hy⟩
            · rcases ihp with hzy | ⟨_, hy⟩
              · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), Or.inl hzy.symm⟩
              · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), hy⟩
          · have hxz' : G'.Adj x z := ⟨hxz, fun h => hxe h.1⟩
            rcases ihp with hzy | ⟨hz, hy⟩
            · exact Or.inl (hxz'.reachable.trans hzy)
            · refine Or.inr ⟨?_, hy⟩
              rcases hz with hzu | hzv
              · exact Or.inl (hxz'.reachable.trans hzu)
              · exact Or.inr (hxz'.reachable.trans hzv)
      have hf_inj : Function.Injective f := by
        intro c1 c2 hc
        by_cases h1 : c1 = G'.connectedComponentMk v
        · by_cases h2 : c2 = G'.connectedComponentMk v
          · exact h1.trans h2.symm
          · simp [f, h1, h2] at hc
        · by_cases h2 : c2 = G'.connectedComponentMk v
          · simp [f, h1, h2] at hc
          · simp only [f, h1, h2, ↓reduceIte, Option.some.injEq] at hc
            obtain ⟨x, rfl⟩ := c1.exists_rep
            obtain ⟨y, rfl⟩ := c2.exists_rep
            have hG : G.Reachable x y := SimpleGraph.ConnectedComponent.exact hc
            obtain ⟨p⟩ := hG
            rcases hreach_split p with hxy | ⟨hx, hy⟩
            · exact SimpleGraph.ConnectedComponent.sound hxy
            · have hxv : ¬ G'.Reachable x v := fun h =>
                h1 (SimpleGraph.ConnectedComponent.sound h)
              have hyv : ¬ G'.Reachable y v := fun h =>
                h2 (SimpleGraph.ConnectedComponent.sound h)
              have hxu : G'.Reachable x u := by tauto
              have hyu : G'.Reachable y u := by tauto
              exact SimpleGraph.ConnectedComponent.sound (hxu.trans hyu.symm)
      have hcc : Fintype.card G'.ConnectedComponent ≤ Fintype.card G.ConnectedComponent + 1 := by
        have hle := Fintype.card_le_of_injective f hf_inj
        simpa [Fintype.card_option] using hle
      omega

private lemma card_le_card_connectedComponent_add_card_edges
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ Fintype.card G.ConnectedComponent + G.edgeFinset.card :=
  card_le_card_connectedComponent_add_card_edges_aux G.edgeFinset.card G rfl

/-- Attachment lemma (equation (2.4) of Howe–Huffman–Kohlmeyer–Kruer `hexagon:2611.00751v1`):
If `P` has diameter at most 2, `H ≤ P`, and every vertex in `V` has at most one `H`-neighbor
in `T`, then `|T| - |E(P) \ E(H)| ≤ 2`. -/
theorem attachment_lemma {V : Type*} [Fintype V] [DecidableEq V]
    (P H : SimpleGraph V) [DecidableRel P.Adj] [DecidableRel H.Adj]
    (_hHP : H ≤ P)
    (hdiam : ∀ u v : V, u ≠ v → P.Adj u v ∨ ∃ w : V, P.Adj u w ∧ P.Adj w v)
    (T : Finset V)
    (hT : ∀ u : V, (H.neighborFinset u ∩ T).card ≤ 1) :
    T.card ≤ (P.edgeFinset \ H.edgeFinset).card + 2 := by
  classical
  let D : Finset (Sym2 V) := P.edgeFinset \ H.edgeFinset
  let rw : ∀ w : V, (P.neighborFinset w ∩ T).Nonempty → T := fun w hw =>
    if hR : (H.neighborFinset w ∩ T).Nonempty then
      ⟨hR.choose, (Finset.mem_inter.mp hR.choose_spec).2⟩
    else
      ⟨hw.choose, (Finset.mem_inter.mp hw.choose_spec).2⟩
  have hrw_R : ∀ (w : V) (hw : (P.neighborFinset w ∩ T).Nonempty)
      {y : T}, H.Adj w y.1 → rw w hw = y := by
    intro w hw y hy
    have hyR : y.1 ∈ H.neighborFinset w ∩ T :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H w y.1).mpr hy, y.2⟩
    have hR : (H.neighborFinset w ∩ T).Nonempty := ⟨y.1, hyR⟩
    simp only [rw, dite_eq_left hR]
    ext
    have hcard := hT w
    have hch := hR.choose_spec
    by_contra hne
    have h2 : 2 ≤ (H.neighborFinset w ∩ T).card :=
      Finset.one_lt_card.mpr ⟨hR.choose, hch, y.1, hyR, hne⟩
    omega
  let pairMap : V → V → Option (Sym2 T) := fun u v =>
    if hu : u ∈ T then
      if hv : v ∈ T then some s(⟨u, hu⟩, ⟨v, hv⟩)
      else if h : (P.neighborFinset v ∩ T).Nonempty then some s(⟨u, hu⟩, rw v h)
      else none
    else
      if hv : v ∈ T then
        if h : (P.neighborFinset u ∩ T).Nonempty then some s(rw u h, ⟨v, hv⟩)
        else none
      else none
  have hpair_symm : ∀ u v : V, pairMap u v = pairMap v u := by
    intro u v
    simp only [pairMap]
    by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
    · simp only [hu, hv, ↓reduceDIte, Sym2.eq_swap]
    · simp only [hu, hv, ↓reduceDIte]
      split_ifs <;> [exact congrArg some Sym2.eq_swap; rfl]
    · simp only [hu, hv, ↓reduceDIte]
      split_ifs <;> [exact congrArg some Sym2.eq_swap; rfl]
    · simp only [hu, hv, ↓reduceDIte]
  let edgeMap : Sym2 V → Option (Sym2 T) := Sym2.lift ⟨pairMap, hpair_symm⟩
  let Eaux : Set (Sym2 T) := { e' : Sym2 T | ∃ e ∈ D, edgeMap e = some e' }
  let Aux : SimpleGraph T := SimpleGraph.fromEdgeSet Eaux
  have hAux_edges : Aux.edgeFinset.card ≤ D.card := by
    let F : Finset (Sym2 T) := D.biUnion fun e => (edgeMap e).toFinset
    have hsub : Aux.edgeFinset ⊆ F := by
      intro e' he'
      induction e' using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he'
        simp only [F, Finset.mem_biUnion, Option.mem_toFinset]
        obtain ⟨e, heD, heq⟩ := he'.1
        exact ⟨e, heD, heq⟩
    calc Aux.edgeFinset.card
        ≤ F.card := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ D, (edgeMap e).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ D, 1 := by
        refine Finset.sum_le_sum fun e _ => ?_
        cases edgeMap e <;> simp
      _ = D.card := by simp
  have hAux_comp : Fintype.card Aux.ConnectedComponent ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hex3 : ∃ c1 c2 c3 : Aux.ConnectedComponent,
        c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 := by
      have hcard : 2 < (Finset.univ : Finset Aux.ConnectedComponent).card := by
        simpa using hgt
      obtain ⟨c1, _, c2, _, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < Finset.univ.card)
      have hne_pair : (Finset.univ.erase c1 |>.erase c2).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (Finset.univ.erase c1).card = Finset.univ.card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_univ c1)
        have hc2mem : c2 ∈ Finset.univ.erase c1 :=
          Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ c2⟩
        rw [Finset.card_erase_of_mem hc2mem, h1]
        omega
      obtain ⟨c3, hc3⟩ := hne_pair
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc3
      exact ⟨c1, c2, c3, h12, hc3.2.symm, hc3.1.symm⟩
    obtain ⟨c1, c2, c3, h12, h13, h23⟩ := hex3
    have hconn_pair : ∀ {x y : T},
        Aux.connectedComponentMk x ≠ Aux.connectedComponentMk y →
        (∃ y' : T, Aux.connectedComponentMk y' = Aux.connectedComponentMk y ∧ H.Adj x.1 y'.1) ∨
        (∃ x' : T, Aux.connectedComponentMk x' = Aux.connectedComponentMk x ∧ H.Adj y.1 x'.1) := by
      intro x y hcc_ne
      have hxy_ne : x ≠ y := fun h => hcc_ne (by subst h; rfl)
      have hxy_val_ne : x.1 ≠ y.1 := fun h => hxy_ne (Subtype.ext h)
      have hadj_del : ∀ a b : T, P.Adj a.1 b.1 → ¬ H.Adj a.1 b.1 → Aux.Adj a b := by
        intro a b hPab hnHab
        have hab_ne : a ≠ b := fun h => hPab.ne (by subst h; rfl)
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨⟨s(a.1, b.1), ?_, ?_⟩, hab_ne⟩
        · exact Finset.mem_sdiff.mpr
            ⟨P.mem_edgeFinset.mpr hPab, fun h => hnHab (H.mem_edgeFinset.mp h)⟩
        · simp [edgeMap, pairMap, a.2, b.2]
      have hadj_w : ∀ (w : V) (hwT : w ∉ T) (a : T),
          P.Adj w a.1 → ¬ H.Adj w a.1 →
          ∀ hw : (P.neighborFinset w ∩ T).Nonempty,
            a = rw w hw ∨ Aux.Adj a (rw w hw) := by
        intro w hwT a hPwa hnHwa hw
        by_cases har : a = rw w hw
        · exact Or.inl har
        · right
          rw [SimpleGraph.fromEdgeSet_adj]
          refine ⟨⟨s(a.1, w), ?_, ?_⟩, har⟩
          · exact Finset.mem_sdiff.mpr
              ⟨P.mem_edgeFinset.mpr hPwa.symm, fun h => hnHwa (H.mem_edgeFinset.mp h).symm⟩
          · simp [edgeMap, pairMap, a.2, hwT, hw]
      rcases hdiam x.1 y.1 hxy_val_ne with hPxy | ⟨w, hPxw, hPwy⟩
      · by_cases hHxy : H.Adj x.1 y.1
        · exact Or.inl ⟨y, rfl, hHxy⟩
        · exact absurd (SimpleGraph.ConnectedComponent.sound (hadj_del x y hPxy hHxy).reachable)
            hcc_ne
      · by_cases hwT : w ∈ T
        · let wt : T := ⟨w, hwT⟩
          by_cases hHxw : H.Adj x.1 w
          · by_cases hHwy : H.Adj w y.1
            · have hcard := hT w
              have h2 : 2 ≤ (H.neighborFinset w ∩ T).card :=
                Finset.one_lt_card.mpr
                  ⟨x.1, Finset.mem_inter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hHxw.symm, x.2⟩,
                   y.1, Finset.mem_inter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hHwy, y.2⟩, hxy_val_ne⟩
              omega
            · have hAux_wy : Aux.Adj wt y := hadj_del wt y hPwy hHwy
              have hcc_wt : Aux.connectedComponentMk wt = Aux.connectedComponentMk y :=
                SimpleGraph.ConnectedComponent.sound hAux_wy.reachable
              exact Or.inl ⟨wt, hcc_wt, hHxw⟩
          · have hAux_xw : Aux.Adj x wt := hadj_del x wt hPxw hHxw
            have hcc_wt : Aux.connectedComponentMk wt = Aux.connectedComponentMk x :=
              SimpleGraph.ConnectedComponent.sound hAux_xw.reachable.symm
            by_cases hHwy : H.Adj w y.1
            · exact Or.inr ⟨wt, hcc_wt, hHwy.symm⟩
            · have hAux_wy : Aux.Adj wt y := hadj_del wt y hPwy hHwy
              exact absurd (SimpleGraph.ConnectedComponent.sound
                (hAux_xw.reachable.trans hAux_wy.reachable)) hcc_ne
        · have hw_ne : (P.neighborFinset w ∩ T).Nonempty :=
            ⟨x.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hPxw.symm, x.2⟩⟩
          have hreach_x : Aux.Reachable x (rw w hw_ne) := by
            by_cases hHwx : H.Adj w x.1
            · rw [hrw_R w hw_ne hHwx]
            · rcases hadj_w w hwT x hPxw.symm hHwx hw_ne with h | h
              · rw [h]
              · exact h.reachable
          have hreach_y : Aux.Reachable y (rw w hw_ne) := by
            by_cases hHwy : H.Adj w y.1
            · rw [hrw_R w hw_ne hHwy]
            · rcases hadj_w w hwT y hPwy hHwy hw_ne with h | h
              · rw [h]
              · exact h.reachable
          exact absurd (SimpleGraph.ConnectedComponent.sound
            (hreach_x.trans hreach_y.symm)) hcc_ne
    let dir : Aux.ConnectedComponent → Aux.ConnectedComponent → Prop := fun A B =>
      ∀ x : T, Aux.connectedComponentMk x = A →
        ∃ y : T, Aux.connectedComponentMk y = B ∧ H.Adj x.1 y.1
    have hdir_dich : ∀ A B : Aux.ConnectedComponent, A ≠ B → dir A B ∨ dir B A := by
      intro A B hAB
      by_cases h : dir A B
      · exact Or.inl h
      · right
        simp only [dir, not_forall, not_exists, not_and] at h
        obtain ⟨x, rfl, hx⟩ := h
        intro y hy
        have hcc_ne : Aux.connectedComponentMk x ≠ Aux.connectedComponentMk y := by
          rw [hy]; exact hAB
        rcases hconn_pair hcc_ne with ⟨y', hy', hxy'⟩ | ⟨x', hx', hyx'⟩
        · exact absurd hxy' (hx y' (hy'.trans hy))
        · exact ⟨x', hx', hyx'⟩
    have hdir_no_two : ∀ A B C : Aux.ConnectedComponent,
        B ≠ C → ¬ (dir A B ∧ dir A C) := by
      intro A B C hBC ⟨hAB, hAC⟩
      obtain ⟨x, hx⟩ := A.exists_rep
      obtain ⟨y, hy, hxy⟩ := hAB x hx
      obtain ⟨z, hz, hxz⟩ := hAC x hx
      have hyz : y.1 ≠ z.1 := fun h => hBC (by
        rw [← hy, ← hz]
        congr 1
        exact Subtype.ext h)
      have hcard := hT x.1
      have h2 : 2 ≤ (H.neighborFinset x.1 ∩ T).card :=
        Finset.one_lt_card.mpr
          ⟨y.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxy, y.2⟩,
           z.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxz, z.2⟩, hyz⟩
      omega
    have hdir_no_chain : ∀ A B C : Aux.ConnectedComponent,
        A ≠ C → ¬ (dir A B ∧ dir B C) := by
      intro A B C hAC ⟨hAB, hBC⟩
      obtain ⟨x, hx⟩ := A.exists_rep
      obtain ⟨y, hy, hxy⟩ := hAB x hx
      obtain ⟨z, hz, hyz⟩ := hBC y hy
      have hxz : x.1 ≠ z.1 := fun h => hAC (by
        rw [← hx, ← hz]
        congr 1
        exact Subtype.ext h)
      have hcard := hT y.1
      have h2 : 2 ≤ (H.neighborFinset y.1 ∩ T).card :=
        Finset.one_lt_card.mpr
          ⟨x.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm, x.2⟩,
           z.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hyz, z.2⟩, hxz⟩
      omega
    rcases hdir_dich c1 c2 h12 with h12' | h21'
    · have h31' : dir c3 c1 := by
        rcases hdir_dich c1 c3 h13 with h13' | h31'
        · exact absurd ⟨h12', h13'⟩ (hdir_no_two c1 c2 c3 h23)
        · exact h31'
      have h32' : dir c3 c2 := by
        rcases hdir_dich c2 c3 h23 with h23' | h32'
        · exact absurd ⟨h12', h23'⟩ (hdir_no_chain c1 c2 c3 h13)
        · exact h32'
      exact hdir_no_two c3 c1 c2 h12 ⟨h31', h32'⟩
    · have h32' : dir c3 c2 := by
        rcases hdir_dich c2 c3 h23 with h23' | h32'
        · exact absurd ⟨h21', h23'⟩ (hdir_no_two c2 c1 c3 h13)
        · exact h32'
      have h31' : dir c3 c1 := by
        rcases hdir_dich c1 c3 h13 with h13' | h31'
        · exact absurd ⟨h13', h32'⟩ (hdir_no_chain c1 c3 c2 h12)
        · exact h31'
      exact hdir_no_two c3 c1 c2 h12 ⟨h31', h32'⟩
  have hT_card : T.card ≤ Fintype.card Aux.ConnectedComponent + Aux.edgeFinset.card := by
    have hcard := card_le_card_connectedComponent_add_card_edges Aux
    rw [Fintype.card_coe] at hcard
    convert hcard
  calc T.card
      ≤ Fintype.card Aux.ConnectedComponent + Aux.edgeFinset.card := hT_card
    _ ≤ 2 + D.card := Nat.add_le_add hAux_comp hAux_edges
    _ = D.card + 2 := Nat.add_comm 2 D.card

end Attachment

section MinDegree

private def delVertexGraph {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1)) :
    SimpleGraph (Fin m) where
  Adj x y := G.Adj (v.succAbove x) (v.succAbove y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

private instance {m : ℕ} (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj] (v : Fin (m + 1)) :
    DecidableRel (delVertexGraph G v).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj (v.succAbove x) (v.succAbove y)))

private lemma delVertexGraph_c4free {m : ℕ} (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    (hfree : C4Free G) (v : Fin (m + 1)) : C4Free (delVertexGraph G v) := by
  intro x y hxy
  have hxy' : v.succAbove x ≠ v.succAbove y := (Fin.succAbove_right_injective).ne hxy
  have hinj : ∀ z ∈ (delVertexGraph G v).neighborFinset x ∩ (delVertexGraph G v).neighborFinset y,
      v.succAbove z ∈ G.neighborFinset (v.succAbove x) ∩ G.neighborFinset (v.succAbove y) := by
    intro z hz
    simp only [mem_inter, mem_neighborFinset] at hz ⊢
    exact hz
  calc ((delVertexGraph G v).neighborFinset x ∩ (delVertexGraph G v).neighborFinset y).card
      ≤ (G.neighborFinset (v.succAbove x) ∩ G.neighborFinset (v.succAbove y)).card :=
        Finset.card_le_card_of_injOn v.succAbove hinj
          (fun a _ b _ hab => Fin.succAbove_right_injective hab)
    _ ≤ 1 := hfree (v.succAbove x) (v.succAbove y) hxy'

private lemma delVertexGraph_card_edges {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (v : Fin (m + 1)) :
    (delVertexGraph G v).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  have hdeg_sum : (∑ x : Fin m, (delVertexGraph G v).degree x) + 2 * G.degree v =
      ∑ u : Fin (m + 1), G.degree u := by
    have hdeg_x : ∀ x : Fin m, (delVertexGraph G v).degree x +
        (if G.Adj v (v.succAbove x) then 1 else 0) = G.degree (v.succAbove x) := by
      intro x
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have himg : (G.neighborFinset (v.succAbove x)).erase v =
          ((delVertexGraph G v).neighborFinset x).image v.succAbove := by
        ext u
        simp only [mem_erase, mem_neighborFinset, Finset.mem_image]
        dsimp only [delVertexGraph]
        constructor
        · rintro ⟨huv, hxu⟩
          obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq huv
          exact ⟨y, hxu, rfl⟩
        · rintro ⟨y, hxy, rfl⟩
          exact ⟨Fin.succAbove_ne v y, hxy⟩
      have hcard_img : ((delVertexGraph G v).neighborFinset x).card =
          ((G.neighborFinset (v.succAbove x)).erase v).card := by
        rw [himg, Finset.card_image_of_injective _ (Fin.succAbove_right_injective)]
      rw [hcard_img]
      split_ifs with hadj
      · have hvmem : v ∈ G.neighborFinset (v.succAbove x) :=
          (SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm
        rw [Finset.card_erase_of_mem hvmem]
        have hpos : 1 ≤ (G.neighborFinset (v.succAbove x)).card :=
          Finset.card_pos.mpr ⟨v, hvmem⟩
        omega
      · have hvnmem : v ∉ G.neighborFinset (v.succAbove x) := by
          rw [mem_neighborFinset]; exact fun h => hadj h.symm
        rw [Finset.erase_eq_of_notMem hvnmem, add_zero]
    have hsum_x : ∑ x : Fin m, ((delVertexGraph G v).degree x +
        (if G.Adj v (v.succAbove x) then 1 else 0)) =
        ∑ x : Fin m, G.degree (v.succAbove x) :=
      Finset.sum_congr rfl fun x _ => hdeg_x x
    rw [Finset.sum_add_distrib] at hsum_x
    have hsum_adj : (∑ x : Fin m, if G.Adj v (v.succAbove x) then 1 else 0) = G.degree v := by
      rw [← card_neighborFinset_eq_degree]
      have himg : G.neighborFinset v =
          (Finset.univ.filter fun x : Fin m => G.Adj v (v.succAbove x)).image v.succAbove := by
        ext u
        simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro huv
          have hne : u ≠ v := huv.ne.symm
          obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨x, huv, rfl⟩
        · rintro ⟨x, hvx, rfl⟩
          exact hvx
      rw [himg, Finset.card_image_of_injective _ (Fin.succAbove_right_injective),
        Finset.card_filter]
    rw [hsum_adj] at hsum_x
    have hfull := Fin.sum_univ_succAbove (fun u => G.degree u) v
    omega
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at hdeg_sum
  omega

/-- Minimum degree bound from `HmyStabilityStmt`: for any `c ∈ (0, 1)` and sufficiently large
index `i`, every vertex `v` of `S.G i` satisfies `d(v) > a + c * q / 2`. -/
theorem min_deg_gt_of_hmy (hmy : HmyStabilityStmt) (S : AssumedSeq)
    {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ I0 : ℕ, ∀ i, I0 ≤ i → ∀ v,
      (S.a i : ℚ) + c * (S.q i : ℚ) / 2 < ((S.G i).degree v : ℚ) := by
  obtain ⟨Q0, hQ0⟩ := hmy c hc0 hc1
  obtain ⟨I1, hI1⟩ : ∃ I1 : ℕ, ∀ i, I1 ≤ i → Q0 ≤ S.q i := by
    refine ⟨Q0, fun i hi => ?_⟩
    have hk := S.k_ge i
    have h1 : i + 1 ≤ 4 ^ (S.k i) := by
      calc i + 1 ≤ S.k i := hk
        _ ≤ 4 ^ (S.k i) := Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4))
    change Q0 ≤ 4 ^ (S.k i)
    omega
  obtain ⟨I2, hI2⟩ : ∃ I2 : ℕ, ∀ i, I2 ≤ i → 3 ≤ S.a i := by
    obtain ⟨m, hm⟩ := exists_nat_gt (3 / S.eps)
    refine ⟨m, fun i hi => ?_⟩
    have hk := S.k_ge i
    have h2pow : (m : ℚ) < (2 ^ (S.k i) : ℚ) := by
      have hm_lt : m < 2 ^ (S.k i) := by
        calc m ≤ i := hi
          _ < i + 1 := Nat.lt_succ_self i
          _ ≤ S.k i := hk
          _ < 2 ^ (S.k i) := Nat.lt_pow_self (by norm_num : 1 < 2)
      exact_mod_cast hm_lt
    have h3 : (3 : ℚ) < (S.a i : ℚ) := by
      have heps := S.heps_pos
      have ha := S.ha i
      have hmul : (3 : ℚ) < S.eps * (2 ^ (S.k i) : ℚ) := by
        calc (3 : ℚ) = S.eps * (3 / S.eps) := by field_simp
          _ < S.eps * (m : ℚ) := mul_lt_mul_of_pos_left hm heps
          _ < S.eps * (2 ^ (S.k i) : ℚ) := mul_lt_mul_of_pos_left h2pow heps
      linarith
    have h3n : 3 < S.a i := by exact_mod_cast h3
    omega
  refine ⟨max I1 I2, fun i hi v => ?_⟩
  have hi1 : I1 ≤ i := le_trans (le_max_left _ _) hi
  have hi2 : I2 ≤ i := le_trans (le_max_right _ _) hi
  by_contra hle
  push Not at hle
  let q := S.q i
  let G := S.G i
  let H := delVertexGraph G v
  have hH_edges_eq : H.edgeFinset.card + G.degree v = G.edgeFinset.card :=
    delVertexGraph_card_edges G v
  have hG_edges_eq : G.edgeFinset.card = EqNum q + S.a i := (S.ext i).eq_Eq_add_a
  have hH_ge : (EqNum q : ℚ) - c * (q : ℚ) / 2 ≤ (H.edgeFinset.card : ℚ) := by
    have hcast : (H.edgeFinset.card : ℚ) + (G.degree v : ℚ) = (EqNum q : ℚ) + (S.a i : ℚ) := by
      exact_mod_cast hH_edges_eq.trans hG_edges_eq
    linarith
  have hH_c4 : C4Free H := delVertexGraph_c4free G (S.ext i).c4free v
  obtain ⟨P, hHP⟩ := hQ0 q (hI1 i hi1) (S.q_even i) H hH_c4 hH_ge
  let T : Finset (Fin (q ^ 2 + q + 1)) :=
    Finset.univ.filter fun u => G.Adj v (v.succAbove u)
  have hT_card : T.card = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    have himg : G.neighborFinset v = T.image v.succAbove := by
      ext w
      simp only [T, mem_neighborFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hvw
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hvw.ne.symm
        exact ⟨u, hvw, rfl⟩
      · rintro ⟨u, hvu, rfl⟩
        exact hvu
    rw [himg, Finset.card_image_of_injective _ Fin.succAbove_right_injective]
  have hT_le1 : ∀ u : Fin (q ^ 2 + q + 1), (H.neighborFinset u ∩ T).card ≤ 1 := by
    intro u
    have hinj : ∀ w ∈ H.neighborFinset u ∩ T,
        v.succAbove w ∈ G.neighborFinset (v.succAbove u) ∩ G.neighborFinset v := by
      intro w hw
      simp only [T, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hw ⊢
      dsimp only [H, delVertexGraph] at hw
      exact ⟨hw.1, hw.2⟩
    calc (H.neighborFinset u ∩ T).card
        ≤ (G.neighborFinset (v.succAbove u) ∩ G.neighborFinset v).card :=
          Finset.card_le_card_of_injOn v.succAbove hinj
            (fun a _ b _ hab => Fin.succAbove_right_injective hab)
      _ ≤ 1 := (S.ext i).c4free (v.succAbove u) v (Fin.succAbove_ne v u)
  have hattach := attachment_lemma P.graph H hHP (fun _ _ h => P.diam_le_two h) T hT_le1
  have hP_edges : P.graph.edgeFinset.card ≤ EqNum q := P.card_edges_le (S.q_even i)
  have hH_sub_P : H.edgeFinset ⊆ P.graph.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact hHP he
  have hD_card : (P.graph.edgeFinset \ H.edgeFinset).card =
      P.graph.edgeFinset.card - H.edgeFinset.card := Finset.card_sdiff_of_subset hH_sub_P
  have hG_le : G.edgeFinset.card ≤ EqNum q + 2 := by
    have hle1 : H.edgeFinset.card ≤ P.graph.edgeFinset.card := Finset.card_le_card hH_sub_P
    omega
  have ha_ge := hI2 i hi2
  omega

/-- Minimum degree bound `d(v) ≥ (1 / 2 - δ) q` for all `δ > 0` and sufficiently large `i`. -/
theorem min_deg_ge_half_sub (hmy : HmyStabilityStmt) (S : AssumedSeq) :
    ∀ δ : ℚ, 0 < δ → ∃ I0 : ℕ, ∀ i, I0 ≤ i → ∀ v,
      (1 / 2 - δ) * (S.q i : ℚ) ≤ ((S.G i).degree v : ℚ) := by
  intro δ hδ
  by_cases hhalf : 1 / 2 ≤ δ
  · refine ⟨0, fun i _ v => ?_⟩
    have h1 : (1 / 2 - δ) * (S.q i : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h2 : (0 : ℚ) ≤ ((S.G i).degree v : ℚ) := by positivity
    linarith
  · push Not at hhalf
    let c : ℚ := 1 - 2 * δ
    have hc0 : 0 < c := by dsimp [c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    obtain ⟨I0, hI0⟩ := min_deg_gt_of_hmy hmy S hc0 hc1
    refine ⟨I0, fun i hi v => ?_⟩
    have hgt := hI0 i hi v
    have ha0 : (0 : ℚ) ≤ (S.a i : ℚ) := by positivity
    have heq : (1 / 2 - δ) * (S.q i : ℚ) = c * (S.q i : ℚ) / 2 := by dsimp [c]; ring
    linarith

end MinDegree

section UpperDegree

/-- Upper degree bound `D₀ ≤ q + 3` for any `C₄`-free graph on `q² + q + 2` vertices with
`q ≥ 3` and at least `E_q + 3` edges (when `Even q`). -/
theorem max_deg_le_q_add_three {q : ℕ} (hq3 : 3 ≤ q) (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj]
    (hfree : C4Free G) (hedge : EqNum q + 3 ≤ G.edgeFinset.card)
    (v : Fin (q ^ 2 + q + 2)) :
    G.degree v ≤ q + 3 := by
  by_contra hgt
  push Not at hgt
  let n : ℕ := q ^ 2 + q + 2
  let D0 : ℕ := G.degree v
  have hD0_ge : q + 4 ≤ D0 := hgt
  have hD0_le : D0 ≤ n - 1 := by
    have hlt : (G.neighborFinset v).card < Fintype.card (Fin (q ^ 2 + q + 2)) :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
        have hmem : v ∈ G.neighborFinset v := h ▸ Finset.mem_univ v
        simp at hmem)
    rw [card_neighborFinset_eq_degree, Fintype.card_fin] at hlt
    omega
  let X : Fin (q ^ 2 + q + 2) → Finset (Fin (q ^ 2 + q + 2)) :=
    fun w => G.neighborFinset w \ G.neighborFinset v
  let x : Fin (q ^ 2 + q + 2) → ℕ := fun w => (X w).card
  have hx_ge : ∀ w ∈ Finset.univ.erase v, (G.degree w : ℤ) - 1 ≤ (x w : ℤ) := by
    intro w hw
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hinter : (G.neighborFinset w ∩ G.neighborFinset v).card ≤ 1 := hfree w v hwv
    have hpart : (G.neighborFinset w ∩ G.neighborFinset v).card + x w = G.degree w := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_inter_add_card_sdiff (G.neighborFinset w) (G.neighborFinset v)
    omega
  have hx_sum_z : (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + 5 - (D0 : ℤ) ≤
      ∑ w ∈ Finset.univ.erase v, (x w : ℤ) := by
    have hsum1 : ∑ w ∈ Finset.univ.erase v, ((G.degree w : ℤ) - 1) ≤
        ∑ w ∈ Finset.univ.erase v, (x w : ℤ) :=
      Finset.sum_le_sum fun w hw => hx_ge w hw
    have hsum_deg : ∑ w ∈ Finset.univ.erase v, (G.degree w : ℤ) =
        2 * (G.edgeFinset.card : ℤ) - (D0 : ℤ) := by
      have hhs : (∑ w : Fin (q ^ 2 + q + 2), (G.degree w : ℤ)) =
          2 * (G.edgeFinset.card : ℤ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hhs
      change (D0 : ℤ) + ∑ w ∈ Finset.univ.erase v, (G.degree w : ℤ) =
        2 * (G.edgeFinset.card : ℤ) at hhs
      omega
    have h2Eq : 2 * (EqNum q : ℤ) = (q : ℤ) * ((q : ℤ) + 1) ^ 2 := by
      exact_mod_cast two_mul_EqNum hqe
    have hedge_z : (q : ℤ) * ((q : ℤ) + 1) ^ 2 + 6 ≤ 2 * (G.edgeFinset.card : ℤ) := by
      have : 2 * (EqNum q : ℤ) + 6 ≤ 2 * (G.edgeFinset.card : ℤ) := by exact_mod_cast (by omega :
        2 * EqNum q + 6 ≤ 2 * G.edgeFinset.card)
      linarith
    have hcard_er : (Finset.univ.erase v : Finset (Fin (q ^ 2 + q + 2))).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hsum_sub : ∑ w ∈ Finset.univ.erase v, ((G.degree w : ℤ) - 1) =
        (∑ w ∈ Finset.univ.erase v, (G.degree w : ℤ)) - ((n - 1 : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_er]
    have hn1 : 1 ≤ n := by dsimp [n]; omega
    have hn_z : ((n - 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 := by
      zify [hn1]; dsimp [n]; ring
    rw [hsum_sub, hsum_deg, hn_z] at hsum1
    linarith
  have hchoose_sum : ∑ w ∈ Finset.univ.erase v, (x w).choose 2 ≤ (n - D0).choose 2 := by
    let S_pairs : Finset (Σ w : Fin (q ^ 2 + q + 2), Finset (Fin (q ^ 2 + q + 2))) :=
      (Finset.univ.erase v).sigma fun w => (X w).powersetCard 2
    let T_pairs : Finset (Finset (Fin (q ^ 2 + q + 2))) :=
      (Finset.univ \ G.neighborFinset v).powersetCard 2
    have hS_card : S_pairs.card = ∑ w ∈ Finset.univ.erase v, (x w).choose 2 := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun w _ => Finset.card_powersetCard 2 (X w)
    have hT_card : T_pairs.card = (n - D0).choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree]
    have hinj : Set.InjOn
        (fun p : (Σ _w : Fin (q ^ 2 + q + 2), Finset (Fin (q ^ 2 + q + 2))) => p.2)
        (S_pairs : Set _) := by
      rintro ⟨w1, s1⟩ hs1 ⟨w2, s2⟩ hs2 heq
      rw [Finset.mem_coe, Finset.mem_sigma] at hs1 hs2
      dsimp only at heq
      subst heq
      have hs1' := Finset.mem_powersetCard.mp hs1.2
      have hs2' := Finset.mem_powersetCard.mp hs2.2
      obtain ⟨a, b, hab, hs1_eq⟩ := Finset.card_eq_two.mp hs1'.2
      have ha1 : a ∈ X w1 := hs1'.1 (by rw [hs1_eq]; simp)
      have hb1 : b ∈ X w1 := hs1'.1 (by rw [hs1_eq]; simp)
      have ha2 : a ∈ X w2 := hs2'.1 (by rw [hs1_eq]; simp)
      have hb2 : b ∈ X w2 := hs2'.1 (by rw [hs1_eq]; simp)
      simp only [X, mem_sdiff, mem_neighborFinset] at ha1 hb1 ha2 hb2
      have hw12 : w1 = w2 := by
        by_contra hne
        have h2 : 2 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card :=
          Finset.one_lt_card.mpr
            ⟨w1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ha1.1.symm,
              (SimpleGraph.mem_neighborFinset _ _ _).mpr hb1.1.symm⟩,
             w2, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ha2.1.symm,
              (SimpleGraph.mem_neighborFinset _ _ _).mpr hb2.1.symm⟩, hne⟩
        have := hfree a b hab
        omega
      subst hw12
      rfl
    have hmap : ∀ p ∈ S_pairs, p.2 ∈ T_pairs := by
      rintro ⟨w, s⟩ hs
      simp only [S_pairs, Finset.mem_sigma, Finset.mem_powersetCard] at hs
      simp only [T_pairs, Finset.mem_powersetCard]
      refine ⟨fun u hu => ?_, hs.2.2⟩
      have huX := hs.2.1 hu
      simp only [X, mem_sdiff] at huX
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huX.2⟩
    rw [← hS_card, ← hT_card]
    exact Finset.card_le_card_of_injOn (fun p => p.2) hmap hinj
  have hconv := sum_choose_two_ge (Finset.univ.erase v) x (q - 1)
  have hcard_er : (Finset.univ.erase v : Finset (Fin (q ^ 2 + q + 2))).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  rw [hcard_er] at hconv
  have h2choose : 2 * (n - D0).choose 2 = (n - D0) * (n - D0 - 1) := by
    rw [Nat.choose_two_right]
    have hev : Even ((n - D0) * (n - D0 - 1)) := Nat.even_mul_pred_self (n - D0)
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
  have hconv_z : 2 * ((q : ℤ) - 1) * (∑ w ∈ Finset.univ.erase v, (x w : ℤ)) ≤
      ((n : ℤ) - (D0 : ℤ)) * ((n : ℤ) - (D0 : ℤ) - 1) +
      ((n : ℤ) - 1) * ((q : ℤ) - 1) * (q : ℤ) := by
    have hq_eq : q - 1 + 1 = q := by omega
    rw [hq_eq] at hconv
    have h1 : 2 * ((q - 1 : ℕ) : ℤ) * ((∑ w ∈ Finset.univ.erase v, x w : ℕ) : ℤ) ≤
        2 * ((∑ w ∈ Finset.univ.erase v, (x w).choose 2 : ℕ) : ℤ) +
        ((n - 1 : ℕ) : ℤ) * (((q - 1 : ℕ) : ℤ) * (q : ℤ)) := by
      exact_mod_cast hconv
    have h2 : 2 * ((∑ w ∈ Finset.univ.erase v, (x w).choose 2 : ℕ) : ℤ) ≤
        2 * (((n - D0).choose 2 : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 2 hchoose_sum
    have h3 : 2 * (((n - D0).choose 2 : ℕ) : ℤ) =
        ((n : ℤ) - (D0 : ℤ)) * ((n : ℤ) - (D0 : ℤ) - 1) := by
      have h3' : ((2 * (n - D0).choose 2 : ℕ) : ℤ) =
          ((n : ℤ) - (D0 : ℤ)) * ((n : ℤ) - (D0 : ℤ) - 1) := by
        rw [h2choose]
        have hsub1 : ((n - D0 : ℕ) : ℤ) = (n : ℤ) - (D0 : ℤ) := by omega
        have hsub2 : ((n - D0 - 1 : ℕ) : ℤ) = (n : ℤ) - (D0 : ℤ) - 1 := by omega
        rw [Nat.cast_mul, hsub1, hsub2]
      push_cast at h3'
      exact h3'
    calc 2 * ((q : ℤ) - 1) * (∑ w ∈ Finset.univ.erase v, (x w : ℤ))
        ≤ 2 * (∑ w ∈ Finset.univ.erase v, ((x w).choose 2 : ℤ)) +
          ((n : ℤ) - 1) * (((q : ℤ) - 1) * (q : ℤ)) := by
          have hq1 : 1 ≤ q := by omega
          have hn1 : 1 ≤ n := by dsimp [n]; omega
          zify [hq1, hn1] at h1
          exact h1
      _ ≤ 2 * (((n - D0).choose 2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * (((q : ℤ) - 1) * (q : ℤ)) := by linarith [h2]
      _ = ((n : ℤ) - (D0 : ℤ)) * ((n : ℤ) - (D0 : ℤ) - 1) +
          ((n : ℤ) - 1) * ((q : ℤ) - 1) * (q : ℤ) := by
          rw [h3]; ring
  have hq1_pos : (0 : ℤ) ≤ 2 * ((q : ℤ) - 1) := by omega
  have hpoly : 0 ≤ ((n : ℤ) - (D0 : ℤ)) * ((n : ℤ) - (D0 : ℤ) - 1) +
      ((n : ℤ) - 1) * ((q : ℤ) - 1) * (q : ℤ) -
      2 * ((q : ℤ) - 1) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + 5 - (D0 : ℤ)) := by
    have := mul_le_mul_of_nonneg_left hx_sum_z hq1_pos
    linarith
  have hquad_nonpos : ((D0 : ℤ) - ((q : ℤ) + 4)) * ((D0 : ℤ) - ((n : ℤ) - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have hq_z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
  have hn_def : (n : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 2 := by
    exact_mod_cast (rfl : n = q ^ 2 + q + 2)
  have hrem : ((n : ℤ) - (D0 : ℤ)) * ((n : ℤ) - (D0 : ℤ) - 1) +
      ((n : ℤ) - 1) * ((q : ℤ) - 1) * (q : ℤ) -
      2 * ((q : ℤ) - 1) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + 5 - (D0 : ℤ)) -
      ((D0 : ℤ) - ((q : ℤ) + 4)) * ((D0 : ℤ) - ((n : ℤ) - 1)) < 0 := by
    have hD0_lo : (q : ℤ) + 4 ≤ (D0 : ℤ) := by exact_mod_cast hD0_ge
    have hD0_hi : (D0 : ℤ) ≤ (q : ℤ) ^ 2 + (q : ℤ) + 1 := by
      have : (D0 : ℤ) ≤ (n : ℤ) - 1 := by omega
      linarith [hn_def]
    have hval1 : (-(q : ℤ) ^ 2 - 5 * (q : ℤ) + 8) < 0 := by nlinarith
    have hval2 : (-(q : ℤ) ^ 4 + 2 * (q : ℤ) ^ 3 + 2 * (q : ℤ) ^ 2 - 11 * (q : ℤ) + 8) < 0 := by
      nlinarith [sq_nonneg ((q : ℤ) - 3)]
    have hlin : ((q : ℤ) ^ 2 - 3) * (
        ((n : ℤ) - (D0 : ℤ)) * ((n : ℤ) - (D0 : ℤ) - 1) +
        ((n : ℤ) - 1) * ((q : ℤ) - 1) * (q : ℤ) -
        2 * ((q : ℤ) - 1) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + 5 - (D0 : ℤ)) -
        ((D0 : ℤ) - ((q : ℤ) + 4)) * ((D0 : ℤ) - ((n : ℤ) - 1))) =
        ((q : ℤ) ^ 2 + (q : ℤ) + 1 - (D0 : ℤ)) * (-(q : ℤ) ^ 2 - 5 * (q : ℤ) + 8) +
        ((D0 : ℤ) - ((q : ℤ) + 4)) *
          (-(q : ℤ) ^ 4 + 2 * (q : ℤ) ^ 3 + 2 * (q : ℤ) ^ 2 - 11 * (q : ℤ) + 8) := by
      rw [hn_def]; ring
    have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 - 3 := by nlinarith
    have hrhs_neg :
        ((q : ℤ) ^ 2 + (q : ℤ) + 1 - (D0 : ℤ)) * (-(q : ℤ) ^ 2 - 5 * (q : ℤ) + 8) +
        ((D0 : ℤ) - ((q : ℤ) + 4)) *
          (-(q : ℤ) ^ 4 + 2 * (q : ℤ) ^ 3 + 2 * (q : ℤ) ^ 2 - 11 * (q : ℤ) + 8) < 0 := by
      by_cases hA : (q : ℤ) ^ 2 + (q : ℤ) + 1 - (D0 : ℤ) = 0
      · have hB : 0 < (D0 : ℤ) - ((q : ℤ) + 4) := by linarith
        rw [hA, zero_mul, zero_add]
        exact mul_neg_of_pos_of_neg hB hval2
      · have hA_pos : 0 < (q : ℤ) ^ 2 + (q : ℤ) + 1 - (D0 : ℤ) := by omega
        have hB_nn : 0 ≤ (D0 : ℤ) - ((q : ℤ) + 4) := by omega
        have h1 : ((q : ℤ) ^ 2 + (q : ℤ) + 1 - (D0 : ℤ)) * (-(q : ℤ) ^ 2 - 5 * (q : ℤ) + 8) < 0 :=
          mul_neg_of_pos_of_neg hA_pos hval1
        have h2 : ((D0 : ℤ) - ((q : ℤ) + 4)) *
            (-(q : ℤ) ^ 4 + 2 * (q : ℤ) ^ 3 + 2 * (q : ℤ) ^ 2 - 11 * (q : ℤ) + 8) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hB_nn hval2.le
        linarith
    rw [← hlin] at hrhs_neg
    rw [← mul_zero ((q : ℤ) ^ 2 - 3)] at hrhs_neg
    exact lt_of_mul_lt_mul_left hrhs_neg hq2_pos.le
  linarith

end UpperDegree

section Z0AndSpectral

private lemma sum_deficiency_eq {q : ℕ} (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (a : ℕ)
    (hedge : G.edgeFinset.card = EqNum q + a) :
    (∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v : ℚ)) =
      2 * (q : ℚ) + 2 - 2 * (a : ℚ) := by
  have hhs : (∑ v : Fin (q ^ 2 + q + 2), (G.degree v : ℚ)) = 2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h2Eq : 2 * (EqNum q : ℚ) = (q : ℚ) * ((q : ℚ) + 1) ^ 2 := by
    exact_mod_cast two_mul_EqNum hqe
  have hedge_q : 2 * (G.edgeFinset.card : ℚ) =
      (q : ℚ) * ((q : ℚ) + 1) ^ 2 + 2 * (a : ℚ) := by
    have : (G.edgeFinset.card : ℚ) = (EqNum q : ℚ) + (a : ℚ) := by exact_mod_cast hedge
    linarith
  simp only [deficiency, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hhs, hedge_q]
  push_cast
  ring

lemma sum_cf_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    (∑ v : V, (cf G q v : ℚ)) =
      ((q : ℚ) + 1) * (∑ v : V, (deficiency G q v : ℚ)) -
        ∑ v : V, (deficiency G q v : ℚ) ^ 2 := by
  have h1 : ∑ v : V, (cf G q v : ℚ) =
      ∑ v : V, ∑ w : V, (if G.Adj v w then (deficiency G q w : ℚ) else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold cf
    push_cast
    rw [← Finset.sum_filter]
    congr 1
    ext w
    simp
  rw [h1, Finset.sum_comm]
  have h2 : ∑ w : V, ∑ v : V, (if G.Adj v w then (deficiency G q w : ℚ) else 0) =
      ∑ w : V, (G.degree w : ℚ) * (deficiency G q w : ℚ) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    have hdeg : ∑ v : V, (if G.Adj v w then (1 : ℚ) else 0) = (G.degree w : ℚ) := by
      simp only [Finset.sum_boole, ← card_neighborFinset_eq_degree]
      congr 2; ext v; simp [adj_comm]
    calc ∑ v : V, (if G.Adj v w then (deficiency G q w : ℚ) else 0)
        = ∑ v : V, (if G.Adj v w then (1 : ℚ) else 0) * (deficiency G q w : ℚ) := by
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      _ = (∑ v : V, (if G.Adj v w then (1 : ℚ) else 0)) * (deficiency G q w : ℚ) :=
          (Finset.sum_mul _ _ _).symm
      _ = (G.degree w : ℚ) * (deficiency G q w : ℚ) := by rw [hdeg]
  rw [h2]
  have h3 : ∑ w : V, (G.degree w : ℚ) * (deficiency G q w : ℚ) =
      ∑ w : V, (((q : ℚ) + 1) * (deficiency G q w : ℚ) - (deficiency G q w : ℚ) ^ 2) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [deficiency, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring
  rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma sum_Z0Mat_eq {q : ℕ} (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (hfree : C4Free G)
    (a : ℕ) (hedge : G.edgeFinset.card = EqNum q + a) :
    (∑ v : Fin (q ^ 2 + q + 2), ∑ w : Fin (q ^ 2 + q + 2), Z0Mat G v w) =
      ((q : ℚ) ^ 2 + (q : ℚ) + 2) +
      (2 * (q : ℚ) + 1) * (2 * (q : ℚ) + 2 - 2 * (a : ℚ)) -
      ∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v : ℚ) ^ 2 := by
  have hcard : Fintype.card (Fin (q ^ 2 + q + 2)) = q ^ 2 + q + 2 := Fintype.card_fin _
  have hrow : ∀ v : Fin (q ^ 2 + q + 2), ∑ w, Z0Mat G v w =
      1 + (q : ℚ) * (deficiency G q v : ℚ) + (cf G q v : ℚ) :=
    Z0Mat_row_sum G hfree q hcard
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, sum_cf_eq G q, sum_deficiency_eq hqe G a hedge]
  push_cast
  ring

private lemma Z0Mat_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    0 ≤ Z0Mat G v w := by
  simp only [Z0Mat, Matrix.of_apply]
  split_ifs <;> norm_num

lemma Z0Mat_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    Z0Mat G v w ^ 2 = Z0Mat G v w := by
  simp only [Z0Mat, Matrix.of_apply]
  split_ifs <;> norm_num

lemma sum_deficiency_sq_le {q : ℕ} (hq8 : 8 ≤ q) (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (hfree : C4Free G)
    (a : ℕ) (hedge : G.edgeFinset.card = EqNum q + a) :
    (∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v : ℚ) ^ 2) ≤ 6 * (q : ℚ) ^ 2 := by
  have hnonneg : 0 ≤ ∑ v : Fin (q ^ 2 + q + 2), ∑ w : Fin (q ^ 2 + q + 2), Z0Mat G v w :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => Z0Mat_nonneg G v w
  rw [sum_Z0Mat_eq hqe G hfree a hedge] at hnonneg
  have ha0 : (0 : ℚ) ≤ (a : ℚ) := by positivity
  have hq_q : (8 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq8
  have h2q1 : (0 : ℚ) ≤ 2 * (q : ℚ) + 1 := by positivity
  have hF_le : 2 * (q : ℚ) + 2 - 2 * (a : ℚ) ≤ 2 * (q : ℚ) + 2 := by linarith
  have hmul : (2 * (q : ℚ) + 1) * (2 * (q : ℚ) + 2 - 2 * (a : ℚ)) ≤
      (2 * (q : ℚ) + 1) * (2 * (q : ℚ) + 2) := mul_le_mul_of_nonneg_left hF_le h2q1
  have hquad : (q : ℚ) ^ 2 + (q : ℚ) + 2 + (2 * (q : ℚ) + 1) * (2 * (q : ℚ) + 2) ≤
      6 * (q : ℚ) ^ 2 := by nlinarith
  linarith

lemma sum_Z0Mat_le {q : ℕ} (hq8 : 8 ≤ q) (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (hfree : C4Free G)
    (a : ℕ) (hedge : G.edgeFinset.card = EqNum q + a) :
    (∑ v : Fin (q ^ 2 + q + 2), ∑ w : Fin (q ^ 2 + q + 2), Z0Mat G v w) ≤
      6 * (q : ℚ) ^ 2 := by
  rw [sum_Z0Mat_eq hqe G hfree a hedge]
  have hsq : 0 ≤ ∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v : ℚ) ^ 2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg _
  have ha0 : (0 : ℚ) ≤ (a : ℚ) := by positivity
  have hq_q : (8 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq8
  have h2q1 : (0 : ℚ) ≤ 2 * (q : ℚ) + 1 := by positivity
  have hF_le : 2 * (q : ℚ) + 2 - 2 * (a : ℚ) ≤ 2 * (q : ℚ) + 2 := by linarith
  have hmul : (2 * (q : ℚ) + 1) * (2 * (q : ℚ) + 2 - 2 * (a : ℚ)) ≤
      (2 * (q : ℚ) + 1) * (2 * (q : ℚ) + 2) := mul_le_mul_of_nonneg_left hF_le h2q1
  have hquad : (q : ℚ) ^ 2 + (q : ℚ) + 2 + (2 * (q : ℚ) + 1) * (2 * (q : ℚ) + 2) ≤
      6 * (q : ℚ) ^ 2 := by nlinarith
  linarith

lemma abs_sum_deficiency_le {q : ℕ} (hq4 : 4 ≤ q) (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (hfree : C4Free G)
    (a : ℕ) (hedge : G.edgeFinset.card = EqNum q + a) :
    |∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v : ℚ)| ≤ 2 * (q : ℚ) + 2 := by
  rw [sum_deficiency_eq hqe G a hedge]
  have hnonneg : 0 ≤ ∑ v : Fin (q ^ 2 + q + 2), ∑ w : Fin (q ^ 2 + q + 2), Z0Mat G v w :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => Z0Mat_nonneg G v w
  rw [sum_Z0Mat_eq hqe G hfree a hedge] at hnonneg
  have hsq : 0 ≤ ∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v : ℚ) ^ 2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg _
  have ha0 : (0 : ℚ) ≤ (a : ℚ) := by positivity
  have hq_q : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq4
  rw [abs_le]
  constructor
  · nlinarith
  · linarith

lemma norm_adjMatrix_mulVec_sq_le {q : ℕ} (hq8 : 8 ≤ q) (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (hfree : C4Free G)
    (a : ℕ) (hedge : G.edgeFinset.card = EqNum q + a)
    (hdeg : ∀ v, G.degree v ≤ q + 3)
    (x : Fin (q ^ 2 + q + 2) → ℚ) (hx : ∑ v, x v = 0) :
    (∑ v, ((G.adjMatrix ℚ).mulVec x v) ^ 2) ≤ (4 * (q : ℚ) + 3) * (∑ v, x v ^ 2) := by
  let V := Fin (q ^ 2 + q + 2)
  let A := G.adjMatrix ℚ
  have hA2_eq : ∀ v w : V, (A * A) v w =
      1 + (if v = w then (G.degree v : ℚ) - 1 else 0) - Z0Mat G v w := by
    intro v w
    rw [Matrix.mul_apply]
    by_cases hvw : v = w
    · subst hvw
      have hz0 : Z0Mat G v v = 0 := by simp [Z0Mat]
      have hsum : ∑ u : V, A v u * A u v = (G.degree v : ℚ) := by
        have hterm : ∀ u : V, A v u * A u v = if G.Adj v u then (1 : ℚ) else 0 := by
          intro u
          simp only [A, SimpleGraph.adjMatrix_apply]
          by_cases hadj : G.Adj v u
          · simp [hadj, hadj.symm]
          · simp [hadj]
        simp_rw [hterm]
        simp only [Finset.sum_boole, ← card_neighborFinset_eq_degree]
        congr 2; ext u; simp
      rw [hsum, hz0]
      simp
    · have hsum : ∑ u : V, A v u * A u w = (codeg G v w : ℚ) := by
        have hterm : ∀ u : V, A v u * A u w =
            if G.Adj v u ∧ G.Adj u w then (1 : ℚ) else 0 := by
          intro u
          simp only [A, SimpleGraph.adjMatrix_apply]
          split_ifs <;> simp_all
        simp_rw [hterm]
        simp only [Finset.sum_boole]
        unfold codeg
        congr 2
        ext u; simp [adj_comm]
      have hle1 : codeg G v w ≤ 1 := hfree v w hvw
      have hz0 : Z0Mat G v w = 1 - (codeg G v w : ℚ) := by
        simp only [Z0Mat, Matrix.of_apply, hvw, ne_eq, not_false_eq_true, true_and]
        interval_cases h : codeg G v w <;> simp
      rw [hsum, hz0]
      simp [hvw]
  have hnorm_eq : (∑ v : V, (A.mulVec x v) ^ 2) =
      ∑ v : V, ∑ w : V, (A * A) v w * (x v * x w) := by
    have h1 : ∀ v : V, (A.mulVec x v) ^ 2 =
        ∑ w : V, ∑ u : V, (A v w * A v u) * (x w * x u) := by
      intro v
      simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ w : V, ∑ v : V, ∑ u : V, (A v w * A v u) * (x w * x u)
        = ∑ w : V, ∑ u : V, ∑ v : V, (A w v * A v u) * (x w * x u) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          have hsym : A v w = A w v := by simp [A, adj_comm]
          rw [hsym]
      _ = ∑ v : V, ∑ w : V, (A * A) v w * (x v * x w) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
  rw [hnorm_eq]
  simp_rw [hA2_eq, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hJ : (∑ v : V, ∑ w : V, (1 : ℚ) * (x v * x w)) = 0 := by
    have : (∑ v : V, ∑ w : V, (1 : ℚ) * (x v * x w)) = (∑ v : V, x v) * (∑ w : V, x w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [this, hx, zero_mul]
  have hdiag : (∑ v : V, ∑ w : V, (if v = w then (G.degree v : ℚ) - 1 else 0) * (x v * x w)) ≤
      ((q : ℚ) + 3) * (∑ v : V, x v ^ 2) := by
    have hinner : ∀ v : V,
        (∑ w : V, (if v = w then (G.degree v : ℚ) - 1 else 0) * (x v * x w)) =
        ((G.degree v : ℚ) - 1) * x v ^ 2 := by
      intro v
      have hterm : ∀ w : V, (if v = w then (G.degree v : ℚ) - 1 else 0) * (x v * x w) =
          if v = w then ((G.degree v : ℚ) - 1) * x v ^ 2 else 0 := by
        intro w
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm]
      simp
    simp_rw [hinner, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hdv : (G.degree v : ℚ) - 1 ≤ (q : ℚ) + 3 := by
      have : (G.degree v : ℚ) ≤ (q : ℚ) + 3 := by exact_mod_cast hdeg v
      linarith
    exact mul_le_mul_of_nonneg_right hdv (sq_nonneg _)
  have hZ0 : -(∑ v : V, ∑ w : V, Z0Mat G v w * (x v * x w)) ≤ 3 * (q : ℚ) * (∑ v : V, x v ^ 2) := by
    let S := ∑ v : V, ∑ w : V, Z0Mat G v w * (x v * x w)
    have hCS : S ^ 2 ≤
        (∑ v : V, ∑ w : V, Z0Mat G v w ^ 2) * (∑ v : V, ∑ w : V, (x v * x w) ^ 2) := by
      have hdiff : 0 ≤ ∑ v1 : V, ∑ w1 : V, ∑ v2 : V, ∑ w2 : V,
          (Z0Mat G v1 w1 * (x v2 * x w2) - Z0Mat G v2 w2 * (x v1 * x w1)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ v1 : V, ∑ w1 : V, ∑ v2 : V, ∑ w2 : V,
          (Z0Mat G v1 w1 * (x v2 * x w2) - Z0Mat G v2 w2 * (x v1 * x w1)) ^ 2) =
          2 * ((∑ v : V, ∑ w : V, Z0Mat G v w ^ 2) *
            (∑ v : V, ∑ w : V, (x v * x w) ^ 2)) - 2 * S ^ 2 := by
        have hsq_id : ∀ v1 w1 v2 w2 : V,
            (Z0Mat G v1 w1 * (x v2 * x w2) - Z0Mat G v2 w2 * (x v1 * x w1)) ^ 2 =
            Z0Mat G v1 w1 ^ 2 * (x v2 * x w2) ^ 2 +
            Z0Mat G v2 w2 ^ 2 * (x v1 * x w1) ^ 2 -
            2 * (Z0Mat G v1 w1 * (x v1 * x w1)) * (Z0Mat G v2 w2 * (x v2 * x w2)) := by
          intro v1 w1 v2 w2; ring
        simp_rw [hsq_id, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hA : (∑ v1 : V, ∑ w1 : V, ∑ v2 : V, ∑ w2 : V,
            Z0Mat G v1 w1 ^ 2 * (x v2 * x w2) ^ 2) =
            (∑ v : V, ∑ w : V, Z0Mat G v w ^ 2) * (∑ v : V, ∑ w : V, (x v * x w) ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v2 _ => ?_
          rw [Finset.mul_sum]
        have hB : (∑ v1 : V, ∑ w1 : V, ∑ v2 : V, ∑ w2 : V,
            Z0Mat G v2 w2 ^ 2 * (x v1 * x w1) ^ 2) =
            (∑ v : V, ∑ w : V, Z0Mat G v w ^ 2) * (∑ v : V, ∑ w : V, (x v * x w) ^ 2) := by
          have hswap : (∑ v1 : V, ∑ w1 : V, ∑ v2 : V, ∑ w2 : V,
              Z0Mat G v2 w2 ^ 2 * (x v1 * x w1) ^ 2) =
              (∑ v1 : V, ∑ w1 : V, (x v1 * x w1) ^ 2) *
                (∑ v2 : V, ∑ w2 : V, Z0Mat G v2 w2 ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun w1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v2 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w2 _ => by ring
          rw [hswap, mul_comm]
        have hC : (∑ v1 : V, ∑ w1 : V, ∑ v2 : V, ∑ w2 : V,
            2 * (Z0Mat G v1 w1 * (x v1 * x w1)) * (Z0Mat G v2 w2 * (x v2 * x w2))) =
            2 * S ^ 2 := by
          have hsq : S ^ 2 = S * S := sq S
          rw [hsq]
          dsimp [S]
          symm
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v1 _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v2 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w2 _ => by ring
        rw [hA, hB, hC]
        ring
      linarith
    have hZ_norm : (∑ v : V, ∑ w : V, Z0Mat G v w ^ 2) ≤ 9 * (q : ℚ) ^ 2 := by
      simp_rw [Z0Mat_sq_eq]
      have hle := sum_Z0Mat_le hq8 hqe G hfree a hedge
      have hq2 : (0 : ℚ) ≤ (q : ℚ) ^ 2 := sq_nonneg _
      linarith
    have hx_norm : (∑ v : V, ∑ w : V, (x v * x w) ^ 2) = (∑ v : V, x v ^ 2) ^ 2 := by
      conv_rhs => rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    have hx2_nn : 0 ≤ ∑ v : V, x v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
    have hS2 : S ^ 2 ≤ (3 * (q : ℚ) * (∑ v : V, x v ^ 2)) ^ 2 := by
      calc S ^ 2 ≤ (∑ v : V, ∑ w : V, Z0Mat G v w ^ 2) *
              (∑ v : V, ∑ w : V, (x v * x w) ^ 2) := hCS
        _ ≤ (9 * (q : ℚ) ^ 2) * (∑ v : V, x v ^ 2) ^ 2 := by
            rw [hx_norm]
            exact mul_le_mul_of_nonneg_right hZ_norm (sq_nonneg _)
        _ = (3 * (q : ℚ) * (∑ v : V, x v ^ 2)) ^ 2 := by ring
    have h3q_nn : 0 ≤ 3 * (q : ℚ) * (∑ v : V, x v ^ 2) := by positivity
    nlinarith
  linarith

end Z0AndSpectral

section HighAndFpos

lemma cf_high_ge {q : ℕ} (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj]
    (hfree : C4Free G) {v : Fin (q ^ 2 + q + 2)} (hv : v ∈ highSet G q) :
    (q : ℤ) - 1 ≤ cf G q v := by
  have hcard : Fintype.card (Fin (q ^ 2 + q + 2)) = q ^ 2 + q + 2 := Fintype.card_fin _
  have hrow := Z0Mat_row_sum G hfree q hcard v
  have hnn : 0 ≤ ∑ w, Z0Mat G v w := Finset.sum_nonneg fun w _ => Z0Mat_nonneg G v w
  rw [hrow] at hnn
  have hfv : deficiency G q v ≤ -1 := by
    simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    omega
  have hfv_q : (deficiency G q v : ℚ) ≤ -1 := by exact_mod_cast hfv
  have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
  have hcf_q : (q : ℚ) - 1 ≤ (cf G q v : ℚ) := by nlinarith
  exact_mod_cast hcf_q

lemma cf_deg_q_add_3 {q : ℕ} (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj]
    (hfree : C4Free G) {v : Fin (q ^ 2 + q + 2)} (hv : G.degree v = q + 3) :
    2 * (q : ℤ) - 1 ≤ cf G q v := by
  have hcard : Fintype.card (Fin (q ^ 2 + q + 2)) = q ^ 2 + q + 2 := Fintype.card_fin _
  have hrow := Z0Mat_row_sum G hfree q hcard v
  have hnn : 0 ≤ ∑ w, Z0Mat G v w := Finset.sum_nonneg fun w _ => Z0Mat_nonneg G v w
  rw [hrow] at hnn
  have hfv : deficiency G q v = -2 := by
    unfold deficiency
    omega
  rw [hfv] at hnn
  have hcf_q : 2 * (q : ℚ) - 1 ≤ (cf G q v : ℚ) := by push_cast at hnn; linarith
  exact_mod_cast hcf_q

private lemma cf_le_cfPos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) :
    cf G q v ≤ (cfPos G q v : ℤ) := by
  unfold cf cfPos
  push_cast
  refine Finset.sum_le_sum fun w _ => ?_
  omega

lemma highSet_card_le_linear {q : ℕ} (hq16 : 16 ≤ q) (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (hfree : C4Free G)
    (a : ℕ) (hedge : G.edgeFinset.card = EqNum q + a)
    (hdeg : ∀ v, G.degree v ≤ q + 3) :
    (highSet G q).card ≤ 120 * q := by
  let V := Fin (q ^ 2 + q + 2)
  let n : ℚ := (q : ℚ) ^ 2 + (q : ℚ) + 2
  let F : ℚ := ∑ v : V, (deficiency G q v : ℚ)
  let x : V → ℚ := fun v => (deficiency G q v : ℚ) - F / n
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hcard_V : (Fintype.card V : ℚ) = n := by
    dsimp [V, n]; rw [Fintype.card_fin]; push_cast; ring
  have hx_sum : ∑ v : V, x v = 0 := by
    simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard_V]
    field_simp
    ring
  have hx_norm : ∑ v : V, x v ^ 2 ≤ 6 * (q : ℚ) ^ 2 := by
    have hexp : ∑ v : V, x v ^ 2 = (∑ v : V, (deficiency G q v : ℚ) ^ 2) - F ^ 2 / n := by
      have h1 : ∀ v : V, x v ^ 2 = (deficiency G q v : ℚ) ^ 2 -
          2 * (F / n) * (deficiency G q v : ℚ) + (F / n) ^ 2 := fun v => by dsimp [x]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hcard_V]
      change (∑ v : V, (deficiency G q v : ℚ) ^ 2) - 2 * (F / n) * F + n * (F / n) ^ 2 =
        (∑ v : V, (deficiency G q v : ℚ) ^ 2) - F ^ 2 / n
      field_simp
      ring
    have hF2 : 0 ≤ F ^ 2 / n := div_nonneg (sq_nonneg _) hn_pos.le
    have hsq := sum_deficiency_sq_le (by omega : 8 ≤ q) hqe G hfree a hedge
    linarith
  have hAx_norm : ∑ v : V, ((G.adjMatrix ℚ).mulVec x v) ^ 2 ≤ 30 * (q : ℚ) ^ 3 := by
    have hbd := norm_adjMatrix_mulVec_sq_le (by omega : 8 ≤ q) hqe G hfree a hedge hdeg x hx_sum
    have hq_q : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq16
    have h4q3 : 4 * (q : ℚ) + 3 ≤ 5 * (q : ℚ) := by linarith
    have hx_nn : 0 ≤ ∑ v : V, x v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
    nlinarith
  have hF_abs : |F| ≤ 2 * (q : ℚ) + 2 :=
    abs_sum_deficiency_le (by omega : 4 ≤ q) hqe G hfree a hedge
  have hAx_high : ∀ v ∈ highSet G q, (q : ℚ) / 2 ≤ (G.adjMatrix ℚ).mulVec x v := by
    intro v hv
    have hAx_eq : (G.adjMatrix ℚ).mulVec x v =
        (cf G q v : ℚ) - (F / n) * (G.degree v : ℚ) := by
      simp only [Matrix.mulVec, dotProduct, x, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ w : V, G.adjMatrix ℚ v w * (deficiency G q w : ℚ) = (cf G q v : ℚ) := by
        unfold cf
        push_cast
        have hfilt : Finset.univ.filter (fun w => G.Adj v w) = G.neighborFinset v := by
          ext w; simp
        have hterm : ∑ w : V, G.adjMatrix ℚ v w * (deficiency G q w : ℚ) =
            ∑ w ∈ Finset.univ.filter (fun w => G.Adj v w), (deficiency G q w : ℚ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [SimpleGraph.adjMatrix_apply]
          split_ifs <;> simp
        rw [hterm, hfilt]
      have h2 : ∑ w : V, G.adjMatrix ℚ v w * (F / n) = (F / n) * (G.degree v : ℚ) := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        have hterm : ∀ w : V, G.adjMatrix ℚ v w = if G.Adj v w then (1 : ℚ) else 0 := by
          intro w; simp [SimpleGraph.adjMatrix_apply]
        simp_rw [hterm]
        simp only [Finset.sum_boole, ← card_neighborFinset_eq_degree]
        congr 2; ext w; simp
      rw [h1, h2]
    have hcf_ge : (q : ℚ) - 1 ≤ (cf G q v : ℚ) := by exact_mod_cast cf_high_ge G hfree hv
    have hdv_le : (G.degree v : ℚ) ≤ (q : ℚ) + 3 := by exact_mod_cast hdeg v
    have hdv_nn : (0 : ℚ) ≤ (G.degree v : ℚ) := by positivity
    have hq_q : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq16
    have hshift : (F / n) * (G.degree v : ℚ) ≤ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      have hF_le : F ≤ 2 * (q : ℚ) + 2 := (abs_le.mp hF_abs).2
      have hF_ge : -(2 * (q : ℚ) + 2) ≤ F := (abs_le.mp hF_abs).1
      nlinarith [hn_pos]
    linarith
  have hsum_high : ((highSet G q).card : ℚ) * ((q : ℚ) ^ 2 / 4) ≤ 30 * (q : ℚ) ^ 3 := by
    have h1 : ((highSet G q).card : ℚ) * ((q : ℚ) ^ 2 / 4) ≤
        ∑ v ∈ highSet G q, ((G.adjMatrix ℚ).mulVec x v) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v hv => ?_
      have hq_nn : (0 : ℚ) ≤ (q : ℚ) / 2 := by positivity
      have hv_ge := hAx_high v hv
      nlinarith
    have h2 : ∑ v ∈ highSet G q, ((G.adjMatrix ℚ).mulVec x v) ^ 2 ≤
        ∑ v : V, ((G.adjMatrix ℚ).mulVec x v) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
    linarith
  have hq_pos : (0 : ℚ) < (q : ℚ) ^ 2 := by
    have hq_q : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq16
    positivity
  have hcard_q : ((highSet G q).card : ℚ) ≤ 120 * (q : ℚ) := by nlinarith
  exact_mod_cast hcard_q

lemma Fpos_eq_sum_deficiency_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    (Fpos G q : ℤ) = (∑ v : V, deficiency G q v) +
      ∑ v ∈ highSet G q, (-deficiency G q v) := by
  have hsplit : ∀ v : V, ((deficiency G q v).toNat : ℤ) =
      deficiency G q v + (if deficiency G q v < 0 then -deficiency G q v else 0) := by
    intro v
    omega
  unfold Fpos
  push_cast
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  unfold highSet
  rw [Finset.sum_filter]

lemma Fpos_le_linear {q : ℕ} (hq16 : 16 ≤ q) (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (hfree : C4Free G)
    (a : ℕ) (ha2 : 2 ≤ a) (hedge : G.edgeFinset.card = EqNum q + a)
    (hdeg : ∀ v, G.degree v ≤ q + 3) :
    Fpos G q ≤ 242 * q := by
  have hF_eq := Fpos_eq_sum_deficiency_add G q
  have hsum_q : (∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v : ℚ)) =
      2 * (q : ℚ) + 2 - 2 * (a : ℚ) := sum_deficiency_eq hqe G a hedge
  have hsum_z : ∑ v : Fin (q ^ 2 + q + 2), deficiency G q v ≤ 2 * (q : ℤ) - 2 := by
    have h1 : (∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v : ℚ)) ≤ 2 * (q : ℚ) - 2 := by
      rw [hsum_q]
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
      linarith
    rw [← Int.cast_sum] at h1
    exact_mod_cast h1
  have hhigh_neg : ∑ v ∈ highSet G q, (-deficiency G q v) ≤ 2 * ((highSet G q).card : ℤ) := by
    have h1 : ∀ v ∈ highSet G q, -deficiency G q v ≤ 2 := by
      intro v _
      have := hdeg v
      unfold deficiency
      omega
    calc ∑ v ∈ highSet G q, (-deficiency G q v)
        ≤ ∑ _v ∈ highSet G q, (2 : ℤ) := Finset.sum_le_sum h1
      _ = 2 * ((highSet G q).card : ℤ) := by simp [mul_comm]
  have hcard_le : ((highSet G q).card : ℤ) ≤ 120 * (q : ℤ) := by
    exact_mod_cast highSet_card_le_linear hq16 hqe G hfree a hedge hdeg
  have hF_z : (Fpos G q : ℤ) ≤ 242 * (q : ℤ) := by linarith
  exact_mod_cast hF_z

lemma highSet_card_le_const {q : ℕ} (hq16 : 16 ≤ q) (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (hfree : C4Free G)
    (a : ℕ) (ha2 : 2 ≤ a) (hedge : G.edgeFinset.card = EqNum q + a)
    (hdeg_hi : ∀ v, G.degree v ≤ q + 3)
    (hdeg_lo : ∀ v, (2 : ℚ) / 5 * (q : ℚ) ≤ (G.degree v : ℚ)) :
    (highSet G q).card ≤ 468512 := by
  let V := Fin (q ^ 2 + q + 2)
  have hFpos_lin := Fpos_le_linear hq16 hqe G hfree a ha2 hedge hdeg_hi
  have hfpos_bd : ∀ v : V, ((deficiency G q v).toNat : ℚ) ≤ 3 / 5 * (q : ℚ) + 1 := by
    intro v
    have hv := hdeg_lo v
    by_cases hneg : 0 ≤ deficiency G q v
    · have h1 : ((deficiency G q v).toNat : ℚ) = (deficiency G q v : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hneg
      rw [h1]
      simp only [deficiency, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
    · have h0 : (deficiency G q v).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      rw [h0]
      simp only [Nat.cast_zero]
      positivity
  have hnei_high : ∀ v : V, (G.neighborFinset v ∩ highSet G q).card ≤ 968 := by
    intro v
    let Hv := G.neighborFinset v ∩ highSet G q
    have hdisj : (Hv : Set V).PairwiseDisjoint fun u => (G.neighborFinset u).erase v := by
      intro u1 hu1 u2 hu2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_erase, mem_neighborFinset] at hw1 hw2
      simp only [Finset.mem_coe, Hv, Finset.mem_inter, mem_neighborFinset] at hu1 hu2
      have h2 : 2 ≤ (G.neighborFinset u1 ∩ G.neighborFinset u2).card :=
        Finset.one_lt_card.mpr
          ⟨v, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hu1.1.symm,
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hu2.1.symm⟩,
           w, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw1.2,
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hw2.2⟩, hw1.1.symm⟩
      have := hfree u1 u2 hne
      omega
    have hsub : Hv.biUnion (fun u => (G.neighborFinset u).erase v) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsum_disj : (∑ u ∈ Hv, ∑ w ∈ (G.neighborFinset u).erase v,
        ((deficiency G q w).toNat : ℚ)) ≤ (Fpos G q : ℚ) := by
      rw [← Finset.sum_biUnion hdisj]
      unfold Fpos
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hterm_ge : ∀ u ∈ Hv, (q : ℚ) / 4 ≤
        ∑ w ∈ (G.neighborFinset u).erase v, ((deficiency G q w).toNat : ℚ) := by
      intro u hu
      have hu_high : u ∈ highSet G q := (Finset.mem_inter.mp hu).2
      have hv_mem : v ∈ G.neighborFinset u :=
        (SimpleGraph.mem_neighborFinset G u v).mpr
          ((SimpleGraph.mem_neighborFinset G v u).mp (Finset.mem_inter.mp hu).1).symm
      have hcf_ge : (q : ℚ) - 1 ≤ (cfPos G q u : ℚ) := by
        have h1 : (q : ℤ) - 1 ≤ cf G q u := cf_high_ge G hfree hu_high
        have h2 : cf G q u ≤ (cfPos G q u : ℤ) := cf_le_cfPos G q u
        exact_mod_cast le_trans h1 h2
      have hsplit : (cfPos G q u : ℚ) = ((deficiency G q v).toNat : ℚ) +
          ∑ w ∈ (G.neighborFinset u).erase v, ((deficiency G q w).toNat : ℚ) := by
        unfold cfPos
        push_cast
        rw [← Finset.add_sum_erase _ _ hv_mem]
      have hv_bd := hfpos_bd v
      have hq_q : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq16
      linarith
    have hHv_le : (Hv.card : ℚ) * ((q : ℚ) / 4) ≤ 242 * (q : ℚ) := by
      have h1 : (Hv.card : ℚ) * ((q : ℚ) / 4) ≤
          ∑ u ∈ Hv, ∑ w ∈ (G.neighborFinset u).erase v, ((deficiency G q w).toNat : ℚ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hterm_ge
      have h2 : (Fpos G q : ℚ) ≤ 242 * (q : ℚ) := by exact_mod_cast hFpos_lin
      linarith
    have hq_pos : (0 : ℚ) < (q : ℚ) := by
      have : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq16
      positivity
    have hcard_q : (Hv.card : ℚ) ≤ 968 := by nlinarith
    exact_mod_cast hcard_q
  have hdouble : ∑ u ∈ highSet G q, (cfPos G q u : ℚ) =
      ∑ w : V, ((deficiency G q w).toNat : ℚ) *
        ((G.neighborFinset w ∩ highSet G q).card : ℚ) := by
    have hL : ∑ u ∈ highSet G q, (cfPos G q u : ℚ) =
        ∑ u ∈ highSet G q, ∑ w : V,
          (if G.Adj u w then ((deficiency G q w).toNat : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold cfPos
      push_cast
      rw [← Finset.sum_filter]
      congr 1; ext w; simp
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfilt : (highSet G q).filter (fun u => G.Adj u w) = G.neighborFinset w ∩ highSet G q := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, adj_comm, and_comm]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hL_ge : ((highSet G q).card : ℚ) * ((q : ℚ) / 2) ≤ ∑ u ∈ highSet G q, (cfPos G q u : ℚ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu => ?_
    have h1 : (q : ℚ) - 1 ≤ (cfPos G q u : ℚ) := by
      have := le_trans (cf_high_ge G hfree hu) (cf_le_cfPos G q u)
      exact_mod_cast this
    have hq_q : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq16
    linarith
  have hR_le : ∑ w : V, ((deficiency G q w).toNat : ℚ) *
      ((G.neighborFinset w ∩ highSet G q).card : ℚ) ≤ 968 * (242 * (q : ℚ)) := by
    have h1 : ∑ w : V, ((deficiency G q w).toNat : ℚ) *
        ((G.neighborFinset w ∩ highSet G q).card : ℚ) ≤
        ∑ w : V, ((deficiency G q w).toNat : ℚ) * 968 := by
      refine Finset.sum_le_sum fun w _ => ?_
      have hnw : ((G.neighborFinset w ∩ highSet G q).card : ℚ) ≤ 968 := by
        exact_mod_cast hnei_high w
      exact mul_le_mul_of_nonneg_left hnw (by positivity)
    rw [← Finset.sum_mul] at h1
    have h2 : (Fpos G q : ℚ) ≤ 242 * (q : ℚ) := by exact_mod_cast hFpos_lin
    have hF_eq : ∑ w : V, ((deficiency G q w).toNat : ℚ) = (Fpos G q : ℚ) := by
      unfold Fpos; push_cast; rfl
    linarith
  have hq_pos : (0 : ℚ) < (q : ℚ) := by
    have : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq16
    positivity
  have hcard_q : ((highSet G q).card : ℚ) ≤ 468512 := by nlinarith
  exact_mod_cast hcard_q

lemma Fpos_le_two_q_add_const {q : ℕ} (hq16 : 16 ≤ q) (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (hfree : C4Free G)
    (a : ℕ) (ha2 : 2 ≤ a) (hedge : G.edgeFinset.card = EqNum q + a)
    (hdeg_hi : ∀ v, G.degree v ≤ q + 3)
    (hdeg_lo : ∀ v, (2 : ℚ) / 5 * (q : ℚ) ≤ (G.degree v : ℚ)) :
    Fpos G q ≤ 2 * q + 937024 := by
  have hF_eq := Fpos_eq_sum_deficiency_add G q
  have hsum_q : (∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v : ℚ)) =
      2 * (q : ℚ) + 2 - 2 * (a : ℚ) := sum_deficiency_eq hqe G a hedge
  have hsum_z : ∑ v : Fin (q ^ 2 + q + 2), deficiency G q v ≤ 2 * (q : ℤ) - 2 := by
    have h1 : (∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v : ℚ)) ≤ 2 * (q : ℚ) - 2 := by
      rw [hsum_q]
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
      linarith
    rw [← Int.cast_sum] at h1
    exact_mod_cast h1
  have hhigh_neg : ∑ v ∈ highSet G q, (-deficiency G q v) ≤ 2 * ((highSet G q).card : ℤ) := by
    have h1 : ∀ v ∈ highSet G q, -deficiency G q v ≤ 2 := by
      intro v _; have := hdeg_hi v; unfold deficiency; omega
    calc ∑ v ∈ highSet G q, (-deficiency G q v)
        ≤ ∑ _v ∈ highSet G q, (2 : ℤ) := Finset.sum_le_sum h1
      _ = 2 * ((highSet G q).card : ℤ) := by simp [mul_comm]
  have hcard_le : ((highSet G q).card : ℤ) ≤ 468512 := by
    exact_mod_cast highSet_card_le_const hq16 hqe G hfree a ha2 hedge hdeg_hi hdeg_lo
  have hF_z : (Fpos G q : ℤ) ≤ 2 * (q : ℤ) + 937024 := by linarith
  exact_mod_cast hF_z

theorem max_deg_le_q_add_two {q : ℕ} (hq_big : 2500000 ≤ q) (hqe : Even q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj] (hfree : C4Free G)
    (a : ℕ) (ha3 : 3 ≤ a) (hedge : G.edgeFinset.card = EqNum q + a)
    (hdeg_lo : ∀ v, (2 : ℚ) / 5 * (q : ℚ) ≤ (G.degree v : ℚ))
    (v : Fin (q ^ 2 + q + 2)) :
    G.degree v ≤ q + 2 := by
  have hdeg_hi : ∀ u, G.degree u ≤ q + 3 := fun u =>
    max_deg_le_q_add_three (by omega) hqe G hfree (by omega) u
  by_contra hgt
  push Not at hgt
  have hdv : G.degree v = q + 3 := by have := hdeg_hi v; omega
  have hv_high : v ∈ highSet G q := by
    simp [highSet, deficiency, hdv]
  have hcfv : 2 * (q : ℤ) - 1 ≤ (cfPos G q v : ℤ) :=
    le_trans (cf_deg_q_add_3 G hfree hdv) (cf_le_cfPos G q v)
  have hcfv_le_Fpos : cfPos G q v ≤ Fpos G q := by
    unfold cfPos Fpos
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  by_cases honly : highSet G q = {v}
  · have hF_eq := Fpos_eq_sum_deficiency_add G q
    have hsum_q : (∑ u : Fin (q ^ 2 + q + 2), (deficiency G q u : ℚ)) =
        2 * (q : ℚ) + 2 - 2 * (a : ℚ) := sum_deficiency_eq hqe G a hedge
    have hsum_z : ∑ u : Fin (q ^ 2 + q + 2), deficiency G q u ≤ 2 * (q : ℤ) - 4 := by
      have ha_q : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
      have h1 : (∑ u : Fin (q ^ 2 + q + 2), (deficiency G q u : ℚ)) ≤ 2 * (q : ℚ) - 4 := by
        rw [hsum_q]; linarith
      exact_mod_cast h1
    have hneg_v : ∑ u ∈ highSet G q, (-deficiency G q u) = 2 := by
      rw [honly, Finset.sum_singleton]
      unfold deficiency
      omega
    omega
  · obtain ⟨u, hu_high, huv⟩ : ∃ u ∈ highSet G q, u ≠ v := by
      by_contra hno
      push Not at hno
      apply honly
      ext w
      simp only [Finset.mem_singleton]
      constructor
      · exact fun hw => hno w hw
      · rintro rfl; exact hv_high
    have hcfu : (q : ℤ) - 1 ≤ (cfPos G q u : ℤ) :=
      le_trans (cf_high_ge G hfree hu_high) (cf_le_cfPos G q u)
    have hFpos_bd :=
      Fpos_le_two_q_add_const (by omega) hqe G hfree a (by omega) hedge hdeg_hi hdeg_lo
    have hFpos_ge : cfPos G q u + cfPos G q v -
        (∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, (deficiency G q w).toNat) ≤ Fpos G q := by
      have hunion : ∑ w ∈ G.neighborFinset u ∪ G.neighborFinset v, (deficiency G q w).toNat ≤
          Fpos G q := by
        unfold Fpos
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hinc := Finset.sum_union_inter (s₁ := G.neighborFinset u) (s₂ := G.neighborFinset v)
        (f := fun w => (deficiency G q w).toNat)
      change (∑ w ∈ G.neighborFinset u ∪ G.neighborFinset v, (deficiency G q w).toNat) +
        (∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, (deficiency G q w).toNat) =
        cfPos G q u + cfPos G q v at hinc
      omega
    have hinter_le : (∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
        ((deficiency G q w).toNat : ℚ)) ≤ 3 / 5 * (q : ℚ) + 1 := by
      have hcard_le1 : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := hfree u v huv
      have hfpos_bd : ∀ w : Fin (q ^ 2 + q + 2),
          ((deficiency G q w).toNat : ℚ) ≤ 3 / 5 * (q : ℚ) + 1 := by
        intro w
        have hw := hdeg_lo w
        by_cases hneg : 0 ≤ deficiency G q w
        · have h1 : ((deficiency G q w).toNat : ℚ) = (deficiency G q w : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg hneg
          rw [h1]
          simp only [deficiency, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
          linarith
        · have h0 : (deficiency G q w).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
          rw [h0]; simp only [Nat.cast_zero]; positivity
      calc (∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, ((deficiency G q w).toNat : ℚ))
          ≤ ∑ _w ∈ G.neighborFinset u ∩ G.neighborFinset v, (3 / 5 * (q : ℚ) + 1) :=
            Finset.sum_le_sum fun w _ => hfpos_bd w
        _ = ((G.neighborFinset u ∩ G.neighborFinset v).card : ℚ) * (3 / 5 * (q : ℚ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (3 / 5 * (q : ℚ) + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hcard_le1
        _ = 3 / 5 * (q : ℚ) + 1 := one_mul _
    have hFpos_ge_q : (cfPos G q u : ℚ) + (cfPos G q v : ℚ) -
        (∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, ((deficiency G q w).toNat : ℚ)) ≤
        (Fpos G q : ℚ) := by
      have h1 : (∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, (deficiency G q w).toNat) ≤
          cfPos G q u + cfPos G q v := by
        unfold cfPos
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          (fun _ _ _ => Nat.zero_le _) |>.trans (Nat.le_add_right _ _)
      exact_mod_cast hFpos_ge
    have hcfu_q : (q : ℚ) - 1 ≤ (cfPos G q u : ℚ) := by exact_mod_cast hcfu
    have hcfv_q : 2 * (q : ℚ) - 1 ≤ (cfPos G q v : ℚ) := by exact_mod_cast hcfv
    have hFpos_bd_q : (Fpos G q : ℚ) ≤ 2 * (q : ℚ) + 937024 := by exact_mod_cast hFpos_bd
    have hq_big_q : (2500000 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_big
    linarith

end HighAndFpos

section DegEstInterface

/-- Bundled degree and deficiency estimates from Section 2 of Howe–Huffman–Kohlmeyer–Kruer (`hexagon:2611.00751v1`). -/
structure DegEstData (S : AssumedSeq) where
  hmax_deg : ∀ i v, (S.G i).degree v ≤ S.q i + 2
  C_high : ℕ
  hhigh_card : ∀ i, (highSet (S.G i) (S.q i)).card ≤ C_high
  hFpos_le : ∀ i, Fpos (S.G i) (S.q i) ≤ 2 * S.q i + C_high
  hmin_deg : ∀ δ : ℚ, 0 < δ → ∃ I0 : ℕ, ∀ i, I0 ≤ i → ∀ v,
    (1 / 2 - δ) * (S.q i : ℚ) ≤ ((S.G i).degree v : ℚ)

/-- Every `AssumedSeq` has a subsequence satisfying `DegEstData`, assuming `HmyStabilityStmt`. -/
theorem exists_degEstData (hmy : HmyStabilityStmt) (S : AssumedSeq) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), Nonempty (DegEstData (S.subseq φ hφ)) := by
  have hmin := min_deg_ge_half_sub hmy S
  obtain ⟨I1, hI1⟩ := hmin (1 / 10) (by norm_num)
  obtain ⟨I2, hI2⟩ : ∃ I2 : ℕ, ∀ i, I2 ≤ i → 3 ≤ S.a i := by
    obtain ⟨m, hm⟩ := exists_nat_gt (3 / S.eps)
    refine ⟨m, fun i hi => ?_⟩
    have hk := S.k_ge i
    have h2pow : (m : ℚ) < (2 ^ (S.k i) : ℚ) := by
      have hm_lt : m < 2 ^ (S.k i) := by
        calc m ≤ i := hi
          _ < i + 1 := Nat.lt_succ_self i
          _ ≤ S.k i := hk
          _ < 2 ^ (S.k i) := Nat.lt_pow_self (by norm_num : 1 < 2)
      exact_mod_cast hm_lt
    have h3 : (3 : ℚ) < (S.a i : ℚ) := by
      have heps := S.heps_pos
      have ha := S.ha i
      have hmul : (3 : ℚ) < S.eps * (2 ^ (S.k i) : ℚ) := by
        calc (3 : ℚ) = S.eps * (3 / S.eps) := by field_simp
          _ < S.eps * (m : ℚ) := mul_lt_mul_of_pos_left hm heps
          _ < S.eps * (2 ^ (S.k i) : ℚ) := mul_lt_mul_of_pos_left h2pow heps
      linarith
    have h3n : 3 < S.a i := by exact_mod_cast h3
    omega
  let I0 : ℕ := max (max I1 I2) 2500000
  let φ : ℕ → ℕ := fun i => I0 + i
  have hφ : StrictMono φ := fun a b hab => by dsimp [φ]; omega
  let S' := S.subseq φ hφ
  have hI0_le : ∀ i, I1 ≤ φ i ∧ I2 ≤ φ i ∧ 2500000 ≤ φ i := fun i => by
    have h1 : I1 ≤ I0 := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : I2 ≤ I0 := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : 2500000 ≤ I0 := le_max_right _ _
    dsimp [φ]
    omega
  have hq_ge_2500000 : ∀ i, 2500000 ≤ S'.q i := fun i => by
    have h25 := (hI0_le i).2.2
    have hki : φ i + 1 ≤ S'.k i := S.k_ge (φ i)
    have hpow : S'.k i ≤ 4 ^ (S'.k i) :=
      Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4))
    change 2500000 ≤ 4 ^ (S'.k i)
    omega
  refine ⟨φ, hφ, ⟨{
    hmax_deg := ?_
    C_high := 937024
    hhigh_card := ?_
    hFpos_le := ?_
    hmin_deg := ?_
  }⟩⟩
  · intro i v
    have hi1 : I1 ≤ φ i := (hI0_le i).1
    have hi2 : I2 ≤ φ i := (hI0_le i).2.1
    have hq_big : 2500000 ≤ S'.q i := hq_ge_2500000 i
    have hlo : ∀ u, (2 : ℚ) / 5 * (S'.q i : ℚ) ≤ ((S'.G i).degree u : ℚ) := by
      intro u
      have := hI1 (φ i) hi1 u
      change (1 / 2 - 1 / 10) * (S'.q i : ℚ) ≤ ((S'.G i).degree u : ℚ) at this
      linarith
    exact max_deg_le_q_add_two hq_big (S'.q_even i) (S'.G i) (S'.ext i).c4free
      (S'.a i) (hI2 (φ i) hi2) (S'.ext i).eq_Eq_add_a hlo v
  · intro i
    have hi1 : I1 ≤ φ i := (hI0_le i).1
    have hi2 : I2 ≤ φ i := (hI0_le i).2.1
    have hq16 : 16 ≤ S'.q i := le_trans (by norm_num) (hq_ge_2500000 i)
    have hdeg_hi : ∀ u, (S'.G i).degree u ≤ S'.q i + 3 := fun u =>
      max_deg_le_q_add_three (by omega) (S'.q_even i) (S'.G i) (S'.ext i).c4free
        (by
          have heq := (S'.ext i).eq_Eq_add_a
          change (S'.G i).edgeFinset.card = EqNum (S'.q i) + S'.a i at heq
          have ha3 : 3 ≤ S'.a i := hI2 (φ i) hi2
          omega) u
    have hlo : ∀ u, (2 : ℚ) / 5 * (S'.q i : ℚ) ≤ ((S'.G i).degree u : ℚ) := by
      intro u
      have := hI1 (φ i) hi1 u
      change (1 / 2 - 1 / 10) * (S'.q i : ℚ) ≤ ((S'.G i).degree u : ℚ) at this
      linarith
    have hc := highSet_card_le_const hq16 (S'.q_even i) (S'.G i) (S'.ext i).c4free
      (S'.a i) (S'.ext i).a_ge_two (S'.ext i).eq_Eq_add_a hdeg_hi hlo
    exact le_trans hc (by norm_num)
  · intro i
    have hi1 : I1 ≤ φ i := (hI0_le i).1
    have hi2 : I2 ≤ φ i := (hI0_le i).2.1
    have hq16 : 16 ≤ S'.q i := le_trans (by norm_num) (hq_ge_2500000 i)
    have hdeg_hi : ∀ u, (S'.G i).degree u ≤ S'.q i + 3 := fun u =>
      max_deg_le_q_add_three (by omega) (S'.q_even i) (S'.G i) (S'.ext i).c4free
        (by
          have heq := (S'.ext i).eq_Eq_add_a
          change (S'.G i).edgeFinset.card = EqNum (S'.q i) + S'.a i at heq
          have ha3 : 3 ≤ S'.a i := hI2 (φ i) hi2
          omega) u
    have hlo : ∀ u, (2 : ℚ) / 5 * (S'.q i : ℚ) ≤ ((S'.G i).degree u : ℚ) := by
      intro u
      have := hI1 (φ i) hi1 u
      change (1 / 2 - 1 / 10) * (S'.q i : ℚ) ≤ ((S'.G i).degree u : ℚ) at this
      linarith
    exact Fpos_le_two_q_add_const hq16 (S'.q_even i) (S'.G i) (S'.ext i).c4free
      (S'.a i) (S'.ext i).a_ge_two (S'.ext i).eq_Eq_add_a hdeg_hi hlo
  · intro δ hδ
    obtain ⟨J0, hJ0⟩ := hmin δ hδ
    refine ⟨J0, fun i hi v => ?_⟩
    exact hJ0 (φ i) (by dsimp [φ]; omega) v

end DegEstInterface

end Erdos60Ws45
