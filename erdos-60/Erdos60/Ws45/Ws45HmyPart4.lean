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
public import Erdos60.Ws45.Ws45HmyPart1
public import Erdos60.Ws45.Ws45HmyPart2
public import Erdos60.Ws45.Ws45HmyPart3

/-!
# HMY Stability Theorem (Part 4): Sections 5.2 (cont.) — Claims 5.17–5.20

Formalizes the auxiliary graph `hmyGaux`, Claims 5.17–5.20,
the polarity graph embedding (HMY Section 6, Claims 6.1–6.4, Theorem 3.2),
and the main theorem `hmy_stability : Erdos60Ws45.HmyStabilityStmt`
from He–Ma–Yang (arXiv:1912.00986v4).
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

private lemma card_sdiff_ge_sub {α : Type*} [DecidableEq α] (s t : Finset α) :
    s.card - t.card ≤ (s \ t).card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 : (s ∩ t).card ≤ t.card := Finset.card_le_card Finset.inter_subset_right
  omega

section HmySection5_2

/-- Auxiliary bipartite graph `G_aux` on good lines (Definition 5.8). -/
def hmyGaux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : SimpleGraph (Finset V) where
  Adj F1 F2 := F1 ≠ F2 ∧ ∃ v ∈ hmyV2 G q δ, ∃ d : HmyV2Data G q δ v,
    d.Extendable ∧ ((F1 = d.LvI ∧ F2 = d.LvII) ∨ (F1 = d.LvII ∧ F2 = d.LvI))
  symm := ⟨by
    rintro F1 F2 ⟨hne, v, hv, d, hd, h | h⟩
    · exact ⟨hne.symm, v, hv, d, hd, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨hne.symm, v, hv, d, hd, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

noncomputable def hmyFI {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun F => ∃ v ∈ hmyV2 G q δ, ∃ d : HmyV2Data G q δ v,
    d.Extendable ∧ F = d.LvI

noncomputable def hmyFII {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun F => ∃ v ∈ hmyV2 G q δ, ∃ d : HmyV2Data G q δ v,
    d.Extendable ∧ F = d.LvII

noncomputable def hmyF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset (Finset V) :=
  hmyFI G q δ ∪ hmyFII G q δ

private lemma oneIntersecting_mono {V : Type*} [DecidableEq V] {q : ℕ}
    {H1 H2 : Finset (Finset V)} (h : OneIntersecting q H2) (hsub : H1 ⊆ H2) :
    OneIntersecting q H1 :=
  ⟨fun f hf => h.1 f (hsub hf), fun f1 hf1 f2 hf2 => h.2 f1 (hsub hf1) f2 (hsub hf2)⟩

private lemma mem_hmyFI {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {δ : ℚ} {F : Finset V}
    (h : F ∈ hmyFI G q δ) :
    ∃ v ∈ hmyV2 G q δ, ∃ d : HmyV2Data G q δ v, d.Extendable ∧ F = d.LvI := by
  classical
  unfold hmyFI at h
  exact (mem_filter.mp h).2

private lemma hmyFI_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {δ : ℚ} {F : Finset V}
    (h : ∃ v ∈ hmyV2 G q δ, ∃ d : HmyV2Data G q δ v, d.Extendable ∧ F = d.LvI) :
    F ∈ hmyFI G q δ := by
  classical
  unfold hmyFI
  exact mem_filter.mpr ⟨mem_univ _, h⟩

private lemma mem_hmyFII {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {δ : ℚ} {F : Finset V}
    (h : F ∈ hmyFII G q δ) :
    ∃ v ∈ hmyV2 G q δ, ∃ d : HmyV2Data G q δ v, d.Extendable ∧ F = d.LvII := by
  classical
  unfold hmyFII at h
  exact (mem_filter.mp h).2

private lemma hmyFII_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {δ : ℚ} {F : Finset V}
    (h : ∃ v ∈ hmyV2 G q δ, ∃ d : HmyV2Data G q δ v, d.Extendable ∧ F = d.LvII) :
    F ∈ hmyFII G q δ := by
  classical
  unfold hmyFII
  exact mem_filter.mpr ⟨mem_univ _, h⟩

/-- Every `F ∈ hmyF G q δ` has a neighbor in `hmyGaux G q δ`. -/
lemma hmyF_has_adj {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq2 : 2 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 2 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {F : Finset V} (hF : F ∈ hmyF G q δ) :
    ∃ F', (hmyGaux G q δ).Adj F F' := by
  rcases mem_union.mp hF with h1 | h2
  · obtain ⟨v, hv, d, hd, rfl⟩ := mem_hmyFI h1
    have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d
    have hne : d.LvI ≠ d.LvII := fun h => by
      have : d.LvI.card = (d.LvI ∩ d.LvII).card := by rw [← h, Finset.inter_self]
      rw [h511.1, h511.2.2.1, card_singleton] at this; omega
    exact ⟨d.LvII, hne, v, hv, d, hd, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨v, hv, d, hd, rfl⟩ := mem_hmyFII h2
    have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d
    have hne : d.LvII ≠ d.LvI := fun h => by
      have : d.LvI.card = (d.LvI ∩ d.LvII).card := by rw [h, Finset.inter_self]
      rw [h511.1, h511.2.2.1, card_singleton] at this; omega
    exact ⟨d.LvI, hne, v, hv, d, hd, Or.inr ⟨rfl, rfl⟩⟩

/-- HMY Claim 5.17: if two components of `G_aux` are friendly, then all pairs in their union
are friendly. -/
lemma hmy_claim_5_17 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 2 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {F F' L L' : Finset V}
    (hF : F ∈ hmyF G q δ) (hF' : F' ∈ hmyF G q δ)
    (hFF' : F = F' ∨ (F ∩ F').card = 1)
    (hLF : (hmyGaux G q δ).Reachable F L)
    (hL'F' : (hmyGaux G q δ).Reachable F' L')
    (hne : L ≠ L') :
    (L ∩ L').card = 1 := by
  have hq2 : 2 ≤ q := by omega
  -- First prove for L' = F' by induction on distance from F to L
  have hstep : ∀ {A B : Finset V}, A ∈ hmyF G q δ → B ∈ hmyF G q δ →
      (A = B ∨ (A ∩ B).card = 1) → ∀ {X : Finset V}, (hmyGaux G q δ).Reachable A X →
      X ≠ B → (X ∩ B).card = 1 := by
    intro A B hA hB hAB X hAX hXB
    obtain ⟨w⟩ := hAX
    induction w with
    | nil =>
      rcases hAB with rfl | h1
      · exact absurd rfl hXB
      · exact h1
    | @cons A0 A1 X0 hadj hrest ih =>
      have hA1 : A1 ∈ hmyF G q δ := by
        rcases hadj with ⟨_, v, hv, d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact mem_union_right _ (hmyFII_mem ⟨v, hv, d, hd, rfl⟩)
        · exact mem_union_left _ (hmyFI_mem ⟨v, hv, d, hd, rfl⟩)
      -- Show A1 = B ∨ (A1 ∩ B).card = 1
      have hA1B : A1 = B ∨ (A1 ∩ B).card = 1 := by
        by_cases h1 : A1 = B
        · exact Or.inl h1
        · right
          rcases hAB with rfl | hAB1
          · -- (A0, A1) is an edge, so |A1 ∩ A0| = 1
            rcases hadj with ⟨_, v, hv, d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d
              rw [Finset.inter_comm, h511.2.2.1, card_singleton]
            · have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d
              rw [h511.2.2.1, card_singleton]
          · obtain ⟨B', hadjB⟩ := hmyF_has_adj hq_even hq2 hV hδq G hfree hR hB
            -- Check if edges (A0, A1) and (B, B') share a vertex
            by_cases hshare : A0 = B' ∨ A1 = B'
            · rcases hshare with rfl | rfl
              · -- (A0, A1) and (A0, B) share A0!
                rcases hadj with ⟨_, v, hv, d, hd, hA01⟩
                rcases hadjB with ⟨_, w, hw, dw, hdw, hBA0⟩
                have hRL : OneIntersecting q (hmyR G q δ ∪ {A1}) := by
                  rcases hA01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact oneIntersecting_mono hd (Finset.union_subset_union_right
                      (Finset.singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _))))
                  · exact oneIntersecting_mono hd (Finset.union_subset_union_right
                      (Finset.singleton_subset_iff.mpr (mem_insert_self _ _)))
                have hA10 : (A1 ∩ A0).card = 1 := by
                  rcases hA01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d
                    rw [Finset.inter_comm, h511.2.2.1, card_singleton]
                  · have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d
                    rw [h511.2.2.1, card_singleton]
                have hAll : OneIntersecting q (hmyR G q δ ∪ {A1, dw.LvI, dw.LvII}) := by
                  refine hmy_extend_with_line hq_even hq2 hV hδq G hfree hR hRL hw dw hdw ?_
                  rcases hBA0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr hA10
                  · exact Or.inl hA10
                have hB_in : B ∈ hmyR G q δ ∪ {A1, dw.LvI, dw.LvII} := by
                  rcases hBA0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))
                  · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem
                      (mem_singleton_self _)))
                exact hAll.2 A1 (mem_union_right _ (mem_insert_self _ _)) B hB_in h1
              · -- A1 = B', so (B, A1) is an edge!
                rcases hadjB with ⟨_, w, hw, dw, hdw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hw dw
                  rw [Finset.inter_comm, h511.2.2.1, card_singleton]
                · have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hw dw
                  rw [h511.2.2.1, card_singleton]
            · -- Independent edges (A0, A1) and (B, B')
              push Not at hshare
              have hA0B : A0 ≠ B := fun h => by
                subst h
                have hA0_card : A0.card = q + 1 := by
                  rcases hadj with ⟨_, v, hv, d, hd, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
                  · exact (hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d).1
                  · exact (hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d).2.1
                rw [Finset.inter_self] at hAB1
                omega
              rcases hadj with ⟨_, v, hv, dv, hdv, hA01⟩
              rcases hadjB with ⟨_, w, hw, dw, hdw, hBB'⟩
              have hneI : dv.LvI ≠ dw.LvI := by
                rcases hA01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hBB' with ⟨rfl, rfl⟩ | ⟨rfl,
                  rfl⟩
                · exact hA0B
                · exact hshare.1
                · exact h1
                · exact hshare.2
              have hneII : dv.LvII ≠ dw.LvII := by
                rcases hA01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hBB' with ⟨rfl, rfl⟩ | ⟨rfl,
                  rfl⟩
                · exact hshare.2
                · exact h1
                · exact hshare.1
                · exact hA0B
              have h516 := hmy_claim_5_16 hq_even hq4 hV hδq G hfree hR hv dv hdv hw dw hdw hneI
                hneII
              rcases h516 with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb,
                hc, hd⟩
              · rcases hA01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hBB' with ⟨rfl, rfl⟩ | ⟨rfl,
                rfl⟩
                · exact hc
                · exact hd
                · exact ha
                · exact hb
              all_goals
              · exfalso
                rcases hA01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hBB' with ⟨rfl, rfl⟩ | ⟨rfl,
                  rfl⟩
                all_goals omega
      exact ih hA1 hA1B hXB
  by_cases hLF' : L = F'
  · rw [hLF']
    have hF'L' : (hmyGaux G q δ).Reachable F' L' := hL'F'
    rw [Finset.inter_comm]
    exact hstep hF' hF' (Or.inl rfl) hF'L' (by rw [← hLF']; exact hne.symm)
  · have h1 : (L ∩ F').card = 1 := hstep hF hF' hFF' hLF hLF'
    have hL_in : L ∈ hmyF G q δ := by
      obtain ⟨w⟩ := hLF
      have hw : ∀ {A B : Finset V}, (hmyGaux G q δ).Walk A B → A ∈ hmyF G q δ → B ∈ hmyF G q δ := by
        intro A B w' hA
        induction w' with
        | nil => exact hA
        | cons hadj _ ih =>
          refine ih ?_
          rcases hadj with ⟨_, v, hv, d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact mem_union_right _ (hmyFII_mem ⟨v, hv, d, hd, rfl⟩)
          · exact mem_union_left _ (hmyFI_mem ⟨v, hv, d, hd, rfl⟩)
      exact hw w hF
    rw [Finset.inter_comm]
    exact hstep hF' hL_in (Or.inr (by rw [Finset.inter_comm]; exact h1)) hL'F' hne.symm

/-- HMY Claim 5.18: a rich component of `G_aux` is friendly with every component of `G_aux`. -/
lemma hmy_claim_5_18 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 2 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {F L L1 L2 : Finset V}
    (hF : F ∈ hmyF G q δ) (hFL : F ∈ hmyL G q δ)
    (hL : L ∈ hmyF G q δ)
    (h1 : (hmyGaux G q δ).Reachable F L1)
    (h2 : (hmyGaux G q δ).Reachable L L2)
    (hne : L1 ≠ L2) :
    (L1 ∩ L2).card = 1 := by
  have hq1 : 1 ≤ q := by omega
  have h57 := hmy_claim_5_7 hq_even hq4 hV (by linarith only [hδq]) G hfree hR
  have hRL : OneIntersecting q (hmyR G q δ ∪ {L}) := by
    rcases mem_union.mp hL with h | h
    · obtain ⟨v, hv, d, hd, rfl⟩ := mem_hmyFI h
      exact oneIntersecting_mono hd (Finset.union_subset_union_right
        (Finset.singleton_subset_iff.mpr (mem_insert_self _ _)))
    · obtain ⟨v, hv, d, hd, rfl⟩ := mem_hmyFII h
      exact oneIntersecting_mono hd (Finset.union_subset_union_right
        (Finset.singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _))))
  have hRLF : OneIntersecting q ((hmyR G q δ ∪ {L}) ∪ {F}) := by
    refine hmy_lemma_2_5 hq1 hV hRL (fun f hf =>
      by rw [mem_singleton.mp hf]; exact (h57.2.1 F hFL).1) ?_
    intro f hf; rw [mem_singleton.mp hf]
    obtain ⟨hs, u, h1', h2', h3', h4', h5'⟩ := (h57.2.1 F hFL).2
    exact ⟨hs, u, fun i => mem_union_left _ (h1' i), h2', h3', h4', h5'⟩
  have hFF' : F = L ∨ (F ∩ L).card = 1 := by
    by_cases heq : F = L
    · exact Or.inl heq
    · right
      exact hRLF.2 F (mem_union_right _ (mem_singleton_self _))
        L (mem_union_left _ (mem_union_right _ (mem_singleton_self _))) heq
  exact hmy_claim_5_17 hq_even hq4 hV hδq G hfree hR hF hL hFF' h1 h2 hne

noncomputable def hmyFr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset (Finset V) := by
  classical
  exact (hmyF G q δ).filter fun L =>
    ∃ F0 ∈ hmyF G q δ ∩ hmyL G q δ, (hmyGaux G q δ).Reachable F0 L

noncomputable def hmyFh {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset (Finset V) := by
  classical
  exact (hmyF G q δ \ hmyFr G q δ).filter fun L =>
    40 ≤ ((hmyFI G q δ).filter fun F => (hmyGaux G q δ).Reachable L F).card ∧
    δ * (q : ℚ) ≤ (((hmyFII G q δ).filter fun F => (hmyGaux G q δ).Reachable L F).card : ℚ)

/-- Helper set `Sq \ B` for Claim 5.19. -/
noncomputable def hmySqB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset V := by
  classical exact hmySq G q \ hmyB G q δ

/-- Helper set `N(V1*)` for Claim 5.19. -/
noncomputable def hmyNV1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset V := by
  classical exact (hmyV1star G q δ).biUnion (fun v => G.neighborFinset v)

/-- Helper set `P` of vertices in `(Sq \ B) \ N(V1*)` with no extendable `V2` neighbor. -/
noncomputable def hmyP {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset V := by
  classical
  exact (hmySqB G q δ \ hmyNV1 G q δ).filter fun u =>
    ∀ v ∈ G.neighborFinset u ∩ hmyV2 G q δ, ∀ d : HmyV2Data G q δ v, ¬ d.Extendable

/-- Helper set `BadTypeI` for Claim 5.19. -/
noncomputable def hmyBadTypeI {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset V := by
  classical
  exact ((hmySqB G q δ \ hmyNV1 G q δ) \ hmyP G q δ).filter fun u =>
    (∃ v ∈ G.neighborFinset u ∩ hmyV2 G q δ, ∃ d : HmyV2Data G q δ v, d.v1 = u ∧ d.Extendable) ∧
    insert u (G.neighborFinset u) ∉ hmyFr G q δ ∪ hmyFh G q δ

/-- Bound `|P|` in Claim 5.19 by double counting non-extendable `V₂` pairs. -/
lemma hmy_claim_5_19_P_le {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hδ_pos : 0 < δ) (hδq : 2 < δ * (q : ℚ))
    (hq_big1 : δ * (q : ℚ) ≤ (1 - ε - 3 * δ) * (q : ℚ) - 2 / δ - 5)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ)
    (hR : OneIntersecting q (hmyR G q δ)) :
    ((hmyP G q δ).card : ℚ) * ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) ≤
      ((hmySqB G q δ).card : ℚ) * (4 * δ * (q : ℚ)) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  let SqB := hmySqB G q δ
  let P := hmyP G q δ
  let Pairs1 := (P ×ˢ hmyV2 G q δ).filter fun p =>
    ∃ d : HmyV2Data G q δ p.2, d.v1 = p.1 ∧ ¬ d.Extendable
  let Pairs2 := (SqB ×ˢ hmyV2 G q δ).filter fun p =>
    ∃ d : HmyV2Data G q δ p.2, d.v2 = p.1 ∧ ¬ d.Extendable
  have hPairs1_ge : (P.card : ℚ) * ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) ≤
      (Pairs1.card : ℚ) := by
    have hsum : ∀ u ∈ P, ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) ≤
        ((Pairs1.filter fun p => p.1 = u).card : ℚ) := by
      intro u hu
      have hu_SqBN := (mem_filter.mp hu).1
      have huSqB : u ∈ SqB := (mem_sdiff.mp hu_SqBN).1
      have hu_nNV1 : u ∉ hmyNV1 G q δ := (mem_sdiff.mp hu_SqBN).2
      have h59 := hmy_claim_5_9 hq1 hδ_pos G hfree hmax hfV hB_le
        (mem_sdiff.mp huSqB).1 (mem_sdiff.mp huSqB).2
        (fun v hv hadj => hu_nNV1 (mem_biUnion.mpr ⟨v, hv,
            (mem_neighborFinset _ _ _).mpr hadj.symm⟩))
      let NuV2 := G.neighborFinset u ∩ hmyV2 G q δ
      let NuV2_2 := NuV2.filter fun v => ∃ (_ : v ∈ hmyV2 G q δ),
        ∃ d : HmyV2Data G q δ v, d.v2 = u ∧ ¬ d.Extendable
      have h514 := hmy_claim_5_14 hq_even hq4 hV hδ_pos hδq hq_big1 G hfree hmax hfV hB_le
        hR huSqB NuV2_2 (fun _ hv => (mem_filter.mp hv).2)
      have hsub : NuV2 \ NuV2_2 ⊆ (Pairs1.filter fun p => p.1 = u).image Prod.snd := by
        intro v hv
        have hv_m := (mem_sdiff.mp hv).1
        have hv_n2 := (mem_sdiff.mp hv).2
        have hvV2 := (mem_inter.mp hv_m).2
        let d := HmyV2Data.get hq_even hq2 hV hδq G hfree hR hvV2
        have hd_ne : ¬ d.Extendable := (mem_filter.mp hu).2 v hv_m d
        have hd1 : d.v1 = u := by
          by_contra hne1
          have hd2 : d.v2 = u := by
            by_contra hne2
            have hu_v : u ∈ G.neighborFinset v :=
              (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                hv_m).1).symm
            have := d.hA_rest u hu_v (Ne.symm hne1) (Ne.symm hne2)
            have := (mem_filter.mp (mem_sdiff.mp this).1).2
            have := (mem_filter.mp (mem_sdiff.mp huSqB).1).2
            omega
          exact hv_n2 (mem_filter.mpr ⟨hv_m, hvV2, d, hd2, hd_ne⟩)
        exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨hu, hvV2⟩, d, hd1, hd_ne⟩, rfl⟩, rfl⟩
      have hc1 : (NuV2 \ NuV2_2).card ≤ (Pairs1.filter fun p => p.1 = u).card := by
        calc (NuV2 \ NuV2_2).card
            ≤ ((Pairs1.filter fun p => p.1 = u).image Prod.snd).card := Finset.card_le_card hsub
          _ ≤ (Pairs1.filter fun p => p.1 = u).card := Finset.card_image_le
      have hc2 : (NuV2.card : ℚ) - (NuV2_2.card : ℚ) ≤ ((NuV2 \ NuV2_2).card : ℚ) := by
        have := card_sdiff_ge_sub NuV2 NuV2_2
        by_cases hle : NuV2_2.card ≤ NuV2.card
        · exact_mod_cast (by omega : NuV2.card - NuV2_2.card ≤ (NuV2 \ NuV2_2).card)
        · push Not at hle
          have : (NuV2.card : ℚ) < (NuV2_2.card : ℚ) := by exact_mod_cast hle
          linarith [show (0 : ℚ) ≤ (NuV2 \ NuV2_2).card by positivity]
      have hc1_q : ((NuV2 \ NuV2_2).card : ℚ) ≤ ((Pairs1.filter fun p => p.1 = u).card : ℚ) := by
        exact_mod_cast hc1
      linarith
    have hcard_eq : Pairs1.card = ∑ u ∈ P, (Pairs1.filter fun p => p.1 = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; rcases p with ⟨u, v⟩
        dsimp only [Pairs1]
        simp only [mem_biUnion, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨hu, hv⟩, h⟩; exact ⟨u, hu, ⟨⟨hu, hv⟩, h⟩, rfl⟩
        · rintro ⟨u', _, ⟨h1, rfl⟩⟩; exact h1
      · intro u1 _ u2 _ hne
        refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    calc (P.card : ℚ) * ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ))
        = ∑ _u ∈ P, ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ P, ((Pairs1.filter fun p => p.1 = u).card : ℚ) := Finset.sum_le_sum hsum
      _ = (Pairs1.card : ℚ) := by exact_mod_cast hcard_eq.symm
  have hPairs1_le_2 : Pairs1.card ≤ Pairs2.card := by
    have hd_uniq : ∀ {v : V} (d1 d2 : HmyV2Data G q δ v),
        d1.v1 = d2.v1 ∧ d1.v2 = d2.v2 ∧ d1.vstar = d2.vstar := by
      intro v d1 d2
      have hv1_eq : d1.v1 = d2.v1 := by
        by_contra hne
        have h1 := d2.hmatch d1.v1 (mem_inter.mp d1.hv1_mem).1 hne
        have hdisj := Finset.disjoint_iff_inter_eq_empty.mp d1.hv1_iso
        rw [hdisj, Finset.card_empty] at h1
        omega
      have hv2_eq : d1.v2 = d2.v2 := by
        by_contra hne
        have h2A := d2.hA_rest d1.v2 (mem_inter.mp d1.hv2_mem).1 (hv1_eq ▸ d1.hv12.symm) hne
        have := (mem_filter.mp (mem_sdiff.mp h2A).1).2
        have := (mem_filter.mp (mem_inter.mp d1.hv2_mem).2).2
        omega
      have hvs_eq : d1.vstar = d2.vstar := by
        have h1 := d1.hpart
        have h2 := d2.hpart
        rw [h1] at h2
        by_contra hne
        have hmem : d1.vstar ∈ (Finset.univ \ insert v (G.neighborFinset v)).erase d2.vstar :=
          mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_univ _, d1.hvstar_nNv⟩⟩
        rw [← h2, mem_erase] at hmem
        exact hmem.1 rfl
      exact ⟨hv1_eq, hv2_eq, hvs_eq⟩
    let f : V × V → V × V := fun p =>
      if hp : p.2 ∈ hmyV2 G q δ then
        ((HmyV2Data.get hq_even hq2 hV hδq G hfree hR hp).v2, p.2)
      else p
    refine Finset.card_le_card_of_injOn f (fun p hp => ?_) (fun p1 hp1 p2 hp2 heq => ?_)
    · obtain ⟨hp_m, d, hd1, hd_ne⟩ := mem_filter.mp hp
      have hv2 := (mem_product.mp hp_m).2
      simp only [f, dite_eq_left hv2]
      let d0 := HmyV2Data.get hq_even hq2 hV hδq G hfree hR hv2
      obtain ⟨e1, e2, e3⟩ := hd_uniq d0 d
      have hd0_ne : ¬ d0.Extendable := by
        intro hext; apply hd_ne
        have hI : d.LvI = d0.LvI := by rw [HmyV2Data.LvI, HmyV2Data.LvI, e1]
        have hII : d.LvII = d0.LvII := by rw [HmyV2Data.LvII, HmyV2Data.LvII, e2, e3]
        rw [HmyV2Data.Extendable, hI, hII]; exact hext
      have hv2_SqB : d0.v2 ∈ SqB := mem_sdiff.mpr
        ⟨(mem_inter.mp d0.hv2_mem).2, fun hb =>
          Finset.disjoint_left.mp (mem_filter.mp hv2).2.1 (mem_inter.mp d0.hv2_mem).1 hb⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hv2_SqB, hv2⟩, d0, rfl, hd0_ne⟩
    · rcases p1 with ⟨u1, v1⟩; rcases p2 with ⟨u2, v2⟩
      have hp1v : v1 ∈ hmyV2 G q δ := (mem_product.mp (mem_filter.mp hp1).1).2
      have hp2v : v2 ∈ hmyV2 G q δ := (mem_product.mp (mem_filter.mp hp2).1).2
      simp only [f, dite_eq_left hp1v, dite_eq_left hp2v] at heq
      have hv_eq : v1 = v2 := congrArg Prod.snd heq
      obtain ⟨_, d1, hd1, _⟩ := mem_filter.mp hp1
      obtain ⟨_, d2, hd2, _⟩ := mem_filter.mp hp2
      subst hv_eq
      obtain ⟨e1, _, _⟩ := hd_uniq d1 d2
      exact Prod.ext (hd1.symm.trans (e1.trans hd2)) rfl
  have hPairs2_le : (Pairs2.card : ℚ) ≤ (SqB.card : ℚ) * (4 * δ * (q : ℚ)) := by
    have hcard_eq : Pairs2.card = ∑ u ∈ SqB, (Pairs2.filter fun p => p.1 = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; rcases p with ⟨u, v⟩
        dsimp only [Pairs2]
        simp only [mem_biUnion, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨hu, hv⟩, h⟩; exact ⟨u, hu, ⟨⟨hu, hv⟩, h⟩, rfl⟩
        · rintro ⟨u', _, ⟨h1, rfl⟩⟩; exact h1
      · intro u1 _ u2 _ hne
        refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hsum : ∀ u ∈ SqB, ((Pairs2.filter fun p => p.1 = u).card : ℚ) ≤ 4 * δ * (q : ℚ) := by
      intro u hu
      let Tu := (Pairs2.filter fun p => p.1 = u).image Prod.snd
      have hTu_card : (Pairs2.filter fun p => p.1 = u).card ≤ Tu.card := by
        refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => mem_image.mpr ⟨p, hp, rfl⟩) ?_
        intro p1 hp1 p2 hp2 heq
        exact Prod.ext ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm) heq
      have hTu_le : (Tu.card : ℚ) ≤ 4 * δ * (q : ℚ) := by
        refine hmy_claim_5_14 hq_even hq4 hV hδ_pos hδq hq_big1 G hfree hmax hfV hB_le hR hu Tu ?_
        intro v hv
        obtain ⟨⟨u', v'⟩, hp, rfl⟩ := mem_image.mp hv
        obtain ⟨hp2, rfl⟩ := mem_filter.mp hp
        obtain ⟨hp_m, d, hd2, hd_ne⟩ := mem_filter.mp hp2
        exact ⟨(mem_product.mp hp_m).2, d, hd2, hd_ne⟩
      have hq : ((Pairs2.filter fun p => p.1 = u).card : ℚ) ≤ (Tu.card : ℚ) := by
        exact_mod_cast hTu_card
      linarith
    calc (Pairs2.card : ℚ)
        = ∑ u ∈ SqB, ((Pairs2.filter fun p => p.1 = u).card : ℚ) := by exact_mod_cast hcard_eq
      _ ≤ ∑ _u ∈ SqB, (4 * δ * (q : ℚ)) := Finset.sum_le_sum hsum
      _ = (SqB.card : ℚ) * (4 * δ * (q : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h12_q : (Pairs1.card : ℚ) ≤ (Pairs2.card : ℚ) := by exact_mod_cast hPairs1_le_2
  linarith

/-- Bound `|BadTypeI|` in Claim 5.19 by double counting `G_aux` edges to `FII \ (Fr ∪ Fh)`. -/
lemma hmy_claim_5_19_BadTypeI_le {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hδ_pos : 0 < δ) (hδq : 2 < δ * (q : ℚ))
    (hq_big1 : δ * (q : ℚ) ≤ (1 - ε - 3 * δ) * (q : ℚ) - 2 / δ - 5)
    (hq_big20 : (20 : ℚ) ≤ (1 - ε - 7 * δ) * (q : ℚ) - (2 + 6 / δ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ)
    (hR : OneIntersecting q (hmyR G q δ)) :
    ((hmyBadTypeI G q δ).card : ℚ) * ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ)) ≤
      ((hmySqB G q δ).card : ℚ) * 80 := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  let SqB := hmySqB G q δ
  let NV1 := hmyNV1 G q δ
  let BadTypeI := hmyBadTypeI G q δ
  let FI_bad := BadTypeI.image (fun u => insert u (G.neighborFinset u))
  let FII_bad := (hmyFII G q δ) \ (hmyFr G q δ ∪ hmyFh G q δ)
  have hFII_bad_le : FII_bad.card ≤ 2 * SqB.card := by
    let Edges := (SqB ×ˢ FII_bad).filter fun p => G.neighborFinset p.1 ⊆ p.2
    have h1 : FII_bad.card ≤ Edges.card := by
      have hinj : ∀ F ∈ FII_bad, ∃ u ∈ SqB, G.neighborFinset u ⊆ F := by
        intro F hF
        obtain ⟨v, hv, d, hd, rfl⟩ := mem_hmyFII ((mem_sdiff.mp hF).1)
        refine ⟨d.v2, mem_sdiff.mpr ⟨(mem_inter.mp d.hv2_mem).2, fun hb =>
          Finset.disjoint_left.mp (mem_filter.mp hv).2.1 (mem_inter.mp d.hv2_mem).1 hb⟩, ?_⟩
        intro z hz; exact mem_insert_of_mem hz
      choose u_fn hu_SqB hu_sub using hinj
      let f : Finset V → V × Finset V := fun F =>
        if hF : F ∈ FII_bad then (u_fn F hF, F) else (Classical.arbitrary V, F)
      refine Finset.card_le_card_of_injOn f
        (fun F hF => by
          dsimp only [f]; rw [dite_eq_left (Finset.mem_coe.mp hF)]
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hu_SqB F hF, hF⟩, hu_sub F hF⟩)
        (fun F1 hF1 F2 hF2 heq => by
          dsimp only [f] at heq
          rw [dite_eq_left (Finset.mem_coe.mp hF1), dite_eq_left (Finset.mem_coe.mp hF2)] at heq
          exact congrArg Prod.snd heq)
    have h2 : Edges.card ≤ 2 * SqB.card := by
      have hcard_eq : Edges.card = ∑ u ∈ SqB, (Edges.filter fun p => p.1 = u).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; rcases p with ⟨u, F⟩
          dsimp only [Edges]
          simp only [mem_biUnion, mem_filter, mem_product]
          constructor
          · rintro ⟨⟨hu, hF⟩, h⟩; exact ⟨u, hu, ⟨⟨hu, hF⟩, h⟩, rfl⟩
          · rintro ⟨u', _, ⟨h1, rfl⟩⟩; exact h1
        · intro u1 _ u2 _ hne
          refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hsum : ∀ u ∈ SqB, (Edges.filter fun p => p.1 = u).card ≤ 2 := by
        intro u hu
        let Fs := (Edges.filter fun p => p.1 = u).image Prod.snd
        have hle : (Edges.filter fun p => p.1 = u).card ≤ Fs.card := by
          refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => mem_image.mpr ⟨p, hp, rfl⟩) ?_
          intro p1 hp1 p2 hp2 heq
          exact Prod.ext ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm) heq
        have hFs_le : Fs.card ≤ 2 := by
          by_contra hgt; push Not at hgt
          obtain ⟨F1, hF1, F2, hF2, F3, hF3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
          have get_d : ∀ F ∈ Fs, ∃ v ∈ G.neighborFinset u ∩ hmyV2 G q δ,
              ∃ d : HmyV2Data G q δ v, d.v2 = u ∧ d.Extendable ∧ d.LvII = F := by
            intro F hF
            obtain ⟨⟨u', F'⟩, hp, rfl⟩ := mem_image.mp hF
            obtain ⟨hp2, hu_eq⟩ := mem_filter.mp hp
            obtain ⟨hp_m, hsub⟩ := mem_filter.mp hp2
            have hF_in := (mem_product.mp hp_m).2
            obtain ⟨v, hv, d, hd, hF_eq⟩ := mem_hmyFII ((mem_sdiff.mp hF_in).1)
            have hd2 : d.v2 = u := by
              rw [← hu_eq]
              by_contra hne
              have hu' : u' ∈ hmySq G q \ hmyB G q δ := (show u' = u from hu_eq) ▸ hu
              have hu_deg : G.degree u' = q := (mem_filter.mp (mem_sdiff.mp hu').1).2
              have hv2_deg : G.degree d.v2 = q := (mem_filter.mp (mem_inter.mp d.hv2_mem).2).2
              have hsub2 : G.neighborFinset u' \ {d.vstar} ⊆ G.neighborFinset d.v2 := by
                intro z hz; have hzF : z ∈ F' := hsub (mem_sdiff.mp hz).1
                change F' = d.LvII at hF_eq
                rw [hF_eq] at hzF
                rcases mem_insert.mp hzF with rfl | hz2
                · exact False.elim ((mem_sdiff.mp hz).2 (mem_singleton.mpr rfl))
                · exact hz2
              have hle1 : (G.neighborFinset u' \ {d.vstar}).card ≤
                  (G.neighborFinset u' ∩ G.neighborFinset d.v2).card :=
                Finset.card_le_card fun z hz => mem_inter.mpr ⟨(mem_sdiff.mp hz).1, hsub2 hz⟩
              have hsd := card_sdiff_ge_sub (G.neighborFinset u') {d.vstar}
              rw [card_neighborFinset_eq_degree, hu_deg, card_singleton] at hsd
              have := hfree u' d.v2 (Ne.symm hne); omega
            exact ⟨v, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
              ((mem_neighborFinset _ _ _).mp (hd2 ▸ (mem_inter.mp d.hv2_mem).1)).symm, hv⟩,
              d, hd2, hd, hF_eq.symm⟩
          obtain ⟨v1, hv1, d1, hd1_2, hd1_e, hF1_eq⟩ := get_d F1 hF1
          obtain ⟨v2, hv2, d2, hd2_2, hd2_e, hF2_eq⟩ := get_d F2 hF2
          obtain ⟨v3, hv3, d3, hd3_2, hd3_e, hF3_eq⟩ := get_d F3 hF3
          have h515 := (hmy_claim_5_15 hq_even hq4 hV hδ_pos hδq hq_big1 hq_big20 G hfree hmax
            hfV hB_le hR hu).2 ⟨v1, hv1, d1, hd1_2, hd1_e⟩ |>.2
            v1 hv1 d1 hd1_2 hd1_e v2 hv2 d2 hd2_2 hd2_e v3 hv3 d3 hd3_2 hd3_e
          rcases h515 with h | h | h
          · exact h12 (by rw [← hF1_eq, ← hF2_eq, HmyV2Data.LvII, HmyV2Data.LvII, hd1_2, hd2_2, h])
          · exact h13 (by rw [← hF1_eq, ← hF3_eq, HmyV2Data.LvII, HmyV2Data.LvII, hd1_2, hd3_2, h])
          · exact h23 (by rw [← hF2_eq, ← hF3_eq, HmyV2Data.LvII, HmyV2Data.LvII, hd2_2, hd3_2, h])
        omega
      calc Edges.card
          = ∑ u ∈ SqB, (Edges.filter fun p => p.1 = u).card := hcard_eq
        _ ≤ ∑ _u ∈ SqB, 2 := Finset.sum_le_sum hsum
        _ = 2 * SqB.card := by simp [mul_comm]
    omega
  let AuxEdges := (FI_bad ×ˢ FII_bad).filter fun p => (hmyGaux G q δ).Adj p.1 p.2
  have hFI_bad_card : FI_bad.card = BadTypeI.card := by
    refine Finset.card_image_of_injOn (fun u1 hu1 u2 hu2 heq => ?_)
    by_contra hne
    have hu1_deg : G.degree u1 = q :=
      (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hu1).1).1).1).1).2
    have hsub : (G.neighborFinset u1).erase u2 ⊆ G.neighborFinset u1 ∩ G.neighborFinset u2 := by
      intro z hz; have hz_in : z ∈ insert u2 (G.neighborFinset u2) := by
        rw [← heq]; exact mem_insert_of_mem (mem_of_mem_erase hz)
      rcases mem_insert.mp hz_in with rfl | hz2
      · exact absurd rfl (mem_erase.mp hz).1
      · exact mem_inter.mpr ⟨mem_of_mem_erase hz, hz2⟩
    have hcard : 2 ≤ (G.neighborFinset u1 ∩ G.neighborFinset u2).card := by
      by_cases hu21 : u2 ∈ G.neighborFinset u1
      · calc 2 ≤ q - 1 := by omega
          _ = ((G.neighborFinset u1).erase u2).card := by
              rw [card_erase_of_mem hu21, card_neighborFinset_eq_degree, hu1_deg]
          _ ≤ (G.neighborFinset u1 ∩ G.neighborFinset u2).card := Finset.card_le_card hsub
      · have hsub2 : G.neighborFinset u1 ⊆ G.neighborFinset u1 ∩ G.neighborFinset u2 := by
          intro z hz; exact hsub (mem_erase.mpr ⟨fun h => hu21 (h ▸ hz), hz⟩)
        calc 2 ≤ q := by omega
          _ = (G.neighborFinset u1).card := by rw [card_neighborFinset_eq_degree, hu1_deg]
          _ ≤ (G.neighborFinset u1 ∩ G.neighborFinset u2).card := Finset.card_le_card hsub2
    have := hfree u1 u2 hne; omega
  have hAux_ge : (BadTypeI.card : ℚ) * ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ)) ≤
      (AuxEdges.card : ℚ) := by
    have hcard_eq : AuxEdges.card = ∑ F1 ∈ FI_bad, (AuxEdges.filter fun p => p.1 = F1).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; rcases p with ⟨a, b⟩
        dsimp only [AuxEdges]
        simp only [mem_biUnion, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨ha, hb⟩, h⟩; exact ⟨a, ha, ⟨⟨ha, hb⟩, h⟩, rfl⟩
        · rintro ⟨a', _, ⟨h1, rfl⟩⟩; exact h1
      · intro a1 _ a2 _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hsum : ∀ F1 ∈ FI_bad, ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ)) ≤
        ((AuxEdges.filter fun p => p.1 = F1).card : ℚ) := by
      intro F1 hF1
      obtain ⟨u, hu_bad, rfl⟩ := mem_image.mp hF1
      have hu_good := (mem_filter.mp hu_bad).1
      have hu_SqBN := (mem_sdiff.mp hu_good).1
      have hu_SqB : u ∈ SqB := (mem_sdiff.mp hu_SqBN).1
      have hu_nNV1 : u ∉ NV1 := (mem_sdiff.mp hu_SqBN).2
      have h59 := hmy_claim_5_9 hq1 hδ_pos G hfree hmax hfV hB_le
        (mem_sdiff.mp hu_SqB).1 (mem_sdiff.mp hu_SqB).2
        (fun v hv hadj => hu_nNV1 (mem_biUnion.mpr ⟨v, hv,
            (mem_neighborFinset _ _ _).mpr hadj.symm⟩))
      obtain ⟨⟨v0, hv0, d0, hd01, hd0_e⟩, hu_nFrh⟩ := (mem_filter.mp hu_bad).2
      have h515 := (hmy_claim_5_15 hq_even hq4 hV hδ_pos hδq hq_big1 hq_big20 G hfree hmax
        hfV hB_le hR hu_SqB).1 ⟨v0, hv0, d0, hd01, hd0_e⟩
      let NuV2 := G.neighborFinset u ∩ hmyV2 G q δ
      have hF1_mem : insert u (G.neighborFinset u) ∈ FI_bad :=
        mem_image.mpr ⟨u, hu_bad, rfl⟩
      have hcard_le : NuV2.card ≤ (AuxEdges.filter fun p =>
        p.1 = insert u (G.neighborFinset u)).card := by
        let f : V → Finset V × Finset V := fun v =>
          if hv : v ∈ NuV2 then
            (insert u (G.neighborFinset u),
              (HmyV2Data.get hq_even hq2 hV hδq G hfree hR (mem_inter.mp hv).2).LvII)
          else (∅, ∅)
        refine Finset.card_le_card_of_injOn f (fun v hv => ?_) (fun v1 hv1 v2 hv2 heq => ?_)
        · dsimp only [f]; rw [dite_eq_left (Finset.mem_coe.mp hv)]
          have hvV2 := (mem_inter.mp hv).2
          let dv := HmyV2Data.get hq_even hq2 hV hδq G hfree hR hvV2
          obtain ⟨hdv1, hdv_ext⟩ := h515 v hv dv
          have hdvII_FII : dv.LvII ∈ hmyFII G q δ := hmyFII_mem ⟨v, hvV2, dv, hdv_ext, rfl⟩
          have hadj : (hmyGaux G q δ).Adj (insert u (G.neighborFinset u)) dv.LvII := by
            refine ⟨?_, v, hvV2, dv, hdv_ext, Or.inl ⟨by rw [HmyV2Data.LvI, hdv1], rfl⟩⟩
            have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hvV2 dv
            intro heq_L
            have : dv.LvI.card = (dv.LvI ∩ dv.LvII).card := by
              rw [HmyV2Data.LvI, hdv1, heq_L, Finset.inter_self]
            rw [h511.1, h511.2.2.1, card_singleton] at this; omega
          have hdvII_nFr : dv.LvII ∉ hmyFr G q δ := fun hFr => hu_nFrh (mem_union_left _ (by
            obtain ⟨_, F0, hF0, hreach⟩ := mem_filter.mp hFr
            refine mem_filter.mpr ⟨mem_union_left _ (hmyFI_mem ⟨v, hvV2, dv, hdv_ext,
              by rw [HmyV2Data.LvI, hdv1]⟩), F0, hF0,
              hreach.trans (SimpleGraph.Adj.reachable hadj.symm)⟩))
          have hdvII_nFh : dv.LvII ∉ hmyFh G q δ := fun hFh => hu_nFrh (mem_union_right _ (by
            obtain ⟨hm, hc1, hc2⟩ := mem_filter.mp hFh
            have hreach := SimpleGraph.Adj.reachable hadj
            have hFI_in : insert u (G.neighborFinset u) ∈ hmyFI G q δ :=
              hmyFI_mem ⟨v, hvV2, dv, hdv_ext, by rw [HmyV2Data.LvI, hdv1]⟩
            refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hFI_in, fun hFr =>
              hu_nFrh (mem_union_left _ hFr)⟩, ?_, ?_⟩
            · convert hc1 using 2; ext F; simp only [mem_filter]
              exact and_congr_right fun _ => ⟨fun hr => hreach.symm.trans hr,
                fun hr => hreach.trans hr⟩
            · have h_eq_L : ((hmyFII G q δ).filter fun F => (hmyGaux G q δ).Reachable
                  (insert u (G.neighborFinset u)) F) =
                  ((hmyFII G q δ).filter fun F => (hmyGaux G q δ).Reachable dv.LvII F) := by
                ext F; simp only [mem_filter]
                exact and_congr_right fun _ => ⟨fun hr => hreach.symm.trans hr,
                  fun hr => hreach.trans hr⟩
              rw [h_eq_L]; exact hc2))
          have hdvII_bad : dv.LvII ∈ FII_bad :=
            mem_sdiff.mpr ⟨hdvII_FII, fun hm => by
              rcases mem_union.mp hm with h | h
              · exact hdvII_nFr h
              · exact hdvII_nFh h⟩
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hF1_mem, hdvII_bad⟩, hadj⟩, rfl⟩
        · dsimp only [f] at heq
          rw [dite_eq_left (Finset.mem_coe.mp hv1), dite_eq_left (Finset.mem_coe.mp hv2)] at heq
          by_contra hne
          have hv1V2 := (mem_inter.mp hv1).2
          have hv2V2 := (mem_inter.mp hv2).2
          let d1 := HmyV2Data.get hq_even hq2 hV hδq G hfree hR hv1V2
          let d2 := HmyV2Data.get hq_even hq2 hV hδq G hfree hR hv2V2
          have h1 := (h515 v1 hv1 d1).1
          have heq_II : d1.LvII = d2.LvII := congrArg Prod.snd heq
          have hv1_m : v1 ∈ d1.LvII := mem_insert_of_mem
            ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
              d1.hv2_mem).1).symm)
          have hv2_m : v2 ∈ d1.LvII := heq_II ▸ mem_insert_of_mem
            ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
              d2.hv2_mem).1).symm)
          have hv1_ns : v1 ≠ d1.vstar := fun h => d1.hvstar_nNu d1.v1 (mem_inter.mp d1.hv1_mem).1
            (h ▸ h1 ▸ (mem_inter.mp hv1).1)
          have hv2_ns : v2 ≠ d1.vstar := fun h => d1.hvstar_nNu d1.v1 (mem_inter.mp d1.hv1_mem).1
            (h ▸ h1 ▸ (mem_inter.mp hv2).1)
          have hv1_n2 : v1 ∈ G.neighborFinset d1.v2 := by
            rcases mem_insert.mp hv1_m with h | h; exact absurd h hv1_ns; exact h
          have hv2_n2 : v2 ∈ G.neighborFinset d1.v2 := by
            rcases mem_insert.mp hv2_m with h | h; exact absurd h hv2_ns; exact h
          have hsub : {v1, v2} ⊆ G.neighborFinset u ∩ G.neighborFinset d1.v2 := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz'
            · exact mem_inter.mpr ⟨(mem_inter.mp hv1).1, hv1_n2⟩
            · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_inter.mp hv2).1, hv2_n2⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
          have := hfree u d1.v2 (h1 ▸ d1.hv12)
          omega
      have hq_c : (NuV2.card : ℚ) ≤
          ((AuxEdges.filter fun p => p.1 = insert u (G.neighborFinset u)).card : ℚ) := by
        exact_mod_cast hcard_le
      linarith
    calc (BadTypeI.card : ℚ) * ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ))
        = (FI_bad.card : ℚ) * ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ)) := by
            rw [hFI_bad_card]
      _ = ∑ _F1 ∈ FI_bad, ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ F1 ∈ FI_bad, ((AuxEdges.filter fun p => p.1 = F1).card : ℚ) :=
            Finset.sum_le_sum hsum
      _ = (AuxEdges.card : ℚ) := by exact_mod_cast hcard_eq.symm
  have hAux_le : AuxEdges.card ≤ 40 * FII_bad.card := by
    have hcard_eq : AuxEdges.card = ∑ F2 ∈ FII_bad, (AuxEdges.filter fun p => p.2 = F2).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; rcases p with ⟨a, b⟩
        dsimp only [AuxEdges]
        simp only [mem_biUnion, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨ha, hb⟩, h⟩; exact ⟨b, hb, ⟨⟨ha, hb⟩, h⟩, rfl⟩
        · rintro ⟨b', _, ⟨h1, rfl⟩⟩; exact h1
      · intro b1 _ b2 _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hsum : ∀ F2 ∈ FII_bad, (AuxEdges.filter fun p => p.2 = F2).card ≤ 40 := by
      intro F2 hF2
      have hF2_F : F2 ∈ hmyF G q δ := mem_union_right _ (mem_sdiff.mp hF2).1
      have hF2_nFr : F2 ∉ hmyFr G q δ := fun h => (mem_sdiff.mp hF2).2 (mem_union_left _ h)
      have hF2_nFh : F2 ∉ hmyFh G q δ := fun h => (mem_sdiff.mp hF2).2 (mem_union_right _ h)
      have hcomp_I_lt : ((hmyFI G q δ).filter fun F =>
        (hmyGaux G q δ).Reachable F2 F).card < 40 := by
        by_contra hge40; push Not at hge40
        have hF2_in_I : ∃ F1 ∈ hmyFI G q δ, (hmyGaux G q δ).Reachable F2 F1 := by
          obtain ⟨F1, hF1⟩ := Finset.card_pos.mp (by omega : 0 < ((hmyFI G q δ).filter
            fun F => (hmyGaux G q δ).Reachable F2 F).card)
          exact ⟨F1, (mem_filter.mp hF1).1, (mem_filter.mp hF1).2⟩
        obtain ⟨F1, hF1_I, hreach1⟩ := hF2_in_I
        obtain ⟨v1, hv1, d1, hd1_e, rfl⟩ := mem_hmyFI hF1_I
        have hu1_SqB : d1.v1 ∈ SqB := mem_sdiff.mpr
          ⟨(mem_inter.mp d1.hv1_mem).2, fun hb =>
            Finset.disjoint_left.mp (mem_filter.mp hv1).2.1 (mem_inter.mp d1.hv1_mem).1 hb⟩
        have hu1_nNV1 : d1.v1 ∉ NV1 := fun hnv => by
          obtain ⟨x, hxV1, hx_adj⟩ := mem_biUnion.mp hnv
          have hL_in : d1.LvI ∈ hmyL G q δ := mem_image.mpr ⟨d1.v1, mem_filter.mpr
            ⟨(mem_inter.mp d1.hv1_mem).2, x, hxV1, (mem_neighborFinset _ _ _).mp hx_adj⟩, rfl⟩
          exact hF2_nFr (mem_filter.mpr ⟨hF2_F, d1.LvI,
            mem_inter.mpr ⟨mem_union_left _ hF1_I, hL_in⟩, hreach1.symm⟩)
        have h59 := hmy_claim_5_9 hq1 hδ_pos G hfree hmax hfV hB_le
          (mem_sdiff.mp hu1_SqB).1 (mem_sdiff.mp hu1_SqB).2
          (fun v hv hadj => hu1_nNV1 (mem_biUnion.mpr ⟨v, hv,
              (mem_neighborFinset _ _ _).mpr hadj.symm⟩))
        have h515 := (hmy_claim_5_15 hq_even hq4 hV hδ_pos hδq hq_big1 hq_big20 G hfree hmax
          hfV hB_le hR hu1_SqB).1 ⟨v1, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
            ((mem_neighborFinset _ _ _).mp (mem_inter.mp d1.hv1_mem).1).symm, hv1⟩, d1, rfl,
              hd1_e⟩
        let NuV2 := G.neighborFinset d1.v1 ∩ hmyV2 G q δ
        have hcomp_II_ge : NuV2.card ≤
            ((hmyFII G q δ).filter fun F => (hmyGaux G q δ).Reachable F2 F).card := by
          let f : V → Finset V := fun v =>
            if hv : v ∈ NuV2 then
              (HmyV2Data.get hq_even hq2 hV hδq G hfree hR (mem_inter.mp hv).2).LvII
            else ∅
          refine Finset.card_le_card_of_injOn f (fun v hv => ?_) (fun va hva vb hvb heq => ?_)
          · dsimp only [f]; rw [dite_eq_left (Finset.mem_coe.mp hv)]
            have hvV2 := (mem_inter.mp hv).2
            let dv := HmyV2Data.get hq_even hq2 hV hδq G hfree hR hvV2
            obtain ⟨hdv1, hdv_ext⟩ := h515 v hv dv
            have hadj : (hmyGaux G q δ).Adj d1.LvI dv.LvII := by
              refine ⟨?_, v, hvV2, dv, hdv_ext, Or.inl ⟨by rw [HmyV2Data.LvI, HmyV2Data.LvI,
                hdv1], rfl⟩⟩
              have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hvV2 dv
              intro heq_L; have : dv.LvI.card = (dv.LvI ∩ dv.LvII).card := by
                rw [HmyV2Data.LvI, hdv1, ← HmyV2Data.LvI, heq_L, Finset.inter_self]
              rw [h511.1, h511.2.2.1, card_singleton] at this; omega
            exact mem_filter.mpr ⟨hmyFII_mem ⟨v, hvV2, dv, hdv_ext, rfl⟩,
              hreach1.trans (SimpleGraph.Adj.reachable hadj)⟩
          · dsimp only [f] at heq
            rw [dite_eq_left (Finset.mem_coe.mp hva), dite_eq_left (Finset.mem_coe.mp hvb)] at heq
            by_contra hne
            let da := HmyV2Data.get hq_even hq2 hV hδq G hfree hR (mem_inter.mp hva).2
            let db := HmyV2Data.get hq_even hq2 hV hδq G hfree hR (mem_inter.mp hvb).2
            have ha1 := (h515 va hva da).1
            have ha_m : va ∈ da.LvII := mem_insert_of_mem
              ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                da.hv2_mem).1).symm)
            have hb_m : vb ∈ da.LvII := heq ▸ mem_insert_of_mem
              ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                db.hv2_mem).1).symm)
            have ha_ns : va ≠ da.vstar := fun h => da.hvstar_nNu da.v1 (mem_inter.mp da.hv1_mem).1
              (h ▸ ha1 ▸ (mem_inter.mp hva).1)
            have hb_ns : vb ≠ da.vstar := fun h => da.hvstar_nNu da.v1 (mem_inter.mp da.hv1_mem).1
              (h ▸ ha1 ▸ (mem_inter.mp hvb).1)
            have ha_n2 : va ∈ G.neighborFinset da.v2 := by
              rcases mem_insert.mp ha_m with h | h; exact absurd h ha_ns; exact h
            have hb_n2 : vb ∈ G.neighborFinset da.v2 := by
              rcases mem_insert.mp hb_m with h | h; exact absurd h hb_ns; exact h
            have hsub : {va, vb} ⊆ G.neighborFinset d1.v1 ∩ G.neighborFinset da.v2 := by
              intro z hz; rcases mem_insert.mp hz with rfl | hz'
              · exact mem_inter.mpr ⟨(mem_inter.mp hva).1, ha_n2⟩
              · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_inter.mp hvb).1, hb_n2⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
            have := hfree d1.v1 da.v2 (ha1 ▸ da.hv12); omega
        have hcomp_II_q : δ * (q : ℚ) ≤
            (((hmyFII G q δ).filter fun F => (hmyGaux G q δ).Reachable F2 F).card : ℚ) := by
          have : (NuV2.card : ℚ) ≤
              (((hmyFII G q δ).filter fun F => (hmyGaux G q δ).Reachable F2 F).card : ℚ) := by
            exact_mod_cast hcomp_II_ge
          linarith
        exact hF2_nFh (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hF2_F, hF2_nFr⟩, hge40, hcomp_II_q⟩)
      have hsub : (AuxEdges.filter fun p => p.2 = F2).image Prod.fst ⊆
          (hmyFI G q δ).filter fun F => (hmyGaux G q δ).Reachable F2 F := by
        intro F1 hF1
        obtain ⟨⟨F1', F2'⟩, hp, rfl⟩ := mem_image.mp hF1
        obtain ⟨hp2, rfl⟩ := mem_filter.mp hp
        obtain ⟨hp_m, hadj⟩ := mem_filter.mp hp2
        obtain ⟨u, hu_bad, hF1_eq⟩ := mem_image.mp (mem_product.mp hp_m).1
        obtain ⟨⟨v0, hv0, d0, hd01, hd0_e⟩, _⟩ := (mem_filter.mp hu_bad).2
        refine mem_filter.mpr ⟨hmyFI_mem ⟨v0, (mem_inter.mp hv0).2, d0, hd0_e,
          by rw [← hF1_eq, HmyV2Data.LvI, hd01]⟩, SimpleGraph.Adj.reachable hadj.symm⟩
      have hle : (AuxEdges.filter fun p => p.2 = F2).card ≤
          ((AuxEdges.filter fun p => p.2 = F2).image Prod.fst).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => mem_image.mpr ⟨p, hp, rfl⟩) ?_
        intro p1 hp1 p2 hp2 heq
        exact Prod.ext heq ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm)
      have := Finset.card_le_card hsub
      omega
    calc AuxEdges.card
        = ∑ F2 ∈ FII_bad, (AuxEdges.filter fun p => p.2 = F2).card := hcard_eq
      _ ≤ ∑ _F2 ∈ FII_bad, 40 := Finset.sum_le_sum hsum
      _ = 40 * FII_bad.card := by simp [mul_comm]
  have hAux_q : (AuxEdges.card : ℚ) ≤ (SqB.card : ℚ) * 80 := by
    have : AuxEdges.card ≤ 80 * SqB.card := by omega
    exact_mod_cast (by linarith : AuxEdges.card ≤ SqB.card * 80)
  linarith

/-- Bound `|(Sq \ B) \ (P ∪ BadTypeI)|` in Claim 5.19 by `|Fr ∪ Fh ∪ L|`. -/
lemma hmy_claim_5_19_Rest_le {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hδ_pos : 0 < δ) (hδq : 2 < δ * (q : ℚ))
    (hq_big1 : δ * (q : ℚ) ≤ (1 - ε - 3 * δ) * (q : ℚ) - 2 / δ - 5)
    (hq_big20 : (80 : ℚ) ≤ (1 - ε - 7 * δ) * (q : ℚ) - (2 + 6 / δ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ)
    (hR : OneIntersecting q (hmyR G q δ)) :
    ((hmySqB G q δ \ (hmyP G q δ ∪ hmyBadTypeI G q δ)).card : ℚ) ≤
      ((hmyFr G q δ ∪ hmyFh G q δ ∪ hmyL G q δ).card : ℚ) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  let SqB := hmySqB G q δ
  let NV1 := hmyNV1 G q δ
  let SqBN := SqB \ NV1
  let P := hmyP G q δ
  let GoodU := SqBN \ P
  let BadTypeI := hmyBadTypeI G q δ
  let Rest := SqB \ (P ∪ BadTypeI)
  have hex_line : ∀ u ∈ Rest, ∃ F ∈ hmyFr G q δ ∪ hmyFh G q δ ∪ hmyL G q δ,
      G.neighborFinset u ⊆ F := by
    intro u hu
    have hu_SqB := (mem_sdiff.mp hu).1
    have hu_nPB := (mem_sdiff.mp hu).2
    have hu_nP : u ∉ P := fun h => hu_nPB (mem_union_left _ h)
    have hu_nBad : u ∉ BadTypeI := fun h => hu_nPB (mem_union_right _ h)
    by_cases hu_NV1 : u ∈ NV1
    · obtain ⟨x, hxV1, hx_adj⟩ := mem_biUnion.mp hu_NV1
      refine ⟨insert u (G.neighborFinset u), mem_union_right _ (mem_image.mpr ⟨u, mem_filter.mpr
        ⟨(mem_sdiff.mp hu_SqB).1, x, hxV1, (mem_neighborFinset _ _ _).mp hx_adj⟩, rfl⟩), ?_⟩
      intro z hz; exact mem_insert_of_mem hz
    · have hu_SqBN : u ∈ SqBN := mem_sdiff.mpr ⟨hu_SqB, hu_NV1⟩
      have hu_GoodU : u ∈ GoodU := mem_sdiff.mpr ⟨hu_SqBN, hu_nP⟩
      by_cases htype1 : ∃ v ∈ G.neighborFinset u ∩ hmyV2 G q δ,
          ∃ d : HmyV2Data G q δ v, d.v1 = u ∧ d.Extendable
      · have hmem : insert u (G.neighborFinset u) ∈ hmyFr G q δ ∪ hmyFh G q δ := by
          by_contra hnot
          exact hu_nBad (mem_filter.mpr ⟨hu_GoodU, htype1, hnot⟩)
        exact ⟨insert u (G.neighborFinset u), mem_union_left _ hmem, fun z hz =>
          mem_insert_of_mem hz⟩
      · -- u is type-II for all extendable v ∈ N(u) ∩ V2; there are ≥ 80 of them and
        -- ≤ 2 lines in FII!
        push Not at htype1
        let NuV2 := G.neighborFinset u ∩ hmyV2 G q δ
        let W := NuV2.filter fun v => ∃ (_ : v ∈ hmyV2 G q δ),
          ∃ d : HmyV2Data G q δ v, d.v2 = u ∧ d.Extendable
        have hW_ge : (80 : ℚ) ≤ (W.card : ℚ) := by
          have h59 := hmy_claim_5_9 hq1 hδ_pos G hfree hmax hfV hB_le
            (mem_sdiff.mp hu_SqB).1 (mem_sdiff.mp hu_SqB).2
            (fun v hv hadj => hu_NV1 (mem_biUnion.mpr ⟨v, hv,
                (mem_neighborFinset _ _ _).mpr hadj.symm⟩))
          let Bad1 := NuV2.filter fun v => ∃ d : HmyV2Data G q δ v, d.v1 = u
          let Bad2 := NuV2.filter fun v => ∃ (_ : v ∈ hmyV2 G q δ),
            ∃ d : HmyV2Data G q δ v, d.v2 = u ∧ ¬ d.Extendable
          have hNuV2_sub : NuV2 \ W ⊆ Bad1 ∪ Bad2 := by
            intro v hv
            have hv_m := (mem_sdiff.mp hv).1
            have hvV2 := (mem_inter.mp hv_m).2
            let d := HmyV2Data.get hq_even hq2 hV hδq G hfree hR hvV2
            by_cases hd1 : d.v1 = u
            · exact mem_union_left _ (mem_filter.mpr ⟨hv_m, d, hd1⟩)
            · have hd2 : d.v2 = u := by
                by_contra hne2
                have hu_v : u ∈ G.neighborFinset v :=
                  (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                    hv_m).1).symm
                have := d.hA_rest u hu_v (Ne.symm hd1) (Ne.symm hne2)
                have := (mem_filter.mp (mem_sdiff.mp this).1).2
                have := (mem_filter.mp (mem_sdiff.mp hu_SqB).1).2; omega
              have hd_ne : ¬ d.Extendable := fun he => (mem_sdiff.mp hv).2
                (mem_filter.mpr ⟨hv_m, hvV2, d, hd2, he⟩)
              exact mem_union_right _ (mem_filter.mpr ⟨hv_m, hvV2, d, hd2, hd_ne⟩)
          have hW_ne : W.Nonempty := by
            by_contra hWe; rw [Finset.not_nonempty_iff_eq_empty] at hWe
            apply hu_nP; refine mem_filter.mpr ⟨hu_SqBN, fun v hv d he => ?_⟩
            have hvV2 := (mem_inter.mp hv).2
            by_cases hd1 : d.v1 = u
            · exact htype1 v hv d hd1 he
            · have hd2 : d.v2 = u := by
                by_contra hne2
                have hu_v : u ∈ G.neighborFinset v :=
                  (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                    hv).1).symm
                have := d.hA_rest u hu_v (Ne.symm hd1) (Ne.symm hne2)
                have := (mem_filter.mp (mem_sdiff.mp this).1).2
                have := (mem_filter.mp (mem_sdiff.mp hu_SqB).1).2; omega
              have : v ∈ W := mem_filter.mpr ⟨hv, hvV2, d, hd2, he⟩
              rw [hWe] at this; simp at this
          obtain ⟨v0, hv0_W⟩ := hW_ne
          obtain ⟨hv0_V2, d0, hd0_2, hd0_e⟩ := (mem_filter.mp hv0_W).2
          have h515 := (hmy_claim_5_15 hq_even hq4 hV hδ_pos hδq hq_big1 (by linarith) G hfree hmax
            hfV hB_le hR hu_SqB).2 ⟨v0, (mem_filter.mp hv0_W).1, d0, hd0_2, hd0_e⟩
          have hBad1_le : Bad1.card ≤ 1 := by
            rw [Finset.card_le_one]; intro a ha b hb
            obtain ⟨da, hda⟩ := (mem_filter.mp ha).2
            obtain ⟨db, hdb⟩ := (mem_filter.mp hb).2
            exact h515.1 a (mem_filter.mp ha).1 da hda b (mem_filter.mp hb).1 db hdb
          have hBad2_le : (Bad2.card : ℚ) ≤ 4 * δ * (q : ℚ) :=
            hmy_claim_5_14 hq_even hq4 hV hδ_pos hδq hq_big1 G hfree hmax hfV hB_le hR hu_SqB
              Bad2 (fun _ hv => (mem_filter.mp hv).2)
          have hcu := Finset.card_le_card hNuV2_sub
          have hcu2 := Finset.card_union_le Bad1 Bad2
          have hsd := card_sdiff_ge_sub NuV2 W
          have hdiff_le : ((NuV2 \ W).card : ℚ) ≤ 1 + 4 * δ * (q : ℚ) := by
            have : (NuV2 \ W).card ≤ Bad1.card + Bad2.card := by omega
            have hq : ((NuV2 \ W).card : ℚ) ≤ (Bad1.card : ℚ) + (Bad2.card : ℚ) := by
              exact_mod_cast this
            have hb1 : (Bad1.card : ℚ) ≤ 1 := by exact_mod_cast hBad1_le
            linarith
          have hNu_le : (NuV2.card : ℚ) ≤ (W.card : ℚ) + ((NuV2 \ W).card : ℚ) := by
            have : NuV2.card ≤ W.card + (NuV2 \ W).card := by omega
            exact_mod_cast this
          dsimp only [NuV2] at hNu_le hdiff_le
          linarith
        have hW_80 : 80 ≤ W.card := by exact_mod_cast hW_ge
        obtain ⟨v0, hv0_W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
        obtain ⟨hv0_V2, d0, hd0_2, hd0_e⟩ := (mem_filter.mp hv0_W).2
        have h515 := (hmy_claim_5_15 hq_even hq4 hV hδ_pos hδq hq_big1 (by linarith) G hfree hmax
          hfV hB_le hR hu_SqB).2 ⟨v0, (mem_filter.mp hv0_W).1, d0, hd0_2, hd0_e⟩
        choose wV2 dw hdw2 hdw_e using fun v (hv : v ∈ W) => (mem_filter.mp hv).2
        let Fset := W.image fun v => if hv : v ∈ W then (dw v hv).LvII else ∅
        have hFset_le2 : Fset.card ≤ 2 := by
          by_contra hgt; push Not at hgt
          obtain ⟨F1, hF1, F2, hF2, F3, hF3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
          obtain ⟨v1, hv1, e1⟩ := mem_image.mp hF1
          obtain ⟨v2, hv2, e2⟩ := mem_image.mp hF2
          obtain ⟨v3, hv3, e3⟩ := mem_image.mp hF3
          simp only [dite_eq_left hv1] at e1; simp only [dite_eq_left hv2] at e2; simp only [dite_eq_left hv3]
            at e3
          rcases h515.2 v1 (mem_filter.mp hv1).1 (dw v1 hv1) (hdw2 v1 hv1) (hdw_e v1 hv1)
            v2 (mem_filter.mp hv2).1 (dw v2 hv2) (hdw2 v2 hv2) (hdw_e v2 hv2)
            v3 (mem_filter.mp hv3).1 (dw v3 hv3) (hdw2 v3 hv3) (hdw_e v3 hv3) with h | h | h
          · exact h12 (by rw [← e1, ← e2, HmyV2Data.LvII, HmyV2Data.LvII, hdw2 v1 hv1,
            hdw2 v2 hv2, h])
          · exact h13 (by rw [← e1, ← e3, HmyV2Data.LvII, HmyV2Data.LvII, hdw2 v1 hv1,
            hdw2 v3 hv3, h])
          · exact h23 (by rw [← e2, ← e3, HmyV2Data.LvII, HmyV2Data.LvII, hdw2 v2 hv2,
            hdw2 v3 hv3, h])
        have hFset_pos : 0 < Fset.card :=
          Finset.card_pos.mpr (Finset.image_nonempty.mpr ⟨v0, hv0_W⟩)
        -- By pigeonhole, some F ∈ Fset has ≥ 40 preimages in W
        have hex_F : ∃ F ∈ Fset, 40 ≤ (W.filter fun v =>
          ∃ hv : v ∈ W, (dw v hv).LvII = F).card := by
          by_contra hno; push Not at hno
          have hsum : ∑ F ∈ Fset, (W.filter fun v => ∃ hv : v ∈ W, (dw v hv).LvII = F).card ≤
              ∑ _F ∈ Fset, 39 := Finset.sum_le_sum fun F hF => by have := hno F hF; omega
          have hpart : W.card = ∑ F ∈ Fset,
              (W.filter fun v => ∃ hv : v ∈ W, (dw v hv).LvII = F).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext v
              dsimp only [Fset]
              simp only [mem_biUnion, mem_filter]
              constructor
              · intro hv; exact ⟨(dw v hv).LvII, mem_image.mpr ⟨v, hv, by simp only [dite_eq_left hv]⟩,
                  hv, hv, rfl⟩
              · rintro ⟨_, _, hv, _⟩; exact hv
            · intro a _ b _ hne
              refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
              obtain ⟨hv1, e1⟩ := (mem_filter.mp h1).2
              obtain ⟨hv2, e2⟩ := (mem_filter.mp h2).2
              exact hne (e1.symm.trans e2)
          have : ∑ _F ∈ Fset, 39 = 39 * Fset.card := by simp [mul_comm]
          omega
        obtain ⟨F, hF_mem, hF_ge40⟩ := hex_F
        obtain ⟨vF, hvF, hF_eq⟩ := mem_image.mp hF_mem
        simp only [dite_eq_left hvF] at hF_eq
        have hF_FII : F ∈ hmyFII G q δ :=
          hmyFII_mem ⟨vF, wV2 vF hvF, dw vF hvF, hdw_e vF hvF, hF_eq.symm⟩
        have hF_F : F ∈ hmyF G q δ := mem_union_right _ hF_FII
        have hF_sub : G.neighborFinset u ⊆ F := by
          intro z hz; rw [← hF_eq, HmyV2Data.LvII, hdw2 vF hvF]; exact mem_insert_of_mem hz
        refine ⟨F, mem_union_left _ ?_, hF_sub⟩
        by_cases hFr : F ∈ hmyFr G q δ
        · exact mem_union_left _ hFr
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hF_F, hFr⟩, ?_, ?_⟩)
          · -- ≥ 40 vertices in FI reachable from F
            let W_F := W.filter fun v => ∃ hv : v ∈ W, (dw v hv).LvII = F
            have hle : W_F.card ≤ ((hmyFI G q δ).filter fun L =>
              (hmyGaux G q δ).Reachable F L).card := by
              let g : V → Finset V := fun v => if hv : v ∈ W then (dw v hv).LvI else ∅
              refine Finset.card_le_card_of_injOn g (fun v hv => ?_) (fun va hva vb hvb heq => ?_)
              · have hvW := (mem_filter.mp hv).1
                obtain ⟨_, hvF_eq⟩ := (mem_filter.mp hv).2
                simp only [g, dite_eq_left hvW]
                have hadj : (hmyGaux G q δ).Adj F (dw v hvW).LvI := by
                  refine ⟨?_, v, wV2 v hvW, dw v hvW, hdw_e v hvW, Or.inr ⟨hvF_eq.symm, rfl⟩⟩
                  have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR (wV2 v hvW) (dw v hvW)
                  intro heq_L
                  have hvF_eq' : (dw v hvW).LvII = F := hvF_eq
                  have : (dw v hvW).LvI.card
                    = ((dw v hvW).LvI ∩ (dw v hvW).LvII).card := by
                    rw [← heq_L, ← hvF_eq', Finset.inter_self]
                  rw [h511.1, h511.2.2.1, card_singleton] at this; omega
                exact mem_filter.mpr ⟨hmyFI_mem ⟨v, wV2 v hvW, dw v hvW, hdw_e v hvW, rfl⟩,
                  SimpleGraph.Adj.reachable hadj⟩
              · have hvaW := (mem_filter.mp hva).1; have hvbW := (mem_filter.mp hvb).1
                simp only [g, dite_eq_left hvaW, dite_eq_left hvbW] at heq
                by_contra hne
                have ha_u : va ∈ G.neighborFinset u := (mem_inter.mp (mem_filter.mp hvaW).1).1
                have hb_u : vb ∈ G.neighborFinset u := (mem_inter.mp (mem_filter.mp hvbW).1).1
                have ha_1 : va ∈ G.neighborFinset (dw va hvaW).v1 :=
                  (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp (dw va
                    hvaW).hv1_mem).1).symm
                have hb_1 : vb ∈ (dw va hvaW).LvI := heq ▸ mem_insert_of_mem
                  ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp (dw
                    vb
                    hvbW).hv1_mem).1).symm)
                have hb_ne1 : vb ≠ (dw va hvaW).v1 := fun h => by
                  have hvb_sq := h ▸ (mem_inter.mp (dw va hvaW).hv1_mem).2
                  have hvb_deg := (mem_filter.mp (mem_filter.mp (wV2 vb hvbW)).1).2
                  have := (mem_filter.mp hvb_sq).2; omega
                have hb_n1 : vb ∈ G.neighborFinset (dw va hvaW).v1 := by
                  rcases mem_insert.mp hb_1 with h | h; exact absurd h hb_ne1; exact h
                have hsub : {va, vb} ⊆ G.neighborFinset u ∩ G.neighborFinset (dw va hvaW).v1 := by
                  intro z hz; rcases mem_insert.mp hz with rfl | hz'
                  · exact mem_inter.mpr ⟨ha_u, ha_1⟩
                  · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hb_u, hb_n1⟩
                have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
                have := hfree u (dw va hvaW).v1 ((hdw2 va hvaW) ▸ (dw va hvaW).hv12.symm)
                omega
            dsimp only [W_F] at hle
            omega
          · -- ≥ δ q vertices in FII reachable from F
            have h511v := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR (wV2 vF hvF) (dw vF hvF)
            have hadj0 : (hmyGaux G q δ).Adj F (dw vF hvF).LvI := by
              refine ⟨?_, vF, wV2 vF hvF, dw vF hvF, hdw_e vF hvF, Or.inr ⟨hF_eq.symm, rfl⟩⟩
              intro heq_L; have : (dw vF hvF).LvI.card
                = ((dw vF hvF).LvI ∩ (dw vF hvF).LvII).card := by
                rw [← heq_L, ← hF_eq, Finset.inter_self]
              rw [h511v.1, h511v.2.2.1, card_singleton] at this; omega
            have hreach1 : (hmyGaux G q δ).Reachable F (dw vF hvF).LvI :=
              SimpleGraph.Adj.reachable hadj0
            have hu1_SqB : (dw vF hvF).v1 ∈ SqB := mem_sdiff.mpr
              ⟨(mem_inter.mp (dw vF hvF).hv1_mem).2, fun hb =>
                Finset.disjoint_left.mp (mem_filter.mp (wV2 vF hvF)).2.1
                  (mem_inter.mp (dw vF hvF).hv1_mem).1 hb⟩
            have hu1_nNV1 : (dw vF hvF).v1 ∉ NV1 := fun hnv => by
              obtain ⟨x, hxV1, hx_adj⟩ := mem_biUnion.mp hnv
              have hL_in : (dw vF hvF).LvI ∈ hmyL G q δ := mem_image.mpr ⟨(dw vF hvF).v1,
                mem_filter.mpr ⟨(mem_inter.mp (dw vF hvF).hv1_mem).2, x, hxV1,
                  (mem_neighborFinset _ _ _).mp hx_adj⟩, rfl⟩
              have hFI_in : (dw vF hvF).LvI ∈ hmyF G q δ :=
                mem_union_left _ (hmyFI_mem ⟨vF, wV2 vF hvF, dw vF hvF, hdw_e vF hvF, rfl⟩)
              exact hFr (mem_filter.mpr ⟨hF_F, (dw vF hvF).LvI,
                mem_inter.mpr ⟨hFI_in, hL_in⟩, hreach1.symm⟩)
            have h59 := hmy_claim_5_9 hq1 hδ_pos G hfree hmax hfV hB_le
              (mem_sdiff.mp hu1_SqB).1 (mem_sdiff.mp hu1_SqB).2
              (fun v hv hadj => hu1_nNV1 (mem_biUnion.mpr ⟨v, hv,
                (mem_neighborFinset _ _ _).mpr hadj.symm⟩))
            have h515_1 := (hmy_claim_5_15 hq_even hq4 hV hδ_pos hδq hq_big1 (by linarith) G hfree
              hmax hfV hB_le hR hu1_SqB).1 ⟨vF, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
                ((mem_neighborFinset _ _ _).mp (mem_inter.mp (dw vF hvF).hv1_mem).1).symm, wV2 vF
                  hvF⟩,
                dw vF hvF, rfl, hdw_e vF hvF⟩
            let NuV2 := G.neighborFinset (dw vF hvF).v1 ∩ hmyV2 G q δ
            have hcomp_II_ge : NuV2.card ≤
                ((hmyFII G q δ).filter fun L => (hmyGaux G q δ).Reachable F L).card := by
              let g : V → Finset V := fun v =>
                if hv : v ∈ NuV2 then
                  (HmyV2Data.get hq_even hq2 hV hδq G hfree hR (mem_inter.mp hv).2).LvII
                else ∅
              refine Finset.card_le_card_of_injOn g (fun v hv => ?_) (fun va hva vb hvb heq => ?_)
              · dsimp only [g]; rw [dite_eq_left (Finset.mem_coe.mp hv)]
                have hvV2 := (mem_inter.mp hv).2
                let dv := HmyV2Data.get hq_even hq2 hV hδq G hfree hR hvV2
                obtain ⟨hdv1, hdv_ext⟩ := h515_1 v hv dv
                have hadj : (hmyGaux G q δ).Adj (dw vF hvF).LvI dv.LvII := by
                  refine ⟨?_, v, hvV2, dv, hdv_ext, Or.inl ⟨by rw [HmyV2Data.LvI, HmyV2Data.LvI,
                    hdv1], rfl⟩⟩
                  have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hvV2 dv
                  intro heq_L; have : dv.LvI.card = (dv.LvI ∩ dv.LvII).card := by
                    rw [HmyV2Data.LvI, hdv1, ← HmyV2Data.LvI, heq_L, Finset.inter_self]
                  rw [h511.1, h511.2.2.1, card_singleton] at this; omega
                exact mem_filter.mpr ⟨hmyFII_mem ⟨v, hvV2, dv, hdv_ext, rfl⟩,
                  hreach1.trans (SimpleGraph.Adj.reachable hadj)⟩
              · dsimp only [g] at heq
                rw [dite_eq_left (Finset.mem_coe.mp hva), dite_eq_left (Finset.mem_coe.mp hvb)] at heq
                by_contra hne
                let da := HmyV2Data.get hq_even hq2 hV hδq G hfree hR (mem_inter.mp hva).2
                let db := HmyV2Data.get hq_even hq2 hV hδq G hfree hR (mem_inter.mp hvb).2
                have ha1 := (h515_1 va hva da).1
                have ha_m : va ∈ da.LvII := mem_insert_of_mem
                  ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                    da.hv2_mem).1).symm)
                have hb_m : vb ∈ da.LvII := heq ▸ mem_insert_of_mem
                  ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                    db.hv2_mem).1).symm)
                have ha_ns : va ≠ da.vstar := fun h =>
                  da.hvstar_nNu da.v1 (mem_inter.mp da.hv1_mem).1
                  (h ▸ ha1 ▸ (mem_inter.mp hva).1)
                have hb_ns : vb ≠ da.vstar := fun h =>
                  da.hvstar_nNu da.v1 (mem_inter.mp da.hv1_mem).1
                  (h ▸ ha1 ▸ (mem_inter.mp hvb).1)
                have ha_n2 : va ∈ G.neighborFinset da.v2 := by
                  rcases mem_insert.mp ha_m with h | h; exact absurd h ha_ns; exact h
                have hb_n2 : vb ∈ G.neighborFinset da.v2 := by
                  rcases mem_insert.mp hb_m with h | h; exact absurd h hb_ns; exact h
                have hsub : {va,
                  vb} ⊆ G.neighborFinset (dw vF hvF).v1 ∩ G.neighborFinset da.v2 := by
                  intro z hz; rcases mem_insert.mp hz with rfl | hz'
                  · exact mem_inter.mpr ⟨(mem_inter.mp hva).1, ha_n2⟩
                  · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_inter.mp hvb).1, hb_n2⟩
                have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
                have := hfree (dw vF hvF).v1 da.v2 (ha1 ▸ da.hv12); omega
            have hcomp_II_q : (NuV2.card : ℚ) ≤
                (((hmyFII G q δ).filter fun L => (hmyGaux G q δ).Reachable F L).card : ℚ) := by
              exact_mod_cast hcomp_II_ge
            linarith
  choose F_fn hF_mem hF_sub using hex_line
  have hRest_le : Rest.card ≤ (hmyFr G q δ ∪ hmyFh G q δ ∪ hmyL G q δ).card := by
    let g : V → Finset V := fun u => if hu : u ∈ Rest then F_fn u hu else ∅
    refine Finset.card_le_card_of_injOn g (fun u hu => by
      change u ∈ Rest at hu
      dsimp only [g]; rw [dite_eq_left hu]; exact hF_mem u hu) (fun u1 hu1 u2 hu2 heq => ?_)
    change u1 ∈ Rest at hu1; change u2 ∈ Rest at hu2
    dsimp only [g] at heq
    rw [dite_eq_left hu1, dite_eq_left hu2] at heq
    by_contra hne
    have h1_deg : G.degree u1 = q := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hu1).1).1).2
    have h2_deg : G.degree u2 = q := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hu2).1).1).2
    have hF_card : (F_fn u1 hu1).card = q + 1 := by
      have hm := hF_mem u1 hu1
      rcases mem_union.mp hm with hm' | hm'
      · have hmF : F_fn u1 hu1 ∈ hmyF G q δ := by
          rcases mem_union.mp hm' with h | h
          · exact (mem_filter.mp h).1
          · exact (mem_sdiff.mp (mem_filter.mp h).1).1
        rcases mem_union.mp hmF with h | h
        · obtain ⟨v, hv, d, _, heq_d⟩ := mem_hmyFI h
          rw [heq_d]; exact (hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d).1
        · obtain ⟨v, hv, d, _, heq_d⟩ := mem_hmyFII h
          rw [heq_d]; exact (hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d).2.1
      · exact ((hmy_claim_5_7 hq_even hq4 hV (by linarith) G hfree hR).2.1 _ hm').1
    have hsub1 : G.neighborFinset u1 ⊆ F_fn u1 hu1 := hF_sub u1 hu1
    have hsub2 : G.neighborFinset u2 ⊆ F_fn u1 hu1 := heq ▸ hF_sub u2 hu2
    have hcu := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      h1_deg, h2_deg, hF_card] at hcu
    have := hfree u1 u2 hne
    omega
  exact_mod_cast hRest_le

/-- HMY Claim 5.19: lower bound on `|Fr ∪ Fh ∪ L|`. -/
lemma hmy_claim_5_19 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ_pos : 0 < δ) (hδq : 2 < δ * (q : ℚ))
    (hq_big : (80 : ℚ) ≤ (1 - ε - 7 * δ) * (q : ℚ) - (2 + 6 / δ))
    (hδ_small : (4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) +
      80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ))) * ((q : ℚ) + ε * (q : ℚ) + 1) + 2 / δ ≤
      (1 - ε) * (q : ℚ) / 2 + 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ))
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ)
    (hR : OneIntersecting q (hmyR G q δ)) :
    2 * ((q : ℚ) ^ 2 - ((hmySq1 G q).card : ℚ)) + (1 - ε) * (q : ℚ) / 2 ≤
      (((hmyFr G q δ ∪ hmyFh G q δ ∪ hmyL G q δ).card : ℚ)) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have h26 : 2 / δ ≤ 6 / δ := by gcongr; norm_num
  have hq_big1 : δ * (q : ℚ) ≤ (1 - ε - 3 * δ) * (q : ℚ) - 2 / δ - 5 := by
    have hM_pos : 0 < (1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ) := by linarith
    have hM1_pos : 0 < (1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ) := by
      have : 0 < 4 * δ * (q : ℚ) := by positivity
      linarith
    have h4dq : 4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hq_ge1 : (1 - ε) * (q : ℚ) / 2 + 1 < (q : ℚ) + ε * (q : ℚ) + 1 := by
        have : 0 < ε * (q : ℚ) := by positivity
        have : 0 < (q : ℚ) := by positivity
        linarith
      have h80_pos : 0 < 80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ)) := by positivity
      have h2d_pos : 0 < 2 / δ := by positivity
      nlinarith
    have h1 : 4 * δ * (q : ℚ) ≤ (1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ) :=
      (div_le_one hM_pos).mp h4dq
    have : 2 / δ + 5 ≤ 1 + 6 / δ + 3 * δ * (q : ℚ) := by
      linarith [hδq, h26]
    linarith
  have hq_big20 : (20 : ℚ) ≤ (1 - ε - 7 * δ) * (q : ℚ) - (2 + 6 / δ) := by linarith
  let SqB := hmySqB G q δ
  let P := hmyP G q δ
  let BadTypeI := hmyBadTypeI G q δ
  let Rest := SqB \ (P ∪ BadTypeI)
  have hP_le := hmy_claim_5_19_P_le hq_even hq4 hV hδ_pos hδq hq_big1 G hfree hmax hfV hB_le hR
  have hBadTypeI_le := hmy_claim_5_19_BadTypeI_le hq_even hq4 hV hδ_pos hδq hq_big1
    (by linarith : (20 : ℚ) ≤ (1 - ε - 7 * δ) * (q : ℚ) - (2 + 6 / δ)) G hfree hmax hfV hB_le hR
  have hRest_q := hmy_claim_5_19_Rest_le hq_even hq4 hV hδ_pos hδq hq_big1 hq_big G hfree hmax
    hfV hB_le hR
  have hSq_le : ((hmySq G q).card : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1 := by
    have hsum : (hmySq G q).card ≤ ∑ v : V, hmyDef G q v := by
      calc (hmySq G q).card
          = ∑ _v ∈ hmySq G q, 1 := by simp
        _ ≤ ∑ v ∈ hmySq G q, hmyDef G q v := Finset.sum_le_sum fun v hv => by
            have := (mem_filter.mp hv).2; simp only [hmyDef]; omega
        _ ≤ ∑ v : V, hmyDef G q v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hq : ((hmySq G q).card : ℚ) ≤ (∑ v : V, hmyDef G q v : ℚ) := by exact_mod_cast hsum
    linarith
  have hSqB_le : (SqB.card : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1 := by
    have : SqB.card ≤ (hmySq G q).card := by
      dsimp only [SqB, hmySqB]; exact Finset.card_le_card Finset.sdiff_subset
    have hq : (SqB.card : ℚ) ≤ ((hmySq G q).card : ℚ) := by exact_mod_cast this
    linarith
  have hSqB_ge : 2 * ((q : ℚ) ^ 2 - ((hmySq1 G q).card : ℚ)) + (1 - ε) * (q : ℚ) + 1 - 2 / δ ≤
      (SqB.card : ℚ) := by
    have hsq_lb := hmy_sq_lower_bound hq_even hq1 hV hε0 hε1 G hfree hmax he
    have hsd := card_sdiff_ge_sub (hmySq G q) (hmyB G q δ)
    have hq_sd : ((hmySq G q).card : ℚ) - ((hmyB G q δ).card : ℚ) ≤ (SqB.card : ℚ) := by
      dsimp only [SqB, hmySqB]
      by_cases hle : (hmyB G q δ).card ≤ (hmySq G q).card
      · exact_mod_cast (by omega : (hmySq G q).card - (hmyB G q δ).card ≤
          (hmySq G q \ hmyB G q δ).card)
      · push Not at hle
        have : ((hmySq G q).card : ℚ) < ((hmyB G q δ).card : ℚ) := by exact_mod_cast hle
        linarith [show (0 : ℚ) ≤ ((hmySq G q \ hmyB G q δ).card : ℚ) by positivity]
    linarith
  have hM_pos : 0 < (1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ) := by linarith
  have hM1_pos : 0 < (1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ) := by
    have : 0 < 4 * δ * (q : ℚ) := by positivity
    linarith
  have hP_q : (P.card : ℚ) ≤
      (4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ))) * (SqB.card : ℚ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hM_pos]; linarith
  have hBad_q : (BadTypeI.card : ℚ) ≤
      (80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ))) * (SqB.card : ℚ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hM1_pos]; linarith
  have hSqB_split : (SqB.card : ℚ) ≤ (Rest.card : ℚ) + (P.card : ℚ) + (BadTypeI.card : ℚ) := by
    have h1 : SqB.card ≤ Rest.card + (P ∪ BadTypeI).card := by
      dsimp only [Rest]
      have := card_sdiff_ge_sub SqB (P ∪ BadTypeI); omega
    have h2 : (P ∪ BadTypeI).card ≤ P.card + BadTypeI.card := Finset.card_union_le P BadTypeI
    exact_mod_cast (by omega : SqB.card ≤ Rest.card + P.card + BadTypeI.card)
  have hcomb : (P.card : ℚ) + (BadTypeI.card : ℚ) ≤
      (4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) +
        80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ))) * ((q : ℚ) + ε * (q : ℚ) + 1) := by
    have hsum_nonneg : 0 ≤ 4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) +
        80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ)) := by positivity
    have hadd : (P.card : ℚ) + (BadTypeI.card : ℚ) ≤
        (4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) +
          80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ))) * (SqB.card : ℚ) := by linarith
    exact hadd.trans (mul_le_mul_of_nonneg_left hSqB_le hsum_nonneg)
  dsimp only [Rest] at hSqB_split
  linarith

/-- HMY Claim 5.20: at least half of the lines in `Fh` are pairwise friendly. -/
lemma hmy_claim_5_20 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (_hδ_pos : 0 < δ) (hδq : 200 ≤ δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ)) :
    ∃ Fh' : Finset (Finset V), Fh' ⊆ hmyFh G q δ ∧
      (hmyFh G q δ).card ≤ 2 * Fh'.card ∧
      (∀ F1 ∈ Fh', ∀ F2 ∈ Fh', F1 ≠ F2 → (F1 ∩ F2).card = 1) := by
  classical
  have hq2 : 2 ≤ q := by omega
  have hδq2 : 2 < δ * (q : ℚ) := by linarith
  -- Partition hmyFh into connected components of hmyGaux
  let compOf : Finset V → Finset (Finset V) := fun L =>
    (hmyFh G q δ).filter fun F => (hmyGaux G q δ).Reachable L F
  let HeavyComps : Finset (Finset (Finset V)) := (hmyFh G q δ).image compOf
  -- Quotient graph H on HeavyComps: C and D are adjacent iff C ≠ D and not friendly
  let H : SimpleGraph (Finset (Finset V)) :=
    { Adj := fun C D => C ∈ HeavyComps ∧ D ∈ HeavyComps ∧ C ≠ D ∧
        ∃ F1 ∈ C, ∃ F2 ∈ D, (F1 ∩ F2).card ≠ 1
      symm := ⟨by
        rintro C D ⟨hC, hD, hne, F1, h1, F2, h2, h12⟩
        exact ⟨hD, hC, hne.symm, F2, h2, F1, h1, by rw [Finset.inter_comm]; exact h12⟩⟩
      loopless := ⟨fun _ ⟨_, _, hne, _⟩ => hne rfl⟩ }
  -- Basic properties of C ∈ HeavyComps
  have hC_prop : ∀ C ∈ HeavyComps,
      C ⊆ hmyFh G q δ ∧ C.Nonempty ∧
      (∀ F1 ∈ C, ∀ F2 ∈ C, (hmyGaux G q δ).Reachable F1 F2) ∧
      (∀ F1 ∈ C, ∀ F2 ∈ C, F1 ≠ F2 → (F1 ∩ F2).card = 1) ∧
      40 ≤ (C ∩ hmyFI G q δ).card ∧
      (200 : ℚ) ≤ ((C ∩ hmyFII G q δ).card : ℚ) := by
    intro C hC
    obtain ⟨L, hLFh, rfl⟩ := mem_image.mp hC
    have hsub : compOf L ⊆ hmyFh G q δ := Finset.filter_subset _ (hmyFh G q δ)
    have hne : (compOf L).Nonempty := ⟨L, mem_filter.mpr ⟨hLFh, SimpleGraph.Reachable.refl L⟩⟩
    have hreach : ∀ F1 ∈ compOf L, ∀ F2 ∈ compOf L, (hmyGaux G q δ).Reachable F1 F2 := by
      intro F1 h1 F2 h2
      exact (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    have hfr : ∀ F1 ∈ compOf L, ∀ F2 ∈ compOf L, F1 ≠ F2 → (F1 ∩ F2).card = 1 := by
      intro F1 h1 F2 h2 hne12
      have hF1 := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1).1).1).1
      exact hmy_claim_5_17 hq_even hq4 hV hδq2 G hfree hR hF1 hF1 (Or.inl rfl)
        (SimpleGraph.Reachable.refl F1) (hreach F1 h1 F2 h2) hne12
    have hLF := (mem_filter.mp hLFh).2
    have hI_sub : (hmyFI G q δ).filter (fun F => (hmyGaux G q δ).Reachable L F) ⊆
        compOf L ∩ hmyFI G q δ := by
      intro F hF
      obtain ⟨hFI, hLrF⟩ := mem_filter.mp hF
      have hFr : F ∉ hmyFr G q δ := fun hr => by
        obtain ⟨_, F0, hF0, h0⟩ := mem_filter.mp hr
        exact (mem_sdiff.mp (mem_filter.mp hLFh).1).2
          (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hLFh).1).1, F0, hF0,
            h0.trans hLrF.symm⟩)
      have hF_Fh : F ∈ hmyFh G q δ := by
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hFI, hFr⟩, ?_, ?_⟩
        · convert hLF.1 using 2; ext X; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun h => hLrF.trans h, fun h => hLrF.symm.trans h⟩
        · convert hLF.2 using 3; ext X; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun h => hLrF.trans h, fun h => hLrF.symm.trans h⟩
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hF_Fh, hLrF⟩, hFI⟩
    have hII_sub : (hmyFII G q δ).filter (fun F => (hmyGaux G q δ).Reachable L F) ⊆
        compOf L ∩ hmyFII G q δ := by
      intro F hF
      obtain ⟨hFII, hLrF⟩ := mem_filter.mp hF
      have hFr : F ∉ hmyFr G q δ := fun hr => by
        obtain ⟨_, F0, hF0, h0⟩ := mem_filter.mp hr
        exact (mem_sdiff.mp (mem_filter.mp hLFh).1).2
          (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hLFh).1).1, F0, hF0,
            h0.trans hLrF.symm⟩)
      have hF_Fh : F ∈ hmyFh G q δ := by
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ hFII, hFr⟩, ?_, ?_⟩
        · convert hLF.1 using 2; ext X; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun h => hLrF.trans h, fun h => hLrF.symm.trans h⟩
        · convert hLF.2 using 3; ext X; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun h => hLrF.trans h, fun h => hLrF.symm.trans h⟩
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hF_Fh, hLrF⟩, hFII⟩
    have hI_card := Finset.card_le_card hI_sub
    have hII_card : (((hmyFII G q δ).filter fun F => (hmyGaux G q δ).Reachable L F).card : ℚ) ≤
        ((compOf L ∩ hmyFII G q δ).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hII_sub
    exact ⟨hsub, hne, hreach, hfr, le_trans hLF.1 hI_card, by linarith⟩
  -- For F ∈ hmyFI, extract unique u_F; for F ∈ hmyFII, extract u_F and s_F
  have hex_uI : ∀ F ∈ hmyFI G q δ, ∃ u : V, F = insert u (G.neighborFinset u) ∧
      G.degree u = q := by
    intro F hF
    obtain ⟨v, hv, d, _, rfl⟩ := mem_hmyFI hF
    exact ⟨d.v1, rfl, (mem_filter.mp (mem_inter.mp d.hv1_mem).2).2⟩
  choose uI huI_eq huI_deg using hex_uI
  have huI_inj : ∀ F1 (h1 : F1 ∈ hmyFI G q δ) F2 (h2 : F2 ∈ hmyFI G q δ),
      uI F1 h1 = uI F2 h2 → F1 = F2 := by
    intro F1 h1 F2 h2 heq
    rw [huI_eq F1 h1, huI_eq F2 h2, heq]
  have hex_II : ∀ F ∈ hmyFII G q δ, ∃ u s : V, F = insert s (G.neighborFinset u) ∧
      G.degree u = q ∧ s ∉ G.neighborFinset u := by
    intro F hF
    obtain ⟨v, hv, d, _, rfl⟩ := mem_hmyFII hF
    exact ⟨d.v2, d.vstar, rfl, (mem_filter.mp (mem_inter.mp d.hv2_mem).2).2,
      d.hvstar_nNu d.v2 (mem_inter.mp d.hv2_mem).1⟩
  choose uII sII hII_eq huII_deg hsII_nN using hex_II
  -- If H.Adj C D, then every F ∈ D ∩ FI and L ∈ C ∩ FII satisfy (F ∩ L).card = 2
  have hCaseB : ∀ {C D : Finset (Finset V)}, H.Adj C D →
      ∀ F (hF : F ∈ hmyFI G q δ), F ∈ D →
      ∀ L (hL : L ∈ hmyFII G q δ), L ∈ C →
      (F ∩ L).card = 2 := by
    intro C D ⟨hC, hD, hCD, F0, hF0, L0, hL0, h0_ne1⟩ F hFI hFD L hFII hLC
    have hC_p := hC_prop C hC
    have hD_p := hC_prop D hD
    have hne_all : ∀ A ∈ C, ∀ B ∈ D, A ≠ B ∧ (A ∩ B).card ≠ 1 := by
      intro A hA B hB
      have hAB_ne : A ≠ B := fun h => by
        subst h
        have : C = D := by
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hD
          dsimp only [compOf] at hA hB ⊢
          ext X; simp only [mem_filter]
          exact and_congr_right fun _ =>
            ⟨fun h => (mem_filter.mp hB).2.trans ((mem_filter.mp hA).2.symm.trans h),
             fun h => (mem_filter.mp hA).2.trans ((mem_filter.mp hB).2.symm.trans h)⟩
        exact hCD this
      refine ⟨hAB_ne, fun h1 => h0_ne1 ?_⟩
      have hA_F := (mem_sdiff.mp (mem_filter.mp (hC_p.1 hA)).1).1
      have hB_F := (mem_sdiff.mp (mem_filter.mp (hD_p.1 hB)).1).1
      have hF0_ne_L0 : F0 ≠ L0 := fun h => by
        subst h
        have : C = D := by
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hD
          dsimp only [compOf] at hF0 hL0 ⊢
          ext X; simp only [mem_filter]
          exact and_congr_right fun _ =>
            ⟨fun h => (mem_filter.mp hL0).2.trans ((mem_filter.mp hF0).2.symm.trans h),
             fun h => (mem_filter.mp hF0).2.trans ((mem_filter.mp hL0).2.symm.trans h)⟩
        exact hCD this
      exact hmy_claim_5_17 hq_even hq4 hV hδq2 G hfree hR hA_F hB_F (Or.inr h1)
        (hC_p.2.2.1 A hA F0 hF0) (hD_p.2.2.1 B hB L0 hL0) hF0_ne_L0
    -- Helper: if A ∈ D ∩ FI and (X, Z) is an edge in C, |A ∩ X| + |A ∩ Z| = 2
    have hflip : ∀ A ∈ D, A ∈ hmyFI G q δ → ∀ X ∈ C, ∀ Z ∈ C, (hmyGaux G q δ).Adj X Z →
        (A ∩ X).card + (A ∩ Z).card = 2 := by
      intro A hA hAI X hX Z hZ hXZ
      have hA_F : A ∈ hmyF G q δ := (mem_sdiff.mp (mem_filter.mp (hD_p.1 hA)).1).1
      obtain ⟨B, hAB⟩ := hmyF_has_adj hq_even hq2 hV hδq2 G hfree hR hA_F
      have hB_D : B ∈ D := by
        obtain ⟨d0, hd0, rfl⟩ := mem_image.mp hD
        dsimp only [compOf] at hA ⊢
        refine mem_filter.mpr ⟨?_, (mem_filter.mp hA).2.trans (SimpleGraph.Adj.reachable hAB)⟩
        have hB_F : B ∈ hmyF G q δ := by
          rcases hAB with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact mem_union_right _ (hmyFII_mem ⟨v, hv, dv, hdv, rfl⟩)
          · exact mem_union_left _ (hmyFI_mem ⟨v, hv, dv, hdv, rfl⟩)
        have hA_Fh := hD_p.1 hA
        have hA_nFr := (mem_sdiff.mp (mem_filter.mp hA_Fh).1).2
        have hB_nFr : B ∉ hmyFr G q δ := fun hr => by
          obtain ⟨_, F0, hF0, hr0⟩ := mem_filter.mp hr
          exact hA_nFr (mem_filter.mpr ⟨hA_F, F0, hF0,
            hr0.trans (SimpleGraph.Adj.reachable hAB.symm)⟩)
        have hLF := (mem_filter.mp hA_Fh).2
        have hAB_r := SimpleGraph.Adj.reachable hAB
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hB_F, hB_nFr⟩, ?_, ?_⟩
        · convert hLF.1 using 2; ext W; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun hr => hAB_r.trans hr,
            fun hr => hAB_r.symm.trans hr⟩
        · convert hLF.2 using 3; ext W; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun hr => hAB_r.trans hr,
            fun hr => hAB_r.symm.trans hr⟩
      obtain ⟨_, v, hv, dv, hdv, hAB'⟩ := hAB
      obtain ⟨_, w, hw, dw, hdw, hXZ'⟩ := hXZ
      have hA_eq : A = dv.LvI := by
        rcases hAB' with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · obtain ⟨v1, _, d1, _, e1⟩ := mem_hmyFI hAI
          exact absurd e1.symm (hmy_LvI_ne_LvII hq4 G hfree d1 dv)
      have hneI : dv.LvI ≠ dw.LvI := by
        rcases hAB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hXZ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hne_all _ hX _ hA).1.symm
        · exact (hne_all _ hZ _ hA).1.symm
        · exact (hne_all _ hX _ hB_D).1.symm
        · exact (hne_all _ hZ _ hB_D).1.symm
      have hneII : dv.LvII ≠ dw.LvII := by
        rcases hAB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hXZ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hne_all _ hZ _ hB_D).1.symm
        · exact (hne_all _ hX _ hB_D).1.symm
        · exact (hne_all _ hZ _ hA).1.symm
        · exact (hne_all _ hX _ hA).1.symm
      have h516 := hmy_claim_5_16 hq_even hq4 hV hδq2 G hfree hR hv dv hdv hw dw hdw hneI hneII
      rcases h516 with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · exfalso
        rcases hAB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hXZ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hne_all _ hX _ hA).2 (by rw [Finset.inter_comm]; exact ha)
        · exact (hne_all _ hZ _ hA).2 (by rw [Finset.inter_comm]; exact ha)
        · exact (hne_all _ hX _ hB_D).2 (by rw [Finset.inter_comm]; exact ha)
        · exact (hne_all _ hZ _ hB_D).2 (by rw [Finset.inter_comm]; exact ha)
      · rw [hA_eq]; rcases hXZ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rw [hA_eq]; rcases hXZ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rw [hA_eq]; rcases hXZ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    -- Symmetrically, if X ∈ C ∩ FI and (A, B) is an edge in D, |A ∩ X| + |B ∩ X| = 2
    have hflip_D : ∀ X ∈ C, X ∈ hmyFI G q δ → ∀ A ∈ D, ∀ B ∈ D, (hmyGaux G q δ).Adj A B →
        (A ∩ X).card + (B ∩ X).card = 2 := by
      intro X hX hXI A hA B hB hAB
      have hX_F : X ∈ hmyF G q δ := (mem_sdiff.mp (mem_filter.mp (hC_p.1 hX)).1).1
      obtain ⟨Z, hXZ⟩ := hmyF_has_adj hq_even hq2 hV hδq2 G hfree hR hX_F
      have hZ_C : Z ∈ C := by
        obtain ⟨d0, hd0, rfl⟩ := mem_image.mp hC
        dsimp only [compOf] at hX ⊢
        refine mem_filter.mpr ⟨?_, (mem_filter.mp hX).2.trans (SimpleGraph.Adj.reachable hXZ)⟩
        have hZ_F : Z ∈ hmyF G q δ := by
          rcases hXZ with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact mem_union_right _ (hmyFII_mem ⟨v, hv, dv, hdv, rfl⟩)
          · exact mem_union_left _ (hmyFI_mem ⟨v, hv, dv, hdv, rfl⟩)
        have hX_Fh := hC_p.1 hX
        have hX_nFr := (mem_sdiff.mp (mem_filter.mp hX_Fh).1).2
        have hZ_nFr : Z ∉ hmyFr G q δ := fun hr => by
          obtain ⟨_, F0, hF0, hr0⟩ := mem_filter.mp hr
          exact hX_nFr (mem_filter.mpr ⟨hX_F, F0, hF0,
            hr0.trans (SimpleGraph.Adj.reachable hXZ.symm)⟩)
        have hLF := (mem_filter.mp hX_Fh).2
        have hXZ_r := SimpleGraph.Adj.reachable hXZ
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hZ_F, hZ_nFr⟩, ?_, ?_⟩
        · convert hLF.1 using 2; ext W; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun hr => hXZ_r.trans hr,
            fun hr => hXZ_r.symm.trans hr⟩
        · convert hLF.2 using 3; ext W; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun hr => hXZ_r.trans hr,
            fun hr => hXZ_r.symm.trans hr⟩
      obtain ⟨_, v, hv, dv, hdv, hAB'⟩ := hAB
      obtain ⟨_, w, hw, dw, hdw, hXZ'⟩ := hXZ
      have hX_eq : X = dw.LvI := by
        rcases hXZ' with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · obtain ⟨v1, _, d1, _, e1⟩ := mem_hmyFI hXI
          exact absurd e1.symm (hmy_LvI_ne_LvII hq4 G hfree d1 dw)
      have hneI : dv.LvI ≠ dw.LvI := by
        rcases hAB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hXZ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hne_all _ hX _ hA).1.symm
        · exact (hne_all _ hZ_C _ hA).1.symm
        · exact (hne_all _ hX _ hB).1.symm
        · exact (hne_all _ hZ_C _ hB).1.symm
      have hneII : dv.LvII ≠ dw.LvII := by
        rcases hAB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hXZ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hne_all _ hZ_C _ hB).1.symm
        · exact (hne_all _ hX _ hB).1.symm
        · exact (hne_all _ hZ_C _ hA).1.symm
        · exact (hne_all _ hX _ hA).1.symm
      have h516 := hmy_claim_5_16 hq_even hq4 hV hδq2 G hfree hR hv dv hdv hw dw hdw hneI hneII
      rcases h516 with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · exfalso
        rcases hAB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hXZ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hne_all _ hX _ hA).2 (by rw [Finset.inter_comm]; exact ha)
        · exact (hne_all _ hZ_C _ hA).2 (by rw [Finset.inter_comm]; exact ha)
        · exact (hne_all _ hX _ hB).2 (by rw [Finset.inter_comm]; exact ha)
        · exact (hne_all _ hZ_C _ hB).2 (by rw [Finset.inter_comm]; exact ha)
      · rw [hX_eq]; rcases hAB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rw [hX_eq]; rcases hAB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rw [hX_eq]; rcases hAB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    -- Now prove (F ∩ L).card = 2 by ruling out (F ∩ L).card = 0 (which would give Case A -> C4!)
    -- Actually (F ∩ L).card is 0 or 2 (by h516 on any edges incident to F and L)
    have hFL_02 : (F ∩ L).card = 0 ∨ (F ∩ L).card = 2 := by
      have hF_Fh : F ∈ hmyF G q δ := (mem_sdiff.mp (mem_filter.mp (hD_p.1 hFD)).1).1
      obtain ⟨F', hFF'⟩ := hmyF_has_adj hq_even hq2 hV hδq2 G hfree hR hF_Fh
      have hF'_D : F' ∈ D := by
        obtain ⟨d0, _, rfl⟩ := mem_image.mp hD
        dsimp only [compOf] at hFD ⊢
        refine mem_filter.mpr ⟨?_, (mem_filter.mp hFD).2.trans (SimpleGraph.Adj.reachable hFF')⟩
        have hF'_F : F' ∈ hmyF G q δ := by
          rcases hFF' with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact mem_union_right _ (hmyFII_mem ⟨v, hv, dv, hdv, rfl⟩)
          · exact mem_union_left _ (hmyFI_mem ⟨v, hv, dv, hdv, rfl⟩)
        have hF_nFr := (mem_sdiff.mp (mem_filter.mp (hD_p.1 hFD)).1).2
        have hF'_nFr : F' ∉ hmyFr G q δ := fun hr => by
          obtain ⟨_, F0', hF0', hr0⟩ := mem_filter.mp hr
          exact hF_nFr (mem_filter.mpr ⟨hF_Fh, F0', hF0',
            hr0.trans (SimpleGraph.Adj.reachable hFF'.symm)⟩)
        have hLF := (mem_filter.mp (hD_p.1 hFD)).2
        have hFF'_r := SimpleGraph.Adj.reachable hFF'
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hF'_F, hF'_nFr⟩, ?_, ?_⟩
        · convert hLF.1 using 2; ext W; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun hr => hFF'_r.trans hr,
            fun hr => hFF'_r.symm.trans hr⟩
        · convert hLF.2 using 3; ext W; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun hr => hFF'_r.trans hr,
            fun hr => hFF'_r.symm.trans hr⟩
      have hL_Fh : L ∈ hmyF G q δ := (mem_sdiff.mp (mem_filter.mp (hC_p.1 hLC)).1).1
      obtain ⟨L', hLL'⟩ := hmyF_has_adj hq_even hq2 hV hδq2 G hfree hR hL_Fh
      have hL'_C : L' ∈ C := by
        obtain ⟨d0, _, rfl⟩ := mem_image.mp hC
        dsimp only [compOf] at hLC ⊢
        refine mem_filter.mpr ⟨?_, (mem_filter.mp hLC).2.trans (SimpleGraph.Adj.reachable hLL')⟩
        have hL'_F : L' ∈ hmyF G q δ := by
          rcases hLL' with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact mem_union_right _ (hmyFII_mem ⟨v, hv, dv, hdv, rfl⟩)
          · exact mem_union_left _ (hmyFI_mem ⟨v, hv, dv, hdv, rfl⟩)
        have hL_nFr := (mem_sdiff.mp (mem_filter.mp (hC_p.1 hLC)).1).2
        have hL'_nFr : L' ∉ hmyFr G q δ := fun hr => by
          obtain ⟨_, F0', hF0', hr0⟩ := mem_filter.mp hr
          exact hL_nFr (mem_filter.mpr ⟨hL_Fh, F0', hF0',
            hr0.trans (SimpleGraph.Adj.reachable hLL'.symm)⟩)
        have hLF := (mem_filter.mp (hC_p.1 hLC)).2
        have hLL'_r := SimpleGraph.Adj.reachable hLL'
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hL'_F, hL'_nFr⟩, ?_, ?_⟩
        · convert hLF.1 using 2; ext W; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun hr => hLL'_r.trans hr,
            fun hr => hLL'_r.symm.trans hr⟩
        · convert hLF.2 using 3; ext W; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun hr => hLL'_r.trans hr,
            fun hr => hLL'_r.symm.trans hr⟩
      obtain ⟨_, v, hv, dv, hdv, hFF''⟩ := hFF'
      obtain ⟨_, w, hw, dw, hdw, hLL''⟩ := hLL'
      have hF_eq : F = dv.LvI := by
        rcases hFF'' with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · obtain ⟨v1, _, d1, _, e1⟩ := mem_hmyFI hFI
          exact absurd e1.symm (hmy_LvI_ne_LvII hq4 G hfree d1 dv)
      have hL_eq : L = dw.LvII := by
        rcases hLL'' with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · obtain ⟨v2, _, d2, _, e2⟩ := mem_hmyFII hFII
          exact absurd e2 (hmy_LvI_ne_LvII hq4 G hfree dw d2)
        · rfl
      have hneI : dv.LvI ≠ dw.LvI := by
        rcases hFF'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hLL'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hne_all _ hLC _ hFD).1.symm
        · exact (hne_all _ hL'_C _ hFD).1.symm
        · exact (hne_all _ hLC _ hF'_D).1.symm
        · exact (hne_all _ hL'_C _ hF'_D).1.symm
      have hneII : dv.LvII ≠ dw.LvII := by
        rcases hFF'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hLL'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hne_all _ hL'_C _ hF'_D).1.symm
        · exact (hne_all _ hLC _ hF'_D).1.symm
        · exact (hne_all _ hL'_C _ hFD).1.symm
        · exact (hne_all _ hLC _ hFD).1.symm
      have h516 := hmy_claim_5_16 hq_even hq4 hV hδq2 G hfree hR hv dv hdv hw dw hdw hneI hneII
      rcases h516 with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · exfalso
        rcases hFF'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hLL'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hne_all _ hLC _ hFD).2 (by rw [Finset.inter_comm]; exact ha)
        · exact (hne_all _ hL'_C _ hFD).2 (by rw [Finset.inter_comm]; exact ha)
        · exact (hne_all _ hLC _ hF'_D).2 (by rw [Finset.inter_comm]; exact ha)
        · exact (hne_all _ hL'_C _ hF'_D).2 (by rw [Finset.inter_comm]; exact ha)
      · left; rw [hF_eq, hL_eq]; exact hb
      · right; rw [hF_eq, hL_eq]; exact hb
      · right; rw [hF_eq, hL_eq]; exact hb
    rcases hFL_02 with h0 | h2
    · exfalso
      -- Since (F ∩ L).card = 0, for any neighbor X of L in C (X ∈ C ∩ FI), (F ∩ X).card = 2!
      have hL_Fh : L ∈ hmyF G q δ := (mem_sdiff.mp (mem_filter.mp (hC_p.1 hLC)).1).1
      obtain ⟨X0, hLX0⟩ := hmyF_has_adj hq_even hq2 hV hδq2 G hfree hR hL_Fh
      have hX0_C : X0 ∈ C := by
        obtain ⟨d0, _, rfl⟩ := mem_image.mp hC
        dsimp only [compOf] at hLC ⊢
        refine mem_filter.mpr ⟨?_, (mem_filter.mp hLC).2.trans (SimpleGraph.Adj.reachable hLX0)⟩
        have hX0_F : X0 ∈ hmyF G q δ := by
          rcases hLX0 with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact mem_union_right _ (hmyFII_mem ⟨v, hv, dv, hdv, rfl⟩)
          · exact mem_union_left _ (hmyFI_mem ⟨v, hv, dv, hdv, rfl⟩)
        have hL_nFr := (mem_sdiff.mp (mem_filter.mp (hC_p.1 hLC)).1).2
        have hX0_nFr : X0 ∉ hmyFr G q δ := fun hr => by
          obtain ⟨_, F0', hF0', hr0⟩ := mem_filter.mp hr
          exact hL_nFr (mem_filter.mpr ⟨hL_Fh, F0', hF0',
            hr0.trans (SimpleGraph.Adj.reachable hLX0.symm)⟩)
        have hLF := (mem_filter.mp (hC_p.1 hLC)).2
        have hLX0_r := SimpleGraph.Adj.reachable hLX0
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hX0_F, hX0_nFr⟩, ?_, ?_⟩
        · convert hLF.1 using 2; ext W; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun hr => hLX0_r.trans hr,
            fun hr => hLX0_r.symm.trans hr⟩
        · convert hLF.2 using 3; ext W; simp only [mem_filter]
          exact and_congr_right fun _ => ⟨fun hr => hLX0_r.trans hr,
            fun hr => hLX0_r.symm.trans hr⟩
      have hFX0 : (F ∩ X0).card = 2 := by
        have := hflip F hFD hFI L hLC X0 hX0_C hLX0; omega
      have hX0_FI : X0 ∈ hmyFI G q δ := by
        rcases hLX0 with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exfalso
          obtain ⟨v2, _, d2, _, e2⟩ := mem_hmyFII hFII
          exact hmy_LvI_ne_LvII hq4 G hfree dv d2 e2
        · exact hmyFI_mem ⟨v, hv, dv, hdv, rfl⟩
      -- By walk induction on C: every Z ∈ C ∩ FI has (F ∩ Z).card = 2
      have hC_all : ∀ Z ∈ C, (Z ∈ hmyFI G q δ → (F ∩ Z).card = 2) ∧
          (Z ∈ hmyFII G q δ → (F ∩ Z).card = 0) := by
        intro Z hZ
        have hr := hC_p.2.2.1 X0 hX0_C Z hZ
        obtain ⟨w⟩ := hr
        let rec goC {A B : Finset V} (w : (hmyGaux G q δ).Walk A B) (hA0 : A ∈ C)
            (hA0_p : (A ∈ hmyFI G q δ → (F ∩ A).card = 2) ∧
              (A ∈ hmyFII G q δ → (F ∩ A).card = 0)) :
            (B ∈ hmyFI G q δ → (F ∩ B).card = 2) ∧ (B ∈ hmyFII G q δ → (F ∩ B).card = 0) :=
          match w with
          | .nil => hA0_p
          | .cons (v := A1) hadj w' => by
            have hA1 : A1 ∈ C := by
              obtain ⟨d0, _, rfl⟩ := mem_image.mp hC
              dsimp only [compOf] at hA0 ⊢
              refine mem_filter.mpr ⟨?_,
                  (mem_filter.mp hA0).2.trans (SimpleGraph.Adj.reachable hadj)⟩
              have hA1_F : A1 ∈ hmyF G q δ := by
                rcases hadj with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact mem_union_right _ (hmyFII_mem ⟨v, hv, dv, hdv, rfl⟩)
                · exact mem_union_left _ (hmyFI_mem ⟨v, hv, dv, hdv, rfl⟩)
              have hA0_nFr := (mem_sdiff.mp (mem_filter.mp (hC_p.1 hA0)).1).2
              have hA1_nFr : A1 ∉ hmyFr G q δ := fun hr => by
                obtain ⟨_, F0', hF0', hr0⟩ := mem_filter.mp hr
                exact hA0_nFr (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (hC_p.1 hA0)).1).1,
                  F0', hF0', hr0.trans (SimpleGraph.Adj.reachable hadj.symm)⟩)
              have hLF := (mem_filter.mp (hC_p.1 hA0)).2
              have hr_A := SimpleGraph.Adj.reachable hadj
              refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hA1_F, hA1_nFr⟩, ?_, ?_⟩
              · convert hLF.1 using 2; ext W; simp only [mem_filter]
                exact and_congr_right fun _ => ⟨fun hr => hr_A.trans hr,
                    fun hr => hr_A.symm.trans hr⟩
              · convert hLF.2 using 3; ext W; simp only [mem_filter]
                exact and_congr_right fun _ => ⟨fun hr => hr_A.trans hr,
                    fun hr => hr_A.symm.trans hr⟩
            have hfl := hflip F hFD hFI A hA0 A1 hA1 hadj
            refine goC w' hA1 ⟨fun hA1_I => ?_, fun hA1_II => ?_⟩
            · rcases hadj with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · obtain ⟨v1, _, d1, _, e1⟩ := mem_hmyFI hA1_I
                exact absurd e1.symm (hmy_LvI_ne_LvII hq4 G hfree d1 dv)
              · have hA0_II : dv.LvII ∈ hmyFII G q δ := hmyFII_mem ⟨v, hv, dv, hdv, rfl⟩
                have := hA0_p.2 hA0_II; omega
            · rcases hadj with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · have hA0_I : dv.LvI ∈ hmyFI G q δ := hmyFI_mem ⟨v, hv, dv, hdv, rfl⟩
                have := hA0_p.1 hA0_I; omega
              · obtain ⟨v2, _, d2, _, e2⟩ := mem_hmyFII hA1_II
                exact absurd e2 (hmy_LvI_ne_LvII hq4 G hfree dv d2)
        exact goC w hX0_C ⟨fun _ => hFX0, fun hX0_II => by
          obtain ⟨v1, _, d1, _, e1⟩ := mem_hmyFI hX0_FI
          obtain ⟨v2, _, d2, _, e2⟩ := mem_hmyFII hX0_II
          exact absurd (e1.symm.trans e2) (hmy_LvI_ne_LvII hq4 G hfree d1 d2)⟩
      -- Symmetrically, for any Z ∈ C ∩ FI and any A ∈ D ∩ FI, (A ∩ Z).card = 2!
      have hCD_all : ∀ Z ∈ C, Z ∈ hmyFI G q δ → ∀ A ∈ D, A ∈ hmyFI G q δ → (A ∩ Z).card = 2 := by
        intro Z hZ hZI A hA hAI
        have hFZ := (hC_all Z hZ).1 hZI
        have hr := hD_p.2.2.1 F hFD A hA
        obtain ⟨w⟩ := hr
        let rec goD {B E : Finset V} (w : (hmyGaux G q δ).Walk B E) (hB0 : B ∈ D)
            (hB0_p : (B ∈ hmyFI G q δ → (B ∩ Z).card = 2) ∧
              (B ∈ hmyFII G q δ → (B ∩ Z).card = 0)) :
            (E ∈ hmyFI G q δ → (E ∩ Z).card = 2) ∧ (E ∈ hmyFII G q δ → (E ∩ Z).card = 0) :=
          match w with
          | .nil => hB0_p
          | .cons (v := B1) hadj w' => by
            have hB1 : B1 ∈ D := by
              obtain ⟨d0, _, rfl⟩ := mem_image.mp hD
              dsimp only [compOf] at hB0 ⊢
              refine mem_filter.mpr ⟨?_,
                  (mem_filter.mp hB0).2.trans (SimpleGraph.Adj.reachable hadj)⟩
              have hB1_F : B1 ∈ hmyF G q δ := by
                rcases hadj with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact mem_union_right _ (hmyFII_mem ⟨v, hv, dv, hdv, rfl⟩)
                · exact mem_union_left _ (hmyFI_mem ⟨v, hv, dv, hdv, rfl⟩)
              have hB0_nFr := (mem_sdiff.mp (mem_filter.mp (hD_p.1 hB0)).1).2
              have hB1_nFr : B1 ∉ hmyFr G q δ := fun hr => by
                obtain ⟨_, F0', hF0', hr0⟩ := mem_filter.mp hr
                exact hB0_nFr (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (hD_p.1 hB0)).1).1,
                  F0', hF0', hr0.trans (SimpleGraph.Adj.reachable hadj.symm)⟩)
              have hLF := (mem_filter.mp (hD_p.1 hB0)).2
              have hr_B := SimpleGraph.Adj.reachable hadj
              refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hB1_F, hB1_nFr⟩, ?_, ?_⟩
              · convert hLF.1 using 2; ext W; simp only [mem_filter]
                exact and_congr_right fun _ => ⟨fun hr => hr_B.trans hr,
                    fun hr => hr_B.symm.trans hr⟩
              · convert hLF.2 using 3; ext W; simp only [mem_filter]
                exact and_congr_right fun _ => ⟨fun hr => hr_B.trans hr,
                    fun hr => hr_B.symm.trans hr⟩
            have hfl := hflip_D Z hZ hZI B hB0 B1 hB1 hadj
            refine goD w' hB1 ⟨fun hB1_I => ?_, fun hB1_II => ?_⟩
            · rcases hadj with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · obtain ⟨v1, _, d1, _, e1⟩ := mem_hmyFI hB1_I
                exact absurd e1.symm (hmy_LvI_ne_LvII hq4 G hfree d1 dv)
              · have hB0_II : dv.LvII ∈ hmyFII G q δ := hmyFII_mem ⟨v, hv, dv, hdv, rfl⟩
                have := hB0_p.2 hB0_II; omega
            · rcases hadj with ⟨_, v, hv, dv, hdv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · have hB0_I : dv.LvI ∈ hmyFI G q δ := hmyFI_mem ⟨v, hv, dv, hdv, rfl⟩
                have := hB0_p.1 hB0_I; omega
              · obtain ⟨v2, _, d2, _, e2⟩ := mem_hmyFII hB1_II
                exact absurd e2 (hmy_LvI_ne_LvII hq4 G hfree dv d2)
        exact (goD w hFD ⟨fun _ => hFZ, fun hFII' => by
          obtain ⟨v1, _, d1, _, e1⟩ := mem_hmyFI hFI
          obtain ⟨v2, _, d2, _, e2⟩ := mem_hmyFII hFII'
          exact absurd (e1.symm.trans e2) (hmy_LvI_ne_LvII hq4 G hfree d1 d2)⟩).1 hAI
      -- Pick 2 distinct in C ∩ FI and 2 distinct in D ∩ FI -> C4!
      have hC_1 : 1 < (C ∩ hmyFI G q δ).card := by have := hC_p.2.2.2.2.1; omega
      have hD_1 : 1 < (D ∩ hmyFI G q δ).card := by have := hD_p.2.2.2.2.1; omega
      obtain ⟨Z1, hZ1, Z2, hZ2, hZ12⟩ := Finset.one_lt_card.mp hC_1
      obtain ⟨A1, hA1, A2, hA2, hA12⟩ := Finset.one_lt_card.mp hD_1
      have hadj_u : ∀ Z (hZ : Z ∈ hmyFI G q δ), Z ∈ C → ∀ A (hA : A ∈ hmyFI G q δ), A ∈ D →
          G.Adj (uI A hA) (uI Z hZ) := by
        intro Z hZI hZC A hAI hAD
        have h2 := hCD_all Z hZC hZI A hAD hAI
        have hne_AZ : A ≠ Z := (hne_all Z hZC A hAD).1.symm
        have hne_u : uI A hAI ≠ uI Z hZI := fun h => hne_AZ (huI_inj A hAI Z hZI h)
        by_contra hnadj
        have hsub : A ∩ Z ⊆ G.neighborFinset (uI A hAI) ∩ G.neighborFinset (uI Z hZI) := by
          intro x hx
          have hxA := (mem_inter.mp hx).1; have hxZ := (mem_inter.mp hx).2
          rw [huI_eq A hAI] at hxA; rw [huI_eq Z hZI] at hxZ
          rcases mem_insert.mp hxA with rfl | hxA'
          · rcases mem_insert.mp hxZ with h | hxZ'
            · exact absurd h hne_u
            · exact absurd ((mem_neighborFinset _ _ _).mp hxZ').symm hnadj
          · rcases mem_insert.mp hxZ with h | hxZ'
            · exact absurd (h ▸ (mem_neighborFinset _ _ _).mp hxA') hnadj
            · exact mem_inter.mpr ⟨hxA', hxZ'⟩
        have hc := Finset.card_le_card hsub; have := hfree (uI A hAI) (uI Z hZI) hne_u; omega
      have huA12 : uI A1 (mem_inter.mp hA1).2 ≠ uI A2 (mem_inter.mp hA2).2 := fun h =>
        hA12 (huI_inj A1 (mem_inter.mp hA1).2 A2 (mem_inter.mp hA2).2 h)
      have huZ12 : uI Z1 (mem_inter.mp hZ1).2 ≠ uI Z2 (mem_inter.mp hZ2).2 := fun h =>
        hZ12 (huI_inj Z1 (mem_inter.mp hZ1).2 Z2 (mem_inter.mp hZ2).2 h)
      have hsub : {uI Z1 (mem_inter.mp hZ1).2, uI Z2 (mem_inter.mp hZ2).2} ⊆
          G.neighborFinset (uI A1 (mem_inter.mp hA1).2) ∩
          G.neighborFinset (uI A2 (mem_inter.mp hA2).2) := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hadj_u Z1 (mem_inter.mp hZ1).2
            (mem_inter.mp hZ1).1 A1 (mem_inter.mp hA1).2 (mem_inter.mp hA1).1),
            (mem_neighborFinset _ _ _).mpr (hadj_u Z1 (mem_inter.mp hZ1).2 (mem_inter.mp hZ1).1
            A2 (mem_inter.mp hA2).2 (mem_inter.mp hA2).1)⟩
        · rw [mem_singleton.mp hz']
          exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hadj_u Z2 (mem_inter.mp hZ2).2
            (mem_inter.mp hZ2).1 A1 (mem_inter.mp hA1).2 (mem_inter.mp hA1).1),
            (mem_neighborFinset _ _ _).mpr (hadj_u Z2 (mem_inter.mp hZ2).2 (mem_inter.mp hZ2).1
            A2 (mem_inter.mp hA2).2 (mem_inter.mp hA2).1)⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair huZ12] at hc
      have := hfree _ _ huA12; omega
    · exact h2
  -- For each C ∈ HeavyComps with a neighbor D in H, find unique wC with f_C(wC) ≥ 0.6 c
  -- and wC adjacent to ≥ 11 of any 20 uI F (F ∈ D ∩ FI)
  let fC : Finset (Finset V) → V → ℕ := fun C w =>
    ((C ∩ hmyFII G q δ).filter fun L => ∃ hL : L ∈ hmyFII G q δ, sII L hL = w).card
  have hAssoc : ∀ C D : Finset (Finset V), H.Adj C D →
      ∃ wC : V, (6 / 10 : ℚ) * ((C ∩ hmyFII G q δ).card : ℚ) ≤ (fC C wC : ℚ) ∧
      ∀ (S : Finset (Finset V)), S ⊆ D ∩ hmyFI G q δ → S.card = 20 →
        11 ≤ (S.filter fun F => ∃ hF : F ∈ hmyFI G q δ, G.Adj wC (uI F hF)).card := by
    intro C D hCD
    have hC := hCD.1; have hD := hCD.2.1
    have hC_p := hC_prop C hC; have hD_p := hC_prop D hD
    let CII := C ∩ hmyFII G q δ
    let DFI := D ∩ hmyFI G q δ
    -- For F ∈ DFI, partition CII into X(F), Y(F), Z(F)
    have hXYZ : ∀ F (hF : F ∈ hmyFI G q δ), F ∈ D → ∀ L (hL : L ∈ hmyFII G q δ), L ∈ C →
        sII L hL = uI F hF ∨ G.Adj (sII L hL) (uI F hF) ∨ G.Adj (uII L hL) (uI F hF) := by
      intro F hF hFD L hL hLC
      have h2 := hCaseB hCD F hF hFD L hL hLC
      have hne_us : uI F hF ≠ uII L hL := by
        intro h
        have hsub : G.neighborFinset (uI F hF) ⊆ F ∩ L := fun z hz =>
          mem_inter.mpr ⟨(huI_eq F hF).symm ▸ mem_insert_of_mem hz,
            (hII_eq L hL).symm ▸ mem_insert_of_mem (h ▸ hz)⟩
        have hc := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, huI_deg F hF] at hc
        omega
      by_cases hs : sII L hL = uI F hF
      · exact Or.inl hs
      · by_cases ha1 : G.Adj (sII L hL) (uI F hF)
        · exact Or.inr (Or.inl ha1)
        · by_cases ha2 : G.Adj (uII L hL) (uI F hF)
          · exact Or.inr (Or.inr ha2)
          · exfalso
            have hsub : F ∩ L ⊆ G.neighborFinset (uI F hF) ∩ G.neighborFinset (uII L hL) := by
              intro z hz
              have hzF := (mem_inter.mp hz).1; have hzL := (mem_inter.mp hz).2
              rw [huI_eq F hF] at hzF; rw [hII_eq L hL] at hzL
              rcases mem_insert.mp hzF with rfl | hzF'
              · rcases mem_insert.mp hzL with h | hzL'
                · exact absurd h.symm hs
                · exact absurd ((mem_neighborFinset _ _ _).mp hzL') ha2
              · rcases mem_insert.mp hzL with h | hzL'
                · rw [← h] at ha1; exact absurd ((mem_neighborFinset _ _ _).mp hzF').symm ha1
                · exact mem_inter.mpr ⟨hzF', hzL'⟩
            have hc := Finset.card_le_card hsub; have := hfree (uI F hF) (uII L hL) hne_us; omega
    -- First show ∃ w0, (c - 12)/6 ≤ fC C w0 using 4 lines in DFI
    have hDFI_40 : 40 ≤ DFI.card := by dsimp only [DFI]; exact hD_p.2.2.2.2.1
    let Xf := fun F => CII.filter fun L => ∃ hL : L ∈ hmyFII G q δ,
      ∃ hF : F ∈ hmyFI G q δ, sII L hL = uI F hF
    let Yf := fun F => CII.filter fun L => ∃ hL : L ∈ hmyFII G q δ,
      ∃ hF : F ∈ hmyFI G q δ, G.Adj (sII L hL) (uI F hF)
    let Zf := fun F => CII.filter fun L => ∃ hL : L ∈ hmyFII G q δ,
      ∃ hF : F ∈ hmyFI G q δ, G.Adj (uII L hL) (uI F hF)
    have huII_inj : ∀ L1 (h1 : L1 ∈ hmyFII G q δ), L1 ∈ C →
        ∀ L2 (h2 : L2 ∈ hmyFII G q δ), L2 ∈ C → uII L1 h1 = uII L2 h2 → L1 = L2 := by
      intro L1 h1 hL1C L2 h2 hL2C heq
      by_contra hne
      have h1_fr := hC_p.2.2.2.1 L1 (mem_inter.mp (mem_inter.mpr ⟨hL1C, h1⟩)).1
        L2 (mem_inter.mp (mem_inter.mpr ⟨hL2C, h2⟩)).1 hne
      have hsub : G.neighborFinset (uII L1 h1) ⊆ L1 ∩ L2 := fun z hz =>
        mem_inter.mpr ⟨(hII_eq L1 h1).symm ▸ mem_insert_of_mem hz,
          (hII_eq L2 h2).symm ▸ mem_insert_of_mem (heq ▸ hz)⟩
      have hc := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree, huII_deg L1 h1] at hc
      omega
    have hinc : ∀ (T : Finset (Finset V)) (g : Finset V → Finset (Finset V)),
        (∀ F ∈ T, g F ⊆ CII) →
        2 * ∑ F ∈ T, (g F).card ≤ 2 * CII.card +
          ∑ F1 ∈ T, ∑ F2 ∈ T.erase F1, (g F1 ∩ g F2).card := by
      intro T g hg
      have hsum1 : ∑ F ∈ T, (g F).card = ∑ L ∈ CII, (T.filter fun F => L ∈ g F).card := by
        have h1 : ∀ F ∈ T, (g F).card = ∑ L ∈ CII, if L ∈ g F then 1 else 0 := by
          intro F hF; rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hg F hF)]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [← Finset.card_filter]
      have hsum2 : ∑ F1 ∈ T, ∑ F2 ∈ T.erase F1, (g F1 ∩ g F2).card =
          ∑ L ∈ CII, (T.filter fun F => L ∈ g F).card *
            ((T.filter fun F => L ∈ g F).card - 1) := by
        have h1 : ∀ F1 ∈ T, ∀ F2 ∈ T.erase F1, (g F1 ∩ g F2).card =
            ∑ L ∈ CII, if L ∈ g F1 ∧ L ∈ g F2 then 1 else 0 := by
          intro F1 hF1 F2 _
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun L _ => L)
            (fun L hL => mem_filter.mpr ⟨hg F1 hF1 (mem_inter.mp hL).1, mem_inter.mp hL⟩)
            (fun _ _ _ _ h => h)
            (fun L hL => ⟨L, mem_inter.mpr (mem_filter.mp hL).2, rfl⟩)
        calc ∑ F1 ∈ T, ∑ F2 ∈ T.erase F1, (g F1 ∩ g F2).card
            = ∑ F1 ∈ T, ∑ F2 ∈ T.erase F1, ∑ L ∈ CII, if L ∈ g F1 ∧ L ∈ g F2 then 1 else 0 :=
              Finset.sum_congr rfl fun F1 h1' => Finset.sum_congr rfl fun F2 h2' =>
                h1 F1 h1' F2 h2'
          _ = ∑ F1 ∈ T, ∑ L ∈ CII, ∑ F2 ∈ T.erase F1,
                if L ∈ g F1 ∧ L ∈ g F2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun F1 _ => Finset.sum_comm
          _ = ∑ L ∈ CII, ∑ F1 ∈ T, ∑ F2 ∈ T.erase F1,
                if L ∈ g F1 ∧ L ∈ g F2 then 1 else 0 := Finset.sum_comm
          _ = ∑ L ∈ CII, (T.filter fun F => L ∈ g F).card *
                ((T.filter fun F => L ∈ g F).card - 1) := by
              refine Finset.sum_congr rfl fun L _ => ?_
              let TL := T.filter fun F => L ∈ g F
              have hinner : ∀ F1 ∈ T,
                  (∑ F2 ∈ T.erase F1, if L ∈ g F1 ∧ L ∈ g F2 then 1 else 0) =
                  if F1 ∈ TL then TL.card - 1 else 0 := by
                intro F1 hF1
                by_cases h1L : L ∈ g F1
                · have hF1_TL : F1 ∈ TL := mem_filter.mpr ⟨hF1, h1L⟩
                  rw [ite_eq_left hF1_TL]
                  have heq : (∑ F2 ∈ T.erase F1, if L ∈ g F1 ∧ L ∈ g F2 then 1 else 0) =
                      ((T.erase F1).filter fun F2 => L ∈ g F2).card := by
                    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun F2 _ => ?_
                    simp [h1L]
                  rw [heq, Finset.filter_erase, Finset.card_erase_of_mem hF1_TL]
                · have hF1_nTL : F1 ∉ TL := fun h => h1L (mem_filter.mp h).2
                  rw [ite_eq_right hF1_nTL]
                  exact Finset.sum_eq_zero fun F2 _ => by simp [h1L]
              have hTL_sub : TL ⊆ T := Finset.filter_subset _ _
              rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
              simp only [TL]
              rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTL_sub,
                Finset.sum_const, smul_eq_mul]
      rw [hsum1, hsum2, Finset.mul_sum]
      have hle : ∑ L ∈ CII, 2 * (T.filter fun F => L ∈ g F).card ≤
          ∑ L ∈ CII, (2 + (T.filter fun F => L ∈ g F).card *
            ((T.filter fun F => L ∈ g F).card - 1)) := by
        refine Finset.sum_le_sum fun L _ => ?_
        set k := (T.filter fun F => L ∈ g F).card
        rcases Nat.lt_trichotomy k 1 with hk | hk | hk
        · omega
        · rw [hk]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
          have hk1 : k - 1 = m + 1 := by omega
          rw [hk1, hm]; nlinarith
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm CII.card 2] at hle
      exact hle
    have hex_w0 : ∃ w0 : V, ((CII.card : ℚ) - 12) / 6 ≤ (fC C w0 : ℚ) := by
      have h4_ex : ∃ S4 : Finset (Finset V), S4 ⊆ DFI ∧ S4.card = 4 :=
        Finset.exists_subset_card_eq (by omega)
      obtain ⟨S4, hS4_sub, hS4_card⟩ := h4_ex
      have hX_disj : (S4 : Set (Finset V)).PairwiseDisjoint Xf := by
        intro F1 hF1 F2 hF2 hne
        refine Finset.disjoint_left.mpr fun L h1 h2 => ?_
        obtain ⟨hL1, hF1', e1⟩ := (mem_filter.mp h1).2
        obtain ⟨hL2, hF2', e2⟩ := (mem_filter.mp h2).2
        exact hne (huI_inj F1 hF1' F2 hF2' (e1.symm.trans e2))
      have hX_sum : ∑ F ∈ S4, (Xf F).card ≤ CII.card := by
        rw [← Finset.card_biUnion hX_disj]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun F _ => Finset.filter_subset _ _)
      -- Each Zf F1 ∩ Zf F2 has card ≤ 2 (actually uII L ∈ N(uI F1) ∩ N(uI F2), and ≤ 2 lines per
      -- u!)
      -- Actually let's bound |Zf F1 ∩ Zf F2| ≤ 2 using the fact that each u ∈ Sq has ≤ 2 lines in
      -- FII?
      -- Wait: we only proved ≤ 2 lines in FII per u ∈ Sq \ B under hmy_claim_5_15! Here we don't
      -- have hq_big20!
      -- Even simpler: in hmy_claim_5_20, we CAN prove ≤ 2? Wait: why not just notice that if L1,
      -- L2, L3 ∈ CII have the same uII,
      -- wait: CII has sII L ∈ V. For L ∈ Zf F1 ∩ Zf F2, uII L ∈ N(uI F1) ∩ N(uI F2), so ALL L ∈ Zf
      -- F1 ∩ Zf F2 have the SAME uII L!
      -- Could there be ≥ 3 lines L ∈ CII with the same uII L = u?
      -- Wait: if L1, L2 ∈ Zf F1 ∩ Zf F2 have the same uII = u, then |L1 ∩ L2| ≥ q (since N(u) ⊆ L1
      -- ∩ L2)!
      -- AND L1, L2 ∈ C ⊆ hmyFh!! By hC_p.2.2.2.1, ANY two distinct L1, L2 ∈ C satisfy |L1 ∩ L2| =
      -- 1!!
      -- Since q ≥ 4 > 1, L1 = L2!!
      -- SO uII IS INJECTIVE ON C!! Which means |Zf F1 ∩ Zf F2| ≤ 1 AFTER ALL!!
        -- Removed inner huII_inj and hinc (now hoisted above hex_w0)
      have hZ_inter : ∀ F1 ∈ S4, ∀ F2 ∈ S4, F1 ≠ F2 → (Zf F1 ∩ Zf F2).card ≤ 1 := by
        intro F1 hF1 F2 hF2 hne
        rw [Finset.card_le_one]
        intro L1 hL1 L2 hL2
        obtain ⟨hL1_II, hF1_I, hadj11⟩ := (mem_filter.mp (mem_inter.mp hL1).1).2
        obtain ⟨_, hF2_I, hadj12⟩ := (mem_filter.mp (mem_inter.mp hL1).2).2
        obtain ⟨hL2_II, _, hadj21⟩ := (mem_filter.mp (mem_inter.mp hL2).1).2
        obtain ⟨_, _, hadj22⟩ := (mem_filter.mp (mem_inter.mp hL2).2).2
        have hu12 : uI F1 hF1_I ≠ uI F2 hF2_I := fun h => hne (huI_inj F1 hF1_I F2 hF2_I h)
        have hu_eq : uII L1 hL1_II = uII L2 hL2_II := by
          by_contra hne_u
          have hsub : {uII L1 hL1_II, uII L2 hL2_II} ⊆
              G.neighborFinset (uI F1 hF1_I) ∩ G.neighborFinset (uI F2 hF2_I) := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz'
            · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj11.symm,
                (mem_neighborFinset _ _ _).mpr hadj12.symm⟩
            · rw [mem_singleton.mp hz']
              exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj21.symm,
                (mem_neighborFinset _ _ _).mpr hadj22.symm⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne_u] at hc
          have := hfree _ _ hu12; omega
        exact huII_inj L1 hL1_II (mem_inter.mp (mem_filter.mp (mem_inter.mp hL1).1).1).1
          L2 hL2_II (mem_inter.mp (mem_filter.mp (mem_inter.mp hL2).1).1).1 hu_eq
      -- Also for Yf F1 ∩ Yf F2, all L have the same sII L!
      have hY_same : ∀ F1 ∈ S4, ∀ F2 ∈ S4, F1 ≠ F2 →
          ∃ w : V, (Yf F1 ∩ Yf F2).card ≤ fC C w := by
        intro F1 hF1 F2 hF2 hne
        by_cases hne_int : (Yf F1 ∩ Yf F2).Nonempty
        · obtain ⟨L0, hL0⟩ := hne_int
          obtain ⟨hL0_II, hF1_I, hadj01⟩ := (mem_filter.mp (mem_inter.mp hL0).1).2
          obtain ⟨_, hF2_I, hadj02⟩ := (mem_filter.mp (mem_inter.mp hL0).2).2
          refine ⟨sII L0 hL0_II, Finset.card_le_card fun L hL => ?_⟩
          obtain ⟨hL_II, _, hadj1⟩ := (mem_filter.mp (mem_inter.mp hL).1).2
          obtain ⟨_, _, hadj2⟩ := (mem_filter.mp (mem_inter.mp hL).2).2
          have hu12 : uI F1 hF1_I ≠ uI F2 hF2_I := fun h => hne (huI_inj F1 hF1_I F2 hF2_I h)
          have hs_eq : sII L hL_II = sII L0 hL0_II := by
            by_contra hne_s
            have hsub : {sII L hL_II, sII L0 hL0_II} ⊆
                G.neighborFinset (uI F1 hF1_I) ∩ G.neighborFinset (uI F2 hF2_I) := by
              intro z hz; rcases mem_insert.mp hz with rfl | hz'
              · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj1.symm,
                  (mem_neighborFinset _ _ _).mpr hadj2.symm⟩
              · rw [mem_singleton.mp hz']
                exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj01.symm,
                  (mem_neighborFinset _ _ _).mpr hadj02.symm⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne_s] at hc
            have := hfree _ _ hu12; omega
          exact mem_filter.mpr ⟨(mem_inter.mp hL).1 |> mem_filter.mp |>.1, hL_II, hs_eq⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne_int
          have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
          exact ⟨Classical.arbitrary V, by rw [hne_int]; simp⟩
      -- Uses hoisted hinc above hex_w0
      have hZ_inter_any : ∀ F1 ∈ DFI, ∀ F2 ∈ DFI, F1 ≠ F2 → (Zf F1 ∩ Zf F2).card ≤ 1 := by
        intro F1 hF1 F2 hF2 hne
        rw [Finset.card_le_one]
        intro L1 hL1 L2 hL2
        obtain ⟨hL1_II, hF1_I, hadj11⟩ := (mem_filter.mp (mem_inter.mp hL1).1).2
        obtain ⟨_, hF2_I, hadj12⟩ := (mem_filter.mp (mem_inter.mp hL1).2).2
        obtain ⟨hL2_II, _, hadj21⟩ := (mem_filter.mp (mem_inter.mp hL2).1).2
        obtain ⟨_, _, hadj22⟩ := (mem_filter.mp (mem_inter.mp hL2).2).2
        have hu12 : uI F1 hF1_I ≠ uI F2 hF2_I := fun h => hne (huI_inj F1 hF1_I F2 hF2_I h)
        have hu_eq : uII L1 hL1_II = uII L2 hL2_II := by
          by_contra hne_u
          have hsub : {uII L1 hL1_II, uII L2 hL2_II} ⊆
              G.neighborFinset (uI F1 hF1_I) ∩ G.neighborFinset (uI F2 hF2_I) := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz'
            · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj11.symm,
                (mem_neighborFinset _ _ _).mpr hadj12.symm⟩
            · rw [mem_singleton.mp hz']
              exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj21.symm,
                (mem_neighborFinset _ _ _).mpr hadj22.symm⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne_u] at hc
          have := hfree _ _ hu12; omega
        exact huII_inj L1 hL1_II (mem_inter.mp (mem_filter.mp (mem_inter.mp hL1).1).1).1
          L2 hL2_II (mem_inter.mp (mem_filter.mp (mem_inter.mp hL2).1).1).1 hu_eq
      have hX_le : ∑ F ∈ S4, (Xf F).card ≤ CII.card := hX_sum
      have hZ_le : 2 * ∑ F ∈ S4, (Zf F).card ≤ 2 * CII.card + 12 := by
        have h1 := hinc S4 Zf fun F _ => Finset.filter_subset _ _
        have h2 : ∑ F1 ∈ S4, ∑ F2 ∈ S4.erase F1, (Zf F1 ∩ Zf F2).card ≤
            ∑ F1 ∈ S4, ∑ _F2 ∈ S4.erase F1, 1 := by
          refine Finset.sum_le_sum fun F1 hF1 => Finset.sum_le_sum fun F2 hF2 => ?_
          exact hZ_inter F1 hF1 F2 (Finset.mem_of_mem_erase hF2)
            (Finset.ne_of_mem_erase hF2).symm
        have h3 : (∑ F1 ∈ S4, ∑ _F2 ∈ S4.erase F1, 1) = 12 := by
          have : ∀ F1 ∈ S4, (∑ _F2 ∈ S4.erase F1, 1) = 3 := fun F1 hF1 => by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hF1, hS4_card]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hS4_card]
        omega
      have hY_le : 2 * ∑ F ∈ S4, (Yf F).card ≤ 2 * CII.card +
          ∑ F1 ∈ S4, ∑ F2 ∈ S4.erase F1, (Yf F1 ∩ Yf F2).card :=
        hinc S4 Yf fun F _ => Finset.filter_subset _ _
      have hcov : ∀ F ∈ S4, CII.card ≤ (Xf F).card + (Yf F).card + (Zf F).card := by
        intro F hF
        have hF_D := (mem_inter.mp (hS4_sub hF)).1
        have hF_I := (mem_inter.mp (hS4_sub hF)).2
        have hsub : CII ⊆ Xf F ∪ Yf F ∪ Zf F := fun L hL => by
          have hL_C := (mem_inter.mp hL).1
          have hL_II := (mem_inter.mp hL).2
          rcases hXYZ F hF_I hF_D L hL_II hL_C with h | h | h
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hL, hL_II, hF_I, h⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hL, hL_II, hF_I, h⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨hL, hL_II, hF_I, h⟩)
        have hc := Finset.card_le_card hsub
        exact hc.trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hsum_cov : 4 * CII.card ≤
          ∑ F ∈ S4, (Xf F).card + ∑ F ∈ S4, (Yf F).card + ∑ F ∈ S4, (Zf F).card := by
        calc 4 * CII.card = ∑ _F ∈ S4, CII.card := by
              rw [Finset.sum_const, smul_eq_mul, hS4_card]
          _ ≤ ∑ F ∈ S4, ((Xf F).card + (Yf F).card + (Zf F).card) :=
              Finset.sum_le_sum hcov
          _ = ∑ F ∈ S4, (Xf F).card + ∑ F ∈ S4, (Yf F).card + ∑ F ∈ S4, (Zf F).card := by
              simp only [Finset.sum_add_distrib]
      have hY_sum_ge : 2 * CII.card - 12 ≤
          ∑ F1 ∈ S4, ∑ F2 ∈ S4.erase F1, (Yf F1 ∩ Yf F2).card := by omega
      have hex_pair : ∃ F1 ∈ S4, ∃ F2 ∈ S4.erase F1,
          CII.card - 12 ≤ 6 * (Yf F1 ∩ Yf F2).card := by
        by_contra hno; push Not at hno
        have hlt : ∑ F1 ∈ S4, ∑ F2 ∈ S4.erase F1, 6 * (Yf F1 ∩ Yf F2).card <
            ∑ F1 ∈ S4, ∑ _F2 ∈ S4.erase F1, (CII.card - 12) := by
          have h1 : ∀ F1 ∈ S4, ∑ F2 ∈ S4.erase F1, 6 * (Yf F1 ∩ Yf F2).card ≤
              ∑ _F2 ∈ S4.erase F1, (CII.card - 12) := by
            intro F1 hF1; refine Finset.sum_le_sum fun F2 hF2 => ?_
            exact Nat.le_of_lt (hno F1 hF1 F2 hF2)
          have hne_S4 : S4.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨Fa, hFa⟩ := hne_S4
          have hne_er : (S4.erase Fa).Nonempty := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hFa, hS4_card]; omega)
          obtain ⟨Fb, hFb⟩ := hne_er
          refine Finset.sum_lt_sum h1 ⟨Fa, hFa, Finset.sum_lt_sum (fun F2 hF2 =>
            Nat.le_of_lt (hno Fa hFa F2 hF2)) ⟨Fb, hFb, hno Fa hFa Fb hFb⟩⟩
        have hsum_const : (∑ F1 ∈ S4, ∑ _F2 ∈ S4.erase F1, (CII.card - 12)) =
            12 * (CII.card - 12) := by
          have : ∀ F1 ∈ S4, (∑ _F2 ∈ S4.erase F1, (CII.card - 12)) = 3 * (CII.card - 12) :=
            fun F1 hF1 => by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hF1, hS4_card]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hS4_card]; ring
        have hmul6 : (∑ F1 ∈ S4, ∑ F2 ∈ S4.erase F1, 6 * (Yf F1 ∩ Yf F2).card) =
            6 * ∑ F1 ∈ S4, ∑ F2 ∈ S4.erase F1, (Yf F1 ∩ Yf F2).card := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        rw [hmul6] at hlt
        have h40 : 40 ≤ CII.card := by
          have := hC_p.2.2.2.2.2; exact_mod_cast (by linarith : (40 : ℚ) ≤ CII.card)
        omega
      obtain ⟨F1, hF1, F2, hF2, hle_pair⟩ := hex_pair
      obtain ⟨w0, hw0⟩ := hY_same F1 hF1 F2 (Finset.mem_of_mem_erase hF2)
        (Finset.ne_of_mem_erase hF2).symm
      refine ⟨w0, ?_⟩
      have h1 : (CII.card : ℚ) - 12 ≤ 6 * (fC C w0 : ℚ) := by
        have h40 : 40 ≤ CII.card := by
          have := hC_p.2.2.2.2.2; exact_mod_cast (by linarith : (40 : ℚ) ≤ CII.card)
        have : CII.card - 12 ≤ 6 * fC C w0 := le_trans hle_pair (Nat.mul_le_mul_left 6 hw0)
        have hq : ((CII.card - 12 : ℕ) : ℚ) ≤ ((6 * fC C w0 : ℕ) : ℚ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega)] at hq
        push_cast at hq; linarith
      linarith
    obtain ⟨w0, hw0⟩ := hex_w0
    have h40_C : 40 ≤ CII.card := by
      have := hC_p.2.2.2.2.2; exact_mod_cast (by linarith : (40 : ℚ) ≤ CII.card)
    have hw0_ge5 : 5 ≤ fC C w0 := by
      have hq40 : (40 : ℚ) ≤ (CII.card : ℚ) := by exact_mod_cast h40_C
      have hq5 : (4 : ℚ) < (fC C w0 : ℚ) := by linarith
      exact_mod_cast (by
        by_contra hlt; push Not at hlt
        have : (fC C w0 : ℚ) ≤ 4 := by exact_mod_cast (by omega : fC C w0 ≤ 4)
        linarith)
    have hZ_inter_any : ∀ F1 ∈ DFI, ∀ F2 ∈ DFI, F1 ≠ F2 → (Zf F1 ∩ Zf F2).card ≤ 1 := by
      intro F1 hF1 F2 hF2 hne
      rw [Finset.card_le_one]
      intro L1 hL1 L2 hL2
      obtain ⟨hL1_II, hF1_I, hadj11⟩ := (mem_filter.mp (mem_inter.mp hL1).1).2
      obtain ⟨_, hF2_I, hadj12⟩ := (mem_filter.mp (mem_inter.mp hL1).2).2
      obtain ⟨hL2_II, _, hadj21⟩ := (mem_filter.mp (mem_inter.mp hL2).1).2
      obtain ⟨_, _, hadj22⟩ := (mem_filter.mp (mem_inter.mp hL2).2).2
      have hu12 : uI F1 hF1_I ≠ uI F2 hF2_I := fun h => hne (huI_inj F1 hF1_I F2 hF2_I h)
      have hu_eq : uII L1 hL1_II = uII L2 hL2_II := by
        by_contra hne_u
        have hsub : {uII L1 hL1_II, uII L2 hL2_II} ⊆
            G.neighborFinset (uI F1 hF1_I) ∩ G.neighborFinset (uI F2 hF2_I) := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj11.symm,
              (mem_neighborFinset _ _ _).mpr hadj12.symm⟩
          · rw [mem_singleton.mp hz']
            exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj21.symm,
              (mem_neighborFinset _ _ _).mpr hadj22.symm⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne_u] at hc
        have := hfree _ _ hu12; omega
      exact huII_inj L1 hL1_II (mem_inter.mp (mem_filter.mp (mem_inter.mp hL1).1).1).1
        L2 hL2_II (mem_inter.mp (mem_filter.mp (mem_inter.mp hL2).1).1).1 hu_eq
    have hS20 : ∀ (S : Finset (Finset V)), S ⊆ DFI → S.card = 20 →
        11 ≤ (S.filter fun F => ∃ hF : F ∈ hmyFI G q δ, G.Adj w0 (uI F hF)).card := by
      intro S hS_sub hS_card
      let S_bad := S.filter fun F => ∃ hF : F ∈ hmyFI G q δ, ¬ G.Adj w0 (uI F hF) ∧ uI F hF ≠ w0
      have hbad_le1 : S_bad.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨F1, hF1, F2, hF2, hne⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨hF1_I, hna1, hne1⟩ := (mem_filter.mp hF1).2
        obtain ⟨hF2_I, hna2, hne2⟩ := (mem_filter.mp hF2).2
        have hsub : (CII.filter fun L => ∃ hL : L ∈ hmyFII G q δ, sII L hL = w0) ⊆
            Zf F1 ∩ Zf F2 := by
          intro L hL
          have hL_CII := (mem_filter.mp hL).1
          obtain ⟨hL_II, hs⟩ := (mem_filter.mp hL).2
          have hF1_D := (mem_inter.mp (hS_sub (mem_filter.mp hF1).1)).1
          have hF2_D := (mem_inter.mp (hS_sub (mem_filter.mp hF2).1)).1
          have hz1 : L ∈ Zf F1 := by
            rcases hXYZ F1 hF1_I hF1_D L hL_II (mem_inter.mp hL_CII).1 with h | h | h
            · exact absurd (hs.symm.trans h).symm hne1
            · exact absurd (hs ▸ h) hna1
            · exact mem_filter.mpr ⟨hL_CII, hL_II, hF1_I, h⟩
          have hz2 : L ∈ Zf F2 := by
            rcases hXYZ F2 hF2_I hF2_D L hL_II (mem_inter.mp hL_CII).1 with h | h | h
            · exact absurd (hs.symm.trans h).symm hne2
            · exact absurd (hs ▸ h) hna2
            · exact mem_filter.mpr ⟨hL_CII, hL_II, hF2_I, h⟩
          exact mem_inter.mpr ⟨hz1, hz2⟩
        have hfC : fC C w0 ≤ (Zf F1 ∩ Zf F2).card := Finset.card_le_card hsub
        have hc := hfC.trans
          (hZ_inter_any F1 (hS_sub (mem_filter.mp hF1).1)
            F2 (hS_sub (mem_filter.mp hF2).1) hne)
        omega
      let S_eq := S.filter fun F => ∃ hF : F ∈ hmyFI G q δ, uI F hF = w0
      have heq_le1 : S_eq.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro F1 hF1 F2 hF2
        obtain ⟨h1, e1⟩ := (mem_filter.mp hF1).2
        obtain ⟨h2, e2⟩ := (mem_filter.mp hF2).2
        exact huI_inj F1 h1 F2 h2 (e1.trans e2.symm)
      have hsub_all : S ⊆
          (S.filter fun F => ∃ hF : F ∈ hmyFI G q δ, G.Adj w0 (uI F hF)) ∪
          S_bad ∪ S_eq := by
        intro F hF
        have hF_I := (mem_inter.mp (hS_sub hF)).2
        by_cases heq : uI F hF_I = w0
        · exact mem_union_right _ (mem_filter.mpr ⟨hF, hF_I, heq⟩)
        · by_cases hadj : G.Adj w0 (uI F hF_I)
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hF, hF_I, hadj⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hF, hF_I, hadj, heq⟩))
      have hc := (Finset.card_le_card hsub_all).trans
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      omega
    have hw0_6 : (6 / 10 : ℚ) * (CII.card : ℚ) ≤ (fC C w0 : ℚ) := by
      obtain ⟨S20, hS20_sub, hS20_card⟩ :=
        Finset.exists_subset_card_eq (by omega : 20 ≤ DFI.card)
      have h11 := hS20 S20 hS20_sub hS20_card
      obtain ⟨S11, hS11_sub, hS11_card⟩ := Finset.exists_subset_card_eq h11
      let CII' := CII.filter fun L => ¬ (∃ hL : L ∈ hmyFII G q δ, sII L hL = w0)
      have hCII'_sum : CII'.card + fC C w0 = CII.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext L; simp only [CII', mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hx : ∃ hL : L ∈ hmyFII G q δ, sII L hL = w0
            · exact Or.inr ⟨h, hx⟩
            · exact Or.inl ⟨h, hx⟩
        · rw [Finset.disjoint_left]; intro L h1 h2
          exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hX11 : ∑ F ∈ S11, (Xf F).card ≤ CII.card := by
        rw [← Finset.card_biUnion]
        · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
        · intro F1 _ F2 _ hne
          refine Finset.disjoint_left.mpr fun L h1 h2 => ?_
          obtain ⟨_, hF1', e1⟩ := (mem_filter.mp h1).2
          obtain ⟨_, hF2', e2⟩ := (mem_filter.mp h2).2
          exact hne (huI_inj F1 hF1' F2 hF2' (e1.symm.trans e2))
      have hY11 : ∑ F ∈ S11, (Yf F ∩ CII').card ≤ CII.card := by
        rw [← Finset.card_biUnion]
        · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
            Finset.inter_subset_left.trans (Finset.filter_subset _ _))
        · intro F1 hF1 F2 hF2 hne
          refine Finset.disjoint_left.mpr fun L h1 h2 => ?_
          obtain ⟨hL1, h1'⟩ := mem_inter.mp h1
          obtain ⟨hL2, _⟩ := mem_inter.mp h2
          obtain ⟨hL_II, hF1_I, hadj1⟩ := (mem_filter.mp hL1).2
          obtain ⟨_, hF2_I, hadj2⟩ := (mem_filter.mp hL2).2
          have hns : sII L hL_II ≠ w0 := fun h => (mem_filter.mp h1').2 ⟨hL_II, h⟩
          obtain ⟨hF1_I', hw0_1⟩ := (mem_filter.mp (hS11_sub hF1)).2
          obtain ⟨hF2_I', hw0_2⟩ := (mem_filter.mp (hS11_sub hF2)).2
          have hu12 : uI F1 hF1_I ≠ uI F2 hF2_I := fun h => hne (huI_inj F1 hF1_I F2 hF2_I h)
          have hsub : {sII L hL_II, w0} ⊆
              G.neighborFinset (uI F1 hF1_I) ∩ G.neighborFinset (uI F2 hF2_I) := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz'
            · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj1.symm,
                (mem_neighborFinset _ _ _).mpr hadj2.symm⟩
            · rw [mem_singleton.mp hz']
              exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hw0_1.symm,
                (mem_neighborFinset _ _ _).mpr hw0_2.symm⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hns] at hc
          have := hfree _ _ hu12; omega
      have hZ11 : 2 * ∑ F ∈ S11, (Zf F).card ≤ 2 * CII.card + 110 := by
        have h1 := hinc S11 Zf fun F _ => Finset.filter_subset _ _
        have h2 : ∑ F1 ∈ S11, ∑ F2 ∈ S11.erase F1, (Zf F1 ∩ Zf F2).card ≤
            ∑ F1 ∈ S11, ∑ _F2 ∈ S11.erase F1, 1 := by
          refine Finset.sum_le_sum fun F1 hF1 => Finset.sum_le_sum fun F2 hF2 => ?_
          exact hZ_inter_any F1 (hS20_sub (mem_filter.mp (hS11_sub hF1)).1)
            F2 (hS20_sub (mem_filter.mp (hS11_sub (Finset.mem_of_mem_erase hF2))).1)
            (Finset.ne_of_mem_erase hF2).symm
        have h3 : (∑ F1 ∈ S11, ∑ _F2 ∈ S11.erase F1, 1) = 110 := by
          have : ∀ F1 ∈ S11, (∑ _F2 ∈ S11.erase F1, 1) = 10 := fun F1 hF1 => by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hF1, hS11_card]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hS11_card]
        omega
      have hcov11 : ∀ F ∈ S11, CII'.card ≤ (Xf F).card + (Yf F ∩ CII').card + (Zf F).card := by
        intro F hF
        have hF_DFI := hS20_sub (mem_filter.mp (hS11_sub hF)).1
        have hF_D := (mem_inter.mp hF_DFI).1
        have hF_I := (mem_inter.mp hF_DFI).2
        have hsub : CII' ⊆ Xf F ∪ (Yf F ∩ CII') ∪ Zf F := fun L hL => by
          have hL_CII := (mem_filter.mp hL).1
          have hL_C := (mem_inter.mp hL_CII).1
          have hL_II := (mem_inter.mp hL_CII).2
          rcases hXYZ F hF_I hF_D L hL_II hL_C with h | h | h
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hL_CII, hL_II, hF_I, h⟩))
          · exact mem_union_left _ (mem_union_right _
              (mem_inter.mpr ⟨mem_filter.mpr ⟨hL_CII, hL_II, hF_I, h⟩, hL⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨hL_CII, hL_II, hF_I, h⟩)
        have hc := Finset.card_le_card hsub
        exact hc.trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hsum11 : 11 * CII'.card ≤
          ∑ F ∈ S11, (Xf F).card + ∑ F ∈ S11, (Yf F ∩ CII').card + ∑ F ∈ S11, (Zf F).card := by
        calc 11 * CII'.card = ∑ _F ∈ S11, CII'.card := by
              rw [Finset.sum_const, smul_eq_mul, hS11_card]
          _ ≤ ∑ F ∈ S11, ((Xf F).card + (Yf F ∩ CII').card + (Zf F).card) :=
              Finset.sum_le_sum hcov11
          _ = ∑ F ∈ S11, (Xf F).card + ∑ F ∈ S11, (Yf F ∩ CII').card + ∑ F ∈ S11, (Zf F).card := by
              simp only [Finset.sum_add_distrib]
      have hnat : 66 * CII.card ≤ 110 * fC C w0 := by omega
      have hq_nat : (66 : ℚ) * (CII.card : ℚ) ≤ 110 * (fC C w0 : ℚ) := by exact_mod_cast hnat
      linarith
    exact ⟨w0, hw0_6, hS20⟩
  -- Define canonical associated vertex wOf C for each C ∈ HeavyComps that has a neighbor in H
  have hex_wOf : ∀ C : Finset (Finset V),
      (∃ D : Finset (Finset V), H.Adj C D) →
      ∃ wC : V, (6 / 10 : ℚ) * ((C ∩ hmyFII G q δ).card : ℚ) ≤ (fC C wC : ℚ) ∧
      ∀ D : Finset (Finset V), H.Adj C D → ∀ (S : Finset (Finset V)),
        S ⊆ D ∩ hmyFI G q δ → S.card = 20 →
        11 ≤ (S.filter fun F => ∃ hF : F ∈ hmyFI G q δ, G.Adj wC (uI F hF)).card := by
    intro C ⟨D0, hCD0⟩
    obtain ⟨wC, hwC_6, hwC_S⟩ := hAssoc C D0 hCD0
    refine ⟨wC, hwC_6, fun D hCD S hS_sub hS_card => ?_⟩
    obtain ⟨wC', hwC'_6, hwC'_S⟩ := hAssoc C D hCD
    have hw_eq : wC = wC' := by
      by_contra hne
      have hdisj : Disjoint
          ((C ∩ hmyFII G q δ).filter fun L => ∃ hL : L ∈ hmyFII G q δ, sII L hL = wC)
          ((C ∩ hmyFII G q δ).filter fun L => ∃ hL : L ∈ hmyFII G q δ, sII L hL = wC') := by
        rw [Finset.disjoint_left]; intro L h1 h2
        obtain ⟨_, e1⟩ := (mem_filter.mp h1).2
        obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
        exact hne (e1.symm.trans e2)
      have hle : fC C wC + fC C wC' ≤ (C ∩ hmyFII G q δ).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      have h40 : 40 ≤ (C ∩ hmyFII G q δ).card := by
        have := (hC_prop C hCD.1).2.2.2.2.2
        exact_mod_cast (by linarith : (40 : ℚ) ≤ ((C ∩ hmyFII G q δ).card : ℚ))
      have hq_le : (fC C wC : ℚ) + (fC C wC' : ℚ) ≤ ((C ∩ hmyFII G q δ).card : ℚ) := by
        exact_mod_cast hle
      have hq40 : (40 : ℚ) ≤ ((C ∩ hmyFII G q δ).card : ℚ) := by exact_mod_cast h40
      linarith
    rw [hw_eq]; exact hwC'_S S hS_sub hS_card
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  let wOf : Finset (Finset V) → V := fun C =>
    if h : ∃ D, H.Adj C D then Classical.choose (hex_wOf C h) else Classical.arbitrary V
  have hwOf_spec : ∀ C D : Finset (Finset V), H.Adj C D →
      (6 / 10 : ℚ) * ((C ∩ hmyFII G q δ).card : ℚ) ≤ (fC C (wOf C) : ℚ) ∧
      ∀ (S : Finset (Finset V)), S ⊆ D ∩ hmyFI G q δ → S.card = 20 →
        11 ≤ (S.filter fun F => ∃ hF : F ∈ hmyFI G q δ, G.Adj (wOf C) (uI F hF)).card := by
    intro C D hCD
    have hex : ∃ D', H.Adj C D' := ⟨D, hCD⟩
    simp only [wOf, dite_eq_left hex]
    have hsp := Classical.choose_spec (hex_wOf C hex)
    exact ⟨hsp.1, hsp.2 D hCD⟩
  -- Two-step equality: if H.Adj C D and H.Adj D E, then wOf C = wOf E
  have hwC_2step : ∀ C D E : Finset (Finset V), H.Adj C D → H.Adj D E → wOf C = wOf E := by
    intro C D E hCD hDE
    have hD_40 : 40 ≤ (D ∩ hmyFI G q δ).card := (hC_prop D hCD.2.1).2.2.2.2.1
    obtain ⟨S1, hS1_sub,
      hS1_card⟩ := Finset.exists_subset_card_eq (by omega : 20 ≤ (D ∩ hmyFI G q δ).card)
    have hD_rem : 20 ≤ ((D ∩ hmyFI G q δ) \ S1).card := by
      rw [Finset.card_sdiff_of_subset hS1_sub]; omega
    obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq hD_rem
    have hpick : ∀ S : Finset (Finset V), S ⊆ D ∩ hmyFI G q δ → S.card = 20 →
        ∃ F ∈ S, ∃ hF : F ∈ hmyFI G q δ, G.Adj (wOf C) (uI F hF) ∧ G.Adj (wOf E) (uI F hF) := by
      intro S hS_sub hS_card
      have h1 := (hwOf_spec C D hCD).2 S hS_sub hS_card
      have h2 := (hwOf_spec E D hDE.symm).2 S hS_sub hS_card
      let A := S.filter fun F => ∃ hF : F ∈ hmyFI G q δ, G.Adj (wOf C) (uI F hF)
      let B := S.filter fun F => ∃ hF : F ∈ hmyFI G q δ, G.Adj (wOf E) (uI F hF)
      have hnon : (A ∩ B).Nonempty := by
        by_contra hno; rw [Finset.not_nonempty_iff_eq_empty] at hno
        have hd : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hno
        have hA_sub : A ⊆ S := Finset.filter_subset _ S
        have hB_sub : B ⊆ S := Finset.filter_subset _ S
        have hc := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
        rw [Finset.card_union_of_disjoint hd] at hc
        change 11 ≤ A.card at h1; change 11 ≤ B.card at h2; omega
      obtain ⟨F, hF⟩ := hnon
      obtain ⟨hF_S, hF_I, hFC⟩ := mem_filter.mp (mem_inter.mp hF).1
      obtain ⟨_, _, hFE⟩ := mem_filter.mp (mem_inter.mp hF).2
      exact ⟨F, hF_S, hF_I, hFC, hFE⟩
    obtain ⟨F1, hF1_S1, hF1_I, h1C, h1E⟩ := hpick S1 hS1_sub hS1_card
    obtain ⟨F2, hF2_S2, hF2_I, h2C, h2E⟩ := hpick S2 (hS2_sub.trans Finset.sdiff_subset) hS2_card
    have hne_F : F1 ≠ F2 := fun h =>
      (mem_sdiff.mp (hS2_sub hF2_S2)).2 (h ▸ hF1_S1)
    have hne_u : uI F1 hF1_I ≠ uI F2 hF2_I := fun h => hne_F (huI_inj F1 hF1_I F2 hF2_I h)
    by_contra hne_w
    have hsub : {uI F1 hF1_I, uI F2 hF2_I} ⊆
        G.neighborFinset (wOf C) ∩ G.neighborFinset (wOf E) := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr h1C, (mem_neighborFinset _ _ _).mpr h1E⟩
      · rw [mem_singleton.mp hz']
        exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr h2C, (mem_neighborFinset _ _ _).mpr h2E⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne_u] at hc
    have := hfree _ _ hne_w; omega
  -- Adjacent components in H cannot have the same associated vertex
  have hwC_adj_ne : ∀ C1 C2 : Finset (Finset V), H.Adj C1 C2 → wOf C1 ≠ wOf C2 := by
    intro C1 C2 h12 heq
    have hC1_40 : 40 ≤ (C1 ∩ hmyFII G q δ).card := by
      have := (hC_prop C1 h12.1).2.2.2.2.2
      exact_mod_cast (by linarith : (40 : ℚ) ≤ ((C1 ∩ hmyFII G q δ).card : ℚ))
    have hC2_40 : 40 ≤ (C2 ∩ hmyFII G q δ).card := by
      have := (hC_prop C2 h12.2.1).2.2.2.2.2
      exact_mod_cast (by linarith : (40 : ℚ) ≤ ((C2 ∩ hmyFII G q δ).card : ℚ))
    have h1_pos : 0 < fC C1 (wOf C1) := by
      have h := (hwOf_spec C1 C2 h12).1
      have h40 : (40 : ℚ) ≤ ((C1 ∩ hmyFII G q δ).card : ℚ) := by exact_mod_cast hC1_40
      have : (0 : ℚ) < (fC C1 (wOf C1) : ℚ) := by linarith
      exact_mod_cast this
    have h2_pos : 0 < fC C2 (wOf C2) := by
      have h := (hwOf_spec C2 C1 h12.symm).1
      have h40 : (40 : ℚ) ≤ ((C2 ∩ hmyFII G q δ).card : ℚ) := by exact_mod_cast hC2_40
      have : (0 : ℚ) < (fC C2 (wOf C2) : ℚ) := by linarith
      exact_mod_cast this
    obtain ⟨L1, hL1⟩ := Finset.card_pos.mp h1_pos
    obtain ⟨L2, hL2⟩ := Finset.card_pos.mp h2_pos
    obtain ⟨hL1_C1, hL1_II⟩ := mem_inter.mp (mem_filter.mp hL1).1
    obtain ⟨_, hs1⟩ := (mem_filter.mp hL1).2
    obtain ⟨hL2_C2, hL2_II⟩ := mem_inter.mp (mem_filter.mp hL2).1
    obtain ⟨_, hs2⟩ := (mem_filter.mp hL2).2
    have hs_eq : sII L1 hL1_II = sII L2 hL2_II := hs1.trans (heq.trans hs2.symm)
    have hw_L1 : sII L1 hL1_II ∈ L1 := by
      have h := mem_insert_self (sII L1 hL1_II) (G.neighborFinset (uII L1 hL1_II))
      rwa [← hII_eq L1 hL1_II] at h
    have hw_L2 : sII L1 hL1_II ∈ L2 := by
      have h := mem_insert_self (sII L2 hL2_II) (G.neighborFinset (uII L2 hL2_II))
      rw [← hII_eq L2 hL2_II] at h
      rwa [← hs_eq] at h
    have hw_in : sII L1 hL1_II ∈ L1 ∩ L2 := mem_inter.mpr ⟨hw_L1, hw_L2⟩
    have hL12_ne : L1 ≠ L2 := by
      intro h; subst h
      have : C1 = C2 := by
        obtain ⟨a, _, rfl⟩ := mem_image.mp h12.1
        obtain ⟨b, _, rfl⟩ := mem_image.mp h12.2.1
        dsimp only [compOf] at hL1_C1 hL2_C2 ⊢; ext X; simp only [mem_filter]
        exact and_congr_right fun _ =>
          ⟨fun h' => (mem_filter.mp hL2_C2).2.trans ((mem_filter.mp hL1_C1).2.symm.trans h'),
           fun h' => (mem_filter.mp hL1_C1).2.trans ((mem_filter.mp hL2_C2).2.symm.trans h')⟩
      exact h12.2.2.1 this
    have hu12_ne : uII L1 hL1_II ≠ uII L2 hL2_II := fun h =>
      hL12_ne (by rw [hII_eq L1 hL1_II, hII_eq L2 hL2_II, hs_eq, h])
    have hL12_le2 : (L1 ∩ L2).card ≤ 2 := by
      have hsub : (L1 ∩ L2).erase (sII L1 hL1_II) ⊆
          G.neighborFinset (uII L1 hL1_II) ∩ G.neighborFinset (uII L2 hL2_II) := by
        intro z hz
        have hne_z := (Finset.mem_erase.mp hz).1
        have hz1 := (mem_inter.mp (Finset.mem_erase.mp hz).2).1
        have hz2 := (mem_inter.mp (Finset.mem_erase.mp hz).2).2
        rw [hII_eq L1 hL1_II] at hz1; rw [hII_eq L2 hL2_II] at hz2
        rcases mem_insert.mp hz1 with rfl | hz1'
        · exact absurd rfl hne_z
        · rcases mem_insert.mp hz2 with h | hz2'
          · exact absurd (h.trans hs_eq.symm) hne_z
          · exact mem_inter.mpr ⟨hz1', hz2'⟩
      have hc := (Finset.card_le_card hsub).trans (hfree _ _ hu12_ne)
      have := Finset.card_erase_add_one hw_in
      omega
    have hL12_ge1 : 1 ≤ (L1 ∩ L2).card := Finset.card_pos.mpr ⟨_, hw_in⟩
    have hL12_ne1 : (L1 ∩ L2).card ≠ 1 := fun h1 => by
      rcases h12 with ⟨hC1_H, hC2_H, hC12_ne, F0, hF0, L0, hL0, h0_ne1⟩
      have hL1_F := (mem_sdiff.mp (mem_filter.mp ((hC_prop C1 hC1_H).1 hL1_C1)).1).1
      have hL2_F := (mem_sdiff.mp (mem_filter.mp ((hC_prop C2 hC2_H).1 hL2_C2)).1).1
      have hF0_ne_L0 : F0 ≠ L0 := fun h => by
        subst h
        have : C1 = C2 := by
          obtain ⟨a, _, rfl⟩ := mem_image.mp hC1_H
          obtain ⟨b, _, rfl⟩ := mem_image.mp hC2_H
          dsimp only [compOf] at hF0 hL0 ⊢; ext X; simp only [mem_filter]
          exact and_congr_right fun _ =>
            ⟨fun h' => (mem_filter.mp hL0).2.trans ((mem_filter.mp hF0).2.symm.trans h'),
             fun h' => (mem_filter.mp hF0).2.trans ((mem_filter.mp hL0).2.symm.trans h')⟩
        exact hC12_ne this
      exact h0_ne1 (hmy_claim_5_17 hq_even hq4 hV hδq2 G hfree hR hL1_F hL2_F (Or.inr h1)
        ((hC_prop C1 hC1_H).2.2.1 L1 hL1_C1 F0 hF0)
        ((hC_prop C2 hC2_H).2.2.1 L2 hL2_C2 L0 hL0) hF0_ne_L0)
    have hL12_eq2 : (L1 ∩ L2).card = 2 := by omega
    obtain ⟨v1, hv1, d1, hd1, rfl⟩ := (mem_filter.mp hL1_II).2
    obtain ⟨v2, hv2, d2, hd2, rfl⟩ := (mem_filter.mp hL2_II).2
    have hneII : d1.LvII ≠ d2.LvII := hL12_ne
    have hneI : d1.LvI ≠ d2.LvI := fun h => by
      have hL1_in_Fh := (hC_prop C1 h12.1).1 hL1_C1
      have hL2_in_Fh := (hC_prop C2 h12.2.1).1 hL2_C2
      have hR1_C1 : d1.LvI ∈ C1 := by
        obtain ⟨a, _, rfl⟩ := mem_image.mp h12.1
        have hadj : (hmyGaux G q δ).Adj d1.LvI d1.LvII := ⟨?_, v1, hv1, d1, hd1, Or.inl ⟨rfl, rfl⟩⟩
        · refine mem_filter.mpr ⟨?_, (mem_filter.mp hL1_C1).2.trans
            (SimpleGraph.Adj.reachable hadj.symm)⟩
          have hR1_F : d1.LvI ∈ hmyF G q δ :=
            mem_union_left _ (mem_filter.mpr ⟨mem_univ _, v1, hv1, d1, hd1, rfl⟩)
          have hL1_nFr := (mem_sdiff.mp (mem_filter.mp hL1_in_Fh).1).2
          have hR1_nFr : d1.LvI ∉ hmyFr G q δ := fun hr => by
            obtain ⟨_, F0', hF0', hr0⟩ := mem_filter.mp hr
            exact hL1_nFr (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hL1_in_Fh).1).1,
              F0', hF0', hr0.trans (SimpleGraph.Adj.reachable hadj)⟩)
          have hLF := (mem_filter.mp hL1_in_Fh).2
          have hr_R := SimpleGraph.Adj.reachable hadj.symm
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hR1_F, hR1_nFr⟩, ?_, ?_⟩
          · convert hLF.1 using 2; ext W; simp only [mem_filter]
            exact and_congr_right fun _ => ⟨fun hr => hr_R.trans hr, fun hr => hr_R.symm.trans hr⟩
          · convert hLF.2 using 3; ext W; simp only [mem_filter]
            exact and_congr_right fun _ => ⟨fun hr => hr_R.trans hr, fun hr => hr_R.symm.trans hr⟩
        · exact hmy_LvI_ne_LvII hq4 G hfree d1 d1
      have hR2_C2 : d2.LvI ∈ C2 := by
        obtain ⟨b, _, rfl⟩ := mem_image.mp h12.2.1
        have hadj : (hmyGaux G q δ).Adj d2.LvI d2.LvII := ⟨?_, v2, hv2, d2, hd2, Or.inl ⟨rfl, rfl⟩⟩
        · refine mem_filter.mpr ⟨?_, (mem_filter.mp hL2_C2).2.trans
            (SimpleGraph.Adj.reachable hadj.symm)⟩
          have hR2_F : d2.LvI ∈ hmyF G q δ :=
            mem_union_left _ (mem_filter.mpr ⟨mem_univ _, v2, hv2, d2, hd2, rfl⟩)
          have hL2_nFr := (mem_sdiff.mp (mem_filter.mp hL2_in_Fh).1).2
          have hR2_nFr : d2.LvI ∉ hmyFr G q δ := fun hr => by
            obtain ⟨_, F0', hF0', hr0⟩ := mem_filter.mp hr
            exact hL2_nFr (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hL2_in_Fh).1).1,
              F0', hF0', hr0.trans (SimpleGraph.Adj.reachable hadj)⟩)
          have hLF := (mem_filter.mp hL2_in_Fh).2
          have hr_R := SimpleGraph.Adj.reachable hadj.symm
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hR2_F, hR2_nFr⟩, ?_, ?_⟩
          · convert hLF.1 using 2; ext W; simp only [mem_filter]
            exact and_congr_right fun _ => ⟨fun hr => hr_R.trans hr, fun hr => hr_R.symm.trans hr⟩
          · convert hLF.2 using 3; ext W; simp only [mem_filter]
            exact and_congr_right fun _ => ⟨fun hr => hr_R.trans hr, fun hr => hr_R.symm.trans hr⟩
        · exact hmy_LvI_ne_LvII hq4 G hfree d2 d2
      have : C1 = C2 := by
        obtain ⟨a, _, rfl⟩ := mem_image.mp h12.1
        obtain ⟨b, _, rfl⟩ := mem_image.mp h12.2.1
        dsimp only [compOf] at hR1_C1 hR2_C2 ⊢; ext X; simp only [mem_filter]
        exact and_congr_right fun _ =>
          ⟨fun h' => (h.symm ▸ (mem_filter.mp hR2_C2).2).trans
            ((mem_filter.mp hR1_C1).2.symm.trans h'),
           fun h' => (h ▸ (mem_filter.mp hR1_C1).2).trans
            ((mem_filter.mp hR2_C2).2.symm.trans h')⟩
      exact h12.2.2.1 this
    have h516 := hmy_claim_5_16 hq_even hq4 hV hδq2 G hfree hR hv1 d1 hd1 hv2 d2 hd2 hneI hneII
    have hR1_I : d1.LvI ∈ hmyFI G q δ := mem_filter.mpr ⟨mem_univ _, v1, hv1, d1, hd1, rfl⟩
    have hL1_in_Fh := (hC_prop C1 h12.1).1 hL1_C1
    have hR1_C1 : d1.LvI ∈ C1 := by
      obtain ⟨a, _, rfl⟩ := mem_image.mp h12.1
      have hadj : (hmyGaux G q δ).Adj d1.LvI d1.LvII := ⟨
        hmy_LvI_ne_LvII hq4 G hfree d1 d1,
        v1, hv1, d1, hd1, Or.inl ⟨rfl, rfl⟩⟩
      refine mem_filter.mpr ⟨?_, (mem_filter.mp hL1_C1).2.trans
        (SimpleGraph.Adj.reachable hadj.symm)⟩
      have hR1_F : d1.LvI ∈ hmyF G q δ := mem_union_left _ hR1_I
      have hL1_nFr := (mem_sdiff.mp (mem_filter.mp hL1_in_Fh).1).2
      have hR1_nFr : d1.LvI ∉ hmyFr G q δ := fun hr => by
        obtain ⟨_, F0', hF0', hr0⟩ := mem_filter.mp hr
        exact hL1_nFr (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hL1_in_Fh).1).1,
          F0', hF0', hr0.trans (SimpleGraph.Adj.reachable hadj)⟩)
      have hLF := (mem_filter.mp hL1_in_Fh).2
      have hr_R := SimpleGraph.Adj.reachable hadj.symm
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hR1_F, hR1_nFr⟩, ?_, ?_⟩
      · convert hLF.1 using 2; ext W; simp only [mem_filter]
        exact and_congr_right fun _ => ⟨fun hr => hr_R.trans hr, fun hr => hr_R.symm.trans hr⟩
      · convert hLF.2 using 3; ext W; simp only [mem_filter]
        exact and_congr_right fun _ => ⟨fun hr => hr_R.trans hr, fun hr => hr_R.symm.trans hr⟩
    have hc := hCaseB h12.symm d1.LvI hR1_I hR1_C1 d2.LvII hL2_II hL2_C2
    rcases h516 with ⟨_, _, _, hd⟩ | ⟨_, hb, _, hd⟩ | ⟨_, hb, _, hd⟩ | ⟨_, hb, _, hd⟩ <;> omega
  -- No odd closed walks in H
  have hno_odd : ∀ C : Finset (Finset V), ∀ w : H.Walk C C, Even w.length := by
    intro C w
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    let rec hwalk {A B : Finset (Finset V)} (w' : H.Walk A B) (hlen : 1 ≤ w'.length) :
        (Even w'.length → wOf A = wOf B) ∧
        (Odd w'.length → ∃ A', H.Adj A A' ∧ wOf A' = wOf B) :=
      match w' with
      | .nil => by simp at hlen
      | .cons (v := A1) hadj w'' => by
        cases w'' with
        | nil => exact ⟨fun he => by simp at he, fun _ => ⟨B, hadj, rfl⟩⟩
        | cons hadj2 w''' =>
          have ih' := hwalk (.cons hadj2 w''') (by simp)
          refine ⟨fun he => ?_, fun ho => ?_⟩
          · have ho' : Odd (SimpleGraph.Walk.cons hadj2 w''').length := by
              rw [SimpleGraph.Walk.length_cons] at he
              exact Nat.not_even_iff_odd.mp fun he' => by
                have := Nat.even_add_one.mp he; exact absurd he' (by simpa using this)
            obtain ⟨A2, h12, h2B⟩ := ih'.2 ho'
            exact (hwC_2step A A1 A2 hadj h12).trans h2B
          · have he' : Even (SimpleGraph.Walk.cons hadj2 w''').length := by
              rw [SimpleGraph.Walk.length_cons] at ho
              exact Nat.not_odd_iff_even.mp fun ho' => by
                have := Nat.odd_add_one.mp ho; exact absurd ho' (by simpa using this)
            exact ⟨A1, hadj, ih'.1 he'⟩
    have hlen : 1 ≤ w.length := Nat.pos_of_ne_zero fun h => by rw [h] at hodd; simp at hodd
    obtain ⟨C', hCC', hwC'⟩ := (hwalk w hlen).2 hodd
    exact hwC_adj_ne C C' hCC' hwC'.symm
  -- 2-color H by parity of walk length from component representative
  let compSet : Finset (Finset V) → Set (Finset (Finset V)) := fun C => {D | H.Reachable C D}
  let compRep : Finset (Finset V) → Finset (Finset V) := fun C =>
    Classical.choose (show (compSet C).Nonempty from ⟨C, SimpleGraph.Reachable.refl C⟩)
  have hcompRep_eq : ∀ {C1 C2}, H.Adj C1 C2 → compRep C1 = compRep C2 := by
    intro C1 C2 h12
    have hset : compSet C1 = compSet C2 := by
      ext D; simp only [compSet, Set.mem_ofPred_eq]
      exact ⟨fun h => (SimpleGraph.Adj.reachable h12).symm.trans h,
        fun h => (SimpleGraph.Adj.reachable h12).trans h⟩
    simp only [compRep, hset]
  let color : Finset (Finset V) → Prop := fun C => ∃ w : H.Walk (compRep C) C, Even w.length
  have hcolor_ne : ∀ {C1 C2}, H.Adj C1 C2 → ¬ (color C1 ↔ color C2) := by
    intro C1 C2 h12 ⟨h1, h2⟩
    have hrep := hcompRep_eq h12
    have hreach1 : H.Reachable (compRep C1) C1 :=
      (Classical.choose_spec
        (show (compSet C1).Nonempty from ⟨C1, SimpleGraph.Reachable.refl C1⟩)).symm
    obtain ⟨w1⟩ := hreach1
    by_cases hw1 : Even w1.length
    · have hw2_ex : ∃ w2 : H.Walk (compRep C1) C2, Even w2.length := by
        rw [hrep]; exact h1 ⟨w1, hw1⟩
      obtain ⟨w2, hw2⟩ := hw2_ex
      let hw_closed := w1.append (SimpleGraph.Walk.cons h12 w2.reverse)
      have hlen : hw_closed.length = w1.length + (1 + w2.length) := by
        simp only [hw_closed, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_reverse]
        omega
      have hev := hno_odd (compRep C1) hw_closed
      rw [hlen] at hev
      obtain ⟨a, ha⟩ := hw1; obtain ⟨b, hb⟩ := hw2; obtain ⟨c, hc⟩ := hev
      omega
    · have ho1 : Odd w1.length := Nat.not_even_iff_odd.mp hw1
      have hw2_ev : ¬ color C1 := fun ⟨w1', hw1'⟩ => by
        let hw_closed := w1.append w1'.reverse
        have hlen : hw_closed.length = w1.length + w1'.length := by
          simp only [hw_closed, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
        have hev := hno_odd (compRep C1) hw_closed
        rw [hlen] at hev
        obtain ⟨a, ha⟩ := ho1; obtain ⟨b, hb⟩ := hw1'; obtain ⟨c, hc⟩ := hev
        omega
      have hw2_no : ¬ color C2 := fun h => hw2_ev (h2 h)
      let hw2_walk : H.Walk (compRep C1) C2 := w1.append (SimpleGraph.Walk.cons h12 .nil)
      have hwev2 : Even hw2_walk.length := by
        simp only [hw2_walk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil]
        obtain ⟨a, ha⟩ := ho1; exact ⟨a + 1, by omega⟩
      have hc2 : color C2 := by dsimp only [color]; rw [← hrep]; exact ⟨hw2_walk, hwev2⟩
      obtain ⟨w2', hw2'⟩ := h2 hc2
      let hw_closed := w1.append w2'.reverse
      have hlen : hw_closed.length = w1.length + w2'.length := by
        simp only [hw_closed, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      have hev := hno_odd (compRep C1) hw_closed
      rw [hlen] at hev
      obtain ⟨a, ha⟩ := ho1; obtain ⟨b, hb⟩ := hw2'; obtain ⟨c, hc⟩ := hev
      omega
  -- Pick the larger side of the 2-coloring of HeavyComps
  let HC1 := HeavyComps.filter fun C => color C
  let HC2 := HeavyComps.filter fun C => ¬ color C
  have hpart_HC : ∑ C ∈ HC1, (C ∩ hmyFh G q δ).card + ∑ C ∈ HC2, (C ∩ hmyFh G q δ).card =
      (hmyFh G q δ).card := by
    have hdisj : Disjoint HC1 HC2 := by
      rw [Finset.disjoint_left]; intro C h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : HC1 ∪ HC2 = HeavyComps := by
      ext C; simp only [HC1, HC2, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : color C; exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, hc⟩
    rw [← Finset.sum_union hdisj, hunion, ← Finset.card_biUnion]
    · congr 1; ext F; simp only [mem_biUnion, mem_inter]
      constructor
      · rintro ⟨_, _, h1, h2⟩; exact h2
      · intro hF
        refine ⟨compOf F, mem_image.mpr ⟨F, hF, rfl⟩,
          mem_filter.mpr ⟨hF, SimpleGraph.Reachable.refl F⟩, hF⟩
    · intro C1 hC1 C2 hC2 hne; rw [Function.onFun, Finset.disjoint_left]; intro F h1 h2
      apply hne
      obtain ⟨a, _, rfl⟩ := mem_image.mp hC1
      obtain ⟨b, _, rfl⟩ := mem_image.mp hC2
      have ha := (mem_filter.mp (mem_inter.mp h1).1).2
      have hb := (mem_filter.mp (mem_inter.mp h2).1).2
      dsimp only [compOf] at ha hb ⊢; ext X; simp only [mem_filter]
      exact and_congr_right fun _ =>
        ⟨fun h => hb.trans (ha.symm.trans h), fun h => ha.trans (hb.symm.trans h)⟩
  let HC_big := if ∑ C ∈ HC2, (C ∩ hmyFh G q δ).card ≤ ∑ C ∈ HC1, (C ∩ hmyFh G q δ).card
    then HC1 else HC2
  have hHC_big_sub : HC_big ⊆ HeavyComps := by
    dsimp only [HC_big]; split_ifs <;> exact Finset.filter_subset _ _
  have hHC_big_ge : (hmyFh G q δ).card ≤ 2 * ∑ C ∈ HC_big, (C ∩ hmyFh G q δ).card := by
    dsimp only [HC_big]; split_ifs with h <;> omega
  have hHC_big_no_adj : ∀ C1 ∈ HC_big, ∀ C2 ∈ HC_big, ¬ H.Adj C1 C2 := by
    intro C1 hC1 C2 hC2 hadj
    apply hcolor_ne hadj
    dsimp only [HC_big] at hC1 hC2
    split_ifs at hC1 hC2
    · exact ⟨fun _ => (mem_filter.mp hC2).2, fun _ => (mem_filter.mp hC1).2⟩
    · exact ⟨fun h => absurd h (mem_filter.mp hC1).2, fun h => absurd h (mem_filter.mp hC2).2⟩
  refine ⟨HC_big.biUnion fun C => C ∩ hmyFh G q δ, ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
  · rw [Finset.card_biUnion]
    · exact hHC_big_ge
    · intro C1 hC1 C2 hC2 hne; rw [Function.onFun, Finset.disjoint_left]; intro F h1 h2
      apply hne
      obtain ⟨a, _, rfl⟩ := mem_image.mp (hHC_big_sub hC1)
      obtain ⟨b, _, rfl⟩ := mem_image.mp (hHC_big_sub hC2)
      have ha := (mem_filter.mp (mem_inter.mp h1).1).2
      have hb := (mem_filter.mp (mem_inter.mp h2).1).2
      dsimp only [compOf] at ha hb ⊢; ext X; simp only [mem_filter]
      exact and_congr_right fun _ =>
        ⟨fun h => hb.trans (ha.symm.trans h), fun h => ha.trans (hb.symm.trans h)⟩
  · intro F1 hF1 F2 hF2 hne
    obtain ⟨C1, hC1, hF1_C1⟩ := mem_biUnion.mp hF1
    obtain ⟨C2, hC2, hF2_C2⟩ := mem_biUnion.mp hF2
    by_cases hC12 : C1 = C2
    · subst hC12
      exact (hC_prop C1 (hHC_big_sub hC1)).2.2.2.1 F1 (mem_inter.mp hF1_C1).1
        F2 (mem_inter.mp hF2_C2).1 hne
    · by_contra hne1
      exact hHC_big_no_adj C1 hC1 C2 hC2
        ⟨hHC_big_sub hC1, hHC_big_sub hC2, hC12, F1, (mem_inter.mp hF1_C1).1,
          F2, (mem_inter.mp hF2_C2).1, hne1⟩

end HmySection5_2

end Erdos60Ws45
