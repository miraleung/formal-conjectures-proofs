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

public import Erdos81.Defs

/-!
# Edge-coloring, Galvin's Theorem, and Core-Exterior Clique Edge Partitions

Standalone formalization of edge-coloring and clique-edge-partition lemmas for Erdős Problem 81:
- `IsProperEdgeColoring`: proper `k`-edge-coloring of a simple graph
- `exists_proper_edgeColoring_of_degenerate`: `(Δ + d)`-edge-coloring for `d`-degenerate graphs
- `exists_equitable_edgeColoring`: equitable balancing of proper `k`-edge-colorings
- `galvin_complete_bipartite`: Galvin's list edge-coloring theorem for `K_{a,a}`
- `lemma_4_1`: core-edge triangle extension
- `lemma_4_2`: core-exterior clique edge partition
-/

@[expose] public section

namespace Ws59Partition

open SimpleGraph

/-- A proper `k`-edge-coloring of a simple graph `G`. -/
def IsProperEdgeColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) (col : Sym2 V → Fin k) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → col s(u, v) ≠ col s(u, w)

/- ### Lemma 2.4a: Degenerate edge-coloring -/

private lemma exists_proper_edgeColoring_restrict {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ)
    (hdeg : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ d)
    (hk : 0 < Δ + d) (S : Finset V) :
    ∃ col : Sym2 V → Fin (Δ + d),
      ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj u w → v ≠ w → col s(u, v) ≠ col s(u, w) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨fun _ ↦ ⟨0, hk⟩, by simp⟩
    obtain ⟨v, hvS, hvdeg⟩ := hdeg S hSne
    set S' := S.erase v
    have hS'card : S'.card < m := by
      rw [← hn]
      exact Finset.card_erase_lt_of_mem hvS
    obtain ⟨col₀, hcol₀⟩ := ih S'.card hS'card S' rfl
    set N := S.filter (G.Adj v)
    have hvN : v ∉ N := by simp [N]
    have hNS' : N ⊆ S' := by
      intro u hu
      simp only [N, Finset.mem_filter] at hu
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
    -- Color edges from `v` to `T ⊆ N` one by one
    have hstep : ∀ T : Finset V, T ⊆ N →
        ∃ col : Sym2 V → Fin (Δ + d),
          (∀ x ∈ S', ∀ y ∈ S', col s(x, y) = col₀ s(x, y)) ∧
          (∀ u ∈ T, ∀ w ∈ T, u ≠ w → col s(v, u) ≠ col s(v, w)) ∧
          (∀ u ∈ T, ∀ w ∈ S', G.Adj u w → col s(v, u) ≠ col s(u, w)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨col₀, fun _ _ _ _ ↦ rfl, by simp, by simp⟩
      | @insert u T huT ihT =>
        intro hTN
        have hTsub : T ⊆ N := Finset.Subset.trans (Finset.subset_insert u T) hTN
        obtain ⟨col, hagree, hTdisj, hTcross⟩ := ihT hTsub
        have huN : u ∈ N := hTN (Finset.mem_insert_self u T)
        have huS' : u ∈ S' := hNS' huN
        have hvu : G.Adj v u := (Finset.mem_filter.mp huN).2
        have hTlt : T.card < d := by
          have h1 : (insert u T).card ≤ N.card := Finset.card_le_card hTN
          rw [Finset.card_insert_of_notMem huT] at h1
          omega
        set Nu := S'.filter (G.Adj u)
        have hNult : Nu.card < Δ := by
          have hvNu : v ∉ Nu := by simp [Nu, S']
          have hsub : insert v Nu ⊆ G.neighborFinset u := by
            intro w hw
            rcases Finset.mem_insert.mp hw with hwv | hw'
            · rw [hwv]; exact (G.mem_neighborFinset u v).mpr hvu.symm
            · exact (G.mem_neighborFinset u w).mpr (Finset.mem_filter.mp hw').2
          have h1 : (insert v Nu).card ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hvNu, G.card_neighborFinset_eq_degree] at h1
          have h2 := hΔ u
          omega
        set F : Finset (Fin (Δ + d)) :=
          T.image (fun w ↦ col s(v, w)) ∪ Nu.image (fun w ↦ col s(u, w))
        have hFlt : F.card < Fintype.card (Fin (Δ + d)) := by
          rw [Fintype.card_fin]
          have h1 : F.card ≤ (T.image (fun w ↦ col s(v, w))).card +
              (Nu.image (fun w ↦ col s(u, w))).card := Finset.card_union_le _ _
          have h2 : (T.image (fun w ↦ col s(v, w))).card ≤ T.card := Finset.card_image_le
          have h3 : (Nu.image (fun w ↦ col s(u, w))).card ≤ Nu.card := Finset.card_image_le
          omega
        obtain ⟨c, hcF⟩ : ∃ c : Fin (Δ + d), c ∉ F := by
          by_contra hall
          push Not at hall
          have hsub : Finset.univ ⊆ F := fun x _ ↦ hall x
          have := Finset.card_le_card hsub
          rw [Finset.card_univ] at this
          omega
        refine ⟨Function.update col s(v, u) c, ?_, ?_, ?_⟩
        · intro x hx y hy
          have hne : s(x, y) ≠ s(v, u) := by
            intro heq
            have hvmem : v ∈ s(x, y) := by rw [heq]; simp
            rw [Sym2.mem_iff] at hvmem
            rcases hvmem with rfl | rfl
            · exact (Finset.mem_erase.mp hx).1 rfl
            · exact (Finset.mem_erase.mp hy).1 rfl
          rw [Function.update_of_ne hne, hagree x hx y hy]
        · intro a ha b hb hab
          have hne_vu : ∀ w ∈ T, s(v, w) ≠ s(v, u) := by
            intro w hw heq
            have hwmem : w ∈ s(v, u) := by rw [← heq]; simp
            rw [Sym2.mem_iff] at hwmem
            rcases hwmem with rfl | rfl
            · exact hvN (hTsub hw)
            · exact huT hw
          rcases Finset.mem_insert.mp ha with rfl | haT <;>
            rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact (hab rfl).elim
          · rw [Function.update_self, Function.update_of_ne (hne_vu b hbT)]
            intro heq
            exact hcF (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hbT, heq.symm⟩))
          · rw [Function.update_self, Function.update_of_ne (hne_vu a haT)]
            intro heq
            exact hcF (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, haT, heq⟩))
          · rw [Function.update_of_ne (hne_vu a haT), Function.update_of_ne (hne_vu b hbT)]
            exact hTdisj a haT b hbT hab
        · intro a ha w hw haw
          have hne_aw : s(a, w) ≠ s(v, u) := by
            intro heq
            have hvmem : v ∈ s(a, w) := by rw [heq]; simp
            rw [Sym2.mem_iff] at hvmem
            rcases hvmem with rfl | rfl
            · exact hvN (hTN ha)
            · exact (Finset.mem_erase.mp hw).1 rfl
          rw [Function.update_of_ne hne_aw]
          rcases Finset.mem_insert.mp ha with rfl | haT
          · rw [Function.update_self]
            intro heq
            have hwNu : w ∈ Nu := Finset.mem_filter.mpr ⟨hw, haw⟩
            exact hcF (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwNu, heq.symm⟩))
          · have hne_va : s(v, a) ≠ s(v, u) := by
              intro heq
              have hamem : a ∈ s(v, u) := by rw [← heq]; simp
              rw [Sym2.mem_iff] at hamem
              rcases hamem with rfl | rfl
              · exact hvN (hTsub haT)
              · exact huT haT
            rw [Function.update_of_ne hne_va]
            exact hTcross a haT w hw haw
    obtain ⟨col, hagree, hNdisj, hNcross⟩ := hstep N (Finset.Subset.refl _)
    refine ⟨col, ?_⟩
    intro a ha b hb c hc hab hac hbc
    by_cases hav : a = v
    · subst hav
      have hbN : b ∈ N := Finset.mem_filter.mpr ⟨hb, hab⟩
      have hcN : c ∈ N := Finset.mem_filter.mpr ⟨hc, hac⟩
      exact hNdisj b hbN c hcN hbc
    · have haS' : a ∈ S' := Finset.mem_erase.mpr ⟨hav, ha⟩
      by_cases hbv : b = v
      · subst hbv
        have hcS' : c ∈ S' := Finset.mem_erase.mpr ⟨hbc.symm, hc⟩
        have haN : a ∈ N := Finset.mem_filter.mpr ⟨ha, hab.symm⟩
        rw [Sym2.eq_swap]
        exact hNcross a haN c hcS' hac
      · have hbS' : b ∈ S' := Finset.mem_erase.mpr ⟨hbv, hb⟩
        by_cases hcv : c = v
        · subst hcv
          have haN : a ∈ N := Finset.mem_filter.mpr ⟨ha, hac.symm⟩
          intro heq
          apply hNcross a haN b hbS' hab
          rw [Sym2.eq_swap]
          exact heq.symm
        · have hcS' : c ∈ S' := Finset.mem_erase.mpr ⟨hcv, hc⟩
          rw [hagree a haS' b hbS', hagree a haS' c hcS']
          exact hcol₀ a haS' b hbS' c hcS' hab hac hbc

/-- Lemma 2.4a: Every `d`-degenerate graph of maximum degree at most `Δ` admits a proper
`(Δ + d)`-edge-coloring. -/
theorem exists_proper_edgeColoring_of_degenerate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ)
    (hdeg : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ d)
    (hk : 0 < Δ + d) :
    ∃ col : Sym2 V → Fin (Δ + d), IsProperEdgeColoring G (Δ + d) col := by
  obtain ⟨col, hcol⟩ := exists_proper_edgeColoring_restrict G d Δ hΔ hdeg hk Finset.univ
  exact ⟨col, fun u v w huv huw hvw ↦ hcol u (Finset.mem_univ u) v (Finset.mem_univ v)
    w (Finset.mem_univ w) huv huw hvw⟩

/- ### Lemma 2.4b: Equitable edge-coloring -/

private lemma walk_cross_edge {V : Type*} {H : SimpleGraph V} (S : Finset V)
    {u w : V} (p : H.Walk u w) (hu : u ∈ S) (hw : w ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, H.Adj x y := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons a b c hab p' ih =>
    by_cases hb : b ∈ S
    · exact ih hb hw
    · exact ⟨a, hu, b, hb, hab⟩

private lemma card_component_le_edges_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent]
    (K : H.ConnectedComponent) :
    (Finset.univ.filter (fun v : V ↦ H.connectedComponentMk v = K)).card ≤
      (H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, H.connectedComponentMk x = K)).card + 1 := by
  set VK := Finset.univ.filter (fun v : V ↦ H.connectedComponentMk v = K)
  set EK := H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, H.connectedComponentMk x = K)
  obtain ⟨v₀, hv₀⟩ := K.nonempty_supp
  have hv₀K : H.connectedComponentMk v₀ = K := hv₀
  have hv₀VK : v₀ ∈ VK := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀K⟩
  have hgrow : ∀ n : ℕ, ∀ S : Finset V, ∀ F : Finset (Sym2 V),
      S ⊆ VK → v₀ ∈ S → F ⊆ EK → (∀ e ∈ F, ∀ x ∈ e, x ∈ S) →
      S.card = F.card + 1 → (VK \ S).card = n → VK.card ≤ EK.card + 1 := by
    intro n
    induction n with
    | zero =>
      intro S F hSVK _ hFEK _ hcard hdiff
      have hVKeq : VK = S := by
        have h1 : VK \ S = ∅ := Finset.card_eq_zero.mp hdiff
        exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1) hSVK
      rw [hVKeq, hcard]
      exact Nat.add_le_add_right (Finset.card_le_card hFEK) 1
    | succ n ih =>
      intro S F hSVK hv₀S hFEK hFS hcard hdiff
      have hne : (VK \ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne
      have hwVK : w ∈ VK := (Finset.mem_sdiff.mp hw).1
      have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
      have hreach : H.Reachable v₀ w := by
        rw [← SimpleGraph.ConnectedComponent.eq]
        exact (Finset.mem_filter.mp hv₀VK).2.trans (Finset.mem_filter.mp hwVK).2.symm
      obtain ⟨p⟩ := hreach
      obtain ⟨x, hxS, y, hyS, hxy⟩ := walk_cross_edge S p hv₀S hwS
      have hxK : H.connectedComponentMk x = K := (Finset.mem_filter.mp (hSVK hxS)).2
      have hyK : H.connectedComponentMk y = K := by
        rw [← hxK]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm
      have hyVK : y ∈ VK := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyK⟩
      have hxyEK : s(x, y) ∈ EK := by
        refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hxy, ?_⟩
        intro z hz
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> assumption
      have hxyF : s(x, y) ∉ F := by
        intro hmem
        exact hyS (hFS s(x, y) hmem y (by simp))
      refine ih (insert y S) (insert s(x, y) F) ?_ ?_ ?_ ?_ ?_ ?_
      · exact Finset.insert_subset_iff.mpr ⟨hyVK, hSVK⟩
      · exact Finset.mem_insert_of_mem hv₀S
      · exact Finset.insert_subset_iff.mpr ⟨hxyEK, hFEK⟩
      · intro e he z hz
        rcases Finset.mem_insert.mp he with rfl | heF
        · rw [Sym2.mem_iff] at hz
          rcases hz with hzx | hzy
          · rw [hzx]; exact Finset.mem_insert_of_mem hxS
          · rw [hzy]; exact Finset.mem_insert_self y S
        · exact Finset.mem_insert_of_mem (hFS e heF z hz)
      · rw [Finset.card_insert_of_notMem hyS, Finset.card_insert_of_notMem hxyF, hcard]
      · have h1 : VK \ insert y S = (VK \ S).erase y := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hyVK, hyS⟩), hdiff]
        simp
  exact hgrow (VK \ {v₀}).card {v₀} ∅ (Finset.singleton_subset_iff.mpr hv₀VK)
    (Finset.mem_singleton_self v₀) (Finset.empty_subset _) (by simp) (by simp) rfl

private lemma two_mul_matching_le_verts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (col : Sym2 V → Fin k) (hcol : IsProperEdgeColoring G k col)
    (c : Fin k) (S : Finset V) :
    2 * (G.edgeFinset.filter (fun e ↦ col e = c ∧ ∀ x ∈ e, x ∈ S)).card ≤ S.card := by
  let M : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ col s(u, v) = c ∧ u ∈ S ∧ v ∈ S
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1, h.2.2.2, h.2.2.1⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  let : DecidableRel M.Adj := fun u v ↦ by dsimp [M]; infer_instance
  have hE : M.edgeFinset = G.edgeFinset.filter (fun e ↦ col e = c ∧ ∀ x ∈ e, x ∈ S) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeSet, M]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, fun x hx ↦ ?_⟩
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h3 u (by simp), h3 v (by simp)⟩
  rw [← hE]
  have hsum : ∑ v : V, M.degree v = 2 * M.edgeFinset.card := M.sum_degrees_eq_twice_card_edges
  rw [← hsum]
  calc
    ∑ v : V, M.degree v = ∑ v ∈ S, M.degree v + ∑ v ∈ Sᶜ, M.degree v := by
      rw [← Finset.sum_add_sum_compl S]
    _ = ∑ v ∈ S, M.degree v := by
      have h0 : ∑ v ∈ Sᶜ, M.degree v = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        rw [← M.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hadj := (M.mem_neighborFinset v w).mp hw
        exact (Finset.mem_compl.mp hv) hadj.2.2.1
      omega
    _ ≤ ∑ _v ∈ S, 1 := by
      apply Finset.sum_le_sum
      intro v _
      rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      have h1 := (M.mem_neighborFinset v w₁).mp hw₁
      have h2 := (M.mem_neighborFinset v w₂).mp hw₂
      by_contra hne
      exact hcol v w₁ w₂ h1.1 h2.1 hne (h1.2.1.trans h2.2.1.symm)
    _ = S.card := by simp

/-- Lemma 2.4b: Any proper `k`-edge-coloring of a finite graph can be balanced into an equitable
proper `k`-edge-coloring where every color class has size at most `⌈|E(G)| / k⌉`. -/
theorem exists_equitable_edgeColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (col : Sym2 V → Fin k) (hcol : IsProperEdgeColoring G k col) :
    ∃ col' : Sym2 V → Fin k, IsProperEdgeColoring G k col' ∧
      ∀ c : Fin k, (G.edgeFinset.filter (fun e ↦ col' e = c)).card ≤ (G.edgeFinset.card + k - 1) / k := by
  let Φ : (Sym2 V → Fin k) → ℕ :=
    fun f ↦ ∑ c : Fin k, ((G.edgeFinset.filter (fun e ↦ f e = c)).card) ^ 2
  generalize hΦ : Φ col = E
  induction E using Nat.strong_induction_on generalizing col with
  | h E ih =>
    by_cases heq : ∀ c : Fin k,
        (G.edgeFinset.filter (fun e ↦ col e = c)).card ≤ (G.edgeFinset.card + k - 1) / k
    · exact ⟨col, hcol, heq⟩
    push Not at heq
    obtain ⟨c₁, hc₁⟩ := heq
    set sz : Fin k → ℕ := fun c ↦ (G.edgeFinset.filter (fun e ↦ col e = c)).card
    have hsum_sz : ∑ c : Fin k, sz c = G.edgeFinset.card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := G.edgeFinset) (t := Finset.univ)
        (f := col) (fun e _ ↦ Finset.mem_univ (col e))
      exact h1.symm
    -- Find c₂ with sz c₂ + 2 ≤ sz c₁
    have hc₂_ex : ∃ c₂ : Fin k, sz c₂ + 2 ≤ sz c₁ := by
      by_contra hall
      push Not at hall
      have hc₁' : (G.edgeFinset.card + k - 1) / k < sz c₁ := hc₁
      have hs1_pos : 1 ≤ sz c₁ := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hc₁')
      have hdiv : G.edgeFinset.card + k - 1 < sz c₁ * k := (Nat.div_lt_iff_lt_mul hk).mp hc₁'
      have hlow : ∀ c : Fin k, sz c₁ - 1 ≤ sz c := fun c ↦ by have := hall c; omega
      have hsum_ge : sz c₁ + (k - 1) * (sz c₁ - 1) ≤ ∑ c : Fin k, sz c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁)]
        apply Nat.add_le_add_left
        calc
          (k - 1) * (sz c₁ - 1) = ∑ _c ∈ Finset.univ.erase c₁, (sz c₁ - 1) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₁),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ c ∈ Finset.univ.erase c₁, sz c :=
            Finset.sum_le_sum (fun c _ ↦ hlow c)
      rw [hsum_sz] at hsum_ge
      have hmul : sz c₁ + (k - 1) * (sz c₁ - 1) = k * (sz c₁ - 1) + 1 := by
        cases k with
        | zero => omega
        | succ k' =>
          have : sz c₁ = (sz c₁ - 1) + 1 := by omega
          simp only [Nat.add_sub_cancel]
          nth_rw 1 [this]
          ring
      have hmul2 : sz c₁ * k = k * (sz c₁ - 1) + k := by
        have : sz c₁ = (sz c₁ - 1) + 1 := by omega
        nth_rw 1 [this]
        ring
      omega
    obtain ⟨c₂, hc₂⟩ := hc₂_ex
    have hc12 : c₁ ≠ c₂ := by
      intro h; subst h; omega
    -- Subgraph H of edges colored c₁ or c₂
    let H : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ (col s(u, v) = c₁ ∨ col s(u, v) = c₂)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
        loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
    let : DecidableRel H.Adj := fun u v ↦ by dsimp [H]; infer_instance
    let : DecidableEq H.ConnectedComponent := Classical.decEq _
    let : Fintype H.ConnectedComponent := Fintype.ofFinite _
    -- Count c₁-edges and c₂-edges in each connected component of H
    let compOf : Sym2 V → Option H.ConnectedComponent :=
      Sym2.lift ⟨fun u v ↦ if H.Adj u v then some (H.connectedComponentMk u) else none,
        fun u v ↦ by
          by_cases h : H.Adj u v
          · have h' : H.Adj v u := h.symm
            simp only [h, h', ↓reduceIte]
            exact congrArg some (SimpleGraph.ConnectedComponent.eq.mpr h.reachable)
          · have h' : ¬ H.Adj v u := fun hv ↦ h hv.symm
            simp [h, h']⟩
    have hcomp_eq : ∀ u v : V, H.Adj u v →
        compOf s(u, v) = some (H.connectedComponentMk u) := by
      intro u v h; simp [compOf, h]
    have hcomp_all : ∀ (e : Sym2 V) (K : H.ConnectedComponent),
        e ∈ H.edgeFinset → (compOf e = some K ↔ ∀ x ∈ e, H.connectedComponentMk x = K) := by
      intro e K he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := H.mem_edgeFinset.mp he
        rw [hcomp_eq u v huv, Option.some.injEq]
        constructor
        · intro h x hx
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact h
          · rw [← h]
            exact (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable).symm
        · intro h
          exact h u (by simp)
    -- Every c₁-edge and c₂-edge of G lies in H.edgeFinset
    have hE1_sub : G.edgeFinset.filter (fun e ↦ col e = c₁) ⊆ H.edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
        exact ⟨he.1, Or.inl he.2⟩
    have hE2_sub : G.edgeFinset.filter (fun e ↦ col e = c₂) ⊆ H.edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
        exact ⟨he.1, Or.inr he.2⟩
    let aK : H.ConnectedComponent → ℕ := fun K ↦
      (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ∀ x ∈ e, H.connectedComponentMk x = K)).card
    let bK : H.ConnectedComponent → ℕ := fun K ↦
      (G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ∀ x ∈ e, H.connectedComponentMk x = K)).card
    -- Sum over components equals sz c₁ and sz c₂
    have hsum_a : ∑ K : H.ConnectedComponent, aK K = sz c₁ := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := G.edgeFinset.filter (fun e ↦ col e = c₁))
        (t := (Finset.univ : Finset H.ConnectedComponent).image some)
        (f := compOf) (by
          intro e he
          have heH : e ∈ H.edgeFinset := hE1_sub he
          induction e using Sym2.ind with
          | _ u v =>
            have huv : H.Adj u v := H.mem_edgeFinset.mp heH
            rw [hcomp_eq u v huv]
            exact Finset.mem_image_of_mem some (Finset.mem_univ _))
      rw [Finset.sum_image (fun _ _ _ _ h' ↦ Option.some.inj h')] at h
      rw [show sz c₁ = (G.edgeFinset.filter (fun e ↦ col e = c₁)).card from rfl, h]
      apply Finset.sum_congr rfl
      intro K _
      dsimp only [aK]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨heG, hce, hall⟩
        have heH : e ∈ H.edgeFinset := hE1_sub (Finset.mem_filter.mpr ⟨heG, hce⟩)
        exact ⟨⟨heG, hce⟩, (hcomp_all e K heH).mpr hall⟩
      · rintro ⟨⟨heG, hce⟩, hcomp⟩
        have heH : e ∈ H.edgeFinset := hE1_sub (Finset.mem_filter.mpr ⟨heG, hce⟩)
        exact ⟨heG, hce, (hcomp_all e K heH).mp hcomp⟩
    have hsum_b : ∑ K : H.ConnectedComponent, bK K = sz c₂ := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := G.edgeFinset.filter (fun e ↦ col e = c₂))
        (t := (Finset.univ : Finset H.ConnectedComponent).image some)
        (f := compOf) (by
          intro e he
          have heH : e ∈ H.edgeFinset := hE2_sub he
          induction e using Sym2.ind with
          | _ u v =>
            have huv : H.Adj u v := H.mem_edgeFinset.mp heH
            rw [hcomp_eq u v huv]
            exact Finset.mem_image_of_mem some (Finset.mem_univ _))
      rw [Finset.sum_image (fun _ _ _ _ h' ↦ Option.some.inj h')] at h
      rw [show sz c₂ = (G.edgeFinset.filter (fun e ↦ col e = c₂)).card from rfl, h]
      apply Finset.sum_congr rfl
      intro K _
      dsimp only [bK]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨heG, hce, hall⟩
        have heH : e ∈ H.edgeFinset := hE2_sub (Finset.mem_filter.mpr ⟨heG, hce⟩)
        exact ⟨⟨heG, hce⟩, (hcomp_all e K heH).mpr hall⟩
      · rintro ⟨⟨heG, hce⟩, hcomp⟩
        have heH : e ∈ H.edgeFinset := hE2_sub (Finset.mem_filter.mpr ⟨heG, hce⟩)
        exact ⟨heG, hce, (hcomp_all e K heH).mp hcomp⟩
    -- Pick a component K with bK K < aK K
    have hK_ex : ∃ K : H.ConnectedComponent, bK K < aK K := by
      by_contra hall
      push Not at hall
      have hle : ∑ K : H.ConnectedComponent, aK K ≤ ∑ K : H.ConnectedComponent, bK K :=
        Finset.sum_le_sum (fun K _ ↦ hall K)
      rw [hsum_a, hsum_b] at hle
      omega
    obtain ⟨K, hKgt⟩ := hK_ex
    -- Show aK K ≤ bK K + 1 using matching bound + connectivity bound
    have hKle : aK K ≤ bK K + 1 := by
      set VK := Finset.univ.filter (fun v : V ↦ H.connectedComponentMk v = K)
      have h1 : 2 * aK K ≤ VK.card := by
        have haK_eq : aK K =
            (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ∀ x ∈ e, x ∈ VK)).card := by
          dsimp only [aK]; congr 1; ext e; simp [VK]
        rw [haK_eq]
        exact two_mul_matching_le_verts G col hcol c₁ VK
      have h2 : VK.card ≤
          (H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, H.connectedComponentMk x = K)).card + 1 :=
        card_component_le_edges_add_one H K
      have h3 : (H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, H.connectedComponentMk x = K)).card =
          aK K + bK K := by
        have hunion : H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, H.connectedComponentMk x = K) =
            G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ∀ x ∈ e, H.connectedComponentMk x = K) ∪
            G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ∀ x ∈ e, H.connectedComponentMk x = K) := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_filter, Finset.mem_union, SimpleGraph.mem_edgeFinset,
              SimpleGraph.mem_edgeSet, H]
            tauto
        have hdisj : Disjoint
            (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ∀ x ∈ e, H.connectedComponentMk x = K))
            (G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ∀ x ∈ e, H.connectedComponentMk x = K)) := by
          rw [Finset.disjoint_left]
          intro e h1' h2'
          exact hc12 ((Finset.mem_filter.mp h1').2.1.symm.trans (Finset.mem_filter.mp h2').2.1)
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      omega
    have hKeq : aK K = bK K + 1 := by omega
    -- Swap c₁ ↔ c₂ on edges of K
    let swap12 : Fin k → Fin k := Equiv.swap c₁ c₂
    let col' : Sym2 V → Fin k := fun e ↦
      if (∀ x ∈ e, H.connectedComponentMk x = K) then swap12 (col e) else col e
    have hcol'_proper : IsProperEdgeColoring G k col' := by
      intro u v w huv huw hvw
      have hval : ∀ x y : V, G.Adj x y →
          col' s(x, y) = if H.connectedComponentMk x = K then swap12 (col s(x, y)) else col s(x, y) := by
        intro x y hxy
        dsimp [col']
        by_cases hxK : H.connectedComponentMk x = K
        · simp only [hxK, ↓reduceIte]
          by_cases h12 : col s(x, y) = c₁ ∨ col s(x, y) = c₂
          · have hHxy : H.Adj x y := ⟨hxy, h12⟩
            have hyK : H.connectedComponentMk y = K := by
              rw [← hxK]
              exact (SimpleGraph.ConnectedComponent.eq.mpr hHxy.reachable).symm
            have hallK : ∀ z ∈ s(x, y), H.connectedComponentMk z = K := by
              intro z hz; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
            simp [hallK]
          · push Not at h12
            have hfix : swap12 (col s(x, y)) = col s(x, y) :=
              Equiv.swap_apply_of_ne_of_ne h12.1 h12.2
            split_ifs <;> simp [hfix]
        · simp only [hxK, ↓reduceIte]
          have hnot : ¬ (∀ z ∈ s(x, y), H.connectedComponentMk z = K) :=
            fun hall ↦ hxK (hall x (by simp))
          rw [ite_eq_right hnot]
      rw [hval u v huv, hval u w huw]
      split_ifs
      · exact (Equiv.swap c₁ c₂).injective.ne (hcol u v w huv huw hvw)
      · exact hcol u v w huv huw hvw
    -- Compute color class sizes of col'
    set sz' : Fin k → ℕ := fun c ↦ (G.edgeFinset.filter (fun e ↦ col' e = c)).card
    have hsz'_other : ∀ c : Fin k, c ≠ c₁ → c ≠ c₂ → sz' c = sz c := by
      intro c hc1 hc2
      dsimp only [sz', sz]; congr 1; ext e
      simp only [Finset.mem_filter, col', swap12]
      constructor
      · rintro ⟨he, hce⟩
        refine ⟨he, ?_⟩
        split_ifs at hce with hK'
        · have hne1 : col e ≠ c₁ := by
            intro h; rw [h, Equiv.swap_apply_left] at hce; exact hc2 hce.symm
          have hne2 : col e ≠ c₂ := by
            intro h; rw [h, Equiv.swap_apply_right] at hce; exact hc1 hce.symm
          rwa [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hce
        · exact hce
      · rintro ⟨he, hce⟩
        refine ⟨he, ?_⟩
        split_ifs
        · rw [hce, Equiv.swap_apply_of_ne_of_ne hc1 hc2]
        · exact hce
    have hsz'_c1 : sz' c₁ = sz c₁ - 1 := by
      have hset : G.edgeFinset.filter (fun e ↦ col' e = c₁) =
          (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K)) ∪
          (G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ∀ x ∈ e, H.connectedComponentMk x = K)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_union, col']
        constructor
        · rintro ⟨he, hce⟩
          split_ifs at hce with hK'
          · right
            have : col e = c₂ := by
              have hinv := congrArg swap12 hce
              simp [swap12] at hinv
              exact hinv
            exact ⟨he, this, hK'⟩
          · left; exact ⟨he, hce, hK'⟩
        · rintro (⟨he, hce, hK'⟩ | ⟨he, hce, hK'⟩)
          · exact ⟨he, by rw [ite_eq_right hK', hce]⟩
          · exact ⟨he, by rw [ite_eq_left hK', hce]; simp [swap12]⟩
      have hdisj : Disjoint
          (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K))
          (G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ∀ x ∈ e, H.connectedComponentMk x = K)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      have hsplit : sz c₁ =
          (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K)).card +
          aK K := by
        have hun : G.edgeFinset.filter (fun e ↦ col e = c₁) =
            G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K) ∪
            G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ∀ x ∈ e, H.connectedComponentMk x = K) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_union]; tauto
        have hd : Disjoint
            (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K))
            (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ∀ x ∈ e, H.connectedComponentMk x = K)) := by
          rw [Finset.disjoint_left]
          intro e h1 h2; exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
        change (G.edgeFinset.filter (fun e ↦ col e = c₁)).card = _
        rw [hun, Finset.card_union_of_disjoint hd]
      have hcard : sz' c₁ =
          (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K)).card +
          bK K := by
        change (G.edgeFinset.filter (fun e ↦ col' e = c₁)).card = _
        rw [hset, Finset.card_union_of_disjoint hdisj]
      omega
    have hsz'_c2 : sz' c₂ = sz c₂ + 1 := by
      have hset : G.edgeFinset.filter (fun e ↦ col' e = c₂) =
          (G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K)) ∪
          (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ∀ x ∈ e, H.connectedComponentMk x = K)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_union, col']
        constructor
        · rintro ⟨he, hce⟩
          split_ifs at hce with hK'
          · right
            have : col e = c₁ := by
              have hinv := congrArg swap12 hce
              simp [swap12] at hinv
              exact hinv
            exact ⟨he, this, hK'⟩
          · left; exact ⟨he, hce, hK'⟩
        · rintro (⟨he, hce, hK'⟩ | ⟨he, hce, hK'⟩)
          · exact ⟨he, by rw [ite_eq_right hK', hce]⟩
          · exact ⟨he, by rw [ite_eq_left hK', hce]; simp [swap12]⟩
      have hdisj : Disjoint
          (G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K))
          (G.edgeFinset.filter (fun e ↦ col e = c₁ ∧ ∀ x ∈ e, H.connectedComponentMk x = K)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      have hsplit : sz c₂ =
          (G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K)).card +
          bK K := by
        have hun : G.edgeFinset.filter (fun e ↦ col e = c₂) =
            G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K) ∪
            G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ∀ x ∈ e, H.connectedComponentMk x = K) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_union]; tauto
        have hd : Disjoint
            (G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K))
            (G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ∀ x ∈ e, H.connectedComponentMk x = K)) := by
          rw [Finset.disjoint_left]
          intro e h1 h2; exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
        change (G.edgeFinset.filter (fun e ↦ col e = c₂)).card = _
        rw [hun, Finset.card_union_of_disjoint hd]
      have hcard : sz' c₂ =
          (G.edgeFinset.filter (fun e ↦ col e = c₂ ∧ ¬ ∀ x ∈ e, H.connectedComponentMk x = K)).card +
          aK K := by
        change (G.edgeFinset.filter (fun e ↦ col' e = c₂)).card = _
        rw [hset, Finset.card_union_of_disjoint hdisj]
      omega
    -- Show Φ col' < Φ col = E
    have hΦlt : Φ col' < E := by
      rw [← hΦ]
      change ∑ c : Fin k, (sz' c) ^ 2 < ∑ c : Fin k, (sz c) ^ 2
      have hrest : ∑ c ∈ (Finset.univ.erase c₁).erase c₂, (sz' c) ^ 2 =
          ∑ c ∈ (Finset.univ.erase c₁).erase c₂, (sz c) ^ 2 := by
        apply Finset.sum_congr rfl
        intro c hc
        have h1 : c ≠ c₂ := (Finset.mem_erase.mp hc).1
        have h2 : c ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        rw [hsz'_other c h2 h1]
      have hc2mem : c₂ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ c₂⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁),
          ← Finset.add_sum_erase _ _ hc2mem]
      rw [← Finset.add_sum_erase _ (fun c ↦ (sz c) ^ 2) (Finset.mem_univ c₁),
          ← Finset.add_sum_erase _ (fun c ↦ (sz c) ^ 2) hc2mem]
      rw [hrest, hsz'_c1, hsz'_c2]
      have hsq : (sz c₁ - 1) ^ 2 + (sz c₂ + 1) ^ 2 < (sz c₁) ^ 2 + (sz c₂) ^ 2 := by
        zify [show 1 ≤ sz c₁ by omega]
        nlinarith
      omega
    exact ih (Φ col') hΦlt col' hcol'_proper rfl

/- ### Galvin's Theorem for `K_{a,a}` -/

private def galvinDigraph {a : ℕ} [NeZero a] (p q : Fin a × Fin a) : Prop :=
  (p.1 = q.1 ∧ (p.1 + p.2).val < (q.1 + q.2).val) ∨
  (p.2 = q.2 ∧ (q.1 + q.2).val < (p.1 + p.2).val)

private instance {a : ℕ} [NeZero a] : DecidableRel (@galvinDigraph a _) :=
  fun p q ↦ by unfold galvinDigraph; infer_instance

private lemma galvinDigraph_outdeg {a : ℕ} [NeZero a] (p : Fin a × Fin a) :
    (Finset.univ.filter (galvinDigraph p)).card = a - 1 := by
  rcases p with ⟨i, j⟩
  set r := (i + j).val
  have hr : r < a := (i + j).isLt
  set rowSet : Finset (Fin a × Fin a) :=
    (Finset.univ.filter (fun j' : Fin a ↦ r < (i + j').val)).image (fun j' ↦ (i, j'))
  set colSet : Finset (Fin a × Fin a) :=
    (Finset.univ.filter (fun i' : Fin a ↦ (i' + j).val < r)).image (fun i' ↦ (i', j))
  have hunion : Finset.univ.filter (galvinDigraph (i, j)) = rowSet ∪ colSet := by
    ext ⟨i', j'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      galvinDigraph, rowSet, colSet, r, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact Or.inl ⟨j', h, rfl, rfl⟩
      · exact Or.inr ⟨i', h, rfl, rfl⟩
    · rintro (⟨j'', h, rfl, rfl⟩ | ⟨i'', h, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, h⟩
  have hdisj : Disjoint rowSet colSet := by
    rw [Finset.disjoint_left]
    intro ⟨i', j'⟩ h1 h2
    simp only [rowSet, colSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq] at h1 h2
    obtain ⟨_, h1lt, rfl, rfl⟩ := h1
    obtain ⟨_, h2lt, rfl, rfl⟩ := h2
    omega
  have hrow : rowSet.card = a - 1 - r := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    have hbij : (Finset.univ.filter (fun j' : Fin a ↦ r < (i + j').val)).card =
        (Finset.univ.filter (fun x : Fin a ↦ r < x.val)).card := by
      refine Finset.card_bij (fun j' _ ↦ i + j') ?_ ?_ ?_
      · intro j' hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢; exact hj'
      · intro a₁ _ a₂ _ h; exact add_left_cancel h
      · intro x hx
        refine ⟨x - i, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simpa using hx
    rw [hbij]
    have hbij2 : (Finset.univ.filter (fun x : Fin a ↦ r < x.val)).card =
        (Finset.Ioo r a).card := by
      refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_Ioo.mpr ⟨hx, x.isLt⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Ioo] at hk
        exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
    rw [hbij2, Nat.card_Ioo]
    omega
  have hcol : colSet.card = r := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    have hbij : (Finset.univ.filter (fun i' : Fin a ↦ (i' + j).val < r)).card =
        (Finset.univ.filter (fun x : Fin a ↦ x.val < r)).card := by
      refine Finset.card_bij (fun i' _ ↦ i' + j) ?_ ?_ ?_
      · intro i' hi'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢; exact hi'
      · intro a₁ _ a₂ _ h; exact add_right_cancel h
      · intro x hx
        refine ⟨x - j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simpa using hx
    rw [hbij]
    have hbij2 : (Finset.univ.filter (fun x : Fin a ↦ x.val < r)).card =
        (Finset.range r).card := by
      refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_range.mpr hx
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, lt_trans hk hr⟩, by simp [hk], rfl⟩
    rw [hbij2, Finset.card_range]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hrow, hcol]
  omega

/-- Gale–Shapley stable matching proves kernel-perfectness of `galvinDigraph`. -/
private lemma galvinDigraph_kernel {a : ℕ} [NeZero a] (S : Finset (Fin a × Fin a)) :
    ∃ K ⊆ S, (∀ u ∈ K, ∀ v ∈ K, ¬ galvinDigraph u v) ∧
      (∀ u ∈ S, u ∉ K → ∃ v ∈ K, galvinDigraph u v) := by
  let propOf : Finset (Fin a × Fin a) → Finset (Fin a × Fin a) := fun A ↦
    A.filter (fun p ↦ ∀ j' : Fin a, (p.1, j') ∈ A → (p.1 + j').val ≤ (p.1 + p.2).val)
  have hrow_uniq : ∀ (A : Finset (Fin a × Fin a)) (i j₁ j₂ : Fin a),
      (i, j₁) ∈ propOf A → (i, j₂) ∈ propOf A → j₁ = j₂ := by
    intro A i j₁ j₂ h1 h2
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    have hle1 : (i + j₂).val ≤ (i + j₁).val := h1'.2 j₂ h2'.1
    have hle2 : (i + j₁).val ≤ (i + j₂).val := h2'.2 j₁ h1'.1
    have heq : i + j₁ = i + j₂ := Fin.ext (le_antisymm hle2 hle1)
    exact add_left_cancel heq
  have hloop : ∀ m : ℕ, ∀ A : Finset (Fin a × Fin a), A.card = m → A ⊆ S →
      (∀ p ∈ S, p ∉ A → ∃ i' : Fin a, (i', p.2) ∈ propOf A ∧ (i' + p.2).val < (p.1 + p.2).val) →
      ∃ K ⊆ S, (∀ u ∈ K, ∀ v ∈ K, ¬ galvinDigraph u v) ∧
        (∀ u ∈ S, u ∉ K → ∃ v ∈ K, galvinDigraph u v) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A hAcard hAS hInv
      by_cases hcol_uniq : ∀ i₁ i₂ j : Fin a,
          (i₁, j) ∈ propOf A → (i₂, j) ∈ propOf A → i₁ = i₂
      · refine ⟨propOf A, Finset.Subset.trans (Finset.filter_subset _ _) hAS, ?_, ?_⟩
        · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hD
          rcases hD with ⟨heq1, hlt⟩ | ⟨heq2, hlt⟩
          · dsimp only at heq1 hlt
            subst heq1
            have := hrow_uniq A i₁ j₁ j₂ h1 h2; subst this; exact lt_irrefl _ hlt
          · dsimp only at heq2 hlt
            subst heq2
            have := hcol_uniq i₁ i₂ j₁ h1 h2; subst this; exact lt_irrefl _ hlt
        · intro ⟨i, j⟩ hS hnotK
          by_cases hA : (i, j) ∈ A
          · set rowA := Finset.univ.filter (fun j' : Fin a ↦ (i, j') ∈ A)
            have hrowne : rowA.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA⟩⟩
            obtain ⟨j', hj'mem, hj'max⟩ :=
              rowA.exists_max_image (fun x : Fin a ↦ (i + x).val) hrowne
            have hj'A : (i, j') ∈ A := (Finset.mem_filter.mp hj'mem).2
            have hj'P : (i, j') ∈ propOf A := by
              refine Finset.mem_filter.mpr ⟨hj'A, fun x hx ↦ ?_⟩
              exact hj'max x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
            have hne : j ≠ j' := fun heq ↦ hnotK (heq ▸ hj'P)
            have hle : (i + j).val ≤ (i + j').val :=
              hj'max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA⟩)
            have hne_val : (i + j).val ≠ (i + j').val := by
              intro hval
              exact hne (add_left_cancel (Fin.ext hval))
            exact ⟨(i, j'), hj'P, Or.inl ⟨rfl, lt_of_le_of_ne hle hne_val⟩⟩
          · obtain ⟨i', hi'P, hi'lt⟩ := hInv (i, j) hS hA
            exact ⟨(i', j), hi'P, Or.inr ⟨rfl, hi'lt⟩⟩
      · push Not at hcol_uniq
        obtain ⟨i₁, i₂, j₀, h1P, h2P, hne12⟩ := hcol_uniq
        have hne_val : (i₁ + j₀).val ≠ (i₂ + j₀).val := by
          intro hval
          exact hne12 (add_right_cancel (Fin.ext hval))
        -- Order so that (ia + j₀).val < (ib + j₀).val
        have hpair : ∃ ia ib : Fin a, (ia, j₀) ∈ propOf A ∧ (ib, j₀) ∈ propOf A ∧
            (ia + j₀).val < (ib + j₀).val := by
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · exact ⟨i₁, i₂, h1P, h2P, hlt⟩
          · exact ⟨i₂, i₁, h2P, h1P, hgt⟩
        obtain ⟨ia, ib, hiaP, hibP, hlt⟩ := hpair
        have hne_ab : ia ≠ ib := by intro h; subst h; omega
        have hibA : (ib, j₀) ∈ A := (Finset.mem_filter.mp hibP).1
        set A' := A.erase (ib, j₀)
        have hA'card : A'.card < m := by
          rw [← hAcard]
          exact Finset.card_erase_lt_of_mem hibA
        have hprop_keep : ∀ i j : Fin a, i ≠ ib → (i, j) ∈ propOf A → (i, j) ∈ propOf A' := by
          intro i j hi hP
          have hP' := Finset.mem_filter.mp hP
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ hi (Prod.mk.inj h).1, hP'.1⟩,
            fun x hx ↦ hP'.2 x (Finset.mem_of_mem_erase hx)⟩
        refine ih A'.card hA'card A' rfl (Finset.Subset.trans (Finset.erase_subset _ _) hAS) ?_
        intro ⟨i, j⟩ hS hnotA'
        by_cases hA : (i, j) ∈ A
        · have heq : (i, j) = (ib, j₀) := by
            by_contra hne
            exact hnotA' (Finset.mem_erase.mpr ⟨hne, hA⟩)
          rcases Prod.mk.inj heq with ⟨hi, hj⟩
          rw [hi, hj]
          exact ⟨ia, hprop_keep ia j₀ hne_ab hiaP, hlt⟩
        · obtain ⟨i', hi'P, hi'lt⟩ := hInv (i, j) hS hA
          by_cases hi'b : i' = ib
          · subst hi'b
            have hjeq : j = j₀ := hrow_uniq A i' j j₀ hi'P hibP
            rw [hjeq]
            exact ⟨ia, hprop_keep ia j₀ hne_ab hiaP, lt_trans hlt (hjeq ▸ hi'lt)⟩
          · exact ⟨i', hprop_keep i' j hi'b hi'P, hi'lt⟩
  exact hloop S.card S rfl (Finset.Subset.refl _) (fun _ hS hnotS ↦ (hnotS hS).elim)

/-- Bondy–Boppana–Siegel list-coloring lemma for kernel-perfect digraphs. -/
private lemma bondy_boppana_siegel {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (D : V → V → Prop) [DecidableRel D]
    (hker : ∀ T : Finset V, ∃ K ⊆ T, (∀ u ∈ K, ∀ v ∈ K, ¬ D u v) ∧
      (∀ u ∈ T, u ∉ K → ∃ v ∈ K, D u v))
    (d₀ : α) (S : Finset V) (L : V → Finset α)
    (hL : ∀ u ∈ S, (S.filter (D u)).card < (L u).card) :
    ∃ f : V → α, (∀ u ∈ S, f u ∈ L u) ∧ (∀ u ∈ S, ∀ v ∈ S, D u v → f u ≠ f v) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S L with
  | h m ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨fun _ ↦ d₀, by simp, by simp⟩
    obtain ⟨u₀, hu₀S⟩ := hSne
    have hLu₀ : (L u₀).Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) (hL u₀ hu₀S))
    obtain ⟨c, hcLu₀⟩ := hLu₀
    set T := S.filter (fun u ↦ c ∈ L u)
    have hu₀T : u₀ ∈ T := Finset.mem_filter.mpr ⟨hu₀S, hcLu₀⟩
    obtain ⟨K, hKT, hKindep, hKabs⟩ := hker T
    have hKS : K ⊆ S := Finset.Subset.trans hKT (Finset.filter_subset _ _)
    have hKne : K.Nonempty := by
      by_cases hu₀K : u₀ ∈ K
      · exact ⟨u₀, hu₀K⟩
      · obtain ⟨v, hvK, _⟩ := hKabs u₀ hu₀T hu₀K
        exact ⟨v, hvK⟩
    set S' := S \ K
    set L' : V → Finset α := fun u ↦ (L u).erase c
    have hS'card : S'.card < m := by
      rw [← hn]
      obtain ⟨v, hvK⟩ := hKne
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ hKS hvK)).2 hvK⟩)
    have hL' : ∀ u ∈ S', (S'.filter (D u)).card < (L' u).card := by
      intro u huS'
      have huS : u ∈ S := (Finset.mem_sdiff.mp huS').1
      have huK : u ∉ K := (Finset.mem_sdiff.mp huS').2
      by_cases hcu : c ∈ L u
      · have huT : u ∈ T := Finset.mem_filter.mpr ⟨huS, hcu⟩
        obtain ⟨v, hvK, huv⟩ := hKabs u huT huK
        have hvS : v ∈ S.filter (D u) := Finset.mem_filter.mpr ⟨hKS hvK, huv⟩
        have hvS' : v ∉ S'.filter (D u) := fun h ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hvK
        have hsub : S'.filter (D u) ⊂ S.filter (D u) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset_filter _ Finset.sdiff_subset, fun h ↦ hvS' (h ▸ hvS)⟩
        have hlt1 : (S'.filter (D u)).card < (S.filter (D u)).card := Finset.card_lt_card hsub
        have hlt2 : (S.filter (D u)).card < (L u).card := hL u huS
        have hcardL' : (L' u).card = (L u).card - 1 := Finset.card_erase_of_mem hcu
        omega
      · have hL'eq : L' u = L u := Finset.erase_eq_of_notMem hcu
        rw [hL'eq]
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
          (hL u huS)
    obtain ⟨f', hf'mem, hf'prop⟩ := ih S'.card hS'card S' L' hL' rfl
    refine ⟨fun u ↦ if u ∈ K then c else f' u, ?_, ?_⟩
    · intro u huS
      by_cases huK : u ∈ K
      · simp only [huK, ↓reduceIte]
        exact (Finset.mem_filter.mp (hKT huK)).2
      · simp only [huK, ↓reduceIte]
        exact Finset.mem_of_mem_erase (hf'mem u (Finset.mem_sdiff.mpr ⟨huS, huK⟩))
    · intro u huS v hvS huv
      by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K
      · exact (hKindep u huK v hvK huv).elim
      · simp only [huK, hvK, ↓reduceIte]
        intro h
        exact (Finset.mem_erase.mp (hf'mem v (Finset.mem_sdiff.mpr ⟨hvS, hvK⟩))).1 h.symm
      · simp only [huK, hvK, ↓reduceIte]
        intro h
        exact (Finset.mem_erase.mp (hf'mem u (Finset.mem_sdiff.mpr ⟨huS, huK⟩))).1 h
      · simp only [huK, hvK, ↓reduceIte]
        exact hf'prop u (Finset.mem_sdiff.mpr ⟨huS, huK⟩) v (Finset.mem_sdiff.mpr ⟨hvS, hvK⟩) huv

/-- Galvin's list edge-coloring theorem for `K_{a,a}`. -/
theorem galvin_complete_bipartite {a : ℕ} {α : Type*} [DecidableEq α]
    (L : Fin a → Fin a → Finset α) (hL : ∀ i j, a ≤ (L i j).card) :
    ∃ f : Fin a → Fin a → α,
      (∀ i j, f i j ∈ L i j) ∧
      (∀ i j₁ j₂, j₁ ≠ j₂ → f i j₁ ≠ f i j₂) ∧
      (∀ i₁ i₂ j, i₁ ≠ i₂ → f i₁ j ≠ f i₂ j) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have : NeZero a := ⟨ha.ne'⟩
  have hne : (L ⟨0, ha⟩ ⟨0, ha⟩).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le ha (hL ⟨0, ha⟩ ⟨0, ha⟩))
  obtain ⟨d₀, _⟩ := hne
  have hdeg : ∀ p ∈ (Finset.univ : Finset (Fin a × Fin a)),
      (Finset.univ.filter (galvinDigraph p)).card < (L p.1 p.2).card := by
    intro ⟨i, j⟩ _
    dsimp only
    rw [galvinDigraph_outdeg (i, j)]
    have := hL i j
    omega
  obtain ⟨g, hgmem, hgprop⟩ :=
    bondy_boppana_siegel galvinDigraph galvinDigraph_kernel d₀ Finset.univ (fun p ↦ L p.1 p.2) hdeg
  refine ⟨fun i j ↦ g (i, j), fun i j ↦ hgmem (i, j) (Finset.mem_univ _), ?_, ?_⟩
  · intro i j₁ j₂ hne
    have hval : (i + j₁).val ≠ (i + j₂).val := fun h ↦ hne (add_left_cancel (Fin.ext h))
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hgprop (i, j₁) (Finset.mem_univ _) (i, j₂) (Finset.mem_univ _) (Or.inl ⟨rfl, hlt⟩)
    · exact (hgprop (i, j₂) (Finset.mem_univ _) (i, j₁) (Finset.mem_univ _) (Or.inl ⟨rfl, hgt⟩)).symm
  · intro i₁ i₂ j hne
    have hval : (i₁ + j).val ≠ (i₂ + j).val := fun h ↦ hne (add_right_cancel (Fin.ext h))
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact (hgprop (i₂, j) (Finset.mem_univ _) (i₁, j) (Finset.mem_univ _) (Or.inr ⟨rfl, hlt⟩)).symm
    · exact hgprop (i₁, j) (Finset.mem_univ _) (i₂, j) (Finset.mem_univ _) (Or.inr ⟨rfl, hgt⟩)

/- ### Lemma 4.1: Core-edge triangle extension -/

private lemma common_neighbors_card_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C R P : Finset (Fin n)) (hPR : P ⊆ R) (τ : ℕ)
    (hτ : ∀ u ∈ C, (R.filter (fun r ↦ ¬ G.Adj u r)).card ≤ τ)
    {u v : Fin n} (hu : u ∈ C) (hv : v ∈ C) :
    P.card - 2 * τ ≤ (P.filter (fun r ↦ G.Adj u r ∧ G.Adj v r)).card := by
  have hunion : P = P.filter (fun r ↦ G.Adj u r ∧ G.Adj v r) ∪
      P.filter (fun r ↦ ¬ (G.Adj u r ∧ G.Adj v r)) := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (P.filter (fun r ↦ G.Adj u r ∧ G.Adj v r))
      (P.filter (fun r ↦ ¬ (G.Adj u r ∧ G.Adj v r))) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsum : (P.filter (fun r ↦ G.Adj u r ∧ G.Adj v r)).card +
      (P.filter (fun r ↦ ¬ (G.Adj u r ∧ G.Adj v r))).card = P.card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion]
  have hsub : P.filter (fun r ↦ ¬ (G.Adj u r ∧ G.Adj v r)) ⊆
      R.filter (fun r ↦ ¬ G.Adj u r) ∪ R.filter (fun r ↦ ¬ G.Adj v r) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : G.Adj u r
    · exact Or.inr ⟨hPR hr.1, fun h2 ↦ hr.2 ⟨h1, h2⟩⟩
    · exact Or.inl ⟨hPR hr.1, h1⟩
  have hbad : (P.filter (fun r ↦ ¬ (G.Adj u r ∧ G.Adj v r))).card ≤ 2 * τ := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (R.filter (fun r ↦ ¬ G.Adj u r)) (R.filter (fun r ↦ ¬ G.Adj v r))
    have h3 := hτ u hu
    have h4 := hτ v hv
    omega
  omega

private lemma greedy_internal_triangles {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C R S P₂ : Finset (Fin n)) (hSC : S ⊆ C) (hP₂R : P₂ ⊆ R)
    (a τ : ℕ) (ha : 2 ≤ a) (hSa : S.card ≤ a)
    (hτ : ∀ u ∈ C, (R.filter (fun r ↦ ¬ G.Adj u r)).card ≤ τ)
    (hP₂ : 2 * a - 3 + 2 * τ ≤ P₂.card) (d₀ : Fin n) :
    ∃ f : Sym2 (Fin n) → Fin n,
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f s(u, v) ∈ P₂ ∧ G.Adj u (f s(u, v)) ∧ G.Adj v (f s(u, v))) ∧
      (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj u w → v ≠ w → f s(u, v) ≠ f s(u, w)) := by
  set Eall := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)
  have hstep : ∀ E : Finset (Sym2 (Fin n)), E ⊆ Eall →
      ∃ f : Sym2 (Fin n) → Fin n,
        (∀ u v : Fin n, s(u, v) ∈ E → f s(u, v) ∈ P₂ ∧ G.Adj u (f s(u, v)) ∧ G.Adj v (f s(u, v))) ∧
        (∀ u v w : Fin n, s(u, v) ∈ E → s(u, w) ∈ E → v ≠ w → f s(u, v) ≠ f s(u, w)) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ ↦ d₀, by simp, by simp⟩
    | @insert e E heE ih =>
      intro hsub
      have hEsub : E ⊆ Eall := Finset.Subset.trans (Finset.subset_insert e E) hsub
      obtain ⟨f, hfmem, hfprop⟩ := ih hEsub
      have heAll : e ∈ Eall := hsub (Finset.mem_insert_self e E)
      induction e using Sym2.ind with
      | _ u v =>
        have heG : G.Adj u v := G.mem_edgeFinset.mp (Finset.mem_filter.mp heAll).1
        have huS : u ∈ S := (Finset.mem_filter.mp heAll).2 u (by simp)
        have hvS : v ∈ S := (Finset.mem_filter.mp heAll).2 v (by simp)
        have huv : u ≠ v := G.ne_of_adj heG
        set Nu := (S.erase u).erase v
        have hNucard : Nu.card = S.card - 2 := by
          have hvSu : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
          rw [Finset.card_erase_of_mem hvSu, Finset.card_erase_of_mem huS]
          omega
        set F := Nu.image (fun w ↦ f s(u, w)) ∪ Nu.image (fun w ↦ f s(v, w))
        set A := P₂.filter (fun r ↦ G.Adj u r ∧ G.Adj v r)
        have hAcard : 2 * a - 3 ≤ A.card := by
          have h1 : P₂.card - 2 * τ ≤ A.card :=
            common_neighbors_card_ge G C R P₂ hP₂R τ hτ (hSC huS) (hSC hvS)
          omega
        have hFlt : F.card < A.card := by
          have h1 : F.card ≤ (Nu.image (fun w ↦ f s(u, w))).card +
              (Nu.image (fun w ↦ f s(v, w))).card := Finset.card_union_le _ _
          have h2 : (Nu.image (fun w ↦ f s(u, w))).card ≤ Nu.card := Finset.card_image_le
          have h3 : (Nu.image (fun w ↦ f s(v, w))).card ≤ Nu.card := Finset.card_image_le
          omega
        have hne : (A \ F).Nonempty := Finset.card_pos.mp (by
          have := Finset.card_sdiff_add_card_inter A F
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := F))
          omega)
        obtain ⟨r, hr⟩ := hne
        have hrA : r ∈ A := (Finset.mem_sdiff.mp hr).1
        have hrF : r ∉ F := (Finset.mem_sdiff.mp hr).2
        have hrP₂ : r ∈ P₂ := (Finset.mem_filter.mp hrA).1
        have hru : G.Adj u r := (Finset.mem_filter.mp hrA).2.1
        have hrv : G.Adj v r := (Finset.mem_filter.mp hrA).2.2
        refine ⟨Function.update f s(u, v) r, ?_, ?_⟩
        · intro x y hxy
          rcases Finset.mem_insert.mp hxy with heq | hxyE
          · rw [heq, Function.update_self]
            have hsym := Sym2.eq_iff.mp heq
            rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hrP₂, hru, hrv⟩
            · exact ⟨hrP₂, hrv, hru⟩
          · have hne_e : s(x, y) ≠ s(u, v) := fun h ↦ heE (h ▸ hxyE)
            rw [Function.update_of_ne hne_e]
            exact hfmem x y hxyE
        · intro x y z hxy hxz hyz
          have hnot_F : ∀ w : Fin n, s(u, w) ∈ E → f s(u, w) ≠ r := by
            intro w hw heqr
            have hwAll : s(u, w) ∈ Eall := hEsub hw
            have hwS : w ∈ S := (Finset.mem_filter.mp hwAll).2 w (by simp)
            have hwu : w ≠ u := (G.ne_of_adj (G.mem_edgeFinset.mp (Finset.mem_filter.mp hwAll).1)).symm
            have hwv : w ≠ v := fun h ↦ heE (h ▸ hw)
            have hwNu : w ∈ Nu := Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwS⟩⟩
            exact hrF (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hwNu, heqr⟩))
          have hnot_Fv : ∀ w : Fin n, s(v, w) ∈ E → f s(v, w) ≠ r := by
            intro w hw heqr
            have hwAll : s(v, w) ∈ Eall := hEsub hw
            have hwS : w ∈ S := (Finset.mem_filter.mp hwAll).2 w (by simp)
            have hwv : w ≠ v := (G.ne_of_adj (G.mem_edgeFinset.mp (Finset.mem_filter.mp hwAll).1)).symm
            have hwu : w ≠ u := fun h ↦ heE (by rw [Sym2.eq_swap]; exact h ▸ hw)
            have hwNu : w ∈ Nu := Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwS⟩⟩
            exact hrF (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwNu, heqr⟩))
          rcases Finset.mem_insert.mp hxy with hxy_eq | hxyE <;>
            rcases Finset.mem_insert.mp hxz with hxz_eq | hxzE
          · have h1 := hxy_eq.trans hxz_eq.symm
            rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h1', h2'⟩
            · exact (hyz h).elim
            · have hxx : G.Adj x x := by
                have hxyG : G.Adj x y := G.mem_edgeFinset.mp (Finset.mem_filter.mp (hsub hxy)).1
                rwa [h2'] at hxyG
              exact (G.loopless.irrefl x hxx).elim
          · have hne_xz : s(x, z) ≠ s(u, v) := fun h ↦ heE (h ▸ hxzE)
            rw [hxy_eq, Function.update_self, Function.update_of_ne hne_xz]
            rcases Sym2.eq_iff.mp hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hnot_F z hxzE).symm
            · exact (hnot_Fv z hxzE).symm
          · have hne_xy : s(x, y) ≠ s(u, v) := fun h ↦ heE (h ▸ hxyE)
            rw [hxz_eq, Function.update_self, Function.update_of_ne hne_xy]
            rcases Sym2.eq_iff.mp hxz_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot_F y hxyE
            · exact hnot_Fv y hxyE
          · have hne_xy : s(x, y) ≠ s(u, v) := fun h ↦ heE (h ▸ hxyE)
            have hne_xz : s(x, z) ≠ s(u, v) := fun h ↦ heE (h ▸ hxzE)
            rw [Function.update_of_ne hne_xy, Function.update_of_ne hne_xz]
            exact hfprop x y z hxyE hxzE hyz
  obtain ⟨f, hfmem, hfprop⟩ := hstep Eall (Finset.Subset.refl _)
  refine ⟨f, ?_, ?_⟩
  · intro u hu v hv huv
    have hmem : s(u, v) ∈ Eall := by
      refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr huv, fun x hx ↦ ?_⟩
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    exact hfmem u v hmem
  · intro u hu v hv w hw huv huw hvw
    have h1 : s(u, v) ∈ Eall := by
      refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr huv, fun x hx ↦ ?_⟩
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : s(u, w) ∈ Eall := by
      refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr huw, fun x hx ↦ ?_⟩
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    exact hfprop u v w h1 h2 hvw

/-- Lemma 4.1: Core-edge triangle extension. Every edge inside `C` can be extended to a triangle
with a vertex in `R` so that incident edges inside `C` choose distinct vertices in `R`. -/
theorem lemma_4_1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C R : Finset (Fin n)) (hdisj : Disjoint C R) (hc : 3 ≤ C.card) (τ : ℕ)
    (hτ : ∀ u ∈ C, (R.filter (fun r ↦ ¬ G.Adj u r)).card ≤ τ)
    (hb : 3 * ((C.card + 1) / 2) - 3 + 4 * τ ≤ R.card) :
    ∃ f : Sym2 (Fin n) → Fin n,
      (∀ u ∈ C, ∀ v ∈ C, G.Adj u v → f s(u, v) ∈ R ∧ G.Adj u (f s(u, v)) ∧ G.Adj v (f s(u, v))) ∧
      (∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ C, G.Adj u v → G.Adj u w → v ≠ w → f s(u, v) ≠ f s(u, w)) := by
  have _ := hdisj
  set a := (C.card + 1) / 2
  have ha2 : 2 ≤ a := by omega
  have haC : a ≤ C.card := by omega
  obtain ⟨d₀, _⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  -- Split C into C₁ (size a) and C₂ (size C.card - a ≤ a)
  obtain ⟨C₁, hC₁C, hC₁card⟩ := Finset.exists_subset_card_eq haC
  set C₂ := C \ C₁
  have hC₂C : C₂ ⊆ C := Finset.sdiff_subset
  have hC₁₂disj : Disjoint C₁ C₂ := Finset.disjoint_sdiff
  have hC₂card : C₂.card ≤ a := by
    rw [Finset.card_sdiff_of_subset hC₁C, hC₁card]
    omega
  -- Split R into disjoint palettes P₁ (size a + 2*τ) and P₂ (size 2*a - 3 + 2*τ)
  have hp₁le : a + 2 * τ ≤ R.card := by omega
  obtain ⟨P₁, hP₁R, hP₁card⟩ := Finset.exists_subset_card_eq hp₁le
  have hp₂le : 2 * a - 3 + 2 * τ ≤ (R \ P₁).card := by
    rw [Finset.card_sdiff_of_subset hP₁R, hP₁card]
    omega
  obtain ⟨P₂, hP₂sub, hP₂card⟩ := Finset.exists_subset_card_eq hp₂le
  have hP₂R : P₂ ⊆ R := Finset.Subset.trans hP₂sub Finset.sdiff_subset
  have hP₁₂disj : Disjoint P₁ P₂ :=
    Disjoint.mono_right hP₂sub Finset.disjoint_sdiff
  -- Cross edges between C₁ and C₂ via Galvin's theorem on P₁
  let e₁ : Fin a ≃ C₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC₁card])).symm
  let e₂ : Fin C₂.card ≃ C₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe C₂)).symm
  let L : Fin a → Fin a → Finset (Fin n) := fun i j ↦
    if h : j.val < C₂.card then
      P₁.filter (fun r ↦ G.Adj (e₁ i).1 r ∧ G.Adj (e₂ ⟨j.val, h⟩).1 r)
    else P₁
  have hL : ∀ i j : Fin a, a ≤ (L i j).card := by
    intro i j
    dsimp only [L]
    split_ifs with h
    · have h1 := common_neighbors_card_ge G C R P₁ hP₁R τ hτ (hC₁C (e₁ i).2) (hC₂C (e₂ ⟨j.val, h⟩).2)
      omega
    · omega
  obtain ⟨g, hgmem, hgrow, hgcol⟩ := galvin_complete_bipartite L hL
  let gCross : Fin n → Fin n → Fin n := fun u v ↦
    if hu : u ∈ C₁ then
      if hv : v ∈ C₂ then
        g (e₁.symm ⟨u, hu⟩) ⟨(e₂.symm ⟨v, hv⟩).val, lt_of_lt_of_le (e₂.symm ⟨v, hv⟩).isLt hC₂card⟩
      else d₀
    else if hv : v ∈ C₁ then
      if hu' : u ∈ C₂ then
        g (e₁.symm ⟨v, hv⟩) ⟨(e₂.symm ⟨u, hu'⟩).val, lt_of_lt_of_le (e₂.symm ⟨u, hu'⟩).isLt hC₂card⟩
      else d₀
    else d₀
  have hgCross_symm : ∀ u v : Fin n, gCross u v = gCross v u := by
    intro u v
    dsimp only [gCross]
    by_cases hu1 : u ∈ C₁ <;> by_cases hv1 : v ∈ C₁
    · have hu2 : u ∉ C₂ := Finset.disjoint_left.mp hC₁₂disj hu1
      have hv2 : v ∉ C₂ := Finset.disjoint_left.mp hC₁₂disj hv1
      simp [hu1, hv1, hu2, hv2]
    · by_cases hv2 : v ∈ C₂
      · simp [hu1, hv1, hv2]
      · simp [hu1, hv1, hv2]
    · by_cases hu2 : u ∈ C₂
      · simp [hu1, hv1, hu2]
      · simp [hu1, hv1, hu2]
    · simp [hu1, hv1]
  have hgCross_eval : ∀ (u : Fin n) (hu : u ∈ C₁) (v : Fin n) (hv : v ∈ C₂),
      gCross u v = g (e₁.symm ⟨u, hu⟩)
        ⟨(e₂.symm ⟨v, hv⟩).val, lt_of_lt_of_le (e₂.symm ⟨v, hv⟩).isLt hC₂card⟩ := by
    intro u hu v hv
    simp [gCross, hu, hv]
  have hgCross_mem : ∀ u ∈ C₁, ∀ v ∈ C₂,
      gCross u v ∈ P₁ ∧ G.Adj u (gCross u v) ∧ G.Adj v (gCross u v) := by
    intro u hu v hv
    rw [hgCross_eval u hu v hv]
    set i := e₁.symm ⟨u, hu⟩
    set j : Fin a := ⟨(e₂.symm ⟨v, hv⟩).val, lt_of_lt_of_le (e₂.symm ⟨v, hv⟩).isLt hC₂card⟩
    have hjlt : j.val < C₂.card := (e₂.symm ⟨v, hv⟩).isLt
    have hmem := hgmem i j
    dsimp only [L] at hmem
    rw [dite_eq_left hjlt, Finset.mem_filter] at hmem
    have he1 : (e₁ i).1 = u := congrArg Subtype.val (e₁.apply_symm_apply ⟨u, hu⟩)
    have he2 : (e₂ ⟨j.val, hjlt⟩).1 = v := by
      have : (⟨j.val, hjlt⟩ : Fin C₂.card) = e₂.symm ⟨v, hv⟩ := Fin.ext rfl
      rw [this]
      exact congrArg Subtype.val (e₂.apply_symm_apply ⟨v, hv⟩)
    rw [he1, he2] at hmem
    exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
  -- Internal edges in C₁ and C₂ via greedy coloring on P₂
  obtain ⟨f₁, hf₁mem, hf₁prop⟩ :=
    greedy_internal_triangles G C R C₁ P₂ hC₁C hP₂R a τ ha2 (by omega) hτ (by omega) d₀
  obtain ⟨f₂, hf₂mem, hf₂prop⟩ :=
    greedy_internal_triangles G C R C₂ P₂ hC₂C hP₂R a τ ha2 hC₂card hτ (by omega) d₀
  -- Combine into a single Sym2 function
  let f : Sym2 (Fin n) → Fin n :=
    Sym2.lift ⟨fun u v ↦
      if u ∈ C₁ ∧ v ∈ C₁ then f₁ s(u, v)
      else if u ∈ C₂ ∧ v ∈ C₂ then f₂ s(u, v)
      else gCross u v,
      fun u v ↦ by
        dsimp only
        have h1 : (u ∈ C₁ ∧ v ∈ C₁) ↔ (v ∈ C₁ ∧ u ∈ C₁) := and_comm
        have h2 : (u ∈ C₂ ∧ v ∈ C₂) ↔ (v ∈ C₂ ∧ u ∈ C₂) := and_comm
        by_cases hc1 : u ∈ C₁ ∧ v ∈ C₁
        · rw [ite_eq_left hc1, ite_eq_left (h1.mp hc1), Sym2.eq_swap]
        · by_cases hc2 : u ∈ C₂ ∧ v ∈ C₂
          · rw [ite_eq_right hc1, ite_eq_right (mt h1.mpr hc1), ite_eq_left hc2, ite_eq_left (h2.mp hc2), Sym2.eq_swap]
          · rw [ite_eq_right hc1, ite_eq_right (mt h1.mpr hc1), ite_eq_right hc2, ite_eq_right (mt h2.mpr hc2),
              hgCross_symm]⟩
  have hCsplit : ∀ x ∈ C, x ∈ C₁ ∨ x ∈ C₂ := by
    intro x hx
    by_cases h : x ∈ C₁
    · exact Or.inl h
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  have hf_C1 : ∀ u ∈ C₁, ∀ v ∈ C₁, f s(u, v) = f₁ s(u, v) := by
    intro u hu v hv; simp [f, hu, hv]
  have hf_C2 : ∀ u ∈ C₂, ∀ v ∈ C₂, f s(u, v) = f₂ s(u, v) := by
    intro u hu v hv
    have hu1 : u ∉ C₁ := Finset.disjoint_right.mp hC₁₂disj hu
    simp [f, hu1, hu, hv]
  have hf_cross12 : ∀ u ∈ C₁, ∀ v ∈ C₂, f s(u, v) = gCross u v := by
    intro u hu v hv
    have hu2 : u ∉ C₂ := Finset.disjoint_left.mp hC₁₂disj hu
    have hv1 : v ∉ C₁ := Finset.disjoint_right.mp hC₁₂disj hv
    simp [f, hv1, hu2]
  have hf_cross21 : ∀ u ∈ C₂, ∀ v ∈ C₁, f s(u, v) = gCross v u := by
    intro u hu v hv
    rw [Sym2.eq_swap, hf_cross12 v hv u hu]
  refine ⟨f, ?_, ?_⟩
  · intro u hu v hv huv
    rcases hCsplit u hu with hu1 | hu2 <;> rcases hCsplit v hv with hv1 | hv2
    · rw [hf_C1 u hu1 v hv1]
      obtain ⟨h1, h2, h3⟩ := hf₁mem u hu1 v hv1 huv
      exact ⟨hP₂R h1, h2, h3⟩
    · rw [hf_cross12 u hu1 v hv2]
      obtain ⟨h1, h2, h3⟩ := hgCross_mem u hu1 v hv2
      exact ⟨hP₁R h1, h2, h3⟩
    · rw [hf_cross21 u hu2 v hv1]
      obtain ⟨h1, h2, h3⟩ := hgCross_mem v hv1 u hu2
      exact ⟨hP₁R h1, h3, h2⟩
    · rw [hf_C2 u hu2 v hv2]
      obtain ⟨h1, h2, h3⟩ := hf₂mem u hu2 v hv2 huv
      exact ⟨hP₂R h1, h2, h3⟩
  · intro u hu v hv w hw huv huw hvw
    rcases hCsplit u hu with hu1 | hu2
    · rcases hCsplit v hv with hv1 | hv2 <;> rcases hCsplit w hw with hw1 | hw2
      · rw [hf_C1 u hu1 v hv1, hf_C1 u hu1 w hw1]
        exact hf₁prop u hu1 v hv1 w hw1 huv huw hvw
      · rw [hf_C1 u hu1 v hv1, hf_cross12 u hu1 w hw2]
        have h1 := (hf₁mem u hu1 v hv1 huv).1
        have h2 := (hgCross_mem u hu1 w hw2).1
        intro heq
        exact Finset.disjoint_left.mp hP₁₂disj h2 (heq ▸ h1)
      · rw [hf_cross12 u hu1 v hv2, hf_C1 u hu1 w hw1]
        have h1 := (hgCross_mem u hu1 v hv2).1
        have h2 := (hf₁mem u hu1 w hw1 huw).1
        intro heq
        exact Finset.disjoint_left.mp hP₁₂disj h1 (heq ▸ h2)
      · rw [hf_cross12 u hu1 v hv2, hf_cross12 u hu1 w hw2,
            hgCross_eval u hu1 v hv2, hgCross_eval u hu1 w hw2]
        apply hgrow
        intro hfin
        have hval := congrArg Fin.val hfin
        have heq2 : e₂.symm ⟨v, hv2⟩ = e₂.symm ⟨w, hw2⟩ := Fin.ext hval
        have hsub : (⟨v, hv2⟩ : C₂) = ⟨w, hw2⟩ := e₂.symm.injective heq2
        exact hvw (congrArg Subtype.val hsub)
    · rcases hCsplit v hv with hv1 | hv2 <;> rcases hCsplit w hw with hw1 | hw2
      · rw [hf_cross21 u hu2 v hv1, hf_cross21 u hu2 w hw1,
            hgCross_eval v hv1 u hu2, hgCross_eval w hw1 u hu2]
        apply hgcol
        intro hfin
        have hsub : (⟨v, hv1⟩ : C₁) = ⟨w, hw1⟩ := e₁.symm.injective hfin
        exact hvw (congrArg Subtype.val hsub)
      · rw [hf_cross21 u hu2 v hv1, hf_C2 u hu2 w hw2]
        have h1 := (hgCross_mem v hv1 u hu2).1
        have h2 := (hf₂mem u hu2 w hw2 huw).1
        intro heq
        exact Finset.disjoint_left.mp hP₁₂disj h1 (heq ▸ h2)
      · rw [hf_C2 u hu2 v hv2, hf_cross21 u hu2 w hw1]
        have h1 := (hf₂mem u hu2 v hv2 huv).1
        have h2 := (hgCross_mem w hw1 u hu2).1
        intro heq
        exact Finset.disjoint_left.mp hP₁₂disj h2 (heq ▸ h1)
      · rw [hf_C2 u hu2 v hv2, hf_C2 u hu2 w hw2]
        exact hf₂prop u hu2 v hv2 w hw2 huv huw hvw

/- ### Lemma 4.2: Core-exterior clique edge partition -/

private lemma edge_eq_of_toFinset_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) (h : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    have hab := G.mem_edgeSet.mp he₁
    have ha : a ∈ e₂.toFinset := by rw [← h]; simp
    have hb : b ∈ e₂.toFinset := by rw [← h]; simp
    rw [Sym2.mem_toFinset] at ha hb
    exact ((Sym2.mem_and_mem_iff hab.ne).mp ⟨ha, hb⟩).symm

private lemma card_clique_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hS : G.IsClique (S : Set V)) :
    (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)).card = S.card * (S.card - 1) / 2 := by
  have hbij : (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp he.1
        rw [Finset.mem_powersetCard, Sym2.toFinset_mk_eq]
        refine ⟨?_, Finset.card_pair hab.ne⟩
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxb
        · rw [hxa]; exact he.2 a (by simp)
        · rw [hxb]; exact he.2 b (by simp)
    · intro e₁ he₁ e₂ _ h
      exact edge_eq_of_toFinset_eq (G.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1) h
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht.2
      have haS : a ∈ S := ht.1 (by simp)
      have hbS : b ∈ S := ht.1 (by simp)
      have hadj : G.Adj a b := hS haS hbS hab
      refine ⟨s(a, b), Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, fun x hx ↦ ?_⟩, ?_⟩
      · rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      · exact Sym2.toFinset_mk_eq
  rw [hbij, Finset.card_powersetCard, Nat.choose_two_right]

private lemma card_perm_apply_eq {k : ℕ} (x y : Fin k) :
    k * (Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π x = y)).card =
      Fintype.card (Equiv.Perm (Fin k)) := by
  have heq : ∀ y' : Fin k,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π x = y')).card =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π x = y)).card := by
    intro y'
    refine Finset.card_bij (fun π _ ↦ Equiv.swap y' y * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
        Function.comp_apply] at hπ ⊢
      rw [hπ, Equiv.swap_apply_left]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      refine ⟨Equiv.swap y' y * π, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
        Function.comp_apply] at hπ ⊢
      rw [hπ, Equiv.swap_apply_right]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Equiv.Perm (Fin k))))
    (t := (Finset.univ : Finset (Fin k)))
    (f := fun π : Equiv.Perm (Fin k) ↦ π x) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum]
  calc
    k * (Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π x = y)).card
      = ∑ _y' : Fin k, (Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π x = y)).card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = ∑ y' : Fin k, (Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π x = y')).card :=
        Finset.sum_congr rfl (fun y' _ ↦ (heq y').symm)

private lemma exists_good_embedding {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C R : Finset (Fin n)) (hc : 3 ≤ C.card) (σ k : ℕ)
    (hσ : ∀ r ∈ R, (C.filter (fun u ↦ ¬ G.Adj u r)).card ≤ σ)
    (col : Sym2 R → Fin k) (hk1 : C.card ≤ k) (hk2 : k + 4 * σ ≤ 2 * C.card) :
    ∃ φ : C → Fin k, Function.Injective φ ∧
      (G.induce (R : Set (Fin n))).edgeFinset.card ≤
        2 * ((G.induce (R : Set (Fin n))).edgeFinset.filter
          (fun e ↦ ∃ u : C, φ u = col e ∧ ∀ r ∈ e, G.Adj u.1 r.1)).card := by
  have hkpos : 0 < k := by omega
  set GR := G.induce (R : Set (Fin n))
  let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let ι : C → Fin k := fun u ↦ Fin.castLE hk1 (eC.symm u)
  have hι_inj : Function.Injective ι := by
    intro u₁ u₂ h
    exact eC.symm.injective (Fin.castLE_injective hk1 h)
  let goodEdges : Equiv.Perm (Fin k) → Finset (Sym2 R) := fun π ↦
    GR.edgeFinset.filter (fun e ↦ ∃ u : C, π (ι u) = col e ∧ ∀ r ∈ e, G.Adj u.1 r.1)
  have hgood_edge_cnt : ∀ e ∈ GR.edgeFinset,
      (C.card - 2 * σ) * Fintype.card (Equiv.Perm (Fin k)) ≤
        k * (Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ e ∈ goodEdges π)).card := by
    intro e he
    set Ue : Finset C := Finset.univ.filter (fun u : C ↦ ∀ r ∈ e, G.Adj u.1 r.1)
    have hUe_card : C.card - 2 * σ ≤ Ue.card := by
      induction e using Sym2.ind with
      | _ r₁ r₂ =>
        have hbij : Ue.card = (C.filter (fun u ↦ G.Adj u r₁.1 ∧ G.Adj u r₂.1)).card := by
          refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
          · intro u hu
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨u.2, hu.2 r₁ (by simp), hu.2 r₂ (by simp)⟩
          · intro u₁ _ u₂ _ h; exact Subtype.ext h
          · intro u hu
            rw [Finset.mem_filter] at hu
            refine ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦ ?_⟩, rfl⟩
            rw [Sym2.mem_iff] at hr
            rcases hr with rfl | rfl
            · exact hu.2.1
            · exact hu.2.2
        rw [hbij]
        have hunion : C = C.filter (fun u ↦ G.Adj u r₁.1 ∧ G.Adj u r₂.1) ∪
            C.filter (fun u ↦ ¬ (G.Adj u r₁.1 ∧ G.Adj u r₂.1)) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hd : Disjoint (C.filter (fun u ↦ G.Adj u r₁.1 ∧ G.Adj u r₂.1))
            (C.filter (fun u ↦ ¬ (G.Adj u r₁.1 ∧ G.Adj u r₂.1))) := by
          rw [Finset.disjoint_left]
          intro u h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hsum : (C.filter (fun u ↦ G.Adj u r₁.1 ∧ G.Adj u r₂.1)).card +
            (C.filter (fun u ↦ ¬ (G.Adj u r₁.1 ∧ G.Adj u r₂.1))).card = C.card := by
          rw [← Finset.card_union_of_disjoint hd, ← hunion]
        have hsub : C.filter (fun u ↦ ¬ (G.Adj u r₁.1 ∧ G.Adj u r₂.1)) ⊆
            C.filter (fun u ↦ ¬ G.Adj u r₁.1) ∪ C.filter (fun u ↦ ¬ G.Adj u r₂.1) := by
          intro u hu
          rw [Finset.mem_filter] at hu
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases h1 : G.Adj u r₁.1
          · exact Or.inr ⟨hu.1, fun h2 ↦ hu.2 ⟨h1, h2⟩⟩
          · exact Or.inl ⟨hu.1, h1⟩
        have hbad : (C.filter (fun u ↦ ¬ (G.Adj u r₁.1 ∧ G.Adj u r₂.1))).card ≤ 2 * σ := by
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_union_le (C.filter (fun u ↦ ¬ G.Adj u r₁.1))
            (C.filter (fun u ↦ ¬ G.Adj u r₂.1))
          have h3 := hσ r₁.1 r₁.2
          have h4 := hσ r₂.1 r₂.2
          omega
        omega
    have hfib : Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ e ∈ goodEdges π) =
        Ue.biUnion (fun u ↦ Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π (ι u) = col e)) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, goodEdges, Ue]
      constructor
      · rintro ⟨_, u, hcolu, hadju⟩
        exact ⟨u, hadju, hcolu⟩
      · rintro ⟨u, hadju, hcolu⟩
        exact ⟨he, u, hcolu, hadju⟩
    have hpair : Set.PairwiseDisjoint (Ue : Set C)
        (fun u ↦ Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π (ι u) = col e)) := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact hne (hι_inj (π.injective (h1'.trans h2'.symm)))
    rw [hfib, Finset.card_biUnion hpair, Finset.mul_sum]
    calc
      (C.card - 2 * σ) * Fintype.card (Equiv.Perm (Fin k))
        ≤ Ue.card * Fintype.card (Equiv.Perm (Fin k)) := Nat.mul_le_mul_right _ hUe_card
      _ = ∑ _u ∈ Ue, Fintype.card (Equiv.Perm (Fin k)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ u ∈ Ue, k * (Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π (ι u) = col e)).card :=
        Finset.sum_congr rfl (fun u _ ↦ (card_perm_apply_eq (ι u) (col e)).symm)
  have hsum_good : GR.edgeFinset.card * (C.card - 2 * σ) * Fintype.card (Equiv.Perm (Fin k)) ≤
      ∑ π : Equiv.Perm (Fin k), k * (goodEdges π).card := by
    have hswap : ∑ π : Equiv.Perm (Fin k), (goodEdges π).card =
        ∑ e ∈ GR.edgeFinset, (Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ e ∈ goodEdges π)).card := by
      simp only [Finset.card_eq_sum_ones]
      calc
        ∑ π : Equiv.Perm (Fin k), ∑ _e ∈ goodEdges π, 1
          = ∑ π : Equiv.Perm (Fin k), ∑ e ∈ GR.edgeFinset, if e ∈ goodEdges π then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro π _
            rw [← Finset.sum_filter]
            congr 1; ext e; simp [goodEdges]
        _ = ∑ e ∈ GR.edgeFinset, ∑ π : Equiv.Perm (Fin k), if e ∈ goodEdges π then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ e ∈ GR.edgeFinset, ∑ _π ∈ Finset.univ.filter (fun π ↦ e ∈ goodEdges π), 1 := by
            apply Finset.sum_congr rfl
            intro e _
            rw [Finset.sum_filter]
    rw [← Finset.mul_sum, hswap, Finset.mul_sum]
    calc
      GR.edgeFinset.card * (C.card - 2 * σ) * Fintype.card (Equiv.Perm (Fin k))
        = ∑ _e ∈ GR.edgeFinset, (C.card - 2 * σ) * Fintype.card (Equiv.Perm (Fin k)) := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ ≤ ∑ e ∈ GR.edgeFinset, k * (Finset.univ.filter (fun π ↦ e ∈ goodEdges π)).card :=
          Finset.sum_le_sum hgood_edge_cnt
  have hπ_ex : ∃ π : Equiv.Perm (Fin k),
      GR.edgeFinset.card * (C.card - 2 * σ) ≤ k * (goodEdges π).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ π : Equiv.Perm (Fin k), k * (goodEdges π).card <
        ∑ _π : Equiv.Perm (Fin k), GR.edgeFinset.card * (C.card - 2 * σ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun π _ ↦ hall π)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
    omega
  obtain ⟨π, hπ_bound⟩ := hπ_ex
  refine ⟨fun u ↦ π (ι u), π.injective.comp hι_inj, ?_⟩
  have hk_le : k ≤ 2 * (C.card - 2 * σ) := by omega
  have h1 : k * GR.edgeFinset.card ≤ 2 * (C.card - 2 * σ) * GR.edgeFinset.card :=
    Nat.mul_le_mul_right _ hk_le
  have h2 : 2 * (C.card - 2 * σ) * GR.edgeFinset.card =
      2 * (GR.edgeFinset.card * (C.card - 2 * σ)) := by ring
  have h3 : 2 * (GR.edgeFinset.card * (C.card - 2 * σ)) ≤ 2 * (k * (goodEdges π).card) :=
    Nat.mul_le_mul_left 2 hπ_bound
  have h4 : 2 * (k * (goodEdges π).card) = k * (2 * (goodEdges π).card) := by ring
  exact Nat.le_of_mul_le_mul_left (by omega : k * GR.edgeFinset.card ≤ k * (2 * (goodEdges π).card)) hkpos

private lemma exists_partition_from_triangles {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Finset (Fin n)))
    (hT_clique : ∀ s ∈ T, s.card = 3 ∧ G.IsClique (s : Set (Fin n)))
    (hT_edge_uniq : ∀ s₁ ∈ T, ∀ s₂ ∈ T, ∀ u v : Fin n,
      u ≠ v → u ∈ s₁ → v ∈ s₁ → u ∈ s₂ → v ∈ s₂ → s₁ = s₂) :
    ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧
      P.card + 2 * T.card = G.edgeFinset.card := by
  set E_cov := G.edgeFinset.filter (fun e ↦ ∃ s ∈ T, ∀ x ∈ e, x ∈ s)
  set E_uncov := G.edgeFinset.filter (fun e ↦ ¬ ∃ s ∈ T, ∀ x ∈ e, x ∈ s)
  set E_rem := E_uncov.image Sym2.toFinset
  set P := T ∪ E_rem
  have hE_rem_card2 : ∀ s ∈ E_rem, s.card = 2 ∧ G.IsClique (s : Set (Fin n)) := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    have heG := (Finset.mem_filter.mp he).1
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp heG
      rw [Sym2.toFinset_mk_eq, Finset.card_pair hab.ne, Finset.coe_pair]
      exact ⟨rfl, isClique_pair.mpr (fun _ ↦ hab)⟩
  have hP_part : G.IsCliqueEdgePartition P := by
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.mp hs with hsT | hsE
      · obtain ⟨hcard, hcl⟩ := hT_clique s hsT
        exact ⟨by omega, hcl⟩
      · obtain ⟨hcard, hcl⟩ := hE_rem_card2 s hsE
        exact ⟨by omega, hcl⟩
    · intro u v huv
      by_cases hcov_uv : ∃ s ∈ T, ∀ x ∈ s(u, v), x ∈ s
      · obtain ⟨s, hsT, hsall⟩ := hcov_uv
        refine ⟨s, ⟨Finset.mem_union_left _ hsT, hsall u (by simp), hsall v (by simp)⟩, ?_⟩
        rintro s' ⟨hs'P, hu', hv'⟩
        rcases Finset.mem_union.mp hs'P with hs'T | hs'E
        · exact hT_edge_uniq s' hs'T s hsT u v huv.ne hu' hv'
            (hsall u (by simp)) (hsall v (by simp))
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs'E
          rw [Sym2.mem_toFinset] at hu' hv'
          have heq : e = s(u, v) := (Sym2.mem_and_mem_iff huv.ne).mp ⟨hu', hv'⟩
          subst heq
          exact ((Finset.mem_filter.mp he).2 ⟨s, hsT, hsall⟩).elim
      · have hmem_uncov : s(u, v) ∈ E_uncov :=
          Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr huv, hcov_uv⟩
        refine ⟨s(u, v).toFinset,
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem_uncov), by simp, by simp⟩, ?_⟩
        rintro s' ⟨hs'P, hu', hv'⟩
        rcases Finset.mem_union.mp hs'P with hs'T | hs'E
        · exact (hcov_uv ⟨s', hs'T, fun x hx ↦ by
            rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩).elim
        · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs'E
          rw [Sym2.mem_toFinset] at hu' hv'
          rw [(Sym2.mem_and_mem_iff huv.ne).mp ⟨hu', hv'⟩]
  have hT_Erem_disj : Disjoint T E_rem := by
    rw [Finset.disjoint_left]
    intro s hsT hsE
    have h3 := (hT_clique s hsT).1
    have h2 := (hE_rem_card2 s hsE).1
    omega
  have hErem_card : E_rem.card = E_uncov.card := by
    apply Finset.card_image_of_injOn
    intro e₁ he₁ e₂ _ h
    exact edge_eq_of_toFinset_eq (G.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1) h
  have hEcov_card : E_cov.card = 3 * T.card := by
    have hbi : E_cov = T.biUnion (fun s ↦ G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ s)) := by
      ext e
      simp only [E_cov, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨he, s, hs, hall⟩; exact ⟨s, hs, he, hall⟩
      · rintro ⟨s, hs, he, hall⟩; exact ⟨he, s, hs, hall⟩
    have hpair : Set.PairwiseDisjoint (T : Set (Finset (Fin n)))
        (fun s ↦ G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ s)) := by
      intro s₁ hs₁ s₂ hs₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      have he1' := Finset.mem_filter.mp he1
      have he2' := Finset.mem_filter.mp he2
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he1'.1
        exact hne (hT_edge_uniq s₁ hs₁ s₂ hs₂ u v huv.ne
          (he1'.2 u (by simp)) (he1'.2 v (by simp)) (he2'.2 u (by simp)) (he2'.2 v (by simp)))
    rw [hbi, Finset.card_biUnion hpair]
    calc
      ∑ s ∈ T, (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ s)).card
        = ∑ _s ∈ T, 3 := by
          apply Finset.sum_congr rfl
          intro s hs
          obtain ⟨hcard, hcl⟩ := hT_clique s hs
          have hce : (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ s)).card =
              s.card * (s.card - 1) / 2 := by
            convert card_clique_edges G s hcl
          rw [hce, hcard]
      _ = 3 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_split : E_cov.card + E_uncov.card = G.edgeFinset.card := by
    have hun : G.edgeFinset = E_cov ∪ E_uncov := by
      ext e; simp only [E_cov, E_uncov, Finset.mem_union, Finset.mem_filter]
      by_cases h : ∃ s ∈ T, ∀ x ∈ e, x ∈ s <;> simp [h]
    have hd : Disjoint E_cov E_uncov := by
      rw [Finset.disjoint_left]
      intro e h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hd, ← hun]
  refine ⟨P, hP_part, ?_⟩
  have hPc : P.card = T.card + E_rem.card := Finset.card_union_of_disjoint hT_Erem_disj
  omega

/-- Lemma 4.2: Core-exterior clique edge partition. -/
theorem lemma_4_2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C R : Finset (Fin n)) (hdisj : Disjoint C R) (hcov : C ∪ R = Finset.univ)
    (hC_clique : G.IsClique (C : Set (Fin n))) (hc : 3 ≤ C.card)
    (σ τ k : ℕ)
    (hσ : ∀ r ∈ R, (C.filter (fun u ↦ ¬ G.Adj u r)).card ≤ σ)
    (hτ : ∀ u ∈ C, (R.filter (fun r ↦ ¬ G.Adj u r)).card ≤ τ)
    (hcol : ∃ col : Sym2 R → Fin k, IsProperEdgeColoring (G.induce (R : Set (Fin n))) k col)
    (hk1 : C.card ≤ k) (hk2 : k + 4 * σ ≤ 2 * C.card)
    (hb : 3 * ((C.card + 1) / 2) - 3 + 4 * τ +
      8 * (((G.induce (R : Set (Fin n))).edgeFinset.card + k - 1) / k) ≤ R.card) :
    ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧
      (P.card : ℝ) ≤ (C.card : ℝ) * (R.card : ℝ) - (C.card : ℝ) * ((C.card : ℝ) - 1) / 2 := by
  have hkpos : 0 < k := by omega
  set GR := G.induce (R : Set (Fin n))
  set q := (GR.edgeFinset.card + k - 1) / k
  -- Step 1: Equitable k-edge-coloring of G[R]
  obtain ⟨col₀, hcol₀⟩ := hcol
  obtain ⟨col, hcol_prop, hcol_eq⟩ := exists_equitable_edgeColoring GR hkpos col₀ hcol₀
  -- Step 2: Good embedding φ : C ↪ Fin k via averaging
  obtain ⟨φ, _hφ_inj, hEgood_ge_raw⟩ := exists_good_embedding G C R hc σ k hσ col hk1 hk2
  set Egood := GR.edgeFinset.filter (fun e ↦ ∃ u : C, φ u = col e ∧ ∀ r ∈ e, G.Adj u.1 r.1)
  have hEgood_ge : GR.edgeFinset.card ≤ 2 * Egood.card := by
    convert hEgood_ge_raw using 2
  have hEgood_sub : Egood ⊆ GR.edgeFinset := Finset.filter_subset _ _
  -- Step 3: Build Family 1 of edge-disjoint triangles T₁
  obtain ⟨d₀, hd₀C⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  let uOf : Sym2 (R : Set (Fin n)) → C := fun e ↦
    if h : ∃ u : C, φ u = col e ∧ ∀ r ∈ e, G.Adj u.1 r.1 then Classical.choose h else ⟨d₀, hd₀C⟩
  have huOf_spec : ∀ e ∈ Egood, φ (uOf e) = col e ∧ ∀ r ∈ e, G.Adj (uOf e).1 r.1 := by
    intro e he
    have hex : ∃ u : C, φ u = col e ∧ ∀ r ∈ e, G.Adj u.1 r.1 := (Finset.mem_filter.mp he).2
    dsimp only [uOf]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  let tri₁ : Sym2 (R : Set (Fin n)) → Finset (Fin n) :=
    fun e ↦ insert (uOf e).1 (e.toFinset.image Subtype.val)
  set T₁ : Finset (Finset (Fin n)) := Egood.image tri₁
  have htri₁_inter_R : ∀ e ∈ Egood, tri₁ e ∩ R = e.toFinset.image Subtype.val := by
    intro e _
    ext x
    simp only [tri₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Sym2.mem_toFinset]
    constructor
    · rintro ⟨rfl | ⟨r, hr, rfl⟩, hxR⟩
      · exact (Finset.disjoint_left.mp hdisj (uOf e).2 hxR).elim
      · exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Or.inr ⟨r, hr, rfl⟩, r.2⟩
  have htri₁_inter_C : ∀ e ∈ Egood, tri₁ e ∩ C = {(uOf e).1} := by
    intro e _
    ext x
    simp only [tri₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Sym2.mem_toFinset,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨r, _, rfl⟩, hxC⟩
      · rfl
      · exact (Finset.disjoint_left.mp hdisj hxC r.2).elim
    · rintro rfl
      exact ⟨Or.inl rfl, (uOf e).2⟩
  have htri₁_inj : Set.InjOn tri₁ (Egood : Set (Sym2 (R : Set (Fin n)))) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁.toFinset.image Subtype.val = e₂.toFinset.image Subtype.val := by
      rw [← htri₁_inter_R e₁ he₁, ← htri₁_inter_R e₂ he₂, heq]
    have h2 : e₁.toFinset = e₂.toFinset := by
      ext r
      have := Finset.ext_iff.mp h1 r.1
      simp only [Finset.mem_image] at this
      constructor
      · intro hr
        obtain ⟨r', hr', hval⟩ := this.mp ⟨r, hr, rfl⟩
        exact (Subtype.ext hval) ▸ hr'
      · intro hr
        obtain ⟨r', hr', hval⟩ := this.mpr ⟨r, hr, rfl⟩
        exact (Subtype.ext hval) ▸ hr'
    exact edge_eq_of_toFinset_eq (GR.mem_edgeFinset.mp (hEgood_sub he₁)) h2
  have hT₁_card : T₁.card = Egood.card := Finset.card_image_of_injOn htri₁_inj
  have hT₁_clique : ∀ s ∈ T₁, s.card = 3 ∧ G.IsClique (s : Set (Fin n)) := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    have heGR : e ∈ GR.edgeFinset := hEgood_sub he
    have hspec := huOf_spec e he
    induction e using Sym2.ind with
    | _ r₁ r₂ =>
      have hadjR : GR.Adj r₁ r₂ := GR.mem_edgeFinset.mp heGR
      have hadjG : G.Adj r₁.1 r₂.1 := hadjR
      have hneR : r₁.1 ≠ r₂.1 := hadjG.ne
      have huR : (uOf s(r₁, r₂)).1 ∉ s(r₁, r₂).toFinset.image Subtype.val := by
        simp only [Finset.mem_image, Sym2.mem_toFinset]
        rintro ⟨r, _, hval⟩
        exact Finset.disjoint_left.mp hdisj (uOf s(r₁, r₂)).2 (hval ▸ r.2)
      have himg : s(r₁, r₂).toFinset.image Subtype.val = {r₁.1, r₂.1} := by
        rw [Sym2.toFinset_mk_eq, Finset.image_insert, Finset.image_singleton]
      constructor
      · dsimp only [tri₁]
        rw [Finset.card_insert_of_notMem huR, himg, Finset.card_pair hneR]
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, tri₁, himg, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact hspec.2 r₁ (by simp)
        · exact hspec.2 r₂ (by simp)
        · exact (hspec.2 r₁ (by simp)).symm
        · exact (hxy rfl).elim
        · exact hadjG
        · exact (hspec.2 r₂ (by simp)).symm
        · exact hadjG.symm
        · exact (hxy rfl).elim
  -- Step 4: Residual graph G' obtained by removing all edges used by T₁
  let usedByT₁ : Sym2 (Fin n) → Prop := fun e ↦ ∃ s ∈ T₁, ∀ x ∈ e, x ∈ s
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ G.Adj x y ∧ ¬ usedByT₁ s(x, y)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩ }
  let : DecidableRel G'.Adj := fun x y ↦ by dsimp [G', usedByT₁]; infer_instance
  have hG'_C : ∀ u ∈ C, ∀ v ∈ C, G.Adj u v → G'.Adj u v := by
    intro u hu v hv huv
    refine ⟨huv, ?_⟩
    rintro ⟨s, hsT₁, hall⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hsT₁
    have hu1 : u ∈ tri₁ e ∩ C := Finset.mem_inter.mpr ⟨hall u (by simp), hu⟩
    have hv1 : v ∈ tri₁ e ∩ C := Finset.mem_inter.mpr ⟨hall v (by simp), hv⟩
    rw [htri₁_inter_C e he, Finset.mem_singleton] at hu1 hv1
    exact huv.ne (hu1.trans hv1.symm)
  have hτ' : ∀ u ∈ C, (R.filter (fun r ↦ ¬ G'.Adj u r)).card ≤ τ + 2 * q := by
    intro u hu
    have hsub : R.filter (fun r ↦ ¬ G'.Adj u r) ⊆
        R.filter (fun r ↦ ¬ G.Adj u r) ∪ R.filter (fun r ↦ usedByT₁ s(u, r)) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : G.Adj u r
      · right; refine ⟨hr.1, ?_⟩; by_contra hnu; exact hr.2 ⟨h1, hnu⟩
      · left; exact ⟨hr.1, h1⟩
    have hused_sub : R.filter (fun r ↦ usedByT₁ s(u, r)) ⊆
        (GR.edgeFinset.filter (fun e ↦ col e = φ ⟨u, hu⟩)).biUnion
          (fun e ↦ e.toFinset.image Subtype.val) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      obtain ⟨hrR, s, hsT₁, hall⟩ := hr
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hsT₁
      have hu1 : u ∈ tri₁ e ∩ C := Finset.mem_inter.mpr ⟨hall u (by simp), hu⟩
      rw [htri₁_inter_C e he, Finset.mem_singleton] at hu1
      have hr1 : r ∈ tri₁ e ∩ R := Finset.mem_inter.mpr ⟨hall r (by simp), hrR⟩
      rw [htri₁_inter_R e he] at hr1
      have hcole : col e = φ ⟨u, hu⟩ := by
        rw [← (huOf_spec e he).1]
        exact congrArg φ (Subtype.ext hu1.symm)
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨hEgood_sub he, hcole⟩, hr1⟩
    have hused_card : (R.filter (fun r ↦ usedByT₁ s(u, r))).card ≤ 2 * q := by
      have h1 := Finset.card_le_card hused_sub
      have h2 := Finset.card_biUnion_le (s := GR.edgeFinset.filter (fun e ↦ col e = φ ⟨u, hu⟩))
        (t := fun e ↦ e.toFinset.image Subtype.val)
      have h3 : ∑ e ∈ GR.edgeFinset.filter (fun e ↦ col e = φ ⟨u, hu⟩),
          (e.toFinset.image Subtype.val).card ≤
          ∑ _e ∈ GR.edgeFinset.filter (fun e ↦ col e = φ ⟨u, hu⟩), 2 := by
        apply Finset.sum_le_sum
        intro e _
        calc
          (e.toFinset.image Subtype.val).card ≤ e.toFinset.card := Finset.card_image_le
          _ ≤ 2 := by
            induction e using Sym2.ind with
            | _ a b =>
              rw [Sym2.toFinset_mk_eq]
              exact Finset.card_le_two
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at h3
      have h4 := hcol_eq (φ ⟨u, hu⟩)
      omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (R.filter (fun r ↦ ¬ G.Adj u r))
      (R.filter (fun r ↦ usedByT₁ s(u, r)))
    have h3 := hτ u hu
    omega
  -- Step 5: Apply Lemma 4.1 to G' to build Family 2 of triangles T₂ covering G[C]
  have hb' : 3 * ((C.card + 1) / 2) - 3 + 4 * (τ + 2 * q) ≤ R.card := by omega
  obtain ⟨f, hfmem, hfprop⟩ := lemma_4_1 G' C R hdisj hc (τ + 2 * q) hτ' hb'
  set E_C := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ C)
  have hE_C_card : E_C.card = C.card * (C.card - 1) / 2 := by
    convert card_clique_edges G C hC_clique
  let tri₂ : Sym2 (Fin n) → Finset (Fin n) := fun e ↦ insert (f e) e.toFinset
  set T₂ : Finset (Finset (Fin n)) := E_C.image tri₂
  have htri₂_fR : ∀ e ∈ E_C, f e ∈ R := by
    intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huvG : G.Adj u v := G.mem_edgeFinset.mp he.1
      have huC : u ∈ C := he.2 u (by simp)
      have hvC : v ∈ C := he.2 v (by simp)
      exact (hfmem u huC v hvC (hG'_C u huC v hvC huvG)).1
  have htri₂_inter_C : ∀ e ∈ E_C, tri₂ e ∩ C = e.toFinset := by
    intro e he
    have hfR : f e ∈ R := htri₂_fR e he
    ext x
    simp only [tri₂, Finset.mem_inter, Finset.mem_insert, Sym2.mem_toFinset]
    constructor
    · rintro ⟨rfl | hx, hxC⟩
      · exact (Finset.disjoint_left.mp hdisj hxC hfR).elim
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, (Finset.mem_filter.mp he).2 x hx⟩
  have htri₂_inter_R : ∀ e ∈ E_C, tri₂ e ∩ R = {f e} := by
    intro e he
    have hfR : f e ∈ R := htri₂_fR e he
    ext x
    simp only [tri₂, Finset.mem_inter, Finset.mem_insert, Sym2.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hx, hxR⟩
      · rfl
      · exact (Finset.disjoint_left.mp hdisj ((Finset.mem_filter.mp he).2 x hx) hxR).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hfR⟩
  have htri₂_inj : Set.InjOn tri₂ (E_C : Set (Sym2 (Fin n))) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁.toFinset = e₂.toFinset := by
      rw [← htri₂_inter_C e₁ he₁, ← htri₂_inter_C e₂ he₂, heq]
    exact edge_eq_of_toFinset_eq (G.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1) h1
  have hT₂_card : T₂.card = E_C.card := Finset.card_image_of_injOn htri₂_inj
  have hT₂_clique : ∀ s ∈ T₂, s.card = 3 ∧ G'.IsClique (s : Set (Fin n)) := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    have he' := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huvG : G.Adj u v := G.mem_edgeFinset.mp he'.1
      have huC : u ∈ C := he'.2 u (by simp)
      have hvC : v ∈ C := he'.2 v (by simp)
      have huvG' : G'.Adj u v := hG'_C u huC v hvC huvG
      obtain ⟨hfR, hfu, hfv⟩ := hfmem u huC v hvC huvG'
      have hfnot : f s(u, v) ∉ s(u, v).toFinset := by
        rw [Sym2.mem_toFinset, Sym2.mem_iff]
        rintro (h | h)
        · rw [h] at hfR; exact Finset.disjoint_left.mp hdisj huC hfR
        · rw [h] at hfR; exact Finset.disjoint_left.mp hdisj hvC hfR
      constructor
      · dsimp only [tri₂]
        rw [Finset.card_insert_of_notMem hfnot, Sym2.toFinset_mk_eq, Finset.card_pair huvG.ne]
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, tri₂, Sym2.toFinset_mk_eq, Finset.mem_insert,
          Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact hfu.symm
        · exact hfv.symm
        · exact hfu
        · exact (hxy rfl).elim
        · exact huvG'
        · exact hfv
        · exact huvG'.symm
        · exact (hxy rfl).elim
  -- Step 6: Combine T = T₁ ∪ T₂ and verify edge-disjointness
  set T := T₁ ∪ T₂
  have hT₁₂_disj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hs2
    have h1 : (tri₁ e₁ ∩ C).card = 1 := by rw [htri₁_inter_C e₁ he₁, Finset.card_singleton]
    have h2 : (tri₂ e₂ ∩ C).card = 2 := by
      rw [htri₂_inter_C e₂ he₂]
      induction e₂ using Sym2.ind with
      | _ u v =>
        rw [Sym2.toFinset_mk_eq, Finset.card_pair (G.mem_edgeFinset.mp (Finset.mem_filter.mp he₂).1).ne]
    rw [heq] at h2
    omega
  have hT_card : T.card = Egood.card + E_C.card := by
    rw [Finset.card_union_of_disjoint hT₁₂_disj, hT₁_card, hT₂_card]
  have hT_clique : ∀ s ∈ T, s.card = 3 ∧ G.IsClique (s : Set (Fin n)) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs1 | hs2
    · exact hT₁_clique s hs1
    · obtain ⟨hcard, hcl⟩ := hT₂_clique s hs2
      exact ⟨hcard, fun x hx y hy hxy ↦ (hcl hx hy hxy).1⟩
  have hT_edge_uniq : ∀ s₁ ∈ T, ∀ s₂ ∈ T, ∀ u v : Fin n,
      u ≠ v → u ∈ s₁ → v ∈ s₁ → u ∈ s₂ → v ∈ s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ u v huv hu1 hv1 hu2 hv2
    rcases Finset.mem_union.mp hs₁ with hs₁1 | hs₁2 <;>
      rcases Finset.mem_union.mp hs₂ with hs₂1 | hs₂2
    · -- Both in T₁
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hs₁1
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hs₂1
      have hmem : ∀ x, x ∈ C ∨ x ∈ R := fun x ↦ Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ x)
      rcases hmem u with huC | huR <;> rcases hmem v with hvC | hvR
      · have h1 : u ∈ tri₁ e₁ ∩ C := Finset.mem_inter.mpr ⟨hu1, huC⟩
        have h2 : v ∈ tri₁ e₁ ∩ C := Finset.mem_inter.mpr ⟨hv1, hvC⟩
        rw [htri₁_inter_C e₁ he₁, Finset.mem_singleton] at h1 h2
        exact (huv (h1.trans h2.symm)).elim
      · have hu1' : u = (uOf e₁).1 := Finset.mem_singleton.mp
          (htri₁_inter_C e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hu1, huC⟩)
        have hu2' : u = (uOf e₂).1 := Finset.mem_singleton.mp
          (htri₁_inter_C e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hu2, huC⟩)
        have hcol_eq' : col e₁ = col e₂ := by
          rw [← (huOf_spec e₁ he₁).1, ← (huOf_spec e₂ he₂).1]
          exact congrArg φ (Subtype.ext (hu1'.symm.trans hu2'))
        have hv1' : v ∈ e₁.toFinset.image Subtype.val :=
          htri₁_inter_R e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hv1, hvR⟩
        have hv2' : v ∈ e₂.toFinset.image Subtype.val :=
          htri₁_inter_R e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hv2, hvR⟩
        obtain ⟨rv1, hrv1, hrv1eq⟩ := Finset.mem_image.mp hv1'
        obtain ⟨rv2, hrv2, hrv2eq⟩ := Finset.mem_image.mp hv2'
        have hrv_eq : rv1 = rv2 := Subtype.ext (hrv1eq.trans hrv2eq.symm)
        subst hrv_eq
        rw [Sym2.mem_toFinset] at hrv1 hrv2
        obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hrv1
        obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hrv2
        subst hw₁; subst hw₂
        have hadj1 : GR.Adj rv1 w₁ := GR.mem_edgeFinset.mp (hEgood_sub he₁)
        have hadj2 : GR.Adj rv1 w₂ := GR.mem_edgeFinset.mp (hEgood_sub he₂)
        by_cases hw : w₁ = w₂
        · subst hw; rfl
        · exact (hcol_prop rv1 w₁ w₂ hadj1 hadj2 hw hcol_eq').elim
      · have hv1' : v = (uOf e₁).1 := Finset.mem_singleton.mp
          (htri₁_inter_C e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hv1, hvC⟩)
        have hv2' : v = (uOf e₂).1 := Finset.mem_singleton.mp
          (htri₁_inter_C e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hv2, hvC⟩)
        have hcol_eq' : col e₁ = col e₂ := by
          rw [← (huOf_spec e₁ he₁).1, ← (huOf_spec e₂ he₂).1]
          exact congrArg φ (Subtype.ext (hv1'.symm.trans hv2'))
        have hu1' : u ∈ e₁.toFinset.image Subtype.val :=
          htri₁_inter_R e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hu1, huR⟩
        have hu2' : u ∈ e₂.toFinset.image Subtype.val :=
          htri₁_inter_R e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hu2, huR⟩
        obtain ⟨ru1, hru1, hru1eq⟩ := Finset.mem_image.mp hu1'
        obtain ⟨ru2, hru2, hru2eq⟩ := Finset.mem_image.mp hu2'
        have hru_eq : ru1 = ru2 := Subtype.ext (hru1eq.trans hru2eq.symm)
        subst hru_eq
        rw [Sym2.mem_toFinset] at hru1 hru2
        obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hru1
        obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hru2
        subst hw₁; subst hw₂
        have hadj1 : GR.Adj ru1 w₁ := GR.mem_edgeFinset.mp (hEgood_sub he₁)
        have hadj2 : GR.Adj ru1 w₂ := GR.mem_edgeFinset.mp (hEgood_sub he₂)
        by_cases hw : w₁ = w₂
        · subst hw; rfl
        · exact (hcol_prop ru1 w₁ w₂ hadj1 hadj2 hw hcol_eq').elim
      · have hu1' : (⟨u, huR⟩ : R) ∈ e₁ := by
          have := htri₁_inter_R e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hu1, huR⟩
          obtain ⟨r, hr, hrval⟩ := Finset.mem_image.mp this
          rw [Sym2.mem_toFinset] at hr
          have hreq : r = ⟨u, huR⟩ := Subtype.ext hrval
          exact hreq ▸ hr
        have hv1' : (⟨v, hvR⟩ : R) ∈ e₁ := by
          have := htri₁_inter_R e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hv1, hvR⟩
          obtain ⟨r, hr, hrval⟩ := Finset.mem_image.mp this
          rw [Sym2.mem_toFinset] at hr
          have hreq : r = ⟨v, hvR⟩ := Subtype.ext hrval
          exact hreq ▸ hr
        have hu2' : (⟨u, huR⟩ : R) ∈ e₂ := by
          have := htri₁_inter_R e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hu2, huR⟩
          obtain ⟨r, hr, hrval⟩ := Finset.mem_image.mp this
          rw [Sym2.mem_toFinset] at hr
          have hreq : r = ⟨u, huR⟩ := Subtype.ext hrval
          exact hreq ▸ hr
        have hv2' : (⟨v, hvR⟩ : R) ∈ e₂ := by
          have := htri₁_inter_R e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hv2, hvR⟩
          obtain ⟨r, hr, hrval⟩ := Finset.mem_image.mp this
          rw [Sym2.mem_toFinset] at hr
          have hreq : r = ⟨v, hvR⟩ := Subtype.ext hrval
          exact hreq ▸ hr
        have hne_sub : (⟨u, huR⟩ : R) ≠ ⟨v, hvR⟩ := fun h ↦ huv (congrArg Subtype.val h)
        have heq1 := (Sym2.mem_and_mem_iff hne_sub).mp ⟨hu1', hv1'⟩
        have heq2 := (Sym2.mem_and_mem_iff hne_sub).mp ⟨hu2', hv2'⟩
        rw [heq1, heq2]
    · -- s₁ ∈ T₁, s₂ ∈ T₂: impossible since s₂ is a G'-clique while s₁ edges are excluded from G'
      have hG'adj : G'.Adj u v := (hT₂_clique s₂ hs₂2).2 hu2 hv2 huv
      have hused : usedByT₁ s(u, v) := ⟨s₁, hs₁1, fun x hx ↦ by
        rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩
      exact (hG'adj.2 hused).elim
    · -- s₁ ∈ T₂, s₂ ∈ T₁: symmetric
      have hG'adj : G'.Adj u v := (hT₂_clique s₁ hs₁2).2 hu1 hv1 huv
      have hused : usedByT₁ s(u, v) := ⟨s₂, hs₂1, fun x hx ↦ by
        rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩
      exact (hG'adj.2 hused).elim
    · -- Both in T₂
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hs₁2
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hs₂2
      have hmem : ∀ x, x ∈ C ∨ x ∈ R := fun x ↦ Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ x)
      rcases hmem u with huC | huR <;> rcases hmem v with hvC | hvR
      · have hu1' : u ∈ e₁ := Sym2.mem_toFinset.mp
          (htri₂_inter_C e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hu1, huC⟩)
        have hv1' : v ∈ e₁ := Sym2.mem_toFinset.mp
          (htri₂_inter_C e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hv1, hvC⟩)
        have hu2' : u ∈ e₂ := Sym2.mem_toFinset.mp
          (htri₂_inter_C e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hu2, huC⟩)
        have hv2' : v ∈ e₂ := Sym2.mem_toFinset.mp
          (htri₂_inter_C e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hv2, hvC⟩)
        rw [(Sym2.mem_and_mem_iff huv).mp ⟨hu1', hv1'⟩,
            (Sym2.mem_and_mem_iff huv).mp ⟨hu2', hv2'⟩]
      · have hv1' : v = f e₁ := Finset.mem_singleton.mp
          (htri₂_inter_R e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hv1, hvR⟩)
        have hv2' : v = f e₂ := Finset.mem_singleton.mp
          (htri₂_inter_R e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hv2, hvR⟩)
        have hu1' : u ∈ e₁ := Sym2.mem_toFinset.mp
          (htri₂_inter_C e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hu1, huC⟩)
        have hu2' : u ∈ e₂ := Sym2.mem_toFinset.mp
          (htri₂_inter_C e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hu2, huC⟩)
        obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hu1'
        obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hu2'
        subst hw₁; subst hw₂
        have hw1C : w₁ ∈ C := (Finset.mem_filter.mp he₁).2 w₁ (by simp)
        have hw2C : w₂ ∈ C := (Finset.mem_filter.mp he₂).2 w₂ (by simp)
        have hadj1 : G'.Adj u w₁ :=
          hG'_C u huC w₁ hw1C (G.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1)
        have hadj2 : G'.Adj u w₂ :=
          hG'_C u huC w₂ hw2C (G.mem_edgeFinset.mp (Finset.mem_filter.mp he₂).1)
        by_cases hw : w₁ = w₂
        · subst hw; rfl
        · exact (hfprop u huC w₁ hw1C w₂ hw2C hadj1 hadj2 hw (hv1'.symm.trans hv2')).elim
      · have hu1' : u = f e₁ := Finset.mem_singleton.mp
          (htri₂_inter_R e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hu1, huR⟩)
        have hu2' : u = f e₂ := Finset.mem_singleton.mp
          (htri₂_inter_R e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hu2, huR⟩)
        have hv1' : v ∈ e₁ := Sym2.mem_toFinset.mp
          (htri₂_inter_C e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hv1, hvC⟩)
        have hv2' : v ∈ e₂ := Sym2.mem_toFinset.mp
          (htri₂_inter_C e₂ he₂ ▸ Finset.mem_inter.mpr ⟨hv2, hvC⟩)
        obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv1'
        obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv2'
        subst hw₁; subst hw₂
        have hw1C : w₁ ∈ C := (Finset.mem_filter.mp he₁).2 w₁ (by simp)
        have hw2C : w₂ ∈ C := (Finset.mem_filter.mp he₂).2 w₂ (by simp)
        have hadj1 : G'.Adj v w₁ :=
          hG'_C v hvC w₁ hw1C (G.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1)
        have hadj2 : G'.Adj v w₂ :=
          hG'_C v hvC w₂ hw2C (G.mem_edgeFinset.mp (Finset.mem_filter.mp he₂).1)
        by_cases hw : w₁ = w₂
        · subst hw; rfl
        · exact (hfprop v hvC w₁ hw1C w₂ hw2C hadj1 hadj2 hw (hu1'.symm.trans hu2')).elim
      · have h1 : u ∈ tri₂ e₁ ∩ R := Finset.mem_inter.mpr ⟨hu1, huR⟩
        have h2 : v ∈ tri₂ e₁ ∩ R := Finset.mem_inter.mpr ⟨hv1, hvR⟩
        rw [htri₂_inter_R e₁ he₁, Finset.mem_singleton] at h1 h2
        exact (huv (h1.trans h2.symm)).elim
  -- Step 7: Partition remaining edges singly into P = T ∪ E_rem
  obtain ⟨P, hP_part, hP_eq⟩ := exists_partition_from_triangles G T hT_clique hT_edge_uniq
  -- Upper bound on G.edgeFinset.card
  have hE_upper : G.edgeFinset.card ≤ E_C.card + C.card * R.card + GR.edgeFinset.card := by
    set E_R := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ R)
    set E_CR := (C ×ˢ R).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))
    have hsub : G.edgeFinset ⊆ E_C ∪ E_CR ∪ E_R := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hmem : ∀ x, x ∈ C ∨ x ∈ R := fun x ↦ Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ x)
        rcases hmem u with huC | huR <;> rcases hmem v with hvC | hvR
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun x hx ↦ ?_⟩))
          rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huC, hvR⟩, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨hvC, huR⟩, Sym2.eq_swap⟩))
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, fun x hx ↦ ?_⟩)
          rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
    have hER_card : E_R.card = GR.edgeFinset.card := by
      symm
      refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ r₁ r₂ =>
          have hadj : G.Adj r₁.1 r₂.1 := GR.mem_edgeFinset.mp he
          refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, fun x hx ↦ ?_⟩
          simp only [Sym2.map_mk, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact r₁.2
          · exact r₂.2
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective Subtype.val_injective h
      · intro e he
        have he' := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ u v =>
          have huR : u ∈ R := he'.2 u (by simp)
          have hvR : v ∈ R := he'.2 v (by simp)
          have hadj : GR.Adj ⟨u, huR⟩ ⟨v, hvR⟩ := G.mem_edgeFinset.mp he'.1
          exact ⟨s(⟨u, huR⟩, ⟨v, hvR⟩), GR.mem_edgeFinset.mpr hadj, rfl⟩
    have hECR_card : E_CR.card ≤ C.card * R.card := by
      calc
        E_CR.card ≤ (C ×ˢ R).card := Finset.card_image_le
        _ = C.card * R.card := Finset.card_product C R
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (E_C ∪ E_CR) E_R
    have h3 := Finset.card_union_le E_C E_CR
    omega
  have hP_nat : P.card + C.card * (C.card - 1) / 2 ≤ C.card * R.card := by
    omega
  have h2even : 2 * (C.card * (C.card - 1) / 2) = C.card * (C.card - 1) := by
    obtain ⟨m, hm⟩ := Nat.even_mul_pred_self C.card
    omega
  have h2nat : 2 * P.card + C.card * (C.card - 1) ≤ 2 * (C.card * R.card) := by omega
  refine ⟨P, hP_part, ?_⟩
  have hcast : ((2 * P.card + C.card * (C.card - 1) : ℕ) : ℝ) ≤ ((2 * (C.card * R.card) : ℕ) : ℝ) := by
    exact_mod_cast h2nat
  push_cast [Nat.cast_sub (by omega : 1 ≤ C.card)] at hcast
  linarith

end Ws59Partition
