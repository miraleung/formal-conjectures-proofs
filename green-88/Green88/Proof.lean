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

public import Green88.Defs
import Mathlib

/-!
# Proof of Ben Green's Open Problem 88
-/

section Green88Helpers


private def IsComp2 {α β γ : Type*} [LT α] [LT β] [LT γ]
    (p q : α × β × γ) : Prop :=
  (p.1 < q.1 ∧ p.2.1 < q.2.1) ∨
  (p.1 < q.1 ∧ p.2.2 < q.2.2) ∨
  (p.2.1 < q.2.1 ∧ p.2.2 < q.2.2) ∨
  (q.1 < p.1 ∧ q.2.1 < p.2.1) ∨
  (q.1 < p.1 ∧ q.2.2 < p.2.2) ∨
  (q.2.1 < p.2.1 ∧ q.2.2 < p.2.2)

section QualitativeBound

open Finset

private lemma isComp2_ne_of_eq12 {n : ℕ} {p q : Fin n × Fin n × Fin n}
    (h : IsComp2 p q) (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : False := by
  unfold IsComp2 at h
  omega

private lemma isComp2_ne_of_eq13 {n : ℕ} {p q : Fin n × Fin n × Fin n}
    (h : IsComp2 p q) (h1 : p.1 = q.1) (h3 : p.2.2 = q.2.2) : False := by
  unfold IsComp2 at h
  omega

private lemma isComp2_ne_of_eq23 {n : ℕ} {p q : Fin n × Fin n × Fin n}
    (h : IsComp2 p q) (h2 : p.2.1 = q.2.1) (h3 : p.2.2 = q.2.2) : False := by
  unfold IsComp2 at h
  omega

private lemma pairwise_eq_of_eq12 {n : ℕ} {S : Finset (Fin n × Fin n × Fin n)}
    (hS : (S : Set (Fin n × Fin n × Fin n)).Pairwise IsComp2)
    {p q : Fin n × Fin n × Fin n} (hp : p ∈ S) (hq : q ∈ S)
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  by_contra hne
  exact isComp2_ne_of_eq12 (hS hp hq hne) h1 h2

private lemma pairwise_eq_of_eq13 {n : ℕ} {S : Finset (Fin n × Fin n × Fin n)}
    (hS : (S : Set (Fin n × Fin n × Fin n)).Pairwise IsComp2)
    {p q : Fin n × Fin n × Fin n} (hp : p ∈ S) (hq : q ∈ S)
    (h1 : p.1 = q.1) (h3 : p.2.2 = q.2.2) : p = q := by
  by_contra hne
  exact isComp2_ne_of_eq13 (hS hp hq hne) h1 h3

private lemma pairwise_eq_of_eq23 {n : ℕ} {S : Finset (Fin n × Fin n × Fin n)}
    (hS : (S : Set (Fin n × Fin n × Fin n)).Pairwise IsComp2)
    {p q : Fin n × Fin n × Fin n} (hp : p ∈ S) (hq : q ∈ S)
    (h2 : p.2.1 = q.2.1) (h3 : p.2.2 = q.2.2) : p = q := by
  by_contra hne
  exact isComp2_ne_of_eq23 (hS hp hq hne) h2 h3

private lemma card_le_sq_of_pairwise {n : ℕ} {S : Finset (Fin n × Fin n × Fin n)}
    (hS : (S : Set (Fin n × Fin n × Fin n)).Pairwise IsComp2) :
    S.card ≤ n ^ 2 := by
  have hinj : Set.InjOn (fun p : Fin n × Fin n × Fin n => (p.1, p.2.1)) S := by
    intro p hp q hq h
    have h' := Prod.mk.inj h
    exact pairwise_eq_of_eq12 hS hp hq h'.1 h'.2
  calc
    S.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
      Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
    _ = n ^ 2 := by simp [sq]

private lemma mem_of_three_projections {n : ℕ} {S : Finset (Fin n × Fin n × Fin n)}
    (hS : (S : Set (Fin n × Fin n × Fin n)).Pairwise IsComp2)
    {a b c a' b' c' : Fin n}
    (h1 : (a', b, c) ∈ S) (h2 : (a, b', c) ∈ S) (h3 : (a, b, c') ∈ S) :
    (a, b, c) ∈ S := by
  by_cases ha : a' = a
  · simpa [ha] using h1
  have h12 : IsComp2 (a', b, c) (a, b', c) := hS h1 h2 (by simp [ha])
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have hb : b < b' := by dsimp only [IsComp2] at h12; omega
    have h23 : IsComp2 (a, b', c) (a, b, c') := hS h2 h3 (by intro h; simp at h; omega)
    have hc : c' < c := by dsimp only [IsComp2] at h23; omega
    have h13 : IsComp2 (a', b, c) (a, b, c') := hS h1 h3 (by simp [ha])
    dsimp only [IsComp2] at h13; omega
  · have hb : b' < b := by dsimp only [IsComp2] at h12; omega
    have h23 : IsComp2 (a, b', c) (a, b, c') := hS h2 h3 (by intro h; simp at h; omega)
    have hc : c < c' := by dsimp only [IsComp2] at h23; omega
    have h13 : IsComp2 (a', b, c) (a, b, c') := hS h1 h3 (by simp [ha])
    dsimp only [IsComp2] at h13; omega

private def triGraph {n : ℕ} (S : Finset (Fin n × Fin n × Fin n)) :
    SimpleGraph (Fin 3 × Fin n) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1 ∧ ∃ c, (u.2, v.2, c) ∈ S) ∨
    (u.1 = 1 ∧ v.1 = 0 ∧ ∃ c, (v.2, u.2, c) ∈ S) ∨
    (u.1 = 1 ∧ v.1 = 2 ∧ ∃ a, (a, u.2, v.2) ∈ S) ∨
    (u.1 = 2 ∧ v.1 = 1 ∧ ∃ a, (a, v.2, u.2) ∈ S) ∨
    (u.1 = 0 ∧ v.1 = 2 ∧ ∃ b, (u.2, b, v.2) ∈ S) ∨
    (u.1 = 2 ∧ v.1 = 0 ∧ ∃ b, (v.2, b, u.2) ∈ S)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

private lemma triGraph_adj_fst_ne {n : ℕ} {S : Finset (Fin n × Fin n × Fin n)}
    {u v : Fin 3 × Fin n} (h : (triGraph S).Adj u v) : u.1 ≠ v.1 := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
    ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega

private lemma triGraph_cliqueFinset_card_le {n : ℕ}
    {S : Finset (Fin n × Fin n × Fin n)}
    (hS : (S : Set (Fin n × Fin n × Fin n)).Pairwise IsComp2)
    [DecidableRel (triGraph S).Adj] :
    ((triGraph S).cliqueFinset 3).card ≤ S.card := by
  let tri : Fin n × Fin n × Fin n → Finset (Fin 3 × Fin n) :=
    fun p => {(0, p.1), (1, p.2.1), (2, p.2.2)}
  have hsub : (triGraph S).cliqueFinset 3 ⊆ S.image tri := by
    intro t ht
    rw [SimpleGraph.mem_cliqueFinset_iff] at ht
    rcases ht with ⟨hclique, hcard⟩
    have hinj : Set.InjOn Prod.fst (t : Set (Fin 3 × Fin n)) := by
      intro u hu v hv huv
      by_contra hne
      exact triGraph_adj_fst_ne (hclique hu hv hne) huv
    have himg : t.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hinj, hcard]
      simp
    have h0 : ∃ a, (0, a) ∈ t := by
      have : (0 : Fin 3) ∈ t.image Prod.fst := by simp [himg]
      rcases Finset.mem_image.mp this with ⟨⟨i, a⟩, hmem, hi⟩
      dsimp at hi; subst hi; exact ⟨a, hmem⟩
    have h1 : ∃ b, (1, b) ∈ t := by
      have : (1 : Fin 3) ∈ t.image Prod.fst := by simp [himg]
      rcases Finset.mem_image.mp this with ⟨⟨i, b⟩, hmem, hi⟩
      dsimp at hi; subst hi; exact ⟨b, hmem⟩
    have h2 : ∃ c, (2, c) ∈ t := by
      have : (2 : Fin 3) ∈ t.image Prod.fst := by simp [himg]
      rcases Finset.mem_image.mp this with ⟨⟨i, c⟩, hmem, hi⟩
      dsimp at hi; subst hi; exact ⟨c, hmem⟩
    rcases h0 with ⟨a, ha⟩
    rcases h1 with ⟨b, hb⟩
    rcases h2 with ⟨c, hc⟩
    have hadj01 : (triGraph S).Adj (0, a) (1, b) := hclique ha hb (by simp)
    have hadj12 : (triGraph S).Adj (1, b) (2, c) := hclique hb hc (by simp)
    have hadj02 : (triGraph S).Adj (0, a) (2, c) := hclique ha hc (by simp)
    have hc' : ∃ c', (a, b, c') ∈ S := by
      rcases hadj01 with ⟨_, _, h⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
        ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩ <;> first | exact h | simp at *
    have ha' : ∃ a', (a', b, c) ∈ S := by
      rcases hadj12 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h⟩ |
        ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> first | exact h | simp at *
    have hb' : ∃ b', (a, b', c) ∈ S := by
      rcases hadj02 with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
        ⟨h1, _, _⟩ | ⟨_, _, h⟩ | ⟨h1, _, _⟩ <;> first | exact h | simp at *
    rcases ha' with ⟨a', ha'⟩
    rcases hb' with ⟨b', hb'⟩
    rcases hc' with ⟨c', hc'⟩
    have habc : (a, b, c) ∈ S := mem_of_three_projections hS ha' hb' hc'
    refine Finset.mem_image.mpr ⟨(a, b, c), habc, ?_⟩
    have htri_sub : tri (a, b, c) ⊆ t := by
      intro x hx
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have htri_card : (tri (a, b, c)).card = 3 := by
      simp [tri]
    exact Finset.eq_of_subset_of_card_le htri_sub (by omega)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma card_le_edge_diff_of_cliqueFree {n : ℕ}
    {S : Finset (Fin n × Fin n × Fin n)}
    (hS : (S : Set (Fin n × Fin n × Fin n)).Pairwise IsComp2)
    {G' : SimpleGraph (Fin 3 × Fin n)}
    [DecidableRel (triGraph S).Adj] [DecidableRel G'.Adj]
    (hG' : G'.CliqueFree 3) :
    S.card ≤ ((triGraph S).edgeFinset \ G'.edgeFinset).card := by
  let isTriEdge (p : Fin n × Fin n × Fin n) (e : Sym2 (Fin 3 × Fin n)) : Prop :=
    e = s((0, p.1), (1, p.2.1)) ∨
    e = s((1, p.2.1), (2, p.2.2)) ∨
    e = s((0, p.1), (2, p.2.2))
  have hex : ∀ p ∈ S, ∃ e ∈ (triGraph S).edgeFinset \ G'.edgeFinset, isTriEdge p e := by
    intro p hp
    by_contra hnone
    push Not at hnone
    have he01 : G'.Adj (0, p.1) (1, p.2.1) := by
      have hm : s((0, p.1), (1, p.2.1)) ∈ (triGraph S).edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact Or.inl ⟨rfl, rfl, p.2.2, hp⟩
      have := hnone s((0, p.1), (1, p.2.1))
      simp only [Finset.mem_sdiff, hm, true_and, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at this
      by_contra hna
      exact this (by tauto) (Or.inl rfl)
    have he12 : G'.Adj (1, p.2.1) (2, p.2.2) := by
      have hm : s((1, p.2.1), (2, p.2.2)) ∈ (triGraph S).edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p.1, hp⟩))
      have := hnone s((1, p.2.1), (2, p.2.2))
      simp only [Finset.mem_sdiff, hm, true_and, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at this
      by_contra hna
      exact this (by tauto) (Or.inr (Or.inl rfl))
    have he02 : G'.Adj (0, p.1) (2, p.2.2) := by
      have hm : s((0, p.1), (2, p.2.2)) ∈ (triGraph S).edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p.2.1, hp⟩))))
      have := hnone s((0, p.1), (2, p.2.2))
      simp only [Finset.mem_sdiff, hm, true_and, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at this
      by_contra hna
      exact this (by tauto) (Or.inr (Or.inr rfl))
    have hcl : G'.IsNClique 3 {(0, p.1), (1, p.2.1), (2, p.2.2)} := by
      rw [SimpleGraph.is3Clique_iff]
      exact ⟨(0, p.1), (1, p.2.1), (2, p.2.2), he01, he02, he12, rfl⟩
    exact hG' _ hcl
  choose f hf_mem hf_tri using fun (p : S) => hex p.1 p.2
  have hinj : Function.Injective f := by
    intro ⟨p, hp⟩ ⟨q, hq⟩ hfeq
    have hfp := hf_tri ⟨p, hp⟩
    have hfq := hf_tri ⟨q, hq⟩
    rw [hfeq] at hfp
    ext1
    rcases hfp with hfp | hfp | hfp <;> rcases hfq with hfq | hfq | hfq
    · rw [hfq, Sym2.eq_iff] at hfp
      rcases hfp with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact (pairwise_eq_of_eq12 hS hq hp (by simpa using h1) (by simpa using h2)).symm
      · simp at h1
    · rw [hfq, Sym2.eq_iff] at hfp
      rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · rw [hfq, Sym2.eq_iff] at hfp
      rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · rw [hfq, Sym2.eq_iff] at hfp
      rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · rw [hfq, Sym2.eq_iff] at hfp
      rcases hfp with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact (pairwise_eq_of_eq23 hS hq hp (by simpa using h1) (by simpa using h2)).symm
      · simp at h1
    · rw [hfq, Sym2.eq_iff] at hfp
      rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · rw [hfq, Sym2.eq_iff] at hfp
      rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · rw [hfq, Sym2.eq_iff] at hfp
      rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · rw [hfq, Sym2.eq_iff] at hfp
      rcases hfp with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact (pairwise_eq_of_eq13 hS hq hp (by simpa using h1) (by simpa using h2)).symm
      · simp at h1
  calc
    S.card = (Finset.univ : Finset S).card := by simp
    _ ≤ ((triGraph S).edgeFinset \ G'.edgeFinset).card :=
      Finset.card_le_card_of_injOn f (fun p _ => hf_mem p) (fun _ _ _ _ h => hinj h)

private lemma qualitative_bound :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ S : Finset (Fin n × Fin n × Fin n),
        (S : Set (Fin n × Fin n × Fin n)).Pairwise IsComp2 →
          (S.card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  intro ε hε
  let ε' : ℝ := ε / 9
  have hε' : 0 < ε' := by positivity
  let δ : ℝ := SimpleGraph.triangleRemovalBound ε'
  have hδ : 0 < δ := SimpleGraph.triangleRemovalBound_pos hε'
  refine ⟨⌈1 / (27 * δ)⌉₊ + 1, fun n hn S hS => ?_⟩
  classical
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    positivity
  have hδn : 1 < 27 * δ * (n : ℝ) := by
    have h1 : 1 / (27 * δ) < (n : ℝ) := by
      calc
        1 / (27 * δ) ≤ (⌈1 / (27 * δ)⌉₊ : ℝ) := Nat.le_ceil _
        _ < (⌈1 / (27 * δ)⌉₊ + 1 : ℕ) := by norm_cast; omega
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    have h27 : (0 : ℝ) < 27 * δ := by positivity
    have := (div_lt_iff₀ h27).mp h1
    linarith
  let G := triGraph S
  have htri_lt : ((G.cliqueFinset 3).card : ℝ) <
      δ * (Fintype.card (Fin 3 × Fin n) : ℝ) ^ 3 := by
    have hcard_le : ((G.cliqueFinset 3).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (triGraph_cliqueFinset_card_le hS).trans (card_le_sq_of_pairwise hS)
    have hV : (Fintype.card (Fin 3 × Fin n) : ℝ) = 3 * (n : ℝ) := by
      simp [Fintype.card_prod]
    rw [hV]
    have hnsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    calc
      ((G.cliqueFinset 3).card : ℝ) ≤ (n : ℝ) ^ 2 := hcard_le
      _ = 1 * (n : ℝ) ^ 2 := by ring
      _ < (27 * δ * (n : ℝ)) * (n : ℝ) ^ 2 := by gcongr
      _ = δ * (3 * (n : ℝ)) ^ 3 := by ring
  obtain ⟨G', hG'_le, hdec, hdiff, hfree⟩ := SimpleGraph.triangle_removal htri_lt
  have hsub : G'.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hG'_le he
  have hS_le : (S.card : ℝ) ≤ (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
    have h1 : S.card ≤ (G.edgeFinset \ G'.edgeFinset).card :=
      card_le_edge_diff_of_cliqueFree hS hfree
    have h2 : ((G.edgeFinset \ G'.edgeFinset).card : ℝ) =
        (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [← h2]
    exact_mod_cast h1
  have hV2 : ((Fintype.card (Fin 3 × Fin n) ^ 2 : ℕ) : ℝ) = 9 * (n : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  calc
    (S.card : ℝ) ≤ (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := hS_le
    _ ≤ ε' * ((Fintype.card (Fin 3 × Fin n) ^ 2 : ℕ) : ℝ) := hdiff.le
    _ = ε * (n : ℝ) ^ 2 := by rw [hV2]; simp only [ε']; ring

end QualitativeBound

section RectangularInduction

open Finset

private lemma isComp2_symm {α β γ : Type*} [LT α] [LT β] [LT γ]
    {p q : α × β × γ} (h : IsComp2 p q) : IsComp2 q p := by
  unfold IsComp2 at h ⊢
  tauto

private lemma isComp2_irrefl {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    (p : α × β × γ) : ¬ IsComp2 p p := by
  unfold IsComp2
  simp only [lt_self_iff_false, and_self, or_self, not_false_eq_true]

private lemma isComp2_of_ne_all {α β γ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    {p q : α × β × γ} (h1 : p.1 ≠ q.1) (h2 : p.2.1 ≠ q.2.1) (h3 : p.2.2 ≠ q.2.2) :
    IsComp2 p q := by
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;>
  rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
  rcases lt_or_gt_of_ne h3 with h3 | h3 <;>
  unfold IsComp2 <;> tauto

private lemma isComp2_of_map {α β γ α' β' γ' : Type*}
    [LT α] [LT β] [LT γ] [LT α'] [LT β'] [LT γ']
    {f₁ : α → α'} {f₂ : β → β'} {f₃ : γ → γ'}
    {p q : α × β × γ} (h : IsComp2 p q)
    (h1 : p.1 < q.1 → f₁ p.1 < f₁ q.1) (h1' : q.1 < p.1 → f₁ q.1 < f₁ p.1)
    (h2 : p.2.1 < q.2.1 → f₂ p.2.1 < f₂ q.2.1) (h2' : q.2.1 < p.2.1 → f₂ q.2.1 < f₂ p.2.1)
    (h3 : p.2.2 < q.2.2 → f₃ p.2.2 < f₃ q.2.2) (h3' : q.2.2 < p.2.2 → f₃ q.2.2 < f₃ p.2.2) :
    IsComp2 (f₁ p.1, f₂ p.2.1, f₃ p.2.2) (f₁ q.1, f₂ q.2.1, f₃ q.2.2) := by
  unfold IsComp2 at h ⊢
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨h1 a, h2 b⟩
  · exact Or.inr (Or.inl ⟨h1 a, h3 b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2 a, h3 b⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1' a, h2' b⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1' a, h3' b⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2' a, h3' b⟩))))

private lemma exists_strictMonoOn_fin {ι : Type*} [LinearOrder ι]
    (A : Finset ι) {m : ℕ} (hm : A.card ≤ m) (hA : A.Nonempty) :
    ∃ f : ι → Fin m, ∀ x ∈ A, ∀ y ∈ A, x < y → f x < f y := by
  classical
  have hm_pos : 0 < m := lt_of_lt_of_le hA.card_pos hm
  let e : Fin A.card ≃o A := A.orderIsoOfFin rfl
  refine ⟨fun x => if hx : x ∈ A then Fin.castLE hm (e.symm ⟨x, hx⟩) else ⟨0, hm_pos⟩, ?_⟩
  intro x hx y hy hxy
  simp only [hx, hy, ↓reduceDIte]
  have hlt : (⟨x, hx⟩ : A) < ⟨y, hy⟩ := hxy
  exact e.symm.strictMono hlt

private lemma rank_compress {α β γ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    (S : Finset (α × β × γ)) (hS : (S : Set (α × β × γ)).Pairwise IsComp2)
    {r s t : ℕ}
    (hr : (S.image Prod.fst).card ≤ r)
    (hs : (S.image (fun p => p.2.1)).card ≤ s)
    (ht : (S.image (fun p => p.2.2)).card ≤ t) :
    ∃ T : Finset (Fin r × Fin s × Fin t),
      (T : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2 ∧ T.card = S.card := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨f₁, hf₁⟩ := exists_strictMonoOn_fin (S.image Prod.fst) hr (hne.image _)
    obtain ⟨f₂, hf₂⟩ := exists_strictMonoOn_fin (S.image (fun p => p.2.1)) hs (hne.image _)
    obtain ⟨f₃, hf₃⟩ := exists_strictMonoOn_fin (S.image (fun p => p.2.2)) ht (hne.image _)
    let φ : α × β × γ → Fin r × Fin s × Fin t := fun p => (f₁ p.1, f₂ p.2.1, f₃ p.2.2)
    have hcomp : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → IsComp2 (φ p) (φ q) := by
      intro p hp q hq hpq
      exact isComp2_of_map (hS hp hq hpq)
        (hf₁ _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq))
        (hf₁ _ (mem_image_of_mem _ hq) _ (mem_image_of_mem _ hp))
        (hf₂ _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq))
        (hf₂ _ (mem_image_of_mem _ hq) _ (mem_image_of_mem _ hp))
        (hf₃ _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq))
        (hf₃ _ (mem_image_of_mem _ hq) _ (mem_image_of_mem _ hp))
    have hinj : Set.InjOn φ S := by
      intro p hp q hq hEq
      by_contra hpq
      have h := hcomp p hp q hq hpq
      rw [hEq] at h
      exact isComp2_irrefl _ h
    refine ⟨S.image φ, ?_, card_image_of_injOn hinj⟩
    intro x hx y hy hxy
    rcases mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
    rcases mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
    exact hcomp p hp q hq (fun h => hxy (congrArg φ h))
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨∅, by simp, rfl⟩

private lemma swap12_isComp2 {r s t : ℕ} (S : Finset (Fin r × Fin s × Fin t))
    (hS : (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2) :
    ∃ T : Finset (Fin s × Fin r × Fin t),
      (T : Set (Fin s × Fin r × Fin t)).Pairwise IsComp2 ∧ T.card = S.card := by
  let φ : Fin r × Fin s × Fin t → Fin s × Fin r × Fin t := fun p => (p.2.1, p.1, p.2.2)
  have hinj : Function.Injective φ := by
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  refine ⟨S.image φ, ?_, card_image_of_injective S hinj⟩
  intro x hx y hy hxy
  rcases mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
  rcases mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
  have hc := hS hp hq (fun h => hxy (congrArg φ h))
  unfold IsComp2 at hc ⊢
  dsimp only [φ]
  tauto

private lemma swap23_isComp2 {r s t : ℕ} (S : Finset (Fin r × Fin s × Fin t))
    (hS : (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2) :
    ∃ T : Finset (Fin r × Fin t × Fin s),
      (T : Set (Fin r × Fin t × Fin s)).Pairwise IsComp2 ∧ T.card = S.card := by
  let φ : Fin r × Fin s × Fin t → Fin r × Fin t × Fin s := fun p => (p.1, p.2.2, p.2.1)
  have hinj : Function.Injective φ := by
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  refine ⟨S.image φ, ?_, card_image_of_injective S hinj⟩
  intro x hx y hy hxy
  rcases mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
  rcases mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
  have hc := hS hp hq (fun h => hxy (congrArg φ h))
  unfold IsComp2 at hc ⊢
  dsimp only [φ]
  tauto

private lemma fin_eq_of_div_mod {r a : ℕ} {x y : Fin r}
    (hd : x.val / a = y.val / a) (hm : x.val % a = y.val % a) : x = y := by
  have hx := Nat.div_add_mod x.val a
  have hy := Nat.div_add_mod y.val a
  exact Fin.ext (by nlinarith)

private lemma div_ceil_props {r k : ℕ} (hk2 : 2 ≤ k) (hkr : k < r) :
    let a := (r + k - 1) / k
    0 < a ∧ r ≤ k * a ∧ a < r ∧ (a : ℝ) ≤ 2 * (r : ℝ) / k := by
  intro a
  have hk_pos : 0 < k := by omega
  have ha_pos : 0 < a := Nat.div_pos (by omega) hk_pos
  have hr_le : r ≤ k * a := by
    have h1 := Nat.lt_mul_div_succ (r + k - 1) hk_pos
    change r + k - 1 < k * (a + 1) at h1
    rw [mul_add, mul_one] at h1
    omega
  have ha_lt : a < r := by
    refine Nat.div_lt_of_lt_mul ?_
    have h1 : r + k ≤ k * r := by nlinarith
    omega
  have ha_upper : (a : ℝ) ≤ 2 * (r : ℝ) / k := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk_pos)]
    have h1 : a * k ≤ r + k - 1 := Nat.div_mul_le_self (r + k - 1) k
    have h2 : a * k ≤ 2 * r := by omega
    exact_mod_cast h2
  exact ⟨ha_pos, hr_le, ha_lt, ha_upper⟩

private lemma card_le_of_div_const {r a : ℕ} (ha : 0 < a) (A : Finset (Fin r))
    (hdiv : ∀ x ∈ A, ∀ y ∈ A, x.val / a = y.val / a) :
    A.card ≤ a := by
  let f : Fin r → Fin a := fun x => ⟨x.val % a, Nat.mod_lt _ ha⟩
  have hinj : Set.InjOn f A := by
    intro x hx y hy hxy
    exact fin_eq_of_div_mod (hdiv x hx y hy) (congrArg Fin.val hxy)
  calc A.card = (A.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin a) := card_le_univ _
    _ = a := Fintype.card_fin a

private lemma card_image_mod_eq {r a : ℕ} (ha : 0 < a) (A : Finset (Fin r))
    (hdiv : ∀ x ∈ A, ∀ y ∈ A, x.val / a = y.val / a) :
    (A.image (fun x => (⟨x.val % a, Nat.mod_lt _ ha⟩ : Fin a))).card = A.card := by
  refine card_image_of_injOn ?_
  intro x hx y hy hxy
  exact fin_eq_of_div_mod (hdiv x hx y hy) (congrArg Fin.val hxy)

private lemma card_le_mul_of_isComp2 {r s t : ℕ}
    (S : Finset (Fin r × Fin s × Fin t))
    (hS : (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2) :
    S.card ≤ r * s := by
  let proj : Fin r × Fin s × Fin t → Fin r × Fin s := fun p => (p.1, p.2.1)
  have hinj : Set.InjOn proj S := by
    intro p hp q hq hEq
    by_contra hpq
    have h := hS hp hq hpq
    simp only [proj, Prod.mk.injEq] at hEq
    unfold IsComp2 at h
    rw [hEq.1, hEq.2] at h
    simp only [lt_self_iff_false, false_and, and_false, or_self] at h
  calc S.card = (S.image proj).card := (card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin r × Fin s)).card := card_le_univ _
    _ = r * s := by simp

private lemma card_le_two_mul_of_chain {k : ℕ}
    (C : Finset (Fin k × Fin k))
    (hC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2)) :
    C.card ≤ 2 * k := by
  let sumMap : Fin k × Fin k → Fin (2 * k) := fun a => ⟨a.1.val + a.2.val, by omega⟩
  have hinj : Set.InjOn sumMap C := by
    intro a ha b hb hEq
    by_contra hab
    have hval : a.1.val + a.2.val = b.1.val + b.2.val := congrArg Fin.val hEq
    rcases hC a ha b hb hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · exact hab (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  calc C.card = (C.image sumMap).card := (card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (2 * k))).card := card_le_univ _
    _ = 2 * k := by simp

private lemma am_gm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x * y * z) ^ ((1 : ℝ) / 3) ≤ (x + y + z) / 3 := by
  set a := x ^ ((1 : ℝ) / 3)
  set b := y ^ ((1 : ℝ) / 3)
  set c := z ^ ((1 : ℝ) / 3)
  have ha : 0 ≤ a := Real.rpow_nonneg hx _
  have hb : 0 ≤ b := Real.rpow_nonneg hy _
  have hc : 0 ≤ c := Real.rpow_nonneg hz _
  have ha3 : a ^ 3 = x := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul hx]
    norm_num
  have hb3 : b ^ 3 = y := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hy]
    norm_num
  have hc3 : c ^ 3 = z := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hz]
    norm_num
  have habc : (x * y * z) ^ ((1 : ℝ) / 3) = a * b * c := by
    rw [Real.mul_rpow (mul_nonneg hx hy) hz, Real.mul_rpow hx hy]
  rw [habc, ← ha3, ← hb3, ← hc3]
  have hident : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
  have hnonneg : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by
    positivity
  linarith

private lemma rect_base_real {r s t k : ℕ} {θ : ℝ}
    (hr : 1 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (hrk : r ≤ k)
    (hθ1 : (1 : ℝ) / 2 ≤ θ) (hθ2 : θ < 2 / 3)
    (hkθ : (k : ℝ) ^ (2 - 3 * θ) = 2) :
    (r : ℝ) * s ≤ 2 * ((r : ℝ) * s * t) ^ θ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (le_trans hr hrs)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (le_trans (le_trans hr hrs) hst)
  have hr_le_s : (r : ℝ) ≤ s := Nat.cast_le.mpr hrs
  have hs_le_t : (s : ℝ) ≤ t := Nat.cast_le.mpr hst
  have hr_le_k : (r : ℝ) ≤ k := Nat.cast_le.mpr hrk
  have h1 : (r : ℝ) ^ (2 - 3 * θ) ≤ 2 := by
    calc (r : ℝ) ^ (2 - 3 * θ) ≤ (k : ℝ) ^ (2 - 3 * θ) :=
          Real.rpow_le_rpow hr_pos.le hr_le_k (by linarith)
      _ = 2 := hkθ
  have h2 : (r : ℝ) ^ (2 * θ - 1) ≤ (s : ℝ) ^ (2 * θ - 1) :=
    Real.rpow_le_rpow hr_pos.le hr_le_s (by linarith)
  have h3 : (r : ℝ) ^ (1 - θ) ≤ 2 * (s : ℝ) ^ (2 * θ - 1) := by
    have hmul := mul_le_mul h1 h2 (Real.rpow_nonneg hr_pos.le _) (by norm_num)
    rw [← Real.rpow_add hr_pos] at hmul
    have hexp : 2 - 3 * θ + (2 * θ - 1) = 1 - θ := by ring
    rwa [hexp] at hmul
  have h4 : (r : ℝ) * s ≤ 2 * (r : ℝ) ^ θ * (s : ℝ) ^ (2 * θ) := by
    have hmul := mul_le_mul_of_nonneg_right h3
      (mul_nonneg (Real.rpow_nonneg hr_pos.le θ) hs_pos.le)
    have hlhs : (r : ℝ) ^ (1 - θ) * ((r : ℝ) ^ θ * s) = r * s := by
      rw [← mul_assoc, ← Real.rpow_add hr_pos]
      have hexp : 1 - θ + θ = 1 := by ring
      rw [hexp, Real.rpow_one]
    have hs1 : (s : ℝ) ^ (2 * θ - 1) * (s : ℝ) = (s : ℝ) ^ (2 * θ) := by
      calc (s : ℝ) ^ (2 * θ - 1) * (s : ℝ)
          = (s : ℝ) ^ (2 * θ - 1) * (s : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (s : ℝ) ^ (2 * θ - 1 + 1) := (Real.rpow_add hs_pos _ _).symm
        _ = (s : ℝ) ^ (2 * θ) := by ring_nf
    have hrhs : 2 * (s : ℝ) ^ (2 * θ - 1) * ((r : ℝ) ^ θ * s) =
        2 * (r : ℝ) ^ θ * (s : ℝ) ^ (2 * θ) := by
      calc 2 * (s : ℝ) ^ (2 * θ - 1) * ((r : ℝ) ^ θ * s)
          = 2 * (r : ℝ) ^ θ * ((s : ℝ) ^ (2 * θ - 1) * s) := by ring
        _ = 2 * (r : ℝ) ^ θ * (s : ℝ) ^ (2 * θ) := by rw [hs1]
    linarith
  have h5 : (s : ℝ) ^ (2 * θ) ≤ (s : ℝ) ^ θ * (t : ℝ) ^ θ := by
    have hst' : (s : ℝ) ^ θ ≤ (t : ℝ) ^ θ :=
      Real.rpow_le_rpow hs_pos.le hs_le_t (by linarith)
    have hs2 : (s : ℝ) ^ (2 * θ) = (s : ℝ) ^ θ * (s : ℝ) ^ θ := by
      rw [← Real.rpow_add hs_pos]
      ring_nf
    rw [hs2]
    exact mul_le_mul_of_nonneg_left hst' (Real.rpow_nonneg hs_pos.le θ)
  have h6 : ((r : ℝ) * s * t) ^ θ = (r : ℝ) ^ θ * (s : ℝ) ^ θ * (t : ℝ) ^ θ := by
    rw [Real.mul_rpow (mul_nonneg hr_pos.le hs_pos.le) ht_pos.le,
      Real.mul_rpow hr_pos.le hs_pos.le]
  rw [h6]
  calc (r : ℝ) * s ≤ 2 * (r : ℝ) ^ θ * (s : ℝ) ^ (2 * θ) := h4
    _ ≤ 2 * (r : ℝ) ^ θ * ((s : ℝ) ^ θ * (t : ℝ) ^ θ) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 2 * ((r : ℝ) ^ θ * (s : ℝ) ^ θ * (t : ℝ) ^ θ) := by ring

private lemma const_bounds {k : ℕ} (hk : 2 ^ 54 ≤ k) :
    let η : ℝ := (2 : ℝ) ^ (-36 : ℤ)
    let J : ℕ := 2 ^ 54
    let δ : ℝ := Real.log 2 / Real.log (k : ℝ)
    let θ : ℝ := (2 - δ) / 3
    0 < δ ∧ δ ≤ 1 / 54 ∧
    (1 : ℝ) / 2 ≤ θ ∧ θ < 2 / 3 ∧
    (k : ℝ) ^ (2 - 3 * θ) = 2 ∧
    2 * η ^ (θ - 1 / 3) ≤ 1 / 32 ∧
    2 * η ^ (-(1 : ℝ) / 3) * (J : ℝ) ^ (θ - 1) ≤ 1 / 32 ∧
    (8 : ℝ) ^ θ ≤ 4 := by
  intro η J δ θ
  have hk_pos : (0 : ℝ) < k := by
    have : (0 : ℕ) < k := lt_of_lt_of_le (by positivity) hk
    exact Nat.cast_pos.mpr this
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_ge : ((2 : ℝ) ^ (54 : ℕ)) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_ge : 54 * Real.log 2 ≤ Real.log (k : ℝ) := by
    calc 54 * Real.log 2 = Real.log ((2 : ℝ) ^ (54 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (by positivity) hk_ge
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hδ0 : 0 < δ := div_pos hlog2 hlogk_pos
  have hδ_le : δ ≤ 1 / 54 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hlogk_pos (by norm_num : (0 : ℝ) < 54)]
    linarith
  have hθ1 : (1 : ℝ) / 2 ≤ θ := by dsimp only [θ]; linarith
  have hθ2 : θ < 2 / 3 := by dsimp only [θ]; linarith
  have hkθ : (k : ℝ) ^ (2 - 3 * θ) = 2 := by
    have hexp : 2 - 3 * θ = δ := by dsimp only [θ]; ring
    rw [hexp, Real.rpow_def_of_pos hk_pos]
    dsimp only [δ]
    rw [mul_div_cancel₀ _ hlogk_pos.ne', Real.exp_log (by norm_num)]
  have hη_eq : η = (2 : ℝ) ^ (-36 : ℝ) := by
    dsimp only [η]
    rw [← Real.rpow_intCast]
    norm_num
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hη_le1 : η ≤ 1 := by
    rw [hη_eq]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h_light : 2 * η ^ (θ - 1 / 3) ≤ 1 / 32 := by
    have h1 : η ^ (θ - 1 / 3) ≤ η ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_ge hη_pos hη_le1 (by linarith)
    have h2 : η ^ ((1 : ℝ) / 6) = 1 / 64 := by
      rw [hη_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have h_group : 2 * η ^ (-(1 : ℝ) / 3) * (J : ℝ) ^ (θ - 1) ≤ 1 / 32 := by
    have hJ_eq : (J : ℝ) = (2 : ℝ) ^ (54 : ℝ) := by
      dsimp only [J]
      norm_num
    have hJ_ge1 : (1 : ℝ) ≤ J := by
      rw [hJ_eq]; exact Real.one_le_rpow (by norm_num) (by norm_num)
    have h1 : (J : ℝ) ^ (θ - 1) ≤ (J : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hJ_ge1 (by linarith)
    have h2 : η ^ (-(1 : ℝ) / 3) * (J : ℝ) ^ (-(1 : ℝ) / 3) = 1 / 64 := by
      rw [hη_eq, hJ_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have h3 : 2 * η ^ (-(1 : ℝ) / 3) * (J : ℝ) ^ (θ - 1) ≤
        2 * (η ^ (-(1 : ℝ) / 3) * (J : ℝ) ^ (-(1 : ℝ) / 3)) := by
      have : 0 ≤ 2 * η ^ (-(1 : ℝ) / 3) := by positivity
      calc 2 * η ^ (-(1 : ℝ) / 3) * (J : ℝ) ^ (θ - 1)
          ≤ 2 * η ^ (-(1 : ℝ) / 3) * (J : ℝ) ^ (-(1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left h1 this
        _ = 2 * (η ^ (-(1 : ℝ) / 3) * (J : ℝ) ^ (-(1 : ℝ) / 3)) := by ring
    linarith
  have h8 : (8 : ℝ) ^ θ ≤ 4 := by
    have h1 : (8 : ℝ) ^ θ ≤ (8 : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ2.le
    have h2 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  exact ⟨hδ0, hδ_le, hθ1, hθ2, hkθ, h_light, h_group, h8⟩

private lemma card_filter_apply_mem {k a : ℕ} (hk : 0 < k) (i : Fin k) (A : Finset (Fin a)) :
    ((Finset.univ : Finset (Fin k → Fin a)).filter (fun f => f i ∈ A)).card * a =
    A.card * a ^ k := by
  classical
  let e : (Fin k → Fin a) ≃ Fin a × ({j : Fin k // j ≠ i} → Fin a) :=
    Equiv.piSplitAt i (fun _ => Fin a)
  let B : Finset (Fin a × ({j : Fin k // j ≠ i} → Fin a)) := A ×ˢ Finset.univ
  have hcard : ((Finset.univ : Finset (Fin k → Fin a)).filter (fun f => f i ∈ A)).card =
      B.card := by
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      simp only [B, mem_product, mem_univ, and_true]
      exact hf
    · intro f₁ _ f₂ _ h
      exact e.injective h
    · intro y hy
      simp only [B, mem_product, mem_univ, and_true] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [mem_filter, mem_univ, true_and]
      have : e (e.symm y) = y := e.apply_symm_apply y
      have h1 : (e (e.symm y)).1 = y.1 := congrArg Prod.fst this
      simpa [e] using h1.symm ▸ hy
  rw [hcard]
  have hsub : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
    have h1 : Fintype.card {j : Fin k // j ≠ i} + Fintype.card {j : Fin k // j = i} =
        Fintype.card (Fin k) := by
      rw [add_comm]
      exact Fintype.card_subtype_compl (fun j : Fin k => j = i) ▸
        Nat.add_sub_cancel' (Fintype.card_subtype_le _)
    have h2 : Fintype.card {j : Fin k // j = i} = 1 := Fintype.card_unique
    rw [Fintype.card_fin] at h1
    omega
  have hB : B.card = A.card * a ^ (k - 1) := by
    simp only [B, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, hsub]
  rw [hB, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]

private lemma greedy_comp2 {k J : ℕ}
    (A : Finset (Fin k × Fin k × Fin k))
    (hl1 : ∀ j l, (A.filter (fun e => e.2.1 = j ∧ e.2.2 = l)).card < J)
    (hl2 : ∀ i l, (A.filter (fun e => e.1 = i ∧ e.2.2 = l)).card < J)
    (hl3 : ∀ i j, (A.filter (fun e => e.1 = i ∧ e.2.1 = j)).card < J)
    (hcomp : ∀ e₁ ∈ A, ∀ e₂ ∈ A,
      ¬((e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1) ∨ (e₁.1 = e₂.1 ∧ e₁.2.2 = e₂.2.2) ∨
        (e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2)) → IsComp2 e₁ e₂) :
    ∃ T : Finset (Fin k × Fin k × Fin k),
      T ⊆ A ∧ (T : Set (Fin k × Fin k × Fin k)).Pairwise IsComp2 ∧
      A.card ≤ 3 * J * T.card := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hne : A.Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      let B := A.filter (fun e =>
        (e.1 = e₀.1 ∧ e.2.1 = e₀.2.1) ∨
        (e.1 = e₀.1 ∧ e.2.2 = e₀.2.2) ∨
        (e.2.1 = e₀.2.1 ∧ e.2.2 = e₀.2.2))
      have he₀B : e₀ ∈ B := by simp [B, he₀]
      have hBA : B ⊆ A := filter_subset _ _
      have hB_card : B.card ≤ 3 * J := by
        have hsub : B ⊆
            (A.filter (fun e => e.2.1 = e₀.2.1 ∧ e.2.2 = e₀.2.2)) ∪
            ((A.filter (fun e => e.1 = e₀.1 ∧ e.2.2 = e₀.2.2)) ∪
             (A.filter (fun e => e.1 = e₀.1 ∧ e.2.1 = e₀.2.1))) := by
          intro e he
          simp only [B, mem_filter] at he
          simp only [mem_union, mem_filter]
          tauto
        calc B.card ≤ ((A.filter (fun e => e.2.1 = e₀.2.1 ∧ e.2.2 = e₀.2.2)) ∪
              ((A.filter (fun e => e.1 = e₀.1 ∧ e.2.2 = e₀.2.2)) ∪
               (A.filter (fun e => e.1 = e₀.1 ∧ e.2.1 = e₀.2.1)))).card := card_le_card hsub
          _ ≤ (A.filter (fun e => e.2.1 = e₀.2.1 ∧ e.2.2 = e₀.2.2)).card +
              ((A.filter (fun e => e.1 = e₀.1 ∧ e.2.2 = e₀.2.2)).card +
               (A.filter (fun e => e.1 = e₀.1 ∧ e.2.1 = e₀.2.1)).card) :=
              le_trans (card_union_le _ _) (Nat.add_le_add_left (card_union_le _ _) _)
          _ ≤ J + (J + J) := by
              have h1 := (hl1 e₀.2.1 e₀.2.2).le
              have h2 := (hl2 e₀.1 e₀.2.2).le
              have h3 := (hl3 e₀.1 e₀.2.1).le
              omega
          _ = 3 * J := by omega
      have hpart : (A \ B).card + B.card = A.card := card_sdiff_add_card_eq_card hBA
      have hlt : (A \ B).card < n := by
        have hpos : 0 < B.card := card_pos.mpr ⟨e₀, he₀B⟩
        omega
      have hsdiff_sub : A \ B ⊆ A := sdiff_subset
      obtain ⟨T', hT'sub, hT'comp, hT'card⟩ := ih (A \ B).card hlt (A \ B)
        (fun j l => lt_of_le_of_lt (card_le_card (filter_subset_filter _ hsdiff_sub)) (hl1 j l))
        (fun i l => lt_of_le_of_lt (card_le_card (filter_subset_filter _ hsdiff_sub)) (hl2 i l))
        (fun i j => lt_of_le_of_lt (card_le_card (filter_subset_filter _ hsdiff_sub)) (hl3 i j))
        (fun e₁ h1 e₂ h2 hn => hcomp e₁ (hsdiff_sub h1) e₂ (hsdiff_sub h2) hn) rfl
      have he₀_not : e₀ ∉ T' := fun h => (mem_sdiff.mp (hT'sub h)).2 he₀B
      refine ⟨insert e₀ T', insert_subset he₀ (hT'sub.trans hsdiff_sub), ?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · have hyAB := hT'sub hy
          have hyB : y ∉ B := (mem_sdiff.mp hyAB).2
          have hyA : y ∈ A := hsdiff_sub hyAB
          have hnot : ¬((y.1 = x.1 ∧ y.2.1 = x.2.1) ∨ (y.1 = x.1 ∧ y.2.2 = x.2.2) ∨
              (y.2.1 = x.2.1 ∧ y.2.2 = x.2.2)) := fun h => hyB (mem_filter.mpr ⟨hyA, h⟩)
          exact isComp2_symm (hcomp y hyA x he₀ hnot)
        · have hxAB := hT'sub hx
          have hxB : x ∉ B := (mem_sdiff.mp hxAB).2
          have hxA : x ∈ A := hsdiff_sub hxAB
          have hnot : ¬((x.1 = y.1 ∧ x.2.1 = y.2.1) ∨ (x.1 = y.1 ∧ x.2.2 = y.2.2) ∨
              (x.2.1 = y.2.1 ∧ x.2.2 = y.2.2)) := fun h => hxB (mem_filter.mpr ⟨hxA, h⟩)
          exact hcomp x hxA y he₀ hnot
        · exact hT'comp hx hy hxy
      · rw [card_insert_of_notMem he₀_not, mul_add, mul_one]
        omega
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, subset_refl _, by simp, by simp [← hcard]⟩

/-- Helper: strict-chain double counting bound for the first coordinate. -/
private lemma sum_proj1_le {r s t k : ℕ}
    (S : Finset (Fin r × Fin s × Fin t))
    (hS : (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2)
    (q₁ : Fin r → Fin k) (q₂ : Fin s → Fin k) (q₃ : Fin t → Fin k)
    (hq₂ : Monotone q₂) (hq₃ : Monotone q₃) :
    ∑ e : Fin k × Fin k × Fin k,
      ((S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)).image Prod.fst).card ≤
    r * (2 * k) := by
  classical
  have hdouble : ∑ e : Fin k × Fin k × Fin k,
      ((S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)).image Prod.fst).card =
      ∑ x : Fin r,
        ((S.filter (fun p => p.1 = x)).image (fun p => (q₂ p.2.1, q₃ p.2.2))).card := by
    simp only [card_eq_sum_ones]
    have h1 : ∀ e : Fin k × Fin k × Fin k,
        ∑ _x ∈ (S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)).image Prod.fst, 1 =
        ∑ x : Fin r,
          if x ∈ (S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)).image Prod.fst
          then 1 else 0 := fun e => by rw [sum_ite_mem, univ_inter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : ∑ _jl ∈ (S.filter (fun p => p.1 = x)).image (fun p => (q₂ p.2.1, q₃ p.2.2)), 1 =
        ∑ jl : Fin k × Fin k,
          if jl ∈ (S.filter (fun p => p.1 = x)).image (fun p => (q₂ p.2.1, q₃ p.2.2))
          then 1 else 0 := by rw [sum_ite_mem, univ_inter]
    rw [h2, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (q₁ x)]
    · refine Finset.sum_congr rfl fun ⟨j, l⟩ _ => ?_
      congr 1
      apply propext
      simp only [mem_image, mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨p, ⟨hpS, h1p, h2p, h3p⟩, rfl⟩
        exact ⟨p, ⟨hpS, rfl⟩, h2p, h3p⟩
      · rintro ⟨p, ⟨hpS, rfl⟩, h2p, h3p⟩
        exact ⟨p, ⟨hpS, rfl, h2p, h3p⟩, rfl⟩
    · intro i _ hi
      refine Finset.sum_eq_zero fun jl _ => ?_
      rw [if_neg]
      intro hx
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩
      have hbox := (mem_filter.mp hp).2
      exact hi (congrArg Prod.fst hbox).symm
    · intro h; exact absurd (mem_univ _) h
  rw [hdouble]
  calc ∑ x : Fin r, ((S.filter (fun p => p.1 = x)).image (fun p => (q₂ p.2.1, q₃ p.2.2))).card
      ≤ ∑ _x : Fin r, (2 * k) := by
        refine Finset.sum_le_sum fun x _ => card_le_two_mul_of_chain _ ?_
        intro a₁ ha₁ b₁ hb₁ hab
        rcases mem_image.mp ha₁ with ⟨p, hp, rfl⟩
        rcases mem_image.mp hb₁ with ⟨q, hq, rfl⟩
        have hpS : p ∈ S := (mem_filter.mp hp).1
        have hqS : q ∈ S := (mem_filter.mp hq).1
        have hp1 : p.1 = x := (mem_filter.mp hp).2
        have hq1 : q.1 = x := (mem_filter.mp hq).2
        have hc := hS hpS hqS (fun h => hab (by rw [h]))
        unfold IsComp2 at hc
        rw [hp1, hq1] at hc
        simp only [lt_self_iff_false, false_and, false_or] at hc
        rcases hc with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inl ⟨hq₂ h2.le, hq₃ h3.le⟩
        · exact Or.inr ⟨hq₂ h2.le, hq₃ h3.le⟩
    _ = r * (2 * k) := by simp

private lemma sum_proj2_le {r s t k : ℕ}
    (S : Finset (Fin r × Fin s × Fin t))
    (hS : (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2)
    (q₁ : Fin r → Fin k) (q₂ : Fin s → Fin k) (q₃ : Fin t → Fin k)
    (hq₁ : Monotone q₁) (hq₃ : Monotone q₃) :
    ∑ e : Fin k × Fin k × Fin k,
      ((S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)).image (fun p => p.2.1)).card ≤
    s * (2 * k) := by
  classical
  let φ : Fin r × Fin s × Fin t → Fin s × Fin r × Fin t := fun p => (p.2.1, p.1, p.2.2)
  let eψ : (Fin k × Fin k × Fin k) ≃ (Fin k × Fin k × Fin k) :=
    ⟨fun e => (e.2.1, e.1, e.2.2), fun e => (e.2.1, e.1, e.2.2),
     fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  have hS' : ((S.image φ) : Set (Fin s × Fin r × Fin t)).Pairwise IsComp2 := by
    intro x hx y hy hxy
    rcases mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
    rcases mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
    have hc := hS hp hq (fun h => hxy (congrArg φ h))
    unfold IsComp2 at hc ⊢; dsimp only [φ]; tauto
  have hmain := sum_proj1_le (S.image φ) hS' q₂ q₁ q₃ hq₁ hq₃
  have hsum : ∑ e : Fin k × Fin k × Fin k,
      ((S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)).image (fun p => p.2.1)).card =
      ∑ e : Fin k × Fin k × Fin k,
      (((S.image φ).filter (fun p => (q₂ p.1, q₁ p.2.1, q₃ p.2.2) = e)).image Prod.fst).card := by
    refine Fintype.sum_equiv eψ _ _ fun ⟨i, j, l⟩ => ?_
    congr 1
    ext y
    simp only [mem_image, mem_filter, eψ, Equiv.coe_fn_mk, φ, Prod.mk.injEq]
    constructor
    · rintro ⟨p, ⟨hpS, h1, h2, h3⟩, rfl⟩
      exact ⟨(p.2.1, p.1, p.2.2), ⟨⟨p, hpS, rfl⟩, h2, h1, h3⟩, rfl⟩
    · rintro ⟨_, ⟨⟨p, hpS, rfl⟩, h2, h1, h3⟩, rfl⟩
      exact ⟨p, ⟨hpS, h1, h2, h3⟩, rfl⟩
  omega

private lemma sum_proj3_le {r s t k : ℕ}
    (S : Finset (Fin r × Fin s × Fin t))
    (hS : (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2)
    (q₁ : Fin r → Fin k) (q₂ : Fin s → Fin k) (q₃ : Fin t → Fin k)
    (hq₁ : Monotone q₁) (hq₂ : Monotone q₂) :
    ∑ e : Fin k × Fin k × Fin k,
      ((S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)).image (fun p => p.2.2)).card ≤
    t * (2 * k) := by
  classical
  let φ : Fin r × Fin s × Fin t → Fin t × Fin s × Fin r := fun p => (p.2.2, p.2.1, p.1)
  let eψ : (Fin k × Fin k × Fin k) ≃ (Fin k × Fin k × Fin k) :=
    ⟨fun e => (e.2.2, e.2.1, e.1), fun e => (e.2.2, e.2.1, e.1),
     fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  have hS' : ((S.image φ) : Set (Fin t × Fin s × Fin r)).Pairwise IsComp2 := by
    intro x hx y hy hxy
    rcases mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
    rcases mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
    have hc := hS hp hq (fun h => hxy (congrArg φ h))
    unfold IsComp2 at hc ⊢; dsimp only [φ]; tauto
  have hmain := sum_proj1_le (S.image φ) hS' q₃ q₂ q₁ hq₂ hq₁
  have hsum : ∑ e : Fin k × Fin k × Fin k,
      ((S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)).image (fun p => p.2.2)).card =
      ∑ e : Fin k × Fin k × Fin k,
      (((S.image φ).filter (fun p => (q₃ p.1, q₂ p.2.1, q₁ p.2.2) = e)).image Prod.fst).card := by
    refine Fintype.sum_equiv eψ _ _ fun ⟨i, j, l⟩ => ?_
    congr 1
    ext z
    simp only [mem_image, mem_filter, eψ, Equiv.coe_fn_mk, φ, Prod.mk.injEq]
    constructor
    · rintro ⟨p, ⟨hpS, h1, h2, h3⟩, rfl⟩
      exact ⟨(p.2.2, p.2.1, p.1), ⟨⟨p, hpS, rfl⟩, h3, h2, h1⟩, rfl⟩
    · rintro ⟨_, ⟨⟨p, hpS, rfl⟩, h3, h2, h1⟩, rfl⟩
      exact ⟨p, ⟨hpS, h1, h2, h3⟩, rfl⟩
  omega

/-- Part 3 of Section 2: bound on the remaining heavy boxes `R` via finite double counting. -/
private lemma marking_bound {r s t k a b c J : ℕ} {η : ℝ}
    (hk_pos : 0 < k) (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hJ_pos : 0 < J) (hη_pos : 0 < η)
    (hr_le : r ≤ k * a) (hs_le : s ≤ k * b) (ht_le : t ≤ k * c)
    (S : Finset (Fin r × Fin s × Fin t))
    (hS : (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2)
    (R : Finset (Fin k × Fin k × Fin k))
    (hRl1 : ∀ j l, (R.filter (fun e => e.2.1 = j ∧ e.2.2 = l)).card < J)
    (hRl2 : ∀ i l, (R.filter (fun e => e.1 = i ∧ e.2.2 = l)).card < J)
    (hRl3 : ∀ i j, (R.filter (fun e => e.1 = i ∧ e.2.1 = j)).card < J)
    (hheavy : ∀ e ∈ R,
      let q₁ : Fin r → Fin k := fun x =>
        ⟨x.val / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_le x.isLt (by rw [mul_comm]; exact hr_le))⟩
      let q₂ : Fin s → Fin k := fun y =>
        ⟨y.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_le y.isLt (by rw [mul_comm]; exact hs_le))⟩
      let q₃ : Fin t → Fin k := fun z =>
        ⟨z.val / c, Nat.div_lt_of_lt_mul (lt_of_lt_of_le z.isLt (by rw [mul_comm]; exact ht_le))⟩
      let Se := S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)
      η < (((Se.image Prod.fst).card : ℝ) / a) *
          (((Se.image (fun p => p.2.1)).card : ℝ) / b) *
          (((Se.image (fun p => p.2.2)).card : ℝ) / c))
    (hqual_k : ∀ T : Finset (Fin k × Fin k × Fin k),
      (T : Set (Fin k × Fin k × Fin k)).Pairwise IsComp2 →
        (T.card : ℝ) ≤ (η / (96 * (J : ℝ))) * (k : ℝ) ^ 2) :
    (R.card : ℝ) ≤ (k : ℝ) ^ 2 / 32 := by
  classical
  let q₁ : Fin r → Fin k := fun x =>
    ⟨x.val / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_le x.isLt (by rw [mul_comm]; exact hr_le))⟩
  let q₂ : Fin s → Fin k := fun y =>
    ⟨y.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_le y.isLt (by rw [mul_comm]; exact hs_le))⟩
  let q₃ : Fin t → Fin k := fun z =>
    ⟨z.val / c, Nat.div_lt_of_lt_mul (lt_of_lt_of_le z.isLt (by rw [mul_comm]; exact ht_le))⟩
  let Se : Fin k × Fin k × Fin k → Finset (Fin r × Fin s × Fin t) :=
    fun e => S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)
  let A₁ : Fin k × Fin k × Fin k → Finset (Fin a) :=
    fun e => (Se e).image (fun p => ⟨p.1.val % a, Nat.mod_lt _ ha_pos⟩)
  let A₂ : Fin k × Fin k × Fin k → Finset (Fin b) :=
    fun e => (Se e).image (fun p => ⟨p.2.1.val % b, Nat.mod_lt _ hb_pos⟩)
  let A₃ : Fin k × Fin k × Fin k → Finset (Fin c) :=
    fun e => (Se e).image (fun p => ⟨p.2.2.val % c, Nat.mod_lt _ hc_pos⟩)
  have hA1 : ∀ e, (A₁ e).card = ((Se e).image Prod.fst).card := fun e => by
    have hEq : A₁ e = ((Se e).image Prod.fst).image
        (fun x => ⟨x.val % a, Nat.mod_lt _ ha_pos⟩) := by rw [Finset.image_image]; rfl
    rw [hEq]
    refine card_image_mod_eq ha_pos _ fun x hx y hy => ?_
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases mem_image.mp hy with ⟨q, hq, rfl⟩
    exact congrArg (fun z : Fin k × Fin k × Fin k => z.1.val)
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hA2 : ∀ e, (A₂ e).card = ((Se e).image (fun p => p.2.1)).card := fun e => by
    have hEq : A₂ e = ((Se e).image (fun p => p.2.1)).image
        (fun y => ⟨y.val % b, Nat.mod_lt _ hb_pos⟩) := by rw [Finset.image_image]; rfl
    rw [hEq]
    refine card_image_mod_eq hb_pos _ fun x hx y hy => ?_
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases mem_image.mp hy with ⟨q, hq, rfl⟩
    exact congrArg (fun z : Fin k × Fin k × Fin k => z.2.1.val)
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hA3 : ∀ e, (A₃ e).card = ((Se e).image (fun p => p.2.2)).card := fun e => by
    have hEq : A₃ e = ((Se e).image (fun p => p.2.2)).image
        (fun z => ⟨z.val % c, Nat.mod_lt _ hc_pos⟩) := by rw [Finset.image_image]; rfl
    rw [hEq]
    refine card_image_mod_eq hc_pos _ fun x hx y hy => ?_
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases mem_image.mp hy with ⟨q, hq, rfl⟩
    exact congrArg (fun z : Fin k × Fin k × Fin k => z.2.2.val)
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  let Ω := (Fin k → Fin a) × (Fin k → Fin b) × (Fin k → Fin c)
  let marked : Ω → Fin k × Fin k × Fin k → Prop :=
    fun ω e => ω.1 e.1 ∈ A₁ e ∧ ω.2.1 e.2.1 ∈ A₂ e ∧ ω.2.2 e.2.2 ∈ A₃ e
  have hΩ_card : Fintype.card Ω = a ^ k * b ^ k * c ^ k := by
    dsimp only [Ω]
    simp [mul_assoc]
  have hΩ_pos : 0 < Fintype.card Ω := by rw [hΩ_card]; positivity
  have hcount_e : ∀ e ∈ R,
      η * (Fintype.card Ω : ℝ) ≤
      (((Finset.univ : Finset Ω).filter (fun ω => marked ω e)).card : ℝ) := by
    intro e he
    have hprod_filt : (Finset.univ : Finset Ω).filter (fun ω => marked ω e) =
        ((Finset.univ : Finset (Fin k → Fin a)).filter (fun f => f e.1 ∈ A₁ e)) ×ˢ
        (((Finset.univ : Finset (Fin k → Fin b)).filter (fun f => f e.2.1 ∈ A₂ e)) ×ˢ
         ((Finset.univ : Finset (Fin k → Fin c)).filter (fun f => f e.2.2 ∈ A₃ e))) := by
      ext ⟨f₁, f₂, f₃⟩
      simp only [marked, mem_filter, mem_univ, true_and]
      rw [mem_product, mem_product]
      simp only [mem_filter, mem_univ, true_and]
    have hnat : ((Finset.univ : Finset Ω).filter (fun ω => marked ω e)).card * (a * b * c) =
        (A₁ e).card * (A₂ e).card * (A₃ e).card * Fintype.card Ω := by
      rw [hprod_filt, card_product, card_product, hΩ_card]
      have h1 := card_filter_apply_mem hk_pos e.1 (A₁ e)
      have h2 := card_filter_apply_mem hk_pos e.2.1 (A₂ e)
      have h3 := card_filter_apply_mem hk_pos e.2.2 (A₃ e)
      calc _ = (((Finset.univ : Finset (Fin k → Fin a)).filter
              (fun f => f e.1 ∈ A₁ e)).card * a) *
            (((Finset.univ : Finset (Fin k → Fin b)).filter
              (fun f => f e.2.1 ∈ A₂ e)).card * b) *
            (((Finset.univ : Finset (Fin k → Fin c)).filter
              (fun f => f e.2.2 ∈ A₃ e)).card * c) := by ring
        _ = ((A₁ e).card * a ^ k) * ((A₂ e).card * b ^ k) * ((A₃ e).card * c ^ k) := by
            rw [h1, h2, h3]
        _ = (A₁ e).card * (A₂ e).card * (A₃ e).card * (a ^ k * b ^ k * c ^ k) := by ring
    have hreal : (((Finset.univ : Finset Ω).filter (fun ω => marked ω e)).card : ℝ) *
        ((a : ℝ) * b * c) =
        ((A₁ e).card : ℝ) * (A₂ e).card * (A₃ e).card * (Fintype.card Ω : ℝ) := by
      exact_mod_cast hnat
    have hhe := hheavy e he
    dsimp only at hhe
    rw [← hA1 e, ← hA2 e, ← hA3 e] at hhe
    have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos
    have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
    have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
    have hpe_eq : (((Finset.univ : Finset Ω).filter (fun ω => marked ω e)).card : ℝ) =
        (((A₁ e).card : ℝ) / a) * (((A₂ e).card : ℝ) / b) * (((A₃ e).card : ℝ) / c) *
        (Fintype.card Ω : ℝ) := by
      have habc : (a : ℝ) * b * c ≠ 0 := by positivity
      field_simp at hreal ⊢
      linarith
    rw [hpe_eq]
    exact mul_le_mul_of_nonneg_right hhe.le (Nat.cast_nonneg _)
  -- Double counting: find ω₀ with ≥ η * R.card marked boxes
  have hexists_ω : ∃ ω₀ : Ω, η * (R.card : ℝ) ≤ ((R.filter (marked ω₀)).card : ℝ) := by
    have hsum_eq : ∑ ω : Ω, ((R.filter (marked ω)).card : ℝ) =
        ∑ e ∈ R, (((Finset.univ : Finset Ω).filter (fun ω => marked ω e)).card : ℝ) := by
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    have hsum_ge : (Fintype.card Ω : ℝ) * (η * (R.card : ℝ)) ≤
        ∑ ω : Ω, ((R.filter (marked ω)).card : ℝ) := by
      rw [hsum_eq]
      calc (Fintype.card Ω : ℝ) * (η * (R.card : ℝ))
          = ∑ _e ∈ R, η * (Fintype.card Ω : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ e ∈ R, (((Finset.univ : Finset Ω).filter (fun ω => marked ω e)).card : ℝ) :=
              Finset.sum_le_sum hcount_e
    by_contra hlt
    push Not at hlt
    have hstrict : ∑ ω : Ω, ((R.filter (marked ω)).card : ℝ) <
        ∑ _ω : Ω, η * (R.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hΩ_pos))
        (fun ω _ => hlt ω)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hstrict
    linarith
  obtain ⟨ω₀, hω₀⟩ := hexists_ω
  let M := R.filter (marked ω₀)
  have hMsub : M ⊆ R := filter_subset _ _
  have hMcomp : ∀ e₁ ∈ M, ∀ e₂ ∈ M,
      ¬((e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1) ∨ (e₁.1 = e₂.1 ∧ e₁.2.2 = e₂.2.2) ∨
        (e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2)) → IsComp2 e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hnot
    have hm₁ : marked ω₀ e₁ := (mem_filter.mp he₁).2
    have hm₂ : marked ω₀ e₂ := (mem_filter.mp he₂).2
    by_cases h1 : e₁.1 = e₂.1
    · have h2 : e₁.2.1 ≠ e₂.2.1 := fun h => hnot (Or.inl ⟨h1, h⟩)
      have h3 : e₁.2.2 ≠ e₂.2.2 := fun h => hnot (Or.inr (Or.inl ⟨h1, h⟩))
      rcases mem_image.mp hm₁.1 with ⟨p₁, hp₁, hmod₁⟩
      rcases mem_image.mp hm₂.1 with ⟨p₂, hp₂, hmod₂⟩
      have hbox₁ := (mem_filter.mp hp₁).2
      have hbox₂ := (mem_filter.mp hp₂).2
      have hp1_eq : p₁.1 = p₂.1 := fin_eq_of_div_mod
        (congrArg Fin.val ((congrArg Prod.fst hbox₁).trans
          (h1.trans (congrArg Prod.fst hbox₂).symm)))
        ((congrArg Fin.val hmod₁).trans ((by rw [h1] : (ω₀.1 e₁.1).val = (ω₀.1 e₂.1).val).trans
          (congrArg Fin.val hmod₂).symm))
      have hpne : p₁ ≠ p₂ := fun h => h2 (congrArg (fun z => z.2.1) (hbox₁.symm.trans (h ▸ hbox₂)))
      have hc := hS (mem_filter.mp hp₁).1 (mem_filter.mp hp₂).1 hpne
      unfold IsComp2 at hc
      rw [hp1_eq] at hc
      simp only [lt_self_iff_false, false_and, false_or] at hc
      have hq2₁ : q₂ p₁.2.1 = e₁.2.1 := congrArg (fun z => z.2.1) hbox₁
      have hq2₂ : q₂ p₂.2.1 = e₂.2.1 := congrArg (fun z => z.2.1) hbox₂
      have hq3₁ : q₃ p₁.2.2 = e₁.2.2 := congrArg (fun z => z.2.2) hbox₁
      have hq3₂ : q₃ p₂.2.2 = e₂.2.2 := congrArg (fun z => z.2.2) hbox₂
      rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr (Or.inr (Or.inl ⟨
          lt_of_le_of_ne (hq2₁ ▸ hq2₂ ▸ Nat.div_le_div_right ha.le) h2,
          lt_of_le_of_ne (hq3₁ ▸ hq3₂ ▸ Nat.div_le_div_right hb.le) h3⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨
          lt_of_le_of_ne (hq2₁ ▸ hq2₂ ▸ Nat.div_le_div_right ha.le) h2.symm,
          lt_of_le_of_ne (hq3₁ ▸ hq3₂ ▸ Nat.div_le_div_right hb.le) h3.symm⟩))))
    · by_cases h2 : e₁.2.1 = e₂.2.1
      · have h3 : e₁.2.2 ≠ e₂.2.2 := fun h => hnot (Or.inr (Or.inr ⟨h2, h⟩))
        rcases mem_image.mp hm₁.2.1 with ⟨p₁, hp₁, hmod₁⟩
        rcases mem_image.mp hm₂.2.1 with ⟨p₂, hp₂, hmod₂⟩
        have hbox₁ := (mem_filter.mp hp₁).2
        have hbox₂ := (mem_filter.mp hp₂).2
        have hp2_eq : p₁.2.1 = p₂.2.1 := fin_eq_of_div_mod
          (congrArg Fin.val ((congrArg (fun z => z.2.1) hbox₁).trans
            (h2.trans (congrArg (fun z => z.2.1) hbox₂).symm)))
          ((congrArg Fin.val hmod₁).trans
            ((by rw [h2] : (ω₀.2.1 e₁.2.1).val = (ω₀.2.1 e₂.2.1).val).trans
              (congrArg Fin.val hmod₂).symm))
        have hpne : p₁ ≠ p₂ := fun h => h1 (congrArg Prod.fst (hbox₁.symm.trans (h ▸ hbox₂)))
        have hc := hS (mem_filter.mp hp₁).1 (mem_filter.mp hp₂).1 hpne
        unfold IsComp2 at hc
        rw [hp2_eq] at hc
        simp only [lt_self_iff_false, false_and, and_false, or_false, false_or] at hc
        have hq1₁ : q₁ p₁.1 = e₁.1 := congrArg Prod.fst hbox₁
        have hq1₂ : q₁ p₂.1 = e₂.1 := congrArg Prod.fst hbox₂
        have hq3₁ : q₃ p₁.2.2 = e₁.2.2 := congrArg (fun z => z.2.2) hbox₁
        have hq3₂ : q₃ p₂.2.2 = e₂.2.2 := congrArg (fun z => z.2.2) hbox₂
        rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr (Or.inl ⟨
            lt_of_le_of_ne (hq1₁ ▸ hq1₂ ▸ Nat.div_le_div_right ha.le) h1,
            lt_of_le_of_ne (hq3₁ ▸ hq3₂ ▸ Nat.div_le_div_right hb.le) h3⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
            lt_of_le_of_ne (hq1₁ ▸ hq1₂ ▸ Nat.div_le_div_right ha.le) (Ne.symm h1),
            lt_of_le_of_ne (hq3₁ ▸ hq3₂ ▸ Nat.div_le_div_right hb.le) (Ne.symm h3)⟩))))
      · by_cases h3 : e₁.2.2 = e₂.2.2
        · rcases mem_image.mp hm₁.2.2 with ⟨p₁, hp₁, hmod₁⟩
          rcases mem_image.mp hm₂.2.2 with ⟨p₂, hp₂, hmod₂⟩
          have hbox₁ := (mem_filter.mp hp₁).2
          have hbox₂ := (mem_filter.mp hp₂).2
          have hp3_eq : p₁.2.2 = p₂.2.2 := fin_eq_of_div_mod
            (congrArg Fin.val ((congrArg (fun z => z.2.2) hbox₁).trans
              (h3.trans (congrArg (fun z => z.2.2) hbox₂).symm)))
            ((congrArg Fin.val hmod₁).trans
              ((by rw [h3] : (ω₀.2.2 e₁.2.2).val = (ω₀.2.2 e₂.2.2).val).trans
                (congrArg Fin.val hmod₂).symm))
          have hpne : p₁ ≠ p₂ := fun h => h1 (congrArg Prod.fst (hbox₁.symm.trans (h ▸ hbox₂)))
          have hc := hS (mem_filter.mp hp₁).1 (mem_filter.mp hp₂).1 hpne
          unfold IsComp2 at hc
          rw [hp3_eq] at hc
          simp only [lt_self_iff_false, and_false, or_false, false_or] at hc
          have hq1₁ : q₁ p₁.1 = e₁.1 := congrArg Prod.fst hbox₁
          have hq1₂ : q₁ p₂.1 = e₂.1 := congrArg Prod.fst hbox₂
          have hq2₁ : q₂ p₁.2.1 = e₁.2.1 := congrArg (fun z => z.2.1) hbox₁
          have hq2₂ : q₂ p₂.2.1 = e₂.2.1 := congrArg (fun z => z.2.1) hbox₂
          rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨
              lt_of_le_of_ne (hq1₁ ▸ hq1₂ ▸ Nat.div_le_div_right ha.le) h1,
              lt_of_le_of_ne (hq2₁ ▸ hq2₂ ▸ Nat.div_le_div_right hb.le) h2⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨
              lt_of_le_of_ne (hq1₁ ▸ hq1₂ ▸ Nat.div_le_div_right ha.le) (Ne.symm h1),
              lt_of_le_of_ne (hq2₁ ▸ hq2₂ ▸ Nat.div_le_div_right hb.le) (Ne.symm h2)⟩)))
        · exact isComp2_of_ne_all h1 h2 h3
  obtain ⟨T, _, hTcomp, hTcard⟩ := greedy_comp2 M
    (fun j l => lt_of_le_of_lt (card_le_card (filter_subset_filter _ hMsub)) (hRl1 j l))
    (fun i l => lt_of_le_of_lt (card_le_card (filter_subset_filter _ hMsub)) (hRl2 i l))
    (fun i j => lt_of_le_of_lt (card_le_card (filter_subset_filter _ hMsub)) (hRl3 i j))
    hMcomp
  have hTbound := hqual_k T hTcomp
  have hM_le : (M.card : ℝ) ≤ 3 * (J : ℝ) * (T.card : ℝ) := by exact_mod_cast hTcard
  have hcomb : η * (R.card : ℝ) ≤ η * ((k : ℝ) ^ 2 / 32) := by
    calc η * (R.card : ℝ) ≤ (M.card : ℝ) := hω₀
      _ ≤ 3 * (J : ℝ) * (T.card : ℝ) := hM_le
      _ ≤ 3 * (J : ℝ) * ((η / (96 * (J : ℝ))) * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hTbound (by positivity)
      _ = η * ((k : ℝ) ^ 2 / 32) := by
          have hJne : (J : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ_pos).ne'
          field_simp
          ring
  exact le_of_mul_le_mul_left hcomb hη_pos

/-- Part 2 of Section 2: greedy removal of groups of `J` aligned heavy boxes. -/
private lemma decompose_heavy {k J : ℕ} {B : ℝ} (hJ_pos : 0 < J)
    (weight : Fin k × Fin k × Fin k → ℝ)
    (halign1 : ∀ G : Finset (Fin k × Fin k × Fin k), G.card = J →
      (∃ j l, ∀ e ∈ G, e.2.1 = j ∧ e.2.2 = l) → (∑ e ∈ G, weight e) ≤ B)
    (halign2 : ∀ G : Finset (Fin k × Fin k × Fin k), G.card = J →
      (∃ i l, ∀ e ∈ G, e.1 = i ∧ e.2.2 = l) → (∑ e ∈ G, weight e) ≤ B)
    (halign3 : ∀ G : Finset (Fin k × Fin k × Fin k), G.card = J →
      (∃ i j, ∀ e ∈ G, e.1 = i ∧ e.2.1 = j) → (∑ e ∈ G, weight e) ≤ B)
    (H : Finset (Fin k × Fin k × Fin k)) :
    ∃ (R : Finset (Fin k × Fin k × Fin k)) (m : ℕ),
      R ⊆ H ∧
      (∀ j l, (R.filter (fun e => e.2.1 = j ∧ e.2.2 = l)).card < J) ∧
      (∀ i l, (R.filter (fun e => e.1 = i ∧ e.2.2 = l)).card < J) ∧
      (∀ i j, (R.filter (fun e => e.1 = i ∧ e.2.1 = j)).card < J) ∧
      m * J ≤ H.card ∧
      (∑ e ∈ H, weight e) ≤ (∑ e ∈ R, weight e) + (m : ℝ) * B := by
  classical
  induction hHcard : H.card using Nat.strong_induction_on generalizing H with
  | h mH ihH =>
    have hstep : ∀ G ⊆ H, G.card = J → (∑ e ∈ G, weight e) ≤ B →
        ∃ (R : Finset (Fin k × Fin k × Fin k)) (m : ℕ),
          R ⊆ H ∧
          (∀ j l, (R.filter (fun e => e.2.1 = j ∧ e.2.2 = l)).card < J) ∧
          (∀ i l, (R.filter (fun e => e.1 = i ∧ e.2.2 = l)).card < J) ∧
          (∀ i j, (R.filter (fun e => e.1 = i ∧ e.2.1 = j)).card < J) ∧
          m * J ≤ mH ∧
          (∑ e ∈ H, weight e) ≤ (∑ e ∈ R, weight e) + (m : ℝ) * B := by
      intro G hGH hGJ hGB
      have hpart := card_sdiff_add_card_eq_card hGH
      have hlt : (H \ G).card < mH := by omega
      obtain ⟨R, m', hRsub, hl1, hl2, hl3, hm', hsum'⟩ := ihH (H \ G).card hlt (H \ G) rfl
      refine ⟨R, m' + 1, hRsub.trans sdiff_subset, hl1, hl2, hl3, ?_, ?_⟩
      · nlinarith
      · have hsplit : ∑ e ∈ H, weight e = (∑ e ∈ H \ G, weight e) + ∑ e ∈ G, weight e := by
          rw [← Finset.sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hGH]
        rw [hsplit]
        push_cast
        linarith
    by_cases h1 : ∃ j l, J ≤ (H.filter (fun e => e.2.1 = j ∧ e.2.2 = l)).card
    · obtain ⟨j, l, hjl⟩ := h1
      obtain ⟨G, hGsub, hGJ⟩ := exists_subset_card_eq hjl
      exact hstep G (hGsub.trans (filter_subset _ _)) hGJ
        (halign1 G hGJ ⟨j, l, fun e he => (mem_filter.mp (hGsub he)).2⟩)
    by_cases h2 : ∃ i l, J ≤ (H.filter (fun e => e.1 = i ∧ e.2.2 = l)).card
    · obtain ⟨i, l, hil⟩ := h2
      obtain ⟨G, hGsub, hGJ⟩ := exists_subset_card_eq hil
      exact hstep G (hGsub.trans (filter_subset _ _)) hGJ
        (halign2 G hGJ ⟨i, l, fun e he => (mem_filter.mp (hGsub he)).2⟩)
    by_cases h3 : ∃ i j, J ≤ (H.filter (fun e => e.1 = i ∧ e.2.1 = j)).card
    · obtain ⟨i, j, hij⟩ := h3
      obtain ⟨G, hGsub, hGJ⟩ := exists_subset_card_eq hij
      exact hstep G (hGsub.trans (filter_subset _ _)) hGJ
        (halign3 G hGJ ⟨i, j, fun e he => (mem_filter.mp (hGsub he)).2⟩)
    push Not at h1 h2 h3
    exact ⟨H, 0, subset_refl _, h1, h2, h3, by simp, by simp⟩

private lemma vk_bound {r s t k a b c : ℕ} {θ : ℝ}
    (hk_pos : 0 < k) (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hθ1 : (1 : ℝ) / 2 ≤ θ) (hkθ : (k : ℝ) ^ (2 - 3 * θ) = 2) (h8θ : (8 : ℝ) ^ θ ≤ 4)
    (ha_upper : (a : ℝ) ≤ 2 * (r : ℝ) / k)
    (hb_upper : (b : ℝ) ≤ 2 * (s : ℝ) / k)
    (hc_upper : (c : ℝ) ≤ 2 * (t : ℝ) / k) :
    ((a : ℝ) * b * c) ^ θ * (k : ℝ) ^ 2 ≤ 8 * ((r : ℝ) * s * t) ^ θ := by
  set V : ℝ := (a : ℝ) * b * c
  have hV_pos : 0 < V := by dsimp only [V]; positivity
  have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hrst_nn : (0 : ℝ) ≤ (r : ℝ) * s * t := by positivity
  have hV_upper : V ≤ 8 * ((r : ℝ) * s * t) / (k : ℝ) ^ 3 := by
    dsimp only [V]
    have h1 := mul_le_mul ha_upper hb_upper (Nat.cast_nonneg b) (by positivity)
    have h2 := mul_le_mul h1 hc_upper (Nat.cast_nonneg c) (by positivity)
    calc (a : ℝ) * b * c ≤ (2 * r / k) * (2 * s / k) * (2 * t / k) := h2
      _ = 8 * ((r : ℝ) * s * t) / (k : ℝ) ^ 3 := by ring
  have h1 : V ^ θ ≤ (8 * ((r : ℝ) * s * t) / (k : ℝ) ^ 3) ^ θ :=
    Real.rpow_le_rpow hV_pos.le hV_upper (by linarith)
  have h2 : (8 * ((r : ℝ) * s * t) / (k : ℝ) ^ 3) ^ θ =
      (8 : ℝ) ^ θ * ((r : ℝ) * s * t) ^ θ / (k : ℝ) ^ (3 * θ) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hrst_nn]
    congr 1
    rw [← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_mul hk_pos_r.le]
    norm_num
  have h3 : (k : ℝ) ^ 2 / (k : ℝ) ^ (3 * θ) = 2 := by
    rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_sub hk_pos_r]
    norm_num
    exact hkθ
  calc V ^ θ * (k : ℝ) ^ 2
      ≤ ((8 : ℝ) ^ θ * ((r : ℝ) * s * t) ^ θ / (k : ℝ) ^ (3 * θ)) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (h2 ▸ h1) (by positivity)
    _ = (8 : ℝ) ^ θ * ((k : ℝ) ^ 2 / (k : ℝ) ^ (3 * θ)) * ((r : ℝ) * s * t) ^ θ := by ring
    _ = (8 : ℝ) ^ θ * 2 * ((r : ℝ) * s * t) ^ θ := by rw [h3]
    _ ≤ 4 * 2 * ((r : ℝ) * s * t) ^ θ := by gcongr
    _ = 8 * ((r : ℝ) * s * t) ^ θ := by ring

private lemma heavy_decomp_on_boxes {r s t k a b c J : ℕ} {θ : ℝ}
    (hr_pos : 0 < r) (hs_pos : 0 < s) (ht_pos : 0 < t)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c) (hJ_pos : 0 < J)
    (ha_lt : a < r) (hb_lt : b < s) (hc_lt : c < t)
    (hr_le : r ≤ k * a) (hs_le : s ≤ k * b) (ht_le : t ≤ k * c)
    (hθ_nn : 0 ≤ θ)
    (S : Finset (Fin r × Fin s × Fin t))
    (hS : (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2)
    (ih : ∀ m < r * s * t, ∀ (r' s' t' : ℕ), r' * s' * t' = m →
      ∀ (T : Finset (Fin r' × Fin s' × Fin t')),
        (T : Set (Fin r' × Fin s' × Fin t')).Pairwise IsComp2 →
          (T.card : ℝ) ≤ 2 * ((r' : ℝ) * s' * t') ^ θ)
    (H : Finset (Fin k × Fin k × Fin k)) :
    let q₁ : Fin r → Fin k := fun x =>
      ⟨x.val / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_le x.isLt (by rw [mul_comm]; exact hr_le))⟩
    let q₂ : Fin s → Fin k := fun y =>
      ⟨y.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_le y.isLt (by rw [mul_comm]; exact hs_le))⟩
    let q₃ : Fin t → Fin k := fun z =>
      ⟨z.val / c, Nat.div_lt_of_lt_mul (lt_of_lt_of_le z.isLt (by rw [mul_comm]; exact ht_le))⟩
    let Se : Fin k × Fin k × Fin k → Finset (Fin r × Fin s × Fin t) :=
      fun e => S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)
    ∃ (R : Finset (Fin k × Fin k × Fin k)) (m : ℕ),
      R ⊆ H ∧
      (∀ j l, (R.filter (fun e => e.2.1 = j ∧ e.2.2 = l)).card < J) ∧
      (∀ i l, (R.filter (fun e => e.1 = i ∧ e.2.2 = l)).card < J) ∧
      (∀ i j, (R.filter (fun e => e.1 = i ∧ e.2.1 = j)).card < J) ∧
      m * J ≤ H.card ∧
      (∑ e ∈ H, ((Se e).card : ℝ)) ≤
        (∑ e ∈ R, ((Se e).card : ℝ)) + (m : ℝ) * (2 * ((J : ℝ) * ((a : ℝ) * b * c)) ^ θ) := by
  classical
  dsimp only
  let q₁ : Fin r → Fin k := fun x =>
    ⟨x.val / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_le x.isLt (by rw [mul_comm]; exact hr_le))⟩
  let q₂ : Fin s → Fin k := fun y =>
    ⟨y.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_le y.isLt (by rw [mul_comm]; exact hs_le))⟩
  let q₃ : Fin t → Fin k := fun z =>
    ⟨z.val / c, Nat.div_lt_of_lt_mul (lt_of_lt_of_le z.isLt (by rw [mul_comm]; exact ht_le))⟩
  let Se : Fin k × Fin k × Fin k → Finset (Fin r × Fin s × Fin t) :=
    fun e => S.filter (fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2) = e)
  have hP1 : ∀ e, ((Se e).image Prod.fst).card ≤ a := fun e =>
    card_le_of_div_const ha_pos _ fun x hx y hy => by
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases mem_image.mp hy with ⟨q, hq, rfl⟩
      exact congrArg (fun z : Fin k × Fin k × Fin k => z.1.val)
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hP2 : ∀ e, ((Se e).image (fun p => p.2.1)).card ≤ b := fun e =>
    card_le_of_div_const hb_pos _ fun x hx y hy => by
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases mem_image.mp hy with ⟨q, hq, rfl⟩
      exact congrArg (fun z : Fin k × Fin k × Fin k => z.2.1.val)
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hP3 : ∀ e, ((Se e).image (fun p => p.2.2)).card ≤ c := fun e =>
    card_le_of_div_const hc_pos _ fun x hx y hy => by
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases mem_image.mp hy with ⟨q, hq, rfl⟩
      exact congrArg (fun z : Fin k × Fin k × Fin k => z.2.2.val)
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hdisj : ∀ G : Finset (Fin k × Fin k × Fin k),
      (G.biUnion Se).card = ∑ e ∈ G, (Se e).card := fun G =>
    Finset.card_biUnion fun e₁ _ e₂ _ hne => Finset.disjoint_left.mpr fun p hp1 hp2 =>
      hne ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  refine decompose_heavy hJ_pos (fun e => ((Se e).card : ℝ))
    (B := 2 * ((J : ℝ) * ((a : ℝ) * b * c)) ^ θ) ?_ ?_ ?_ H
  · intro G hGJ ⟨j, l, hjl⟩
    let U := G.biUnion Se
    have hUcomp : (U : Set _).Pairwise IsComp2 :=
      hS.mono (Finset.coe_subset.mpr (biUnion_subset.mpr fun e _ => filter_subset _ _))
    have hU1 : (U.image Prod.fst).card ≤ min (J * a) r := le_min
      (calc (U.image Prod.fst).card
          = (G.biUnion (fun e => (Se e).image Prod.fst)).card := by
              congr 1; ext x; simp only [U, mem_image, mem_biUnion]
              exact ⟨fun ⟨p, ⟨e, he, hp⟩, hx⟩ => ⟨e, he, p, hp, hx⟩,
                fun ⟨e, he, p, hp, hx⟩ => ⟨p, ⟨e, he, hp⟩, hx⟩⟩
        _ ≤ ∑ e ∈ G, ((Se e).image Prod.fst).card := card_biUnion_le
        _ ≤ ∑ _e ∈ G, a := Finset.sum_le_sum fun e _ => hP1 e
        _ = J * a := by rw [Finset.sum_const, smul_eq_mul, hGJ])
      (by calc (U.image Prod.fst).card ≤ Fintype.card (Fin r) := card_le_univ _
            _ = r := Fintype.card_fin r)
    have hU2 : (U.image (fun p => p.2.1)).card ≤ b :=
      card_le_of_div_const hb_pos _ fun x hx y hy => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases mem_image.mp hy with ⟨q, hq, rfl⟩
        rcases mem_biUnion.mp hp with ⟨ep, hep, hpSe⟩
        rcases mem_biUnion.mp hq with ⟨eq, heq, hqSe⟩
        exact congrArg Fin.val (((congrArg (fun z => z.2.1) (mem_filter.mp hpSe).2).trans
          (hjl ep hep).1).trans ((congrArg (fun z => z.2.1) (mem_filter.mp hqSe).2).trans
          (hjl eq heq).1).symm)
    have hU3 : (U.image (fun p => p.2.2)).card ≤ c :=
      card_le_of_div_const hc_pos _ fun x hx y hy => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases mem_image.mp hy with ⟨q, hq, rfl⟩
        rcases mem_biUnion.mp hp with ⟨ep, hep, hpSe⟩
        rcases mem_biUnion.mp hq with ⟨eq, heq, hqSe⟩
        exact congrArg Fin.val (((congrArg (fun z => z.2.2) (mem_filter.mp hpSe).2).trans
          (hjl ep hep).2).trans ((congrArg (fun z => z.2.2) (mem_filter.mp hqSe).2).trans
          (hjl eq heq).2).symm)
    obtain ⟨T, hTcomp, hTcard⟩ := rank_compress U hUcomp hU1 hU2 hU3
    have hlt : min (J * a) r * b * c < r * s * t :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_le_of_lt (min_le_right _ _) hb_lt hr_pos) hc_lt
    have hbound := ih _ hlt (min (J * a) r) b c rfl T hTcomp
    rw [hTcard] at hbound
    have hUc : (U.card : ℝ) = ∑ e ∈ G, ((Se e).card : ℝ) := by exact_mod_cast hdisj G
    rw [hUc] at hbound
    refine le_trans hbound (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ?_ hθ_nn) (by norm_num))
    have hle : ((min (J * a) r : ℕ) : ℝ) ≤ (J : ℝ) * a := by exact_mod_cast min_le_left (J * a) r
    calc ((min (J * a) r : ℕ) : ℝ) * b * c ≤ ((J : ℝ) * a) * b * c := by gcongr
      _ = (J : ℝ) * ((a : ℝ) * b * c) := by ring
  · intro G hGJ ⟨i, l, hil⟩
    let U := G.biUnion Se
    have hUcomp : (U : Set _).Pairwise IsComp2 :=
      hS.mono (Finset.coe_subset.mpr (biUnion_subset.mpr fun e _ => filter_subset _ _))
    have hU1 : (U.image Prod.fst).card ≤ a :=
      card_le_of_div_const ha_pos _ fun x hx y hy => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases mem_image.mp hy with ⟨q, hq, rfl⟩
        rcases mem_biUnion.mp hp with ⟨ep, hep, hpSe⟩
        rcases mem_biUnion.mp hq with ⟨eq, heq, hqSe⟩
        exact congrArg Fin.val (((congrArg Prod.fst (mem_filter.mp hpSe).2).trans
          (hil ep hep).1).trans ((congrArg Prod.fst (mem_filter.mp hqSe).2).trans
          (hil eq heq).1).symm)
    have hU2 : (U.image (fun p => p.2.1)).card ≤ min (J * b) s := le_min
      (calc (U.image (fun p => p.2.1)).card
          = (G.biUnion (fun e => (Se e).image (fun p => p.2.1))).card := by
              congr 1; ext x; simp only [U, mem_image, mem_biUnion]
              exact ⟨fun ⟨p, ⟨e, he, hp⟩, hx⟩ => ⟨e, he, p, hp, hx⟩,
                fun ⟨e, he, p, hp, hx⟩ => ⟨p, ⟨e, he, hp⟩, hx⟩⟩
        _ ≤ ∑ e ∈ G, ((Se e).image (fun p => p.2.1)).card := card_biUnion_le
        _ ≤ ∑ _e ∈ G, b := Finset.sum_le_sum fun e _ => hP2 e
        _ = J * b := by rw [Finset.sum_const, smul_eq_mul, hGJ])
      (by calc (U.image (fun p => p.2.1)).card ≤ Fintype.card (Fin s) := card_le_univ _
            _ = s := Fintype.card_fin s)
    have hU3 : (U.image (fun p => p.2.2)).card ≤ c :=
      card_le_of_div_const hc_pos _ fun x hx y hy => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases mem_image.mp hy with ⟨q, hq, rfl⟩
        rcases mem_biUnion.mp hp with ⟨ep, hep, hpSe⟩
        rcases mem_biUnion.mp hq with ⟨eq, heq, hqSe⟩
        exact congrArg Fin.val (((congrArg (fun z => z.2.2) (mem_filter.mp hpSe).2).trans
          (hil ep hep).2).trans ((congrArg (fun z => z.2.2) (mem_filter.mp hqSe).2).trans
          (hil eq heq).2).symm)
    obtain ⟨T, hTcomp, hTcard⟩ := rank_compress U hUcomp hU1 hU2 hU3
    have hlt : a * min (J * b) s * c < r * s * t :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_lt_of_le ha_lt (min_le_right _ _) hs_pos) hc_lt
    have hbound := ih _ hlt a (min (J * b) s) c rfl T hTcomp
    rw [hTcard] at hbound
    have hUc : (U.card : ℝ) = ∑ e ∈ G, ((Se e).card : ℝ) := by exact_mod_cast hdisj G
    rw [hUc] at hbound
    refine le_trans hbound (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ?_ hθ_nn) (by norm_num))
    have hle : ((min (J * b) s : ℕ) : ℝ) ≤ (J : ℝ) * b := by exact_mod_cast min_le_left (J * b) s
    calc (a : ℝ) * ((min (J * b) s : ℕ) : ℝ) * c ≤ (a : ℝ) * ((J : ℝ) * b) * c := by gcongr
      _ = (J : ℝ) * ((a : ℝ) * b * c) := by ring
  · intro G hGJ ⟨i, j, hij⟩
    let U := G.biUnion Se
    have hUcomp : (U : Set _).Pairwise IsComp2 :=
      hS.mono (Finset.coe_subset.mpr (biUnion_subset.mpr fun e _ => filter_subset _ _))
    have hU1 : (U.image Prod.fst).card ≤ a :=
      card_le_of_div_const ha_pos _ fun x hx y hy => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases mem_image.mp hy with ⟨q, hq, rfl⟩
        rcases mem_biUnion.mp hp with ⟨ep, hep, hpSe⟩
        rcases mem_biUnion.mp hq with ⟨eq, heq, hqSe⟩
        exact congrArg Fin.val (((congrArg Prod.fst (mem_filter.mp hpSe).2).trans
          (hij ep hep).1).trans ((congrArg Prod.fst (mem_filter.mp hqSe).2).trans
          (hij eq heq).1).symm)
    have hU2 : (U.image (fun p => p.2.1)).card ≤ b :=
      card_le_of_div_const hb_pos _ fun x hx y hy => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases mem_image.mp hy with ⟨q, hq, rfl⟩
        rcases mem_biUnion.mp hp with ⟨ep, hep, hpSe⟩
        rcases mem_biUnion.mp hq with ⟨eq, heq, hqSe⟩
        exact congrArg Fin.val (((congrArg (fun z => z.2.1) (mem_filter.mp hpSe).2).trans
          (hij ep hep).2).trans ((congrArg (fun z => z.2.1) (mem_filter.mp hqSe).2).trans
          (hij eq heq).2).symm)
    have hU3 : (U.image (fun p => p.2.2)).card ≤ min (J * c) t := le_min
      (calc (U.image (fun p => p.2.2)).card
          = (G.biUnion (fun e => (Se e).image (fun p => p.2.2))).card := by
              congr 1; ext x; simp only [U, mem_image, mem_biUnion]
              exact ⟨fun ⟨p, ⟨e, he, hp⟩, hx⟩ => ⟨e, he, p, hp, hx⟩,
                fun ⟨e, he, p, hp, hx⟩ => ⟨p, ⟨e, he, hp⟩, hx⟩⟩
        _ ≤ ∑ e ∈ G, ((Se e).image (fun p => p.2.2)).card := card_biUnion_le
        _ ≤ ∑ _e ∈ G, c := Finset.sum_le_sum fun e _ => hP3 e
        _ = J * c := by rw [Finset.sum_const, smul_eq_mul, hGJ])
      (by calc (U.image (fun p => p.2.2)).card ≤ Fintype.card (Fin t) := card_le_univ _
            _ = t := Fintype.card_fin t)
    obtain ⟨T, hTcomp, hTcard⟩ := rank_compress U hUcomp hU1 hU2 hU3
    have hlt : a * b * min (J * c) t < r * s * t :=
      Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul'' ha_lt hb_lt) (min_le_right _ _) ht_pos
    have hbound := ih _ hlt a b (min (J * c) t) rfl T hTcomp
    rw [hTcard] at hbound
    have hUc : (U.card : ℝ) = ∑ e ∈ G, ((Se e).card : ℝ) := by exact_mod_cast hdisj G
    rw [hUc] at hbound
    refine le_trans hbound (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ?_ hθ_nn) (by norm_num))
    have hle : ((min (J * c) t : ℕ) : ℝ) ≤ (J : ℝ) * c := by exact_mod_cast min_le_left (J * c) t
    calc (a : ℝ) * b * ((min (J * c) t : ℕ) : ℝ) ≤ (a : ℝ) * b * ((J : ℝ) * c) := by gcongr
      _ = (J : ℝ) * ((a : ℝ) * b * c) := by ring

private lemma rect_induction {k : ℕ} (hk : 2 ^ 54 ≤ k)
    (hqual_k : ∀ T : Finset (Fin k × Fin k × Fin k),
      (T : Set (Fin k × Fin k × Fin k)).Pairwise IsComp2 →
        (T.card : ℝ) ≤ ((2 : ℝ) ^ (-36 : ℤ) / (96 * (2 ^ 54 : ℕ))) * (k : ℝ) ^ 2) :
    ∀ (r s t : ℕ) (S : Finset (Fin r × Fin s × Fin t)),
      (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2 →
        (S.card : ℝ) ≤ 2 * ((r : ℝ) * s * t) ^ ((2 - Real.log 2 / Real.log (k : ℝ)) / 3) := by
  classical
  set η : ℝ := (2 : ℝ) ^ (-36 : ℤ)
  set J : ℕ := 2 ^ 54
  set δ : ℝ := Real.log 2 / Real.log (k : ℝ)
  set θ : ℝ := (2 - δ) / 3
  have hcb := const_bounds hk
  dsimp only at hcb
  change 0 < δ ∧ δ ≤ 1 / 54 ∧ (1 : ℝ) / 2 ≤ θ ∧ θ < 2 / 3 ∧
    (k : ℝ) ^ (2 - 3 * θ) = 2 ∧ 2 * η ^ (θ - 1 / 3) ≤ 1 / 32 ∧
    2 * η ^ (-(1 : ℝ) / 3) * (J : ℝ) ^ (θ - 1) ≤ 1 / 32 ∧ (8 : ℝ) ^ θ ≤ 4 at hcb
  obtain ⟨hδ0, hδ_le, hθ1, hθ2, hkθ, h_light_c, h_group_c, h8θ⟩ := hcb
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hJ_pos : 0 < J := by dsimp only [J]; positivity
  have hk_pos : 0 < k := lt_of_lt_of_le hJ_pos hk
  have hk_ge2 : 2 ≤ k := le_trans (by dsimp only [J]; norm_num) hk
  suffices hmain : ∀ n : ℕ, ∀ (r s t : ℕ), r * s * t = n →
      ∀ (S : Finset (Fin r × Fin s × Fin t)),
        (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2 →
          (S.card : ℝ) ≤ 2 * ((r : ℝ) * s * t) ^ θ by
    intro r s t S hS
    exact hmain (r * s * t) r s t rfl S hS
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsorted : ∀ (r s t : ℕ), r * s * t = n → r ≤ s → s ≤ t →
        ∀ (S : Finset (Fin r × Fin s × Fin t)),
          (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2 →
            (S.card : ℝ) ≤ 2 * ((r : ℝ) * s * t) ^ θ := by
      intro r s t hprod hrs hst S hS
      by_cases hr0 : r = 0
      · subst hr0
        have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem (fun x => Fin.elim0 x.1)
        rw [hSe, card_empty, Nat.cast_zero]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
      by_cases hrk : r ≤ k
      · have hcard : (S.card : ℝ) ≤ (r : ℝ) * s := by
          exact_mod_cast card_le_mul_of_isComp2 S hS
        exact le_trans hcard (rect_base_real (Nat.pos_of_ne_zero hr0) hrs hst hrk hθ1 hθ2 hkθ)
      push Not at hrk
      have hks : k < s := lt_of_lt_of_le hrk hrs
      have hkt : k < t := lt_of_lt_of_le hks hst
      set a := (r + k - 1) / k
      set b := (s + k - 1) / k
      set c := (t + k - 1) / k
      obtain ⟨ha_pos, hr_le, ha_lt, ha_upper⟩ := div_ceil_props hk_ge2 hrk
      obtain ⟨hb_pos, hs_le, hb_lt, hb_upper⟩ := div_ceil_props hk_ge2 hks
      obtain ⟨hc_pos, ht_le, hc_lt, hc_upper⟩ := div_ceil_props hk_ge2 hkt
      let q₁ : Fin r → Fin k := fun x =>
        ⟨x.val / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_le x.isLt (by rw [mul_comm]; exact hr_le))⟩
      let q₂ : Fin s → Fin k := fun y =>
        ⟨y.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_le y.isLt (by rw [mul_comm]; exact hs_le))⟩
      let q₃ : Fin t → Fin k := fun z =>
        ⟨z.val / c, Nat.div_lt_of_lt_mul (lt_of_lt_of_le z.isLt (by rw [mul_comm]; exact ht_le))⟩
      let boxOf : Fin r × Fin s × Fin t → Fin k × Fin k × Fin k :=
        fun p => (q₁ p.1, q₂ p.2.1, q₃ p.2.2)
      let Se : Fin k × Fin k × Fin k → Finset (Fin r × Fin s × Fin t) :=
        fun e => S.filter (fun p => boxOf p = e)
      let P₁ : Fin k × Fin k × Fin k → ℕ := fun e => ((Se e).image Prod.fst).card
      let P₂ : Fin k × Fin k × Fin k → ℕ := fun e => ((Se e).image (fun p => p.2.1)).card
      let P₃ : Fin k × Fin k × Fin k → ℕ := fun e => ((Se e).image (fun p => p.2.2)).card
      have hP1_le : ∀ e, P₁ e ≤ a := fun e => card_le_of_div_const ha_pos _ fun x hx y hy => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases mem_image.mp hy with ⟨q, hq, rfl⟩
        exact congrArg (fun z : Fin k × Fin k × Fin k => z.1.val)
          ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      have hP2_le : ∀ e, P₂ e ≤ b := fun e => card_le_of_div_const hb_pos _ fun x hx y hy => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases mem_image.mp hy with ⟨q, hq, rfl⟩
        exact congrArg (fun z : Fin k × Fin k × Fin k => z.2.1.val)
          ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      have hP3_le : ∀ e, P₃ e ≤ c := fun e => card_le_of_div_const hc_pos _ fun x hx y hy => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases mem_image.mp hy with ⟨q, hq, rfl⟩
        exact congrArg (fun z : Fin k × Fin k × Fin k => z.2.2.val)
          ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      set V : ℝ := (a : ℝ) * b * c
      have hV_pos : 0 < V := by dsimp only [V]; positivity
      let u : Fin k × Fin k × Fin k → ℝ := fun e => (P₁ e : ℝ) / a
      let v : Fin k × Fin k × Fin k → ℝ := fun e => (P₂ e : ℝ) / b
      let w : Fin k × Fin k × Fin k → ℝ := fun e => (P₃ e : ℝ) / c
      let pe : Fin k × Fin k × Fin k → ℝ := fun e => u e * v e * w e
      have hu_nn : ∀ e, 0 ≤ u e := fun e => by dsimp only [u]; positivity
      have hv_nn : ∀ e, 0 ≤ v e := fun e => by dsimp only [v]; positivity
      have hw_nn : ∀ e, 0 ≤ w e := fun e => by dsimp only [w]; positivity
      have hpe_nn : ∀ e, 0 ≤ pe e :=
        fun e => mul_nonneg (mul_nonneg (hu_nn e) (hv_nn e)) (hw_nn e)
      have hpe_le1 : ∀ e, pe e ≤ 1 := fun e => by
        have h1 : u e ≤ 1 := (div_le_one (Nat.cast_pos.mpr ha_pos)).mpr (Nat.cast_le.mpr (hP1_le e))
        have h2 : v e ≤ 1 := (div_le_one (Nat.cast_pos.mpr hb_pos)).mpr (Nat.cast_le.mpr (hP2_le e))
        have h3 : w e ≤ 1 := (div_le_one (Nat.cast_pos.mpr hc_pos)).mpr (Nat.cast_le.mpr (hP3_le e))
        calc u e * v e * w e ≤ 1 * 1 * 1 :=
              mul_le_mul (mul_le_mul h1 h2 (hv_nn e) zero_le_one) h3 (hw_nn e) (by norm_num)
          _ = 1 := by norm_num
      have hSe_bound : ∀ e, ((Se e).card : ℝ) ≤ 2 * V ^ θ * (pe e) ^ θ := by
        intro e
        have hSe_comp : ((Se e) : Set _).Pairwise IsComp2 :=
          hS.mono (Finset.coe_subset.mpr (filter_subset _ _))
        obtain ⟨T, hTcomp, hTcard⟩ := rank_compress (Se e) hSe_comp le_rfl le_rfl le_rfl
        have hlt : P₁ e * P₂ e * P₃ e < n := by
          rw [← hprod]
          calc P₁ e * P₂ e * P₃ e ≤ a * b * c :=
                Nat.mul_le_mul (Nat.mul_le_mul (hP1_le e) (hP2_le e)) (hP3_le e)
            _ < r * s * t := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' ha_lt hb_lt) hc_lt
        have hbound := ih (P₁ e * P₂ e * P₃ e) hlt (P₁ e) (P₂ e) (P₃ e) rfl T hTcomp
        rw [hTcard] at hbound
        have hprod_eq : (P₁ e : ℝ) * (P₂ e : ℝ) * (P₃ e : ℝ) = V * pe e := by
          dsimp only [V, pe, u, v, w]
          have ha0 : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha_pos).ne'
          have hb0 : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb_pos).ne'
          have hc0 : (c : ℝ) ≠ 0 := (Nat.cast_pos.mpr hc_pos).ne'
          field_simp
        rw [hprod_eq, Real.mul_rpow hV_pos.le (hpe_nn e)] at hbound
        linarith
      have hq₁_mono : Monotone q₁ := fun _ _ h => Nat.div_le_div_right h
      have hq₂_mono : Monotone q₂ := fun _ _ h => Nat.div_le_div_right h
      have hq₃_mono : Monotone q₃ := fun _ _ h => Nat.div_le_div_right h
      have hsum_u : ∑ e : Fin k × Fin k × Fin k, u e ≤ 2 * (k : ℝ) ^ 2 := by
        have hreal : (∑ e : Fin k × Fin k × Fin k, (P₁ e : ℝ)) ≤ (r : ℝ) * (2 * k) := by
          exact_mod_cast sum_proj1_le S hS q₁ q₂ q₃ hq₂_mono hq₃_mono
        have hr_real : (r : ℝ) ≤ k * a := by exact_mod_cast hr_le
        dsimp only [u]
        rw [← Finset.sum_div, div_le_iff₀ (Nat.cast_pos.mpr ha_pos)]
        calc ∑ e, (P₁ e : ℝ) ≤ (r : ℝ) * (2 * k) := hreal
          _ ≤ (k * a) * (2 * k) := mul_le_mul_of_nonneg_right hr_real (by positivity)
          _ = 2 * (k : ℝ) ^ 2 * a := by ring
      have hsum_v : ∑ e : Fin k × Fin k × Fin k, v e ≤ 2 * (k : ℝ) ^ 2 := by
        have hreal : (∑ e : Fin k × Fin k × Fin k, (P₂ e : ℝ)) ≤ (s : ℝ) * (2 * k) := by
          exact_mod_cast sum_proj2_le S hS q₁ q₂ q₃ hq₁_mono hq₃_mono
        have hs_real : (s : ℝ) ≤ k * b := by exact_mod_cast hs_le
        dsimp only [v]
        rw [← Finset.sum_div, div_le_iff₀ (Nat.cast_pos.mpr hb_pos)]
        calc ∑ e, (P₂ e : ℝ) ≤ (s : ℝ) * (2 * k) := hreal
          _ ≤ (k * b) * (2 * k) := mul_le_mul_of_nonneg_right hs_real (by positivity)
          _ = 2 * (k : ℝ) ^ 2 * b := by ring
      have hsum_w : ∑ e : Fin k × Fin k × Fin k, w e ≤ 2 * (k : ℝ) ^ 2 := by
        have hreal : (∑ e : Fin k × Fin k × Fin k, (P₃ e : ℝ)) ≤ (t : ℝ) * (2 * k) := by
          exact_mod_cast sum_proj3_le S hS q₁ q₂ q₃ hq₁_mono hq₂_mono
        have ht_real : (t : ℝ) ≤ k * c := by exact_mod_cast ht_le
        dsimp only [w]
        rw [← Finset.sum_div, div_le_iff₀ (Nat.cast_pos.mpr hc_pos)]
        calc ∑ e, (P₃ e : ℝ) ≤ (t : ℝ) * (2 * k) := hreal
          _ ≤ (k * c) * (2 * k) := mul_le_mul_of_nonneg_right ht_real (by positivity)
          _ = 2 * (k : ℝ) ^ 2 * c := by ring
      have hsum_pe : ∑ e : Fin k × Fin k × Fin k, (pe e) ^ ((1 : ℝ) / 3) ≤ 2 * (k : ℝ) ^ 2 := by
        calc ∑ e, (pe e) ^ ((1 : ℝ) / 3)
            ≤ ∑ e, (u e + v e + w e) / 3 :=
              Finset.sum_le_sum fun e _ => am_gm_three (hu_nn e) (hv_nn e) (hw_nn e)
          _ = ((∑ e, u e) + (∑ e, v e) + (∑ e, w e)) / 3 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ ≤ (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 3 := by linarith
          _ = 2 * (k : ℝ) ^ 2 := by ring
      let E_light := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter (fun e => pe e ≤ η)
      let E_heavy := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter (fun e => η < pe e)
      -- Part 1: Light boxes
      have hpart1 : ∑ e ∈ E_light, ((Se e).card : ℝ) ≤
          2 * V ^ θ * (k : ℝ) ^ 2 * (1 / 32) := by
        have h1 : ∑ e ∈ E_light, ((Se e).card : ℝ) ≤
            2 * V ^ θ * η ^ (θ - 1 / 3) * ∑ e ∈ E_light, (pe e) ^ ((1 : ℝ) / 3) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e he => ?_
          have hpe_le : pe e ≤ η := (mem_filter.mp he).2
          have hpow : (pe e) ^ θ ≤ η ^ (θ - 1 / 3) * (pe e) ^ ((1 : ℝ) / 3) := by
            by_cases hz : pe e = 0
            · rw [hz, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num), mul_zero]
            · have hpos : 0 < pe e := lt_of_le_of_ne (hpe_nn e) (Ne.symm hz)
              have hexp : (pe e) ^ θ = (pe e) ^ (θ - 1 / 3) * (pe e) ^ ((1 : ℝ) / 3) := by
                rw [← Real.rpow_add hpos]; ring_nf
              rw [hexp]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hpos.le hpe_le (by linarith))
                (Real.rpow_nonneg hpos.le _)
          calc ((Se e).card : ℝ) ≤ 2 * V ^ θ * (pe e) ^ θ := hSe_bound e
            _ ≤ 2 * V ^ θ * (η ^ (θ - 1 / 3) * (pe e) ^ ((1 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = 2 * V ^ θ * η ^ (θ - 1 / 3) * (pe e) ^ ((1 : ℝ) / 3) := by ring
        have hsum_sub : ∑ e ∈ E_light, (pe e) ^ ((1 : ℝ) / 3) ≤ 2 * (k : ℝ) ^ 2 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun e _ _ => Real.rpow_nonneg (hpe_nn e) _)) hsum_pe
        calc ∑ e ∈ E_light, ((Se e).card : ℝ)
            ≤ 2 * V ^ θ * η ^ (θ - 1 / 3) * (2 * (k : ℝ) ^ 2) :=
              le_trans h1 (mul_le_mul_of_nonneg_left hsum_sub (by positivity))
          _ = 2 * V ^ θ * (k : ℝ) ^ 2 * (2 * η ^ (θ - 1 / 3)) := by ring
          _ ≤ 2 * V ^ θ * (k : ℝ) ^ 2 * (1 / 32) :=
              mul_le_mul_of_nonneg_left h_light_c (by positivity)
      -- Count of heavy boxes
      have hheavy_card : (E_heavy.card : ℝ) ≤ 2 * η ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ 2 := by
        have h1 : (E_heavy.card : ℝ) * η ^ ((1 : ℝ) / 3) ≤
            ∑ e ∈ E_heavy, (pe e) ^ ((1 : ℝ) / 3) := by
          calc (E_heavy.card : ℝ) * η ^ ((1 : ℝ) / 3)
              = ∑ _e ∈ E_heavy, η ^ ((1 : ℝ) / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ e ∈ E_heavy, (pe e) ^ ((1 : ℝ) / 3) :=
                Finset.sum_le_sum fun e he =>
                  Real.rpow_le_rpow hη_pos.le (mem_filter.mp he).2.le (by norm_num)
        have h2 : (E_heavy.card : ℝ) * η ^ ((1 : ℝ) / 3) ≤ 2 * (k : ℝ) ^ 2 :=
          le_trans h1 (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun e _ _ => Real.rpow_nonneg (hpe_nn e) _)) hsum_pe)
        have hinv : η ^ ((1 : ℝ) / 3) * η ^ (-(1 : ℝ) / 3) = 1 := by
          rw [← Real.rpow_add hη_pos]; norm_num
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hη_pos.le (-(1 : ℝ) / 3))
        calc (E_heavy.card : ℝ) = (E_heavy.card : ℝ) * (η ^ ((1 : ℝ) / 3) * η ^ (-(1 : ℝ) / 3)) :=
              by rw [hinv, mul_one]
          _ = (E_heavy.card : ℝ) * η ^ ((1 : ℝ) / 3) * η ^ (-(1 : ℝ) / 3) := by ring
          _ ≤ 2 * (k : ℝ) ^ 2 * η ^ (-(1 : ℝ) / 3) := h3
          _ = 2 * η ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ 2 := by ring
      -- Part 2: Apply heavy_decomp_on_boxes to E_heavy
      obtain ⟨R, m, hRsub, hRl1, hRl2, hRl3, hmJ, hHbound⟩ :=
        heavy_decomp_on_boxes (Nat.pos_of_ne_zero hr0) (by omega) (by omega)
          ha_pos hb_pos hc_pos hJ_pos ha_lt hb_lt hc_lt hr_le hs_le ht_le (by linarith)
          S hS (fun m hm => ih m (hprod ▸ hm)) E_heavy
      have hpart2 : (m : ℝ) * (2 * ((J : ℝ) * V) ^ θ) ≤
          2 * V ^ θ * (k : ℝ) ^ 2 * (1 / 32) := by
        have hm_le : (m : ℝ) ≤ 2 * η ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ 2 / J := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hJ_pos)]
          have hmJ' : (m : ℝ) * J ≤ (E_heavy.card : ℝ) := by exact_mod_cast hmJ
          exact le_trans hmJ' hheavy_card
        have hJ_pos_r : (0 : ℝ) < J := Nat.cast_pos.mpr hJ_pos
        have hJV : ((J : ℝ) * V) ^ θ = (J : ℝ) ^ θ * V ^ θ :=
          Real.mul_rpow hJ_pos_r.le hV_pos.le
        have hJ_pow : (J : ℝ) ^ θ / J = (J : ℝ) ^ (θ - 1) := by
          calc (J : ℝ) ^ θ / (J : ℝ) = (J : ℝ) ^ θ / (J : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (J : ℝ) ^ (θ - 1) := (Real.rpow_sub hJ_pos_r θ 1).symm
        calc (m : ℝ) * (2 * ((J : ℝ) * V) ^ θ)
            ≤ (2 * η ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ 2 / J) * (2 * ((J : ℝ) * V) ^ θ) :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
          _ = 2 * V ^ θ * (k : ℝ) ^ 2 * (2 * η ^ (-(1 : ℝ) / 3) * ((J : ℝ) ^ θ / J)) := by
              rw [hJV]; ring
          _ = 2 * V ^ θ * (k : ℝ) ^ 2 * (2 * η ^ (-(1 : ℝ) / 3) * (J : ℝ) ^ (θ - 1)) := by
              rw [hJ_pow]
          _ ≤ 2 * V ^ θ * (k : ℝ) ^ 2 * (1 / 32) :=
              mul_le_mul_of_nonneg_left h_group_c (by positivity)
      -- Part 3: Remaining heavy boxes R
      have hR_card : (R.card : ℝ) ≤ (k : ℝ) ^ 2 / 32 :=
        marking_bound hk_pos ha_pos hb_pos hc_pos hJ_pos hη_pos hr_le hs_le ht_le
          S hS R hRl1 hRl2 hRl3 (fun e he => (mem_filter.mp (hRsub he)).2) hqual_k
      have hpart3 : ∑ e ∈ R, ((Se e).card : ℝ) ≤ 2 * V ^ θ * (k : ℝ) ^ 2 * (1 / 32) := by
        calc ∑ e ∈ R, ((Se e).card : ℝ)
            ≤ ∑ _e ∈ R, (2 * V ^ θ) := by
              refine Finset.sum_le_sum fun e _ => ?_
              have h1 : (pe e) ^ θ ≤ 1 := Real.rpow_le_one (hpe_nn e) (hpe_le1 e) (by linarith)
              calc ((Se e).card : ℝ) ≤ 2 * V ^ θ * (pe e) ^ θ := hSe_bound e
                _ ≤ 2 * V ^ θ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = 2 * V ^ θ := mul_one _
          _ = (R.card : ℝ) * (2 * V ^ θ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((k : ℝ) ^ 2 / 32) * (2 * V ^ θ) :=
              mul_le_mul_of_nonneg_right hR_card (by positivity)
          _ = 2 * V ^ θ * (k : ℝ) ^ 2 * (1 / 32) := by ring
      -- Combine all 3 parts
      have hS_part : (S.card : ℝ) =
          (∑ e ∈ E_light, ((Se e).card : ℝ)) + ∑ e ∈ E_heavy, ((Se e).card : ℝ) := by
        have hnat : S.card = ∑ e : Fin k × Fin k × Fin k, (Se e).card := by
          have := Finset.card_eq_sum_card_fiberwise (f := boxOf) (s := S) (t := Finset.univ)
            (fun _ _ => mem_univ _)
          simpa [Se] using this
        have hunion : (Finset.univ : Finset (Fin k × Fin k × Fin k)) = E_light ∪ E_heavy := by
          ext e
          simp only [E_light, E_heavy, mem_union, mem_filter, mem_univ, true_and]
          exact (iff_true_intro (le_or_gt (pe e) η)).symm
        have hdisj_lh : Disjoint E_light E_heavy := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          have := (mem_filter.mp h1).2
          have := (mem_filter.mp h2).2
          linarith
        rw [hnat, Nat.cast_sum, hunion, Finset.sum_union hdisj_lh]
      have hVk_bound : V ^ θ * (k : ℝ) ^ 2 ≤ 8 * ((r : ℝ) * s * t) ^ θ :=
        vk_bound hk_pos ha_pos hb_pos hc_pos hθ1 hkθ h8θ ha_upper hb_upper hc_upper
      calc (S.card : ℝ) ≤ (3 / 32) * (2 * (V ^ θ * (k : ℝ) ^ 2)) := by linarith
        _ ≤ (3 / 32) * (2 * (8 * ((r : ℝ) * s * t) ^ θ)) := by gcongr
        _ = (3 / 4) * (2 * ((r : ℝ) * s * t) ^ θ) := by ring
        _ ≤ 2 * ((r : ℝ) * s * t) ^ θ := by
            have : (0 : ℝ) ≤ ((r : ℝ) * s * t) ^ θ := Real.rpow_nonneg (by positivity) _
            linarith
    intro r s t hprod S hS
    have hsort2 : ∀ (r' s' t' : ℕ), r' * s' * t' = n → r' ≤ s' →
        ∀ (S' : Finset (Fin r' × Fin s' × Fin t')),
          (S' : Set (Fin r' × Fin s' × Fin t')).Pairwise IsComp2 →
            (S'.card : ℝ) ≤ 2 * ((r' : ℝ) * s' * t') ^ θ := by
      intro r' s' t' hp' hrs' S' hS'
      by_cases hst' : s' ≤ t'
      · exact hsorted r' s' t' hp' hrs' hst' S' hS'
      · push Not at hst'
        obtain ⟨T₁, hT₁c, hT₁card⟩ := swap23_isComp2 S' hS'
        by_cases hrt' : r' ≤ t'
        · have h := hsorted r' t' s' (by linarith) hrt' hst'.le T₁ hT₁c
          rw [hT₁card] at h
          convert h using 3; ring
        · push Not at hrt'
          obtain ⟨T₂, hT₂c, hT₂card⟩ := swap12_isComp2 T₁ hT₁c
          have h := hsorted t' r' s' (by linarith) hrt'.le hrs' T₂ hT₂c
          rw [hT₂card, hT₁card] at h
          convert h using 3; ring
    by_cases hrs : r ≤ s
    · exact hsort2 r s t hprod hrs S hS
    · push Not at hrs
      obtain ⟨T, hTc, hTcard⟩ := swap12_isComp2 S hS
      have h := hsort2 s r t (by linarith) hrs.le T hTc
      rw [hTcard] at h
      convert h using 3; ring

private lemma cast_fin3 {m n : ℕ} (h : m = n)
    (S : Finset (Fin m × Fin m × Fin m))
    (hS : (S : Set (Fin m × Fin m × Fin m)).Pairwise IsComp2) :
    ∃ T : Finset (Fin n × Fin n × Fin n),
      (T : Set (Fin n × Fin n × Fin n)).Pairwise IsComp2 ∧ T.card = S.card := by
  subst h
  exact ⟨S, hS, rfl⟩

private lemma lex_square {M : ℕ} (T : Finset (Fin M × Fin M × Fin M))
    (hT : (T : Set (Fin M × Fin M × Fin M)).Pairwise IsComp2) :
    ∃ T' : Finset (Fin (M * M) × Fin (M * M) × Fin (M * M)),
      (T' : Set (Fin (M * M) × Fin (M * M) × Fin (M * M))).Pairwise IsComp2 ∧
      T'.card = T.card * T.card := by
  classical
  let α := Fin M ×ₗ Fin M
  let φ : (Fin M × Fin M × Fin M) × (Fin M × Fin M × Fin M) → α × α × α :=
    fun ⟨p, q⟩ => (toLex (p.1, q.1), toLex (p.2.1, q.2.1), toLex (p.2.2, q.2.2))
  have hinj : Function.Injective φ := by
    intro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ ⟨⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩⟩ h
    simp only [φ, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  let U : Finset (α × α × α) := (T ×ˢ T).image φ
  have hU_card : U.card = T.card * T.card := by
    rw [card_image_of_injective _ hinj, card_product]
  have hU_comp : (U : Set (α × α × α)).Pairwise IsComp2 := by
    intro x hx y hy hxy
    rcases mem_image.mp (Finset.mem_coe.mp hx) with ⟨⟨p₁, q₁⟩, h1, rfl⟩
    rcases mem_image.mp (Finset.mem_coe.mp hy) with ⟨⟨p₂, q₂⟩, h2, rfl⟩
    rw [mem_product] at h1 h2
    by_cases hp : p₁ = p₂
    · subst hp
      have hq : q₁ ≠ q₂ := fun h => hxy (by rw [h])
      have hc := hT h1.2 h2.2 hq
      unfold IsComp2 at hc ⊢
      dsimp only [φ]
      rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨Prod.Lex.right _ a, Prod.Lex.right _ b⟩
      · exact Or.inr (Or.inl ⟨Prod.Lex.right _ a, Prod.Lex.right _ b⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Prod.Lex.right _ a, Prod.Lex.right _ b⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.Lex.right _ a, Prod.Lex.right _ b⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.Lex.right _ a, Prod.Lex.right _ b⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Prod.Lex.right _ a, Prod.Lex.right _ b⟩))))
    · have hc := hT h1.1 h2.1 hp
      unfold IsComp2 at hc ⊢
      dsimp only [φ]
      rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨Prod.Lex.left _ _ a, Prod.Lex.left _ _ b⟩
      · exact Or.inr (Or.inl ⟨Prod.Lex.left _ _ a, Prod.Lex.left _ _ b⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Prod.Lex.left _ _ a, Prod.Lex.left _ _ b⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.Lex.left _ _ a, Prod.Lex.left _ _ b⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.Lex.left _ _ a, Prod.Lex.left _ _ b⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Prod.Lex.left _ _ a, Prod.Lex.left _ _ b⟩))))
  have hcard : Fintype.card α = M * M := by
    change Fintype.card (Fin M ×ₗ Fin M) = M * M
    rw [show Fintype.card (Fin M ×ₗ Fin M) = Fintype.card (Fin M × Fin M) from
      Fintype.card_congr (Equiv.refl _)]
    simp
  have h1 : (U.image Prod.fst).card ≤ M * M := by
    calc (U.image Prod.fst).card ≤ Fintype.card α := card_le_univ _
      _ = M * M := hcard
  have h2 : (U.image (fun p => p.2.1)).card ≤ M * M := by
    calc (U.image (fun p => p.2.1)).card ≤ Fintype.card α := card_le_univ _
      _ = M * M := hcard
  have h3 : (U.image (fun p => p.2.2)).card ≤ M * M := by
    calc (U.image (fun p => p.2.2)).card ≤ Fintype.card α := card_le_univ _
      _ = M * M := hcard
  obtain ⟨T', hT'comp, hT'card⟩ := rank_compress U hU_comp h1 h2 h3
  exact ⟨T', hT'comp, hT'card.trans hU_card⟩

private lemma remove_const_two {δ : ℝ}
    (hM : ∀ (r s t : ℕ) (S : Finset (Fin r × Fin s × Fin t)),
      (S : Set (Fin r × Fin s × Fin t)).Pairwise IsComp2 →
        (S.card : ℝ) ≤ 2 * ((r : ℝ) * s * t) ^ ((2 - δ) / 3))
    (N : ℕ) (S : Finset (Fin N × Fin N × Fin N))
    (hS : (S : Set (Fin N × Fin N × Fin N)).Pairwise IsComp2) :
    (S.card : ℝ) ≤ (N : ℝ) ^ (2 - δ) := by
  by_cases hN : N = 0
  · subst hN
    have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem (fun x => Fin.elim0 x.1)
    rw [hSe, card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (le_refl 0) _
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hiter : ∀ m : ℕ,
        ∃ T : Finset (Fin (N ^ (2 ^ m)) × Fin (N ^ (2 ^ m)) × Fin (N ^ (2 ^ m))),
          (T : Set (Fin (N ^ (2 ^ m)) × Fin (N ^ (2 ^ m)) × Fin (N ^ (2 ^ m)))).Pairwise IsComp2 ∧
          T.card = S.card ^ (2 ^ m) := by
      intro m
      induction m with
      | zero =>
        obtain ⟨T, hTc, hTcard⟩ := cast_fin3 (show N = N ^ (2 ^ 0) by simp) S hS
        exact ⟨T, hTc, by simpa using hTcard⟩
      | succ m ih =>
        obtain ⟨T, hTcomp, hTcard⟩ := ih
        obtain ⟨T', hT'comp, hT'card⟩ := lex_square T hTcomp
        have heq : N ^ (2 ^ m) * N ^ (2 ^ m) = N ^ (2 ^ (m + 1)) := by
          rw [← pow_add, pow_succ, mul_two]
        obtain ⟨T'', hT''comp, hT''card⟩ := cast_fin3 heq T' hT'comp
        refine ⟨T'', hT''comp, ?_⟩
        rw [hT''card, hT'card, hTcard, ← pow_add, pow_succ, mul_two]
    have hpow : ∀ m : ℕ, (S.card : ℝ) ^ (2 ^ m) ≤ 2 * ((N : ℝ) ^ (2 - δ)) ^ (2 ^ m) := by
      intro m
      obtain ⟨T, hTcomp, hTcard⟩ := hiter m
      have h1 := hM (N ^ (2 ^ m)) (N ^ (2 ^ m)) (N ^ (2 ^ m)) T hTcomp
      rw [hTcard, Nat.cast_pow] at h1
      have h2 : (((N ^ (2 ^ m) : ℕ) : ℝ) * (N ^ (2 ^ m) : ℕ) * (N ^ (2 ^ m) : ℕ)) ^ ((2 - δ) / 3) =
          ((N : ℝ) ^ (2 - δ)) ^ (2 ^ m) := by
        push_cast
        have hnn : (0 : ℝ) ≤ (N : ℝ) ^ (2 ^ m) := pow_nonneg hNpos.le _
        have hcube : (N : ℝ) ^ (2 ^ m) * (N : ℝ) ^ (2 ^ m) * (N : ℝ) ^ (2 ^ m) =
            ((N : ℝ) ^ (2 ^ m)) ^ (3 : ℕ) := by ring
        rw [hcube, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
        have hexp : ((3 : ℕ) : ℝ) * ((2 - δ) / 3) = 2 - δ := by push_cast; ring
        rw [hexp, ← Real.rpow_natCast (N : ℝ) (2 ^ m), ← Real.rpow_mul hNpos.le,
          ← Real.rpow_natCast ((N : ℝ) ^ (2 - δ)) (2 ^ m), ← Real.rpow_mul hNpos.le, mul_comm]
      linarith
    by_contra hlt
    push Not at hlt
    set B : ℝ := (N : ℝ) ^ (2 - δ)
    have hBpos : 0 < B := Real.rpow_pos_of_pos hNpos _
    set ρ : ℝ := (S.card : ℝ) / B
    have hρ : 1 < ρ := (one_lt_div hBpos).mpr hlt
    set m : ℕ := Nat.ceil (2 / (ρ - 1)) + 1
    have hm_le : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    have h1 : 1 + (m : ℝ) * (ρ - 1) ≤ ρ ^ m := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ρ - 1) m
      simpa [add_sub_cancel] using this
    have h2 : ρ ^ m ≤ ρ ^ (2 ^ m) := pow_le_pow_right₀ hρ.le hm_le
    have h3 : ρ ^ (2 ^ m) ≤ 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos hBpos _)]
      exact hpow m
    have h4 : 2 / (ρ - 1) < (m : ℝ) := by
      have : 2 / (ρ - 1) ≤ (Nat.ceil (2 / (ρ - 1)) : ℝ) := Nat.le_ceil _
      push_cast [m]
      linarith
    have h5 : 2 < (m : ℝ) * (ρ - 1) := (div_lt_iff₀ (by linarith)).mp h4
    linarith

private lemma main_power_bound
    (hqual : ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ S : Finset (Fin n × Fin n × Fin n),
        (S : Set (Fin n × Fin n × Fin n)).Pairwise IsComp2 →
          (S.card : ℝ) ≤ ε * (n : ℝ) ^ 2) :
    ∃ δ > (0 : ℝ), ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),
      (S : Set (Fin 3 → Fin N)).Pairwise Arxiv.«1609.08688».IsComparable₂ →
        (S.card : ℝ) ≤ (N : ℝ) ^ (2 - δ) := by
  let ε : ℝ := (2 : ℝ) ^ (-36 : ℤ) / (96 * (2 ^ 54 : ℕ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨N₀, hN₀⟩ := hqual ε hε
  let k : ℕ := max N₀ (2 ^ 54)
  have hk_ge : 2 ^ 54 ≤ k := le_max_right _ _
  have hqual_k := hN₀ k (le_max_left _ _)
  let δ : ℝ := Real.log 2 / Real.log (k : ℝ)
  obtain ⟨hδ0, -, -, -, -, -, -, -⟩ := const_bounds hk_ge
  refine ⟨δ, hδ0, fun N S hS => ?_⟩
  let φ : (Fin 3 → Fin N) → Fin N × Fin N × Fin N := fun f => (f 0, f 1, f 2)
  have hinj : Function.Injective φ := by
    intro f g h
    simp only [φ, Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hcomp : ((S.image φ) : Set (Fin N × Fin N × Fin N)).Pairwise IsComp2 := by
    intro x hx y hy hxy
    rcases mem_image.mp (Finset.mem_coe.mp hx) with ⟨f, hf, rfl⟩
    rcases mem_image.mp (Finset.mem_coe.mp hy) with ⟨g, hg, rfl⟩
    have hfg : f ≠ g := fun h => hxy (congrArg φ h)
    have hc := hS hf hg hfg
    rcases hc with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
    · fin_cases i <;> fin_cases j <;> simp at hij
      · exact Or.inl ⟨hi, hj⟩
      · exact Or.inr (Or.inl ⟨hi, hj⟩)
      · exact Or.inl ⟨hj, hi⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hi, hj⟩))
      · exact Or.inr (Or.inl ⟨hj, hi⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hj, hi⟩))
    · fin_cases i <;> fin_cases j <;> simp at hij
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hj⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hj⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, hi⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, hj⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, hi⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hj, hi⟩))))
  have hbound := remove_const_two (rect_induction hk_ge hqual_k) N (S.image φ) hcomp
  rwa [card_image_of_injective S hinj] at hbound

end RectangularInduction

end Green88Helpers

@[expose] public section

open Arxiv.«1609.08688»

namespace Green88

theorem green_88_proof :
    ∃ δ > (0 : ℝ), ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),
      (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂ →
        (S.card : ℝ) ≤ (N : ℝ) ^ (2 - δ) := by
  exact main_power_bound qualitative_bound

end Green88
