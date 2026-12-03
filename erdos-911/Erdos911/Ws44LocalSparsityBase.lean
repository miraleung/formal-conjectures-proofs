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
public import Erdos911.Defs
public import Erdos911.Ws44GraphBase
public import Erdos911.Ws44ProbBase

/-!
# WS44 Section 4: Logarithmic Local Density and Local Sparsity Reduction

Formalization of Section 4 (Lemmas 4.1, 4.2, 4.3, Proposition 4.4, and
Proposition 4.5) of Howe, Huffman, Kohlmeyer, and Kruer, *Size Ramsey Numbers
at High Average Degree*, for Erdős Problem #911 (`WS44`):
- Relative-degree dense connected subsets (Lemma 4.1).
- Vertex labelings with few repeated labels via LLL and $J^2$ coloring (Lemma 4.2).
- The palette obstruction to small size Ramsey hosts (Lemma 4.3).
- Quantitative bounded-component size Ramsey lower bound (Proposition 4.4).
- Local sparsity reduction (`local_sparsity_reduction`, Proposition 4.5).
-/

set_option linter.unusedSectionVars false

@[expose] public section

open SimpleGraph Finset Erdos911

namespace Erdos911Ws44

/- ## 1. Connected components, nested induced subgraphs, and Lemma 4.1 -/

lemma inducedFin_inducedFin_edgeSet_ncard {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) (U : Finset (Fin S.card)) :
    (inducedFin (inducedFin G S) U).edgeSet.ncard =
      (inducedFin G (U.image (S.orderEmbOfFin rfl))).edgeSet.ncard := by
  let f : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  let U' : Finset (Fin n) := U.image f
  have hcard : U'.card = U.card := Finset.card_image_of_injective U f.injective
  have h1 := two_mul_inducedFin_edgeSet_ncard (inducedFin G S) U
  have h2 := two_mul_inducedFin_edgeSet_ncard G U'
  have hsum :
      ∑ i ∈ U, (U.filter ((inducedFin G S).Adj i)).card =
        ∑ v ∈ U', (U'.filter (G.Adj v)).card := by
    rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjU, hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hjU, hadj⟩
    · intro j₁ _ j₂ _ h
      exact f.injective h
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwU', hadj⟩
      rcases Finset.mem_image.mp hwU' with ⟨j, hjU, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hjU, hadj⟩, rfl⟩
  rw [hsum, ← h2] at h1
  dsimp only [U', f] at h1
  omega

lemma inducedFin_degree_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (i : Fin S.card) :
    (inducedFin G S).degree i ≤ G.degree (S.orderEmbOfFin rfl i) := by
  rw [inducedFin_degree_eq, SimpleGraph.degree]
  refine Finset.card_le_card fun v hv => ?_
  rw [SimpleGraph.mem_neighborFinset]
  exact (Finset.mem_filter.mp hv).2

private lemma inducedFin_connected_mono {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂)
    {U : Finset (Fin n)} (hconn : (inducedFin G₁ U).Connected) :
    (inducedFin G₂ U).Connected := by
  have : Nonempty (Fin U.card) := hconn.nonempty
  refine SimpleGraph.Connected.mk fun a b => ?_
  rcases hconn a b with ⟨p⟩
  let φ : inducedFin G₁ U →g inducedFin G₂ U := ⟨id, fun hab => hle hab⟩
  exact ⟨p.map φ⟩

/-- The vertex set (as a `Finset`) of a connected component `c` of `G`. -/
noncomputable def compVerts {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter (fun v => G.connectedComponentMk v = c)

lemma mem_compVerts {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) (v : Fin n) :
    v ∈ compVerts G c ↔ G.connectedComponentMk v = c := by
  classical
  simp [compVerts]

lemma compVerts_nonempty {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) : (compVerts G c).Nonempty := by
  rcases c.exists_rep with ⟨v, rfl⟩
  exact ⟨v, (mem_compVerts G _ v).mpr rfl⟩

private lemma compVerts_closed {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) {u v : Fin n} (hu : u ∈ compVerts G c) (huv : G.Adj u v) :
    v ∈ compVerts G c := by
  rw [mem_compVerts] at hu ⊢
  rw [← hu]
  exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv).symm

private lemma compVerts_filter_adj_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) {v : Fin n} (hv : v ∈ compVerts G c) :
    ((compVerts G c).filter (G.Adj v)).card = G.degree v := by
  rw [SimpleGraph.degree]
  congr 1
  ext u
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.2, fun h => ⟨compVerts_closed G c hv h, h⟩⟩

private lemma compVerts_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) : (inducedFin G (compVerts G c)).Connected := by
  have hpos : 0 < (compVerts G c).card := Finset.card_pos.mpr (compVerts_nonempty G c)
  have : Nonempty (Fin (compVerts G c).card) := ⟨⟨0, hpos⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  let f := (compVerts G c).orderEmbOfFin rfl
  have ha : f a ∈ compVerts G c := Finset.orderEmbOfFin_mem _ rfl a
  have hb : f b ∈ compVerts G c := Finset.orderEmbOfFin_mem _ rfl b
  have hreach : G.Reachable (f a) (f b) :=
    SimpleGraph.ConnectedComponent.exact
      (((mem_compVerts G c _).mp ha).trans ((mem_compVerts G c _).mp hb).symm)
  rcases hreach with ⟨p⟩
  suffices hwalk : ∀ {x y : Fin n} (q : G.Walk x y) (_hx : x ∈ compVerts G c)
      (a' b' : Fin (compVerts G c).card), f a' = x → f b' = y →
      (inducedFin G (compVerts G c)).Reachable a' b' by
    exact hwalk p ha a b rfl rfl
  intro x y q
  induction q with
  | nil =>
    intro _ a' b' ha' hb'
    have : a' = b' := f.injective (ha'.trans hb'.symm)
    subst this
    exact SimpleGraph.Reachable.refl a'
  | @cons x z y hxz q' ih =>
    intro hx a' b' ha' hb'
    have hz : z ∈ compVerts G c := compVerts_closed G c hx hxz
    have hz_range : z ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact hz
    rcases hz_range with ⟨z', hz'⟩
    have hadj : (inducedFin G (compVerts G c)).Adj a' z' := by
      change G.Adj (f a') (f z')
      rw [ha', hz']
      exact hxz
    exact (SimpleGraph.Adj.reachable hadj).trans (ih hz z' b' hz' hb')

private lemma sum_compVerts_edgeSet_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ c : G.ConnectedComponent, (inducedFin G (compVerts G c)).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  have h2 : 2 * ∑ c : G.ConnectedComponent, (inducedFin G (compVerts G c)).edgeSet.ncard =
      2 * G.edgeSet.ncard := by
    rw [Finset.mul_sum, two_mul_edgeSet_ncard_eq_sum_degree]
    have hterm : ∀ c : G.ConnectedComponent,
        2 * (inducedFin G (compVerts G c)).edgeSet.ncard =
          ∑ v ∈ compVerts G c, G.degree v := by
      intro c
      rw [two_mul_inducedFin_edgeSet_ncard]
      exact Finset.sum_congr rfl fun v hv => compVerts_filter_adj_card G c hv
    simp_rw [hterm]
    have hdisj : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent)
        (compVerts G) := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne (((mem_compVerts G c₁ v).mp hv₁).symm.trans ((mem_compVerts G c₂ v).mp hv₂))
    rw [← Finset.sum_biUnion hdisj]
    have hunion : Finset.univ.biUnion (compVerts G) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨G.connectedComponentMk v, (mem_compVerts G _ v).mpr rfl⟩
    rw [hunion]
  omega

lemma compVerts_card_le_of_isContained {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)}
    {G₂ : SimpleGraph (Fin n₂)} (φ : G₁.Copy G₂) {K : ℕ}
    (hK : ∀ c : G₂.ConnectedComponent, (compVerts G₂ c).card ≤ K)
    (c : G₁.ConnectedComponent) : (compVerts G₁ c).card ≤ K := by
  rcases compVerts_nonempty G₁ c with ⟨v₀, hv₀⟩
  let c₂ : G₂.ConnectedComponent := G₂.connectedComponentMk (φ v₀)
  have hle : (compVerts G₁ c).card ≤ (compVerts G₂ c₂).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro v hv
      have hreach : G₁.Reachable v₀ v :=
        SimpleGraph.ConnectedComponent.exact
          (((mem_compVerts G₁ c v₀).mp hv₀).trans ((mem_compVerts G₁ c v).mp hv).symm)
      rcases hreach with ⟨p⟩
      have hreach₂ : G₂.Reachable (φ v₀) (φ v) := ⟨p.map φ.toHom⟩
      exact (mem_compVerts G₂ c₂ (φ v)).mpr (SimpleGraph.ConnectedComponent.sound hreach₂).symm
    · intro u _ v _ h
      exact φ.injective h
  exact hle.trans (hK c₂)

/-- Lemma 4.1 (Relative-degree dense connected subset):
If `F` has minimum degree `d ≥ 1` on `n > 0` vertices and `R ≤ F` retains at least
`3 * e(F) / 4` edges, then there exists a nonempty vertex set `U` that is connected in
`R` (and hence in `F`), spans at least `w(U) / 8` edges of `R` (where `w(v) = deg_F(v)`),
and satisfies `|U| ≥ d / 4 + 1` (hence `|U| ≥ d / 8 + 1`). -/
theorem exists_relative_degree_dense_set {n d : ℕ} (F R : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel R.Adj]
    (hn : 0 < n) (hd : 1 ≤ d) (hmin : ∀ v : Fin n, d ≤ F.degree v)
    (hRF : R ≤ F) (hret : 3 * F.edgeSet.ncard ≤ 4 * R.edgeSet.ncard) :
    ∃ U : Finset (Fin n),
      U.Nonempty ∧
      (inducedFin R U).Connected ∧
      (inducedFin F U).Connected ∧
      ∑ v ∈ U, F.degree v ≤ 8 * (inducedFin R U).edgeSet.ncard ∧
      d / 4 + 1 ≤ U.card := by
  classical
  let wt : Fin n → ℕ := fun v => (F.degree v + 3) / 4
  rcases exists_weighted_peeled_core_nat R Finset.univ wt with ⟨S, _, hSdeg, hSedge⟩
  rw [inducedFin_univ_edgeSet_ncard] at hSedge
  have hpeel : 4 * ∑ v ∈ Finset.univ \ S, (wt v - 1) ≤ 2 * F.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard_eq_sum_degree, Finset.mul_sum]
    calc ∑ v ∈ Finset.univ \ S, 4 * (wt v - 1)
        ≤ ∑ v ∈ Finset.univ \ S, F.degree v := by
          refine Finset.sum_le_sum fun v _ => ?_
          dsimp only [wt]
          omega
      _ ≤ ∑ v : Fin n, F.degree v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  have heF_pos : 0 < F.edgeSet.ncard := by
    have := minDeg_mul_card_le_two_mul_edges F hmin
    have hmul : 1 ≤ d * n := Nat.mul_pos hd hn
    omega
  have heS_pos : 0 < (inducedFin R S).edgeSet.ncard := by omega
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have h0 : 2 * (inducedFin R ∅).edgeSet.ncard = 0 := by
      rw [two_mul_inducedFin_edgeSet_ncard]
      simp
    omega
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  let i₀ : Fin S.card := ⟨0, hSpos⟩
  let c : (inducedFin R S).ConnectedComponent := (inducedFin R S).connectedComponentMk i₀
  let f : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  let U : Finset (Fin n) := (compVerts (inducedFin R S) c).image f
  have hUne : U.Nonempty := (compVerts_nonempty (inducedFin R S) c).image f
  have hUS : U ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem S rfl i
  have hU_conn_R : (inducedFin R U).Connected := by
    have hconnC := compVerts_connected (inducedFin R S) c
    have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.mpr hUne⟩⟩
    let g := (compVerts (inducedFin R S) c).orderEmbOfFin rfl
    let h := U.orderEmbOfFin rfl
    refine SimpleGraph.Connected.mk fun a b => ?_
    have ha : h a ∈ U := Finset.orderEmbOfFin_mem U rfl a
    have hb : h b ∈ U := Finset.orderEmbOfFin_mem U rfl b
    rcases Finset.mem_image.mp ha with ⟨ia, hia, hfa⟩
    rcases Finset.mem_image.mp hb with ⟨ib, hib, hfb⟩
    have hia_r : ia ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hia
    have hib_r : ib ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hib
    rcases hia_r with ⟨a', ha'⟩
    rcases hib_r with ⟨b', hb'⟩
    rcases hconnC a' b' with ⟨p⟩
    suffices hwalk : ∀ {x y : Fin (compVerts (inducedFin R S) c).card}
        (q : (inducedFin (inducedFin R S) (compVerts (inducedFin R S) c)).Walk x y)
        (u' v' : Fin U.card), h u' = f (g x) → h v' = f (g y) →
        (inducedFin R U).Reachable u' v' by
      exact hwalk p a b (by rw [ha', hfa]) (by rw [hb', hfb])
    intro x y q
    induction q with
    | nil =>
      intro u' v' hu' hv'
      have : u' = v' := h.injective (hu'.trans hv'.symm)
      subst this
      exact SimpleGraph.Reachable.refl u'
    | @cons x z y hxz q' ih =>
      intro u' v' hu' hv'
      have hz_mem : f (g z) ∈ U :=
        Finset.mem_image_of_mem f (Finset.orderEmbOfFin_mem _ rfl z)
      have hz_r : f (g z) ∈ Set.range h := by rw [Finset.range_orderEmbOfFin]; exact hz_mem
      rcases hz_r with ⟨z', hz'⟩
      have hadj : (inducedFin R U).Adj u' z' := by
        change R.Adj (h u') (h z')
        rw [hu', hz']
        exact hxz
      exact (SimpleGraph.Adj.reachable hadj).trans (ih z' v' hz' hv')
  have hU_conn_F : (inducedFin F U).Connected := inducedFin_connected_mono hRF hU_conn_R
  have hU_deg : ∀ v ∈ U, wt v ≤ (U.filter (R.Adj v)).card := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    have hsub : S.filter (R.Adj (f i)) ⊆ U.filter (R.Adj (f i)) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
      have hw_r : w ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hwS
      rcases hw_r with ⟨j, rfl⟩
      have hj : j ∈ compVerts (inducedFin R S) c := compVerts_closed (inducedFin R S) c hi hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hj, hadj⟩
    exact (hSdeg (f i) (hUS hv)).trans (Finset.card_le_card hsub)
  have hdense : ∑ v ∈ U, F.degree v ≤ 8 * (inducedFin R U).edgeSet.ncard := by
    have h2 := two_mul_inducedFin_edgeSet_ncard R U
    have hsum : ∑ v ∈ U, F.degree v ≤ 4 * ∑ v ∈ U, (U.filter (R.Adj v)).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have := hU_deg v hv
      dsimp only [wt] at this
      omega
    omega
  have hcard : d / 4 + 1 ≤ U.card := by
    have hsum_min : d * U.card ≤ ∑ v ∈ U, F.degree v := by
      calc d * U.card = ∑ _v ∈ U, d := by simp [mul_comm]
        _ ≤ ∑ v ∈ U, F.degree v := Finset.sum_le_sum fun v _ => hmin v
    have h2e : 2 * (inducedFin R U).edgeSet.ncard ≤ U.card * (U.card - 1) := by
      rw [two_mul_inducedFin_edgeSet_ncard]
      calc ∑ v ∈ U, (U.filter (R.Adj v)).card
          ≤ ∑ v ∈ U, (U.erase v).card := by
            refine Finset.sum_le_sum fun v _ => Finset.card_le_card fun u hu => ?_
            rcases Finset.mem_filter.mp hu with ⟨huU, hadj⟩
            exact Finset.mem_erase.mpr ⟨(R.ne_of_adj hadj).symm, huU⟩
        _ = ∑ _v ∈ U, (U.card - 1) :=
            Finset.sum_congr rfl fun v hv => Finset.card_erase_of_mem hv
        _ = U.card * (U.card - 1) := by simp
    have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
    have hmul : d * U.card ≤ 4 * (U.card * (U.card - 1)) := by omega
    have hmul' : d * U.card ≤ (4 * (U.card - 1)) * U.card := by
      calc d * U.card ≤ 4 * (U.card * (U.card - 1)) := hmul
        _ = (4 * (U.card - 1)) * U.card := by ring
    have hdle : d ≤ 4 * (U.card - 1) := Nat.le_of_mul_le_mul_right hmul' hUpos
    omega
  exact ⟨U, hUne, hU_conn_R, hU_conn_F, hdense, hcard⟩

/- ## 2. Lemma 4.2: A palette with few repeated labels -/

private lemma exists_square_coloring {N D : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (hD : ∀ w : Fin N, J.degree w ≤ D) :
    ∃ c₂ : Fin N → Fin (D ^ 2 + 1),
      (∀ u v : Fin N, J.Adj u v → c₂ u ≠ c₂ v) ∧
      (∀ u v w : Fin N, u ≠ v → J.Adj u w → J.Adj w v → c₂ u ≠ c₂ v) := by
  classical
  let distLe2 : Fin N → Fin N → Prop := fun u v =>
    u ≠ v ∧ (J.Adj u v ∨ ∃ w : Fin N, J.Adj u w ∧ J.Adj w v)
  have hsymm : ∀ u v, distLe2 u v → distLe2 v u := by
    rintro u v ⟨hne, h | ⟨w, huw, hwv⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨w, hwv.symm, huw.symm⟩⟩
  have hdeg2 : ∀ u : Fin N, (Finset.univ.filter (distLe2 u)).card ≤ D ^ 2 := by
    intro u
    have hsub : Finset.univ.filter (distLe2 u) ⊆
        J.neighborFinset u ∪
          (J.neighborFinset u).biUnion (fun w => (J.neighborFinset w).erase u) := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hne, hadj | ⟨w, huw, hwv⟩⟩
      · exact Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
        · exact Finset.mem_erase.mpr ⟨hne.symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwv⟩
    have hbi : ((J.neighborFinset u).biUnion (fun w => (J.neighborFinset w).erase u)).card ≤
        D * (D - 1) := by
      calc ((J.neighborFinset u).biUnion (fun w => (J.neighborFinset w).erase u)).card
          ≤ ∑ w ∈ J.neighborFinset u, ((J.neighborFinset w).erase u).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ J.neighborFinset u, (D - 1) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have huw : u ∈ J.neighborFinset w :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr
                ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).symm
            rw [Finset.card_erase_of_mem huw]
            exact Nat.sub_le_sub_right (hD w) 1
        _ = J.degree u * (D - 1) := by
            rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ D * (D - 1) := Nat.mul_le_mul_right _ (hD u)
    have htot : D + D * (D - 1) = D ^ 2 := by
      cases D with
      | zero => simp
      | succ d =>
        simp only [Nat.add_sub_cancel]
        ring
    calc (Finset.univ.filter (distLe2 u)).card
        ≤ (J.neighborFinset u ∪
            (J.neighborFinset u).biUnion (fun w => (J.neighborFinset w).erase u)).card :=
          Finset.card_le_card hsub
      _ ≤ (J.neighborFinset u).card +
            ((J.neighborFinset u).biUnion (fun w => (J.neighborFinset w).erase u)).card :=
          Finset.card_union_le _ _
      _ ≤ D + D * (D - 1) := Nat.add_le_add (hD u) hbi
      _ = D ^ 2 := htot
  suffices h : ∀ k ≤ N, ∃ c : Fin N → Fin (D ^ 2 + 1),
      ∀ u v : Fin N, u.1 < k → v.1 < k → distLe2 u v → c u ≠ c v by
    rcases h N le_rfl with ⟨c₂, hc₂⟩
    refine ⟨c₂, fun u v huv => hc₂ u v u.2 v.2 ⟨J.ne_of_adj huv, Or.inl huv⟩,
      fun u v w hne huw hwv => hc₂ u v u.2 v.2 ⟨hne, Or.inr ⟨w, huw, hwv⟩⟩⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ => ⟨0, Nat.succ_pos _⟩, fun u _ hu => by omega⟩
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨c, hc⟩
    let v₀ : Fin N := ⟨k, hk⟩
    let forb : Finset (Fin (D ^ 2 + 1)) := (Finset.univ.filter (distLe2 v₀)).image c
    have hlt : forb.card < (Finset.univ : Finset (Fin (D ^ 2 + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc forb.card ≤ (Finset.univ.filter (distLe2 v₀)).card := Finset.card_image_le
        _ ≤ D ^ 2 := hdeg2 v₀
        _ < D ^ 2 + 1 := Nat.lt_succ_self _
    have hex : ∃ col : Fin (D ^ 2 + 1), col ∉ forb := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin (D ^ 2 + 1))) ⊆ forb := fun col _ => hall col
      have hle := Finset.card_le_card hsub
      omega
    rcases hex with ⟨col, hcol⟩
    refine ⟨Function.update c v₀ col, fun u v hu hv hdist => ?_⟩
    by_cases huv₀ : u = v₀
    · subst huv₀
      have hne : v ≠ v₀ := hdist.1.symm
      rw [Function.update_self, Function.update_of_ne hne]
      intro heq
      apply hcol
      rw [heq]
      exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩)
    · by_cases hvv₀ : v = v₀
      · subst hvv₀
        rw [Function.update_self, Function.update_of_ne huv₀]
        intro heq
        apply hcol
        rw [← heq]
        exact Finset.mem_image_of_mem c
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsymm u v₀ hdist⟩)
      · rw [Function.update_of_ne huv₀, Function.update_of_ne hvv₀]
        have hu' : u.1 < k := by
          have : u.1 ≠ k := fun h => huv₀ (Fin.ext h)
          omega
        have hv' : v.1 < k := by
          have : v.1 ≠ k := fun h => hvv₀ (Fin.ext h)
          omega
        exact hc u v hu' hv' hdist

private lemma card_repeat_positions_le (P₀ : ℕ) (m : ℕ) (T : Finset (Fin m)) :
    ((Finset.univ : Finset (Fin m → Fin P₀)).filter
      (fun g => ∀ i ∈ T, ∃ j : Fin m, j.1 < i.1 ∧ g i = g j)).card ≤
      P₀ ^ (m - T.card) * m ^ T.card := by
  classical
  induction m with
  | zero =>
    have hT : T = ∅ := Finset.eq_empty_of_isEmpty T
    subst hT
    calc ((Finset.univ : Finset (Fin 0 → Fin P₀)).filter _).card
        ≤ (Finset.univ : Finset (Fin 0 → Fin P₀)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = P₀ ^ (0 - 0) * 0 ^ 0 := by simp
  | succ m ih =>
    let T' : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ T)
    let Sprev : Finset (Fin m → Fin P₀) :=
      Finset.univ.filter (fun g => ∀ i ∈ T', ∃ j : Fin m, j.1 < i.1 ∧ g i = g j)
    let Scurr : Finset (Fin (m + 1) → Fin P₀) :=
      Finset.univ.filter (fun g => ∀ i ∈ T, ∃ j : Fin (m + 1), j.1 < i.1 ∧ g i = g j)
    have hT'_le : T'.card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ T'
    have hrestrict : ∀ g ∈ Scurr, (fun i : Fin m => g i.castSucc) ∈ Sprev := by
      intro g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      have hiT : i.castSucc ∈ T := (Finset.mem_filter.mp hi).2
      rcases (Finset.mem_filter.mp hg).2 i.castSucc hiT with ⟨j, hjlt, hgj⟩
      have hjlt' : j.1 < m := lt_trans hjlt i.2
      exact ⟨⟨j.1, hjlt'⟩, hjlt, hgj⟩
    by_cases hlast : Fin.last m ∈ T
    · have hTcard : T.card = T'.card + 1 := by
        have hbij : (T.erase (Fin.last m)).card = T'.card := by
          refine Finset.card_bij (fun i hi => ⟨i.1, ?_⟩) ?_ ?_ ?_
          · have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
            have : i.1 ≠ m := fun h => hne (Fin.ext h)
            omega
          · intro i hi
            have hiT : i ∈ T := (Finset.mem_erase.mp hi).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert hiT using 1
            exact Fin.ext rfl
          · intro a _ b _ h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj
            refine ⟨j.castSucc, Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hj).2⟩, rfl⟩
            intro heq
            have : j.1 = m := congrArg Fin.val heq
            omega
        have := Finset.card_erase_add_one hlast
        omega
      let target : Finset (Σ _ : Fin m → Fin P₀, Fin P₀) :=
        Sprev.sigma (fun g' => (Finset.univ : Finset (Fin m)).image g')
      have hle_sig : Scurr.card ≤ target.card := by
        refine Finset.card_le_card_of_injOn
          (fun g => ⟨fun i => g i.castSucc, g (Fin.last m)⟩) ?_ ?_
        · intro g hg
          refine Finset.mem_sigma.mpr ⟨hrestrict g hg, ?_⟩
          rcases (Finset.mem_filter.mp hg).2 (Fin.last m) hlast with ⟨j, hjlt, hgj⟩
          have hjlt' : j.1 < m := by simpa using hjlt
          refine Finset.mem_image.mpr ⟨⟨j.1, hjlt'⟩, Finset.mem_univ _, ?_⟩
          exact hgj.symm
        · intro g₁ _ g₂ _ heq
          have h1 : (fun i : Fin m => g₁ i.castSucc) = (fun i => g₂ i.castSucc) :=
            congrArg Sigma.fst heq
          have h2 : g₁ (Fin.last m) = g₂ (Fin.last m) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          funext i
          exact Fin.lastCases h2 (fun i' => congrFun h1 i') i
      have htarget : target.card ≤ Sprev.card * m := by
        rw [Finset.card_sigma]
        calc ∑ g' ∈ Sprev, ((Finset.univ : Finset (Fin m)).image g').card
            ≤ ∑ _g' ∈ Sprev, m := Finset.sum_le_sum fun g' _ => by
              calc ((Finset.univ : Finset (Fin m)).image g').card
                  ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
                _ = m := by simp
          _ = Sprev.card * m := by simp
      have hsub_eq : m + 1 - T.card = m - T'.card := by omega
      calc Scurr.card ≤ target.card := hle_sig
        _ ≤ Sprev.card * m := htarget
        _ ≤ (P₀ ^ (m - T'.card) * m ^ T'.card) * m := Nat.mul_le_mul_right m (ih T')
        _ = P₀ ^ (m + 1 - T.card) * m ^ T.card := by
            rw [hsub_eq, hTcard, pow_succ]; ring
        _ ≤ P₀ ^ (m + 1 - T.card) * (m + 1) ^ T.card :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
    · have hTcard : T.card = T'.card := by
        refine Finset.card_bij (fun i hi => ⟨i.1, ?_⟩) ?_ ?_ ?_
        · have hne : i ≠ Fin.last m := fun heq => hlast (heq ▸ hi)
          have : i.1 ≠ m := fun h => hne (Fin.ext h)
          omega
        · intro i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          convert hi using 1
          exact Fin.ext rfl
        · intro a _ b _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          exact ⟨j.castSucc, (Finset.mem_filter.mp hj).2, rfl⟩
      let target : Finset ((Fin m → Fin P₀) × Fin P₀) := Sprev ×ˢ Finset.univ
      have hle_prod : Scurr.card ≤ target.card := by
        refine Finset.card_le_card_of_injOn
          (fun g => (fun i => g i.castSucc, g (Fin.last m))) ?_ ?_
        · intro g hg
          exact Finset.mem_product.mpr ⟨hrestrict g hg, Finset.mem_univ _⟩
        · intro g₁ _ g₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          funext i
          exact Fin.lastCases h2 (fun i' => congrFun h1 i') i
      have hsub_eq : m + 1 - T.card = (m - T'.card) + 1 := by omega
      calc Scurr.card ≤ target.card := hle_prod
        _ = Sprev.card * P₀ := by simp [target]
        _ ≤ (P₀ ^ (m - T'.card) * m ^ T'.card) * P₀ := Nat.mul_le_mul_right P₀ (ih T')
        _ = P₀ ^ (m + 1 - T.card) * m ^ T.card := by
            rw [hsub_eq, hTcard, pow_succ]; ring
        _ ≤ P₀ ^ (m + 1 - T.card) * (m + 1) ^ T.card :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)

private lemma card_repeat_indices_eq {u P₀ : ℕ} (g : Fin u → Fin P₀) :
    ((Finset.univ : Finset (Fin u)).filter (fun i => ∃ j : Fin u, j.1 < i.1 ∧ g i = g j)).card =
      u - (Finset.univ.image g).card := by
  classical
  let Rep := (Finset.univ : Finset (Fin u)).filter (fun i => ∃ j : Fin u, j.1 < i.1 ∧ g i = g j)
  let First := (Finset.univ : Finset (Fin u)).filter
    (fun i => ¬∃ j : Fin u, j.1 < i.1 ∧ g i = g j)
  have hsum : Rep.card + First.card = u := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin u)))
      (p := fun i => ∃ j : Fin u, j.1 < i.1 ∧ g i = g j)
    simpa [Rep, First] using this
  have hbij : First.card = (Finset.univ.image g).card := by
    refine Finset.card_bij (fun i _ => g i) ?_ ?_ ?_
    · intro i _; exact Finset.mem_image_of_mem g (Finset.mem_univ i)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      by_contra hne
      have hlt : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := by
        have : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
        omega
      rcases hlt with h | h
      · exact h2 ⟨i₁, h, heq.symm⟩
      · exact h1 ⟨i₂, h, heq⟩
    · intro y hy
      let Sy := (Finset.univ : Finset (Fin u)).filter (fun i => g i = y)
      have hSy_ne : Sy.Nonempty := by
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let i₀ := Sy.min' hSy_ne
      have hi₀_mem : i₀ ∈ Sy := Finset.min'_mem Sy hSy_ne
      have hi₀_eq : g i₀ = y := (Finset.mem_filter.mp hi₀_mem).2
      refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi₀_eq⟩
      rintro ⟨j, hjlt, hgj⟩
      have hj_mem : j ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgj.symm.trans hi₀_eq⟩
      have hle : i₀ ≤ j := Finset.min'_le Sy j hj_mem
      have : i₀.1 ≤ j.1 := hle
      omega
  dsimp only [Rep] at hsum
  omega

private lemma prob_uniform_on_finset {N P₀ : ℕ} [Nonempty (Fin P₀)] (U : Finset (Fin N))
    (Q : (Fin U.card → Fin P₀) → Prop) [DecidablePred Q] :
    prob (uniformDist (fun _ : Fin N => Fin P₀))
      (fun ω => Q (fun i : Fin U.card => ω (U.orderEmbOfFin rfl i))) =
      (((Finset.univ : Finset (Fin U.card → Fin P₀)).filter Q).card : ℝ) /
        (P₀ : ℝ) ^ U.card := by
  let P := uniformDist (fun _ : Fin N => Fin P₀)
  let f := U.orderEmbOfFin rfl
  let eU : Fin U.card ≃ {v : Fin N // v ∈ U} :=
    { toFun := fun i => ⟨f i, Finset.orderEmbOfFin_mem U rfl i⟩
      invFun := fun v =>
        Classical.choose ((Finset.range_orderEmbOfFin U rfl ▸ v.2 : v.1 ∈ Set.range f))
      left_inv := fun i => f.injective (Classical.choose_spec
        (Finset.range_orderEmbOfFin U rfl ▸ Finset.orderEmbOfFin_mem U rfl i :
          f i ∈ Set.range f))
      right_inv := fun v => Subtype.ext (Classical.choose_spec
        (Finset.range_orderEmbOfFin U rfl ▸ v.2 : v.1 ∈ Set.range f)) }
  unfold prob
  rw [← Equiv.sum_comp (splitEquiv (α := fun _ : Fin N => Fin P₀) U), Fintype.sum_prod_type]
  have hinner : ∀ ω₁ : ∀ i : {i // i ∈ U}, Fin P₀,
      (∑ ω₂ : ∀ i : {i // i ∉ U}, Fin P₀,
        if Q (fun i : Fin U.card => mergeAssign (α := fun _ => Fin P₀) U ω₁ ω₂ (f i))
        then prodWeight P (mergeAssign (α := fun _ => Fin P₀) U ω₁ ω₂) else 0) =
      if Q (fun i : Fin U.card => ω₁ (eU i)) then (1 / (P₀ : ℝ)) ^ U.card else 0 := by
    intro ω₁
    have harg : ∀ ω₂ : ∀ i : {i // i ∉ U}, Fin P₀,
        (fun i : Fin U.card => mergeAssign (α := fun _ => Fin P₀) U ω₁ ω₂ (f i)) =
          fun i : Fin U.card => ω₁ (eU i) := by
      intro ω₂
      funext i
      have hfi : f i ∈ U := Finset.orderEmbOfFin_mem U rfl i
      simp [mergeAssign, eU, hfi]
    simp_rw [harg, prodWeight_merge]
    by_cases hQ : Q (fun i : Fin U.card => ω₁ (eU i))
    · simp only [ite_eq_left hQ, ← Finset.mul_sum]
      have hpmf : ∀ i : {i // i ∈ U}, P.pmf i.1 (ω₁ i) = 1 / (P₀ : ℝ) := fun _ => by
        simp [P, uniformDist]
      simp_rw [hpmf, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [sum_prod_part_one P (fun i => i ∉ U), mul_one]
    · simp [hQ]
  have hsum_eq :
      (∑ x : ∀ i : {i // i ∈ U}, Fin P₀, ∑ y : ∀ i : {i // i ∉ U}, Fin P₀,
        if Q (fun i : Fin U.card => (splitEquiv (α := fun _ => Fin P₀) U (x, y)) (f i))
        then prodWeight P (splitEquiv (α := fun _ => Fin P₀) U (x, y)) else 0) =
      ∑ ω₁ : ∀ i : {i // i ∈ U}, Fin P₀,
        if Q (fun i : Fin U.card => ω₁ (eU i)) then (1 / (P₀ : ℝ)) ^ U.card else 0 := by
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    exact hinner ω₁
  rw [hsum_eq]
  let eFun : (∀ i : {i // i ∈ U}, Fin P₀) ≃ (Fin U.card → Fin P₀) :=
    Equiv.piCongrLeft' (fun _ => Fin P₀) eU.symm
  have heFun : ∀ ω₁ : ∀ i : {i // i ∈ U}, Fin P₀,
      (fun i : Fin U.card => ω₁ (eU i)) = eFun ω₁ := fun _ => rfl
  simp_rw [heFun]
  rw [Equiv.sum_comp eFun (fun g => if Q g then (1 / (P₀ : ℝ)) ^ U.card else 0)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [one_div, inv_pow, div_eq_mul_inv]

private lemma prob_uniform_repeat_ge_le {N P₀ K r : ℕ} [Nonempty (Fin P₀)] (hP₀ : 0 < P₀)
    (U : Finset (Fin N)) (hUK : U.card ≤ K) (hr : 1 ≤ r) :
    prob (uniformDist (fun _ : Fin N => Fin P₀))
      (fun ω => r ≤ U.card - (U.image ω).card) ≤
      (2 : ℝ) ^ U.card * ((K : ℝ) / (P₀ : ℝ)) ^ r := by
  classical
  let f := U.orderEmbOfFin rfl
  have himg_eq : ∀ ω : Fin N → Fin P₀,
      (U.image ω).card = (Finset.univ.image (fun i : Fin U.card => ω (f i))).card := by
    intro ω
    congr 1
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hvU, rfl⟩
      have hv_r : v ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hvU
      rcases hv_r with ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨f i, Finset.orderEmbOfFin_mem U rfl i, rfl⟩
  have hcongr : prob (uniformDist (fun _ : Fin N => Fin P₀))
      (fun ω => r ≤ U.card - (U.image ω).card) =
      prob (uniformDist (fun _ : Fin N => Fin P₀))
        (fun ω => r ≤ U.card - (Finset.univ.image (fun i : Fin U.card => ω (f i))).card) :=
    prob_congr _ fun ω => by rw [himg_eq ω]
  rw [hcongr, prob_uniform_on_finset U
    (fun g => r ≤ U.card - (Finset.univ.image g).card)]
  by_cases hrU : U.card < r
  · have hempty : (Finset.univ : Finset (Fin U.card → Fin P₀)).filter
        (fun g => r ≤ U.card - (Finset.univ.image g).card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro g _ hle
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · push Not at hrU
    let Sbad : Finset (Fin U.card → Fin P₀) :=
      Finset.univ.filter (fun g => r ≤ U.card - (Finset.univ.image g).card)
    let ST : Finset (Fin U.card) → Finset (Fin U.card → Fin P₀) := fun T =>
      Finset.univ.filter (fun g => ∀ i ∈ T, ∃ j : Fin U.card, j.1 < i.1 ∧ g i = g j)
    let Pow := (Finset.univ : Finset (Fin U.card)).powersetCard r
    have hsub : Sbad ⊆ Pow.biUnion ST := by
      intro g hg
      have hge := (Finset.mem_filter.mp hg).2
      rw [← card_repeat_indices_eq g] at hge
      rcases Finset.exists_subset_card_eq hge with ⟨T, hTsub, hTcard⟩
      refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun i hi => (Finset.mem_filter.mp (hTsub hi)).2⟩⟩
    have hcard_le : Sbad.card ≤ 2 ^ U.card * (P₀ ^ (U.card - r) * K ^ r) := by
      calc Sbad.card ≤ (Pow.biUnion ST).card := Finset.card_le_card hsub
        _ ≤ ∑ T ∈ Pow, (ST T).card := Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ Pow, (P₀ ^ (U.card - r) * K ^ r) := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hTc : T.card = r := (Finset.mem_powersetCard.mp hT).2
          have hst : (ST T).card ≤ P₀ ^ (U.card - T.card) * U.card ^ T.card := by
            convert card_repeat_positions_le P₀ U.card T
          calc (ST T).card ≤ P₀ ^ (U.card - T.card) * U.card ^ T.card := hst
            _ = P₀ ^ (U.card - r) * U.card ^ r := by rw [hTc]
            _ ≤ P₀ ^ (U.card - r) * K ^ r :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hUK r)
        _ = U.card.choose r * (P₀ ^ (U.card - r) * K ^ r) := by
            rw [Finset.sum_const, smul_eq_mul]
            dsimp only [Pow]
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ ≤ 2 ^ U.card * (P₀ ^ (U.card - r) * K ^ r) := by
            refine Nat.mul_le_mul_right _ ?_
            have hpow : U.card.choose r ≤ ∑ k ∈ Finset.range (U.card + 1), U.card.choose k :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hrU))
            rwa [Nat.sum_range_choose] at hpow
    have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := Nat.cast_pos.mpr hP₀
    have hcard_r : (Sbad.card : ℝ) ≤
        (2 : ℝ) ^ U.card * ((P₀ : ℝ) ^ (U.card - r) * (K : ℝ) ^ r) := by
      exact_mod_cast hcard_le
    change (Sbad.card : ℝ) / (P₀ : ℝ) ^ U.card ≤ _
    rw [div_le_iff₀ (pow_pos hP₀_pos U.card)]
    have hpow_eq : (P₀ : ℝ) ^ (U.card - r) * (P₀ : ℝ) ^ r = (P₀ : ℝ) ^ U.card := by
      rw [← pow_add, Nat.sub_add_cancel hrU]
    calc (Sbad.card : ℝ) ≤ (2 : ℝ) ^ U.card * ((P₀ : ℝ) ^ (U.card - r) * (K : ℝ) ^ r) := hcard_r
      _ = (2 : ℝ) ^ U.card * ((K : ℝ) / (P₀ : ℝ)) ^ r * (P₀ : ℝ) ^ U.card := by
          rw [div_pow, ← hpow_eq]
          field_simp [hP₀_pos.ne']

private lemma card_repeated_labels_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (c : α → β) :
    (U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ c v' = c v)).card ≤ 2 * (U.card - (U.image c).card) := by
  classical
  let Rep := U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ c v' = c v)
  let F : β → Finset α := fun b => U.filter (fun v => c v = b)
  have hU_card : U.card = ∑ b ∈ U.image c, (F b).card := by
    have hpart := Finset.card_biUnion (s := U.image c) (t := F) (by
      intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun, F]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2))
    have hunion : (U.image c).biUnion F = U := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, F]
      constructor
      · rintro ⟨_, _, hvU, _⟩; exact hvU
      · intro hvU; exact ⟨c v, ⟨v, hvU, rfl⟩, hvU, rfl⟩
    conv_lhs => rw [← hunion]
    exact hpart
  have hRep_card : Rep.card = ∑ b ∈ U.image c, if 2 ≤ (F b).card then (F b).card else 0 := by
    have hsub : ∀ b ∈ U.image c,
        (Rep.filter (fun v => c v = b)).card = if 2 ≤ (F b).card then (F b).card else 0 := by
      intro b _
      split_ifs with h2
      · congr 1
        ext v
        simp only [Rep, F, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hvU, _⟩, hcv⟩; exact ⟨hvU, hcv⟩
        · rintro ⟨hvU, hcv⟩
          have hlt : 1 < (F b).card := by omega
          rcases Finset.exists_mem_ne hlt v with ⟨v', hv'F, hv'ne⟩
          rcases Finset.mem_filter.mp hv'F with ⟨hv'U, hcv'⟩
          exact ⟨⟨hvU, ⟨v', hv'U, hv'ne, hcv'.trans hcv.symm⟩⟩, hcv⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv hcv
        rcases (Finset.mem_filter.mp hv).2 with ⟨v', hv'U, hv'ne, hcv'⟩
        have hvF : v ∈ F b := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hcv⟩
        have hv'F : v' ∈ F b := Finset.mem_filter.mpr ⟨hv'U, hcv'.trans hcv⟩
        have hpair : ({v, v'} : Finset α) ⊆ F b := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hvF
          · rw [Finset.mem_singleton.mp hx']; exact hv'F
        have hcard2 : 2 ≤ (F b).card := by
          calc 2 = ({v, v'} : Finset α).card := (Finset.card_pair hv'ne.symm).symm
            _ ≤ (F b).card := Finset.card_le_card hpair
        exact h2 hcard2
    have hpart := Finset.card_biUnion (s := U.image c)
      (t := fun b => Rep.filter (fun v => c v = b)) (by
        intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2))
    have hunion : (U.image c).biUnion (fun b => Rep.filter (fun v => c v = b)) = Rep := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hvR, _⟩; exact hvR
      · intro hvR; exact ⟨c v, ⟨v, (Finset.mem_filter.mp hvR).1, rfl⟩, hvR, rfl⟩
    conv_lhs => rw [← hunion]
    exact hpart.trans (Finset.sum_congr rfl hsub)
  have hF_pos : ∀ b ∈ U.image c, 1 ≤ (F b).card := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hvU, rfl⟩
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvU, rfl⟩⟩
  have hdiff : U.card - (U.image c).card = ∑ b ∈ U.image c, ((F b).card - 1) := by
    have hadd : ∑ b ∈ U.image c, ((F b).card - 1) + (U.image c).card = U.card := by
      rw [hU_card]
      have h1 : (U.image c).card = ∑ _b ∈ U.image c, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b hb => Nat.sub_add_cancel (hF_pos b hb)
    omega
  rw [hRep_card, hdiff, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs with h2
  · omega
  · exact Nat.zero_le _

/-- Lemma 4.2 (Palette with few repeated labels):
For any graph `J` of maximum degree at most `D ≥ 2`, `K ≥ 1`, and `0 < ε < 1`, there is a
labeling using `P = (D^2 + 1) * ⌈K (D + 1)^(12 / ε)⌉` labels that is a proper coloring of `J^2`
(hence adjacent vertices have distinct labels and two distinct edges with the same unordered
label pair have both endpoints repeating) and every connected set `U` of size `1 ≤ |U| ≤ K`
has at most `2 * ε * |U|` vertices whose label repeats in `U`. -/
theorem exists_sparse_repeat_labeling {N D K : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (hD : ∀ w : Fin N, J.degree w ≤ D) (hD2 : 2 ≤ D) (hK : 1 ≤ K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P₀ : ℕ := Nat.ceil ((K : ℝ) * ((D : ℝ) + 1) ^ (12 / ε))
    let P : ℕ := (D ^ 2 + 1) * P₀
    ∃ lab : Fin N → Fin P,
      (∀ x y : Fin N, J.Adj x y → lab x ≠ lab y) ∧
      (∀ U : Finset (Fin N), 1 ≤ U.card → U.card ≤ K → (inducedFin J U).Connected →
        ((U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ lab v' = lab v)).card : ℝ) ≤
          2 * ε * (U.card : ℝ)) ∧
      (∀ (U : Finset (Fin N)) (a b x y : Fin N),
        a ∈ U → b ∈ U → x ∈ U → y ∈ U →
        J.Adj a b → J.Adj x y → s(a, b) ≠ s(x, y) →
        s(lab a, lab b) = s(lab x, lab y) →
        (∃ a' ∈ U, a' ≠ a ∧ lab a' = lab a) ∧ (∃ b' ∈ U, b' ≠ b ∧ lab b' = lab b)) := by
  classical
  intro P₀ P
  have hD1_ge3 : (3 : ℝ) ≤ (D : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hD2
    linarith
  have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_ge1 : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ (12 / ε) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hP₀_ge : (K : ℝ) * ((D : ℝ) + 1) ^ (12 / ε) ≤ (P₀ : ℝ) := Nat.le_ceil _
  have hP₀_pos : 0 < P₀ := by
    have : (0 : ℝ) < (P₀ : ℝ) := lt_of_lt_of_le (by positivity) hP₀_ge
    exact_mod_cast this
  have : Nonempty (Fin P₀) := ⟨⟨0, hP₀_pos⟩⟩
  let μ := uniformDist (fun _ : Fin N => Fin P₀)
  let κ := { U : Finset (Fin N) // 1 ≤ U.card ∧ U.card ≤ K ∧ (inducedFin J U).Connected }
  let A : κ → (Fin N → Fin P₀) → Prop := fun U ω =>
    ε * (U.1.card : ℝ) < ((U.1.card - (U.1.image ω).card : ℕ) : ℝ)
  let S : κ → Finset (Fin N) := fun U => U.1
  have hdep : ∀ U : κ, DependsOn (S U) (A U) := by
    intro U ω₁ ω₂ h
    dsimp only [A, S]
    have himg : U.1.image ω₁ = U.1.image ω₂ := Finset.image_congr fun v hv => h v hv
    rw [himg]
  let x : κ → ℝ := fun U => (((D : ℝ) + 1) ^ (4 * U.1.card))⁻¹
  have hx0 : ∀ U : κ, 0 < x U := fun U => inv_pos.mpr (pow_pos hD1_pos _)
  have hx1 : ∀ U : κ, x U < 1 := fun U => by
    dsimp only [x]
    rw [inv_lt_one₀ (pow_pos hD1_pos _)]
    have h1 : (1 : ℝ) < (D : ℝ) + 1 := by linarith
    have h4 : 1 ≤ 4 * U.1.card := by have := U.2.1; omega
    exact one_lt_pow₀ h1 (by omega)
  have hvar : ∀ v : Fin N,
      ∑ W ∈ Finset.univ.filter (fun W : κ => v ∈ S W), x W ≤ 1 / 8 := by
    intro v
    have hsum_t :
        ∑ W ∈ Finset.univ.filter (fun W : κ => v ∈ S W), x W ≤
          ∑ t ∈ Finset.Icc 1 K, (((D : ℝ) + 1) ^ (2 * t))⁻¹ := by
      let f_t : ℕ → Finset κ := fun t =>
        Finset.univ.filter (fun W : κ => v ∈ W.1 ∧ W.1.card = t)
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ) f_t := by
        intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun, f_t]
        rw [Finset.disjoint_left]
        intro W h1 h2
        exact hne (((Finset.mem_filter.mp h1).2.2).symm.trans (Finset.mem_filter.mp h2).2.2)
      have hbi : (Finset.Icc 1 K).biUnion f_t = Finset.univ.filter (fun W : κ => v ∈ S W) := by
        ext W
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and, f_t, S]
        constructor
        · rintro ⟨_, _, hvW, _⟩; exact hvW
        · intro hvW; exact ⟨W.1.card, ⟨W.2.1, W.2.2.1⟩, hvW, rfl⟩
      rw [← hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hcard_ft : (f_t t).card ≤ (4 * D) ^ (t - 1) := by
        have hle1 : (f_t t).card ≤
            ((Finset.univ : Finset (Finset (Fin N))).filter
              (fun U => U.card = t ∧ v ∈ U ∧ (inducedFin J U).Connected)).card := by
          refine Finset.card_le_card_of_injOn (fun W : κ => W.1) ?_ ?_
          · intro W hW
            rcases (Finset.mem_filter.mp hW).2 with ⟨hvW, hcard⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hvW, W.2.2.2⟩
          · intro W₁ _ W₂ _ heq; exact Subtype.ext heq
        exact hle1.trans (card_connected_finsets_containing_le J D hD v t ht1)
      have hconst : ∑ W ∈ f_t t, x W = ((f_t t).card : ℝ) * (((D : ℝ) + 1) ^ (4 * t))⁻¹ := by
        calc ∑ W ∈ f_t t, x W
            = ∑ _W ∈ f_t t, (((D : ℝ) + 1) ^ (4 * t))⁻¹ :=
              Finset.sum_congr rfl fun W hW => by
                dsimp only [x]
                rw [(Finset.mem_filter.mp hW).2.2]
          _ = ((f_t t).card : ℝ) * (((D : ℝ) + 1) ^ (4 * t))⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have h4D : (4 * (D : ℝ)) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
      have hpow_le : ((f_t t).card : ℝ) ≤ ((D : ℝ) + 1) ^ (2 * t) := by
        have h1 : ((f_t t).card : ℝ) ≤ (4 * (D : ℝ)) ^ (t - 1) := by exact_mod_cast hcard_ft
        calc ((f_t t).card : ℝ) ≤ (4 * (D : ℝ)) ^ (t - 1) := h1
          _ ≤ (((D : ℝ) + 1) ^ 2) ^ (t - 1) :=
              pow_le_pow_left₀ (by positivity) h4D (t - 1)
          _ = ((D : ℝ) + 1) ^ (2 * (t - 1)) := by rw [← pow_mul]
          _ ≤ ((D : ℝ) + 1) ^ (2 * t) :=
              pow_le_pow_right₀ (by linarith) (by omega)
      calc ((f_t t).card : ℝ) * (((D : ℝ) + 1) ^ (4 * t))⁻¹
          ≤ ((D : ℝ) + 1) ^ (2 * t) * (((D : ℝ) + 1) ^ (4 * t))⁻¹ :=
            mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr (pow_nonneg hD1_pos.le _))
        _ = (((D : ℝ) + 1) ^ (2 * t))⁻¹ := by
            have h4t : 4 * t = 2 * t + 2 * t := by omega
            rw [h4t, pow_add, mul_inv]
            field_simp [hD1_pos.ne']
    let q₀ : ℝ := (((D : ℝ) + 1) ^ 2)⁻¹
    have hq₀_nonneg : 0 ≤ q₀ := by positivity
    have hq₀_le : q₀ ≤ 1 / 9 := by
      dsimp only [q₀]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have hgeom : ∑ t ∈ Finset.Icc 1 K, q₀ ^ t ≤ q₀ / (1 - q₀) := by
      have hrew : ∑ t ∈ Finset.Icc 1 K, q₀ ^ t = ∑ i ∈ Finset.range K, q₀ ^ (i + 1) := by
        refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
        · intro t ht
          rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb h
          rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
          rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩
          omega
        · intro i hi
          have hiK := Finset.mem_range.mp hi
          exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht
          have h1 := (Finset.mem_Icc.mp ht).1
          rw [Nat.sub_add_cancel h1]
      rw [hrew]
      have hfactor : ∑ i ∈ Finset.range K, q₀ ^ (i + 1) = q₀ * ∑ i ∈ Finset.range K, q₀ ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
      rw [hfactor, geom_sum_eq (by linarith)]
      have hnum : 1 - q₀ ^ K ≤ 1 := by linarith [pow_nonneg hq₀_nonneg K]
      have hden : 0 < 1 - q₀ := by linarith
      have hneg : (q₀ ^ K - 1) / (q₀ - 1) = (1 - q₀ ^ K) / (1 - q₀) := by
        have h1 : q₀ - 1 = -(1 - q₀) := by ring
        have h2 : q₀ ^ K - 1 = -(1 - q₀ ^ K) := by ring
        rw [h1, h2, neg_div_neg_eq]
      rw [hneg, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith) hden.le
    have hrew_sum : ∑ t ∈ Finset.Icc 1 K, (((D : ℝ) + 1) ^ (2 * t))⁻¹ =
        ∑ t ∈ Finset.Icc 1 K, q₀ ^ t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [q₀]
      rw [inv_pow, ← pow_mul]
    have hfrac : q₀ / (1 - q₀) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith [hsum_t, hrew_sum, hgeom, hfrac]
  have hlll : ∀ U : κ, prob μ (A U) ≤
      x U * ∏ W ∈ Finset.univ.filter (fun W : κ => W ≠ U ∧ ¬Disjoint (S U) (S W)), (1 - x W) := by
    intro U
    let r : ℕ := Nat.floor (ε * (U.1.card : ℝ)) + 1
    have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
    have hr_gt : ε * (U.1.card : ℝ) < (r : ℝ) := by
      dsimp only [r]
      push_cast
      exact Nat.lt_floor_add_one _
    have hprob_A : prob μ (A U) ≤ (((D : ℝ) + 1) ^ (10 * U.1.card))⁻¹ := by
      have hmono : prob μ (A U) ≤ prob μ (fun ω => r ≤ U.1.card - (U.1.image ω).card) := by
        refine prob_mono μ fun ω hω => ?_
        dsimp only [A] at hω
        have hfl : Nat.floor (ε * (U.1.card : ℝ)) < U.1.card - (U.1.image ω).card := by
          rw [Nat.floor_lt (by positivity)]
          exact hω
        dsimp only [r]
        omega
      have hbound := prob_uniform_repeat_ge_le hP₀_pos U.1 U.2.2.1 hr1
      have hKP₀ : (K : ℝ) / (P₀ : ℝ) ≤ ((D : ℝ) + 1) ^ (-(12 / ε)) := by
        rw [Real.rpow_neg hD1_pos.le, div_le_iff₀ (Nat.cast_pos.mpr hP₀_pos),
          mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        linarith [hP₀_ge]
      have hKP₀_le1 : ((D : ℝ) + 1) ^ (-(12 / ε)) ≤ 1 := by
        rw [Real.rpow_neg hD1_pos.le]
        exact inv_le_one_of_one_le₀ hpow_ge1
      have hr_pow : ((K : ℝ) / (P₀ : ℝ)) ^ r ≤ ((D : ℝ) + 1) ^ (-(12 * (U.1.card : ℝ))) := by
        calc ((K : ℝ) / (P₀ : ℝ)) ^ r
            ≤ (((D : ℝ) + 1) ^ (-(12 / ε))) ^ r :=
              pow_le_pow_left₀ (by positivity) hKP₀ r
          _ = ((D : ℝ) + 1) ^ (-(12 / ε) * (r : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hD1_pos.le]
          _ ≤ ((D : ℝ) + 1) ^ (-(12 / ε) * (ε * (U.1.card : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              have hneg : -(12 / ε) ≤ 0 := by
                have : 0 < 12 / ε := by positivity
                linarith
              nlinarith
          _ = ((D : ℝ) + 1) ^ (-(12 * (U.1.card : ℝ))) := by
              congr 1; field_simp [hε0.ne']
      have h2u : (2 : ℝ) ^ U.1.card ≤ ((D : ℝ) + 1) ^ (2 * U.1.card) := by
        calc (2 : ℝ) ^ U.1.card ≤ ((D : ℝ) + 1) ^ U.1.card :=
              pow_le_pow_left₀ (by norm_num) (by linarith) U.1.card
          _ ≤ ((D : ℝ) + 1) ^ (2 * U.1.card) :=
              pow_le_pow_right₀ (by linarith) (by omega)
      have hneg12 : ((D : ℝ) + 1) ^ (-(12 * (U.1.card : ℝ))) =
          (((D : ℝ) + 1) ^ (12 * U.1.card))⁻¹ := by
        rw [Real.rpow_neg hD1_pos.le, show (12 * (U.1.card : ℝ)) = ((12 * U.1.card : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast]
      calc prob μ (A U)
          ≤ (2 : ℝ) ^ U.1.card * ((K : ℝ) / (P₀ : ℝ)) ^ r := hmono.trans hbound
        _ ≤ ((D : ℝ) + 1) ^ (2 * U.1.card) * (((D : ℝ) + 1) ^ (12 * U.1.card))⁻¹ := by
            rw [← hneg12]
            exact mul_le_mul h2u hr_pow (by positivity) (by positivity)
        _ = (((D : ℝ) + 1) ^ (10 * U.1.card))⁻¹ := by
            have h12 : 12 * U.1.card = 2 * U.1.card + 10 * U.1.card := by omega
            rw [h12, pow_add, mul_inv]
            field_simp [hD1_pos.ne']
    have hexp_inv := cond_lll_exp_factor S x (fun W => (hx0 W).le) (S U) (q := 1 / 8)
      (by norm_num) (fun v _ => hvar v)
    have hprod_ge : Real.exp (-((U.1.card : ℝ) / 4)) ≤
        ∏ W ∈ Finset.univ.filter (fun W : κ => W ≠ U ∧ ¬Disjoint (S U) (S W)), (1 - x W) := by
      have hsub : Finset.univ.filter (fun W : κ => W ≠ U ∧ ¬Disjoint (S U) (S W)) ⊆
          Finset.univ.filter (fun W : κ => ¬Disjoint (S U) (S W)) :=
        fun W hW => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2.2⟩
      have hprod_le1 :
          ∏ W ∈ Finset.univ.filter (fun W : κ => ¬Disjoint (S U) (S W)), (1 - x W) ≤
            ∏ W ∈ Finset.univ.filter (fun W : κ => W ≠ U ∧ ¬Disjoint (S U) (S W)), (1 - x W) := by
        rw [← Finset.prod_sdiff hsub]
        have h1 : ∏ W ∈ Finset.univ.filter (fun W : κ => ¬Disjoint (S U) (S W)) \
            Finset.univ.filter (fun W : κ => W ≠ U ∧ ¬Disjoint (S U) (S W)), (1 - x W) ≤ 1 :=
          Finset.prod_le_one₀ (fun W _ => by linarith [hx1 W]) (fun W _ => by linarith [hx0 W])
        have h2 : 0 ≤ ∏ W ∈ Finset.univ.filter (fun W : κ => W ≠ U ∧ ¬Disjoint (S U) (S W)),
            (1 - x W) := Finset.prod_nonneg fun W _ => by linarith [hx1 W]
        nlinarith
      have hpos_p : 0 < ∏ W ∈ Finset.univ.filter (fun W : κ => ¬Disjoint (S U) (S W)),
          (1 - x W) := Finset.prod_pos fun W _ => by linarith [hx1 W]
      have hinv_eq : (∏ W ∈ Finset.univ.filter (fun W : κ => ¬Disjoint (S U) (S W)),
          (1 - x W))⁻¹ ≤ Real.exp ((U.1.card : ℝ) / 4) := by
        rw [← Finset.prod_inv_distrib]
        have hsimp : 2 * (1 / 8 : ℝ) * ((S U).card : ℝ) = (U.1.card : ℝ) / 4 := by
          dsimp only [S]; ring
        rwa [hsimp] at hexp_inv
      have hrec : Real.exp (-((U.1.card : ℝ) / 4)) ≤
          ∏ W ∈ Finset.univ.filter (fun W : κ => ¬Disjoint (S U) (S W)), (1 - x W) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hpos_p]
        exact hinv_eq
      exact hrec.trans hprod_le1
    have hD1_exp : Real.exp ((U.1.card : ℝ) / 4) ≤ ((D : ℝ) + 1) ^ (6 * U.1.card) := by
      have he3 : Real.exp 1 ≤ (D : ℝ) + 1 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp ((U.1.card : ℝ) / 4)
          ≤ Real.exp (U.1.card : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1) ^ U.1.card := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ ((D : ℝ) + 1) ^ U.1.card := pow_le_pow_left₀ (Real.exp_pos 1).le he3 _
        _ ≤ ((D : ℝ) + 1) ^ (6 * U.1.card) := pow_le_pow_right₀ (by linarith) (by omega)
    have hfin : (((D : ℝ) + 1) ^ (10 * U.1.card))⁻¹ ≤
        x U * Real.exp (-((U.1.card : ℝ) / 4)) := by
      dsimp only [x]
      rw [Real.exp_neg, ← mul_inv,
        inv_le_inv₀ (pow_pos hD1_pos _) (mul_pos (pow_pos hD1_pos _) (Real.exp_pos _))]
      have h10 : 10 * U.1.card = 4 * U.1.card + 6 * U.1.card := by omega
      rw [h10, pow_add]
      exact mul_le_mul_of_nonneg_left hD1_exp (pow_nonneg hD1_pos.le _)
    calc prob μ (A U)
        ≤ (((D : ℝ) + 1) ^ (10 * U.1.card))⁻¹ := hprob_A
      _ ≤ x U * Real.exp (-((U.1.card : ℝ) / 4)) := hfin
      _ ≤ x U * ∏ W ∈ Finset.univ.filter (fun W : κ => W ≠ U ∧ ¬Disjoint (S U) (S W)),
            (1 - x W) := mul_le_mul_of_nonneg_left hprod_ge (hx0 U).le
  have havoid := exists_of_prob_pos μ (cond_asymmetric_lll μ A S hdep x hx0 hx1 hlll).1
  rcases havoid with ⟨c₀, hc₀⟩
  rcases exists_square_coloring J hD with ⟨c₂, hc₂_adj, hc₂_d2⟩
  let lab : Fin N → Fin P := fun v => finProdFinEquiv (c₂ v, c₀ v)
  refine ⟨lab, ?_, ?_, ?_⟩
  · intro x y hxy heq
    have hpair := finProdFinEquiv.injective heq
    exact hc₂_adj x y hxy (congrArg Prod.fst hpair)
  · intro U hU1 hUK hUconn
    have hnotA := hc₀ ⟨U, hU1, hUK, hUconn⟩
    dsimp only [A] at hnotA
    push Not at hnotA
    have hsub : U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ lab v' = lab v) ⊆
        U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ c₀ v' = c₀ v) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvU, v', hv'U, hne, hlab⟩
      exact Finset.mem_filter.mpr
        ⟨hvU, v', hv'U, hne, congrArg Prod.snd (finProdFinEquiv.injective hlab)⟩
    have hrep : (U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ lab v' = lab v)).card ≤
        2 * (U.card - (U.image c₀).card) := by
      have h1 : (U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ c₀ v' = c₀ v)).card ≤
          2 * (U.card - (U.image c₀).card) := by
        convert card_repeated_labels_le U c₀
      exact (Finset.card_le_card hsub).trans h1
    have hrep_r : ((U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ lab v' = lab v)).card : ℝ) ≤
        2 * ((U.card - (U.image c₀).card : ℕ) : ℝ) := by exact_mod_cast hrep
    linarith
  · intro U a b x y haU hbU hxU hyU hab hxy hne_e hlab_e
    rcases Sym2.eq_iff.mp hlab_e with ⟨hax, hby⟩ | ⟨hay, hbx⟩
    · have hne_ax : x ≠ a := by
        rintro rfl
        have hne_by : y ≠ b := fun h => hne_e (by rw [h])
        exact hc₂_d2 b y x hne_by.symm hab.symm hxy
          (congrArg Prod.fst (finProdFinEquiv.injective hby))
      have hne_by : y ≠ b := by
        rintro rfl
        have hne_ax' : x ≠ a := fun h => hne_e (by rw [h])
        exact hc₂_d2 a x y hne_ax'.symm hab hxy.symm
          (congrArg Prod.fst (finProdFinEquiv.injective hax))
      exact ⟨⟨x, hxU, hne_ax, hax.symm⟩, ⟨y, hyU, hne_by, hby.symm⟩⟩
    · have hne_ay : y ≠ a := by
        rintro rfl
        have hne_bx : x ≠ b := fun h => hne_e (by rw [h, Sym2.eq_swap])
        exact hc₂_d2 b x y hne_bx.symm hab.symm hxy.symm
          (congrArg Prod.fst (finProdFinEquiv.injective hbx))
      have hne_bx : x ≠ b := by
        rintro rfl
        have hne_ay' : y ≠ a := fun h => hne_e (by rw [h, Sym2.eq_swap])
        exact hc₂_d2 a y x hne_ay'.symm hab hxy
          (congrArg Prod.fst (finProdFinEquiv.injective hay))
      exact ⟨⟨y, hyU, hne_ay, hay.symm⟩, ⟨x, hxU, hne_bx, hbx.symm⟩⟩

/- ## 3. Lemma 4.3: The palette obstruction -/

private abbrev LabelPair (P : ℕ) := { s : Sym2 (Fin P) // ¬s.IsDiag }

private lemma card_distinct_label_pairs_ge {n K τ P : ℕ} {ε : ℝ}
    (F R_sub : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel R_sub.Adj]
    (hRF : R_sub ≤ F)
    (hsparse : ∀ U : Finset (Fin n), U.card ≤ K →
      (inducedFin F U).edgeSet.ncard ≤ τ * U.card)
    (U : Finset (Fin n)) (hUK : U.card ≤ K)
    (lab' : Fin n → Fin P)
    (hproper : ∀ u v : Fin n, u ∈ U → v ∈ U → R_sub.Adj u v → lab' u ≠ lab' v)
    (hrep : ((U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ lab' v' = lab' v)).card : ℝ) ≤
      2 * ε * (U.card : ℝ))
    (hcoll : ∀ a b x y : Fin n, a ∈ U → b ∈ U → x ∈ U → y ∈ U →
      R_sub.Adj a b → R_sub.Adj x y → s(a, b) ≠ s(x, y) →
      s(lab' a, lab' b) = s(lab' x, lab' y) →
      (∃ a' ∈ U, a' ≠ a ∧ lab' a' = lab' a) ∧ (∃ b' ∈ U, b' ≠ b ∧ lab' b' = lab' b)) :
    ((inducedFin R_sub U).edgeSet.ncard : ℝ) - 2 * (τ : ℝ) * ε * (U.card : ℝ) ≤
      ((((R_sub.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)).image
        (Sym2.map lab')).filter (fun s => ¬s.IsDiag)).card : ℝ) := by
  classical
  let Rep : Finset (Fin n) := U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ lab' v' = lab' v)
  let EU : Finset (Sym2 (Fin n)) := R_sub.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)
  let Ebad : Finset (Sym2 (Fin n)) := EU.filter (fun e => ∀ v ∈ e, v ∈ Rep)
  let Egood : Finset (Sym2 (Fin n)) := EU.filter (fun e => ¬∀ v ∈ e, v ∈ Rep)
  let LU : Finset (Sym2 (Fin P)) := (EU.image (Sym2.map lab')).filter (fun s => ¬s.IsDiag)
  have hEU_card : EU.card = (inducedFin R_sub U).edgeSet.ncard :=
    (inducedFin_edgeSet_ncard R_sub U).symm
  have hsplit : Ebad.card + Egood.card = EU.card :=
    Finset.card_filter_add_card_filter_not (s := EU) (p := fun e => ∀ v ∈ e, v ∈ Rep)
  have hEbad_le : Ebad.card ≤ τ * Rep.card := by
    have hsub : Ebad ⊆ F.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ Rep) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heEU, hall⟩
      have heR : e ∈ R_sub.edgeFinset := (Finset.mem_filter.mp heEU).1
      rw [SimpleGraph.mem_edgeFinset] at heR
      exact Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hRF heR), hall⟩
    have hRepK : Rep.card ≤ K := (Finset.card_filter_le U _).trans hUK
    calc Ebad.card ≤ (F.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ Rep)).card :=
          Finset.card_le_card hsub
      _ = (inducedFin F Rep).edgeSet.ncard := (inducedFin_edgeSet_ncard F Rep).symm
      _ ≤ τ * Rep.card := hsparse Rep hRepK
  have hEgood_le : Egood.card ≤ LU.card := by
    refine Finset.card_le_card_of_injOn (Sym2.map lab') ?_ ?_
    · intro e he
      have heEU : e ∈ EU := (Finset.mem_filter.mp he).1
      rcases Finset.mem_filter.mp heEU with ⟨heR, hallU⟩
      rw [SimpleGraph.mem_edgeFinset] at heR
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heEU, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact hproper a b (hallU a (Sym2.mem_mk_left a b)) (hallU b (Sym2.mem_mk_right a b)) heR
    · intro e₁ he₁ e₂ he₂ heq
      by_contra hne
      rcases Finset.mem_filter.mp he₁ with ⟨he₁EU, hnot₁⟩
      rcases Finset.mem_filter.mp he₁EU with ⟨he₁R, hall₁⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1 with ⟨he₂R, hall₂⟩
      rw [SimpleGraph.mem_edgeFinset] at he₁R he₂R
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ x y =>
          have haU : a ∈ U := hall₁ a (Sym2.mem_mk_left a b)
          have hbU : b ∈ U := hall₁ b (Sym2.mem_mk_right a b)
          have hxU : x ∈ U := hall₂ x (Sym2.mem_mk_left x y)
          have hyU : y ∈ U := hall₂ y (Sym2.mem_mk_right x y)
          have hlab_eq : s(lab' a, lab' b) = s(lab' x, lab' y) := by
            simpa only [Sym2.map_mk] using heq
          rcases hcoll a b x y haU hbU hxU hyU he₁R he₂R hne hlab_eq with ⟨haR, hbR⟩
          apply hnot₁
          intro v hv
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨haU, haR⟩
          · exact Finset.mem_filter.mpr ⟨hbU, hbR⟩
  have hnat : (inducedFin R_sub U).edgeSet.ncard ≤ LU.card + τ * Rep.card := by omega
  have hr :
      ((inducedFin R_sub U).edgeSet.ncard : ℝ) ≤ (LU.card : ℝ) + (τ : ℝ) * (Rep.card : ℝ) := by
    exact_mod_cast hnat
  have hrep' : (Rep.card : ℝ) ≤ 2 * ε * (U.card : ℝ) := by
    convert hrep
  have hτ_nonneg : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
  have hmul : (τ : ℝ) * (Rep.card : ℝ) ≤ 2 * (τ : ℝ) * ε * (U.card : ℝ) := by nlinarith
  linarith

private lemma prob_bernoulli_blue_pairs_le {P : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (S : Finset (LabelPair P)) {w : ℕ} (hw1 : 1 ≤ w) (hSw : 2 * S.card ≤ w)
    (hℓpos : 0 < Real.log (1 / (16 * Real.exp 1 * p))) :
    prob (bernoulliDist (fun _ : LabelPair P => p) (fun _ => hp0.le) (fun _ => hp1))
      (fun ω => (w + 31) / 32 ≤ (S.filter (fun e => ω e = true)).card) ≤
      Real.exp (-((w : ℝ) * Real.log (1 / (16 * Real.exp 1 * p)) / 32)) := by
  classical
  let μ := bernoulliDist (fun _ : LabelPair P => p) (fun _ => hp0.le) (fun _ => hp1)
  let k : ℕ := (w + 31) / 32
  let ℓ : ℝ := Real.log (1 / (16 * Real.exp 1 * p))
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hwk : (w : ℝ) ≤ 32 * (k : ℝ) := by
    have : w ≤ 32 * k := by dsimp only [k]; omega
    exact_mod_cast this
  have h16ep : 16 * Real.exp 1 * p < 1 := by
    have hgt : 1 < 1 / (16 * Real.exp 1 * p) := by
      have := Real.exp_lt_exp.mpr hℓpos
      rw [Real.exp_zero, Real.exp_log (by positivity)] at this
      exact this
    rwa [one_lt_div (by positivity)] at hgt
  by_cases hSk : S.card < k
  · have hzero : prob μ (fun ω => k ≤ (S.filter (fun e => ω e = true)).card) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hnot : ¬(k ≤ (S.filter (fun e => ω e = true)).card) := by
        have := Finset.card_filter_le S (fun e => ω e = true)
        omega
      simp [hnot]
    rw [hzero]
    exact (Real.exp_pos _).le
  · push Not at hSk
    let X : LabelPair P → (LabelPair P → Bool) → ℝ :=
      fun e ω => if ω e = true then 1 else 0
    have hsumX : ∀ ω, ∑ e ∈ S, X e ω = ((S.filter (fun e => ω e = true)).card : ℝ) := by
      intro ω
      simp [X, Finset.sum_boole]
    have hexpX : ∀ e, expect μ (X e) = p := fun e => by
      dsimp only [X]
      rw [expect_indicator_eq_prob, prob_bernoulli_single]
    have hμ_eq : ∑ e ∈ S, expect μ (X e) = (S.card : ℝ) * p := by
      simp_rw [hexpX, Finset.sum_const, nsmul_eq_mul]
    have hμ_pos : 0 < ∑ e ∈ S, expect μ (X e) := by
      rw [hμ_eq]
      have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hSw_r : 2 * (S.card : ℝ) ≤ (w : ℝ) := by exact_mod_cast hSw
    have hμ_le_k : ∑ e ∈ S, expect μ (X e) ≤ (k : ℝ) := by
      rw [hμ_eq]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hp16 : 16 * p < 1 := by nlinarith
      nlinarith
    have hch := chernoff_upper_tail_ge μ S (fun e => {e}) X
      (fun e _ ω => by dsimp only [X]; split_ifs <;> norm_num)
      (fun e _ ω => by dsimp only [X]; split_ifs <;> norm_num)
      (fun e _ ω₁ ω₂ h => by dsimp only [X]; rw [h e (Finset.mem_singleton_self e)])
      (fun e₁ _ e₂ _ hne => Finset.disjoint_singleton.mpr hne)
      hμ_pos hμ_le_k
    have hcongr : prob μ (fun ω => k ≤ (S.filter (fun e => ω e = true)).card) =
        prob μ (fun ω => (k : ℝ) ≤ ∑ e ∈ S, X e ω) :=
      prob_congr μ fun ω => by rw [hsumX ω]; exact_mod_cast Iff.rfl
    rw [hcongr]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase : Real.exp 1 * (∑ e ∈ S, expect μ (X e)) / (k : ℝ) ≤ Real.exp (-ℓ) := by
      rw [hμ_eq, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      rw [div_le_iff₀ hk_pos]
      have h1 : Real.exp 1 * ((S.card : ℝ) * p) ≤ Real.exp 1 * ((w : ℝ) / 2 * p) := by
        have : 0 ≤ Real.exp 1 * p := by positivity
        nlinarith
      have h2 : 16 * Real.exp 1 * p * ((w : ℝ) / 32) ≤ 16 * Real.exp 1 * p * (k : ℝ) := by
        have : 0 ≤ 16 * Real.exp 1 * p := by positivity
        nlinarith
      linarith
    calc prob μ (fun ω => (k : ℝ) ≤ ∑ e ∈ S, X e ω)
        ≤ (Real.exp 1 * (∑ e ∈ S, expect μ (X e)) / (k : ℝ)) ^ (k : ℝ) := hch
      _ ≤ (Real.exp (-ℓ)) ^ (k : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg k)
      _ = Real.exp (-(k : ℝ) * ℓ) := by rw [← Real.exp_mul]; ring_nf
      _ ≤ Real.exp (-((w : ℝ) * ℓ / 32)) := by
          apply Real.exp_le_exp.mpr
          nlinarith

private noncomputable def palettePairsOf {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (P : ℕ) (U : Finset (Fin n)) (lam : Fin U.card → Fin P) : Finset (LabelPair P) :=
  Finset.univ.filter (fun e : LabelPair P =>
    ∃ i j : Fin U.card, (inducedFin F U).Adj i j ∧ s(lam i, lam j) = e.1)

private noncomputable def paletteBadMap {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (P : ℕ) (U : Finset (Fin n)) (lam : Fin U.card → Fin P) (ω : LabelPair P → Bool) : Prop :=
  ((∑ v ∈ U, F.degree v) + 31) / 32 ≤
    ((palettePairsOf F P U lam).filter (fun e => ω e = true)).card

private def paletteIsExc {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (q P : ℕ) (c : F.ConnectedComponent) (ω : LabelPair P → Bool) : Prop :=
  ∃ U ∈ (compVerts F c).powerset,
    (q + 7) / 8 ≤ U.card ∧ (inducedFin F U).Connected ∧
      ∃ lam : Fin U.card → Fin P, paletteBadMap F P U lam ω

private noncomputable def paletteExcMass {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (q P : ℕ) (ω : LabelPair P → Bool) : ℝ := by
  classical
  exact ∑ c : F.ConnectedComponent,
    if paletteIsExc F q P c ω then ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) else 0

private lemma palette_exc_expect_lt {n q Δ K P : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hq : 128 ≤ q) (hmin : ∀ v : Fin n, q ≤ F.degree v)
    (hmax : ∀ v : Fin n, F.degree v ≤ Δ)
    (hcomp : ∀ c : F.ConnectedComponent, (compVerts F c).card ≤ K)
    (hΔ128 : 128 ≤ Δ) (hP_pos : 0 < P) (heF_r : (0 : ℝ) < (F.edgeSet.ncard : ℝ))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hℓpos : 0 < Real.log (1 / (16 * Real.exp 1 * p)))
    (hlogP : Real.log (P : ℝ) + 2 * Real.log (Δ : ℝ) ≤
      (q : ℝ) * Real.log (1 / (16 * Real.exp 1 * p)) / 64)
    (htail : (K : ℝ) * ∑ u ∈ Finset.Icc ((q + 7) / 8) K,
        Real.exp (-((q : ℝ) * Real.log (1 / (16 * Real.exp 1 * p)) * (u : ℝ) / 64)) < 1 / 1000) :
    expect (bernoulliDist (fun _ : LabelPair P => p) (fun _ => hp0.le) (fun _ => hp1))
      (paletteExcMass F q P) < (F.edgeSet.ncard : ℝ) / 1000 := by
  classical
  set μ := bernoulliDist (fun _ : LabelPair P => p) (fun _ => hp0.le) (fun _ => hp1)
  set ℓ : ℝ := Real.log (1 / (16 * Real.exp 1 * p))
  have hprob_exc : ∀ c : F.ConnectedComponent, prob μ (paletteIsExc F q P c) < 1 / 1000 := by
    intro c
    let uSet := Finset.Icc ((q + 7) / 8) K
    let ConnU : ℕ → Finset (Finset (Fin n)) := fun u =>
      ((compVerts F c).powersetCard u).filter (fun U => (inducedFin F U).Connected)
    have hmono : prob μ (paletteIsExc F q P c) ≤
        prob μ (fun ω => ∃ u ∈ uSet, ∃ U ∈ ConnU u,
          ∃ lam : Fin U.card → Fin P, paletteBadMap F P U lam ω) := by
      refine prob_mono μ fun ω hω => ?_
      rcases hω with ⟨U, hUpow, hUge, hUconn, lam, hbad⟩
      have hUsub : U ⊆ compVerts F c := Finset.mem_powerset.mp hUpow
      have hUK : U.card ≤ K := (Finset.card_le_card hUsub).trans (hcomp c)
      exact ⟨U.card, Finset.mem_Icc.mpr ⟨hUge, hUK⟩, U,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hUsub, rfl⟩, hUconn⟩, lam, hbad⟩
    have hsum_u : prob μ (fun ω => ∃ u ∈ uSet, ∃ U ∈ ConnU u,
        ∃ lam : Fin U.card → Fin P, paletteBadMap F P U lam ω) ≤
        ∑ u ∈ uSet, ∑ U ∈ ConnU u, ∑ lam : Fin U.card → Fin P,
          prob μ (paletteBadMap F P U lam) := by
      calc _ ≤ ∑ u ∈ uSet, prob μ (fun ω => ∃ U ∈ ConnU u,
              ∃ lam : Fin U.card → Fin P, paletteBadMap F P U lam ω) :=
            prob_finset_exists_le μ uSet _
        _ ≤ ∑ u ∈ uSet, ∑ U ∈ ConnU u, prob μ (fun ω => ∃ lam ∈ (Finset.univ :
              Finset (Fin U.card → Fin P)), paletteBadMap F P U lam ω) := by
            refine Finset.sum_le_sum fun u _ => ?_
            exact (prob_mono μ fun ω ⟨U, hU, lam, hb⟩ =>
              ⟨U, hU, lam, Finset.mem_univ _, hb⟩).trans (prob_finset_exists_le μ (ConnU u) _)
        _ ≤ ∑ u ∈ uSet, ∑ U ∈ ConnU u, ∑ lam : Fin U.card → Fin P,
              prob μ (paletteBadMap F P U lam) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun U _ =>
              prob_finset_exists_le μ Finset.univ _
    have hterm_u : ∀ u ∈ uSet,
        ∑ U ∈ ConnU u, ∑ lam : Fin U.card → Fin P, prob μ (paletteBadMap F P U lam) ≤
          (K : ℝ) * Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 64)) := by
      intro u hu
      rcases Finset.mem_Icc.mp hu with ⟨hu_ge, _⟩
      have hu1 : 1 ≤ u := by omega
      have hConnU_card : (ConnU u).card ≤ K * Δ ^ (2 * u) := by
        have hsub_bi : ConnU u ⊆ (compVerts F c).biUnion (fun v₀ =>
            Finset.univ.filter (fun U => U.card = u ∧ v₀ ∈ U ∧ (inducedFin F U).Connected)) := by
          intro U hU
          rcases Finset.mem_filter.mp hU with ⟨hUpc, hUconn⟩
          rcases Finset.mem_powersetCard.mp hUpc with ⟨hUsub, hUcard⟩
          have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
          rcases hUne with ⟨v₀, hv₀⟩
          exact Finset.mem_biUnion.mpr ⟨v₀, hUsub hv₀,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUcard, hv₀, hUconn⟩⟩
        have h4Δ : 4 * Δ ≤ Δ ^ 2 := by nlinarith
        calc (ConnU u).card
            ≤ ((compVerts F c).biUnion (fun v₀ => Finset.univ.filter
                (fun U => U.card = u ∧ v₀ ∈ U ∧ (inducedFin F U).Connected))).card :=
              Finset.card_le_card hsub_bi
          _ ≤ ∑ v₀ ∈ compVerts F c, (Finset.univ.filter
                (fun U => U.card = u ∧ v₀ ∈ U ∧ (inducedFin F U).Connected)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _v₀ ∈ compVerts F c, (4 * Δ) ^ (u - 1) :=
              Finset.sum_le_sum fun v₀ _ => card_connected_finsets_containing_le F Δ hmax v₀ u hu1
          _ = (compVerts F c).card * (4 * Δ) ^ (u - 1) := by simp
          _ ≤ K * (Δ ^ 2) ^ (u - 1) :=
              Nat.mul_le_mul (hcomp c) (Nat.pow_le_pow_left h4Δ (u - 1))
          _ = K * Δ ^ (2 * (u - 1)) := by rw [← pow_mul]
          _ ≤ K * Δ ^ (2 * u) :=
              Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) (by omega))
      have hbad_le : ∀ U ∈ ConnU u, ∀ lam : Fin U.card → Fin P,
          prob μ (paletteBadMap F P U lam) ≤ Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 32)) := by
        intro U hU lam
        have hUcard : U.card = u := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
        let wU : ℕ := ∑ v ∈ U, F.degree v
        have hqu_le : q * u ≤ wU := by
          calc q * u = q * U.card := by rw [hUcard]
            _ = ∑ _v ∈ U, q := by simp [mul_comm]
            _ ≤ ∑ v ∈ U, F.degree v := Finset.sum_le_sum fun v _ => hmin v
        have hwU1 : 1 ≤ wU := by
          have : 128 ≤ q * u := by
            calc 128 = 128 * 1 := by ring
              _ ≤ q * u := Nat.mul_le_mul hq hu1
          omega
        have hPairs_le : 2 * (palettePairsOf F P U lam).card ≤ wU := by
          have hcard_p : (palettePairsOf F P U lam).card ≤ (inducedFin F U).edgeFinset.card := by
            let g : Sym2 (Fin U.card) → Sym2 (Fin P) := Sym2.map lam
            have hsub_im : (palettePairsOf F P U lam).image Subtype.val ⊆
                (inducedFin F U).edgeFinset.image g := by
              intro s hs
              rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
              have he' : ∃ i j : Fin U.card, (inducedFin F U).Adj i j ∧ s(lam i, lam j) = e.1 := by
                dsimp only [palettePairsOf] at he
                exact (Finset.mem_filter.mp he).2
              rcases he' with ⟨i, j, hadj, heq⟩
              exact Finset.mem_image.mpr
                ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hadj, by simpa [g] using heq⟩
            calc (palettePairsOf F P U lam).card
                = ((palettePairsOf F P U lam).image Subtype.val).card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
              _ ≤ ((inducedFin F U).edgeFinset.image g).card := Finset.card_le_card hsub_im
              _ ≤ (inducedFin F U).edgeFinset.card := Finset.card_image_le
          have he_eq : (inducedFin F U).edgeFinset.card = (inducedFin F U).edgeSet.ncard := by
            rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
          have h2e := two_mul_inducedFin_edgeSet_ncard F U
          have hsum_deg : ∑ v ∈ U, (U.filter (F.Adj v)).card ≤ wU := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [SimpleGraph.degree]
            exact Finset.card_le_card fun x hx =>
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hx).2
          omega
        have hch := prob_bernoulli_blue_pairs_le hp0 hp1
          (palettePairsOf F P U lam) hwU1 hPairs_le hℓpos
        have hbm : prob μ (paletteBadMap F P U lam) =
            prob μ (fun ω => (wU + 31) / 32 ≤
              ((palettePairsOf F P U lam).filter (fun e => ω e = true)).card) :=
          le_antisymm (prob_mono μ fun _ h => h) (prob_mono μ fun _ h => h)
        rw [hbm]
        refine hch.trans (Real.exp_le_exp.mpr ?_)
        have hqu_r : (q : ℝ) * (u : ℝ) ≤ (wU : ℝ) := by exact_mod_cast hqu_le
        nlinarith
      have hsum_inner : ∑ U ∈ ConnU u, ∑ lam : Fin U.card → Fin P,
            prob μ (paletteBadMap F P U lam) ≤
          ((ConnU u).card : ℝ) * (P : ℝ) ^ u * Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 32)) := by
        calc ∑ U ∈ ConnU u, ∑ lam : Fin U.card → Fin P, prob μ (paletteBadMap F P U lam)
            ≤ ∑ U ∈ ConnU u, ∑ _lam : Fin U.card → Fin P,
                Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 32)) :=
              Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun lam _ => hbad_le U hU lam
          _ = ∑ U ∈ ConnU u, (P : ℝ) ^ u * Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 32)) := by
              refine Finset.sum_congr rfl fun U hU => ?_
              have hUcard : U.card = u :=
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_fin, hUcard, nsmul_eq_mul, Nat.cast_pow]
          _ = ((ConnU u).card : ℝ) * (P : ℝ) ^ u * Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 32)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hConnU_r : ((ConnU u).card : ℝ) ≤ (K : ℝ) * (Δ : ℝ) ^ (2 * u) := by
        exact_mod_cast hConnU_card
      have hP_r : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
      have hΔ_r : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp_comb : (Δ : ℝ) ^ (2 * u) * (P : ℝ) ^ u *
          Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 32)) ≤
          Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 64)) := by
        have hΔpow : (Δ : ℝ) ^ (2 * u) = Real.exp ((u : ℝ) * (2 * Real.log (Δ : ℝ))) := by
          rw [pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (pow_pos hΔ_r 2), Real.log_pow]
          congr 1; ring
        have hPpow : (P : ℝ) ^ u = Real.exp ((u : ℝ) * Real.log (P : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hP_r, mul_comm]
        rw [hΔpow, hPpow, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
        nlinarith [hlogP]
      calc ∑ U ∈ ConnU u, ∑ lam : Fin U.card → Fin P, prob μ (paletteBadMap F P U lam)
          ≤ ((ConnU u).card : ℝ) * (P : ℝ) ^ u * Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 32)) :=
            hsum_inner
        _ ≤ ((K : ℝ) * (Δ : ℝ) ^ (2 * u)) * (P : ℝ) ^ u *
              Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 32)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hConnU_r (by positivity)) (Real.exp_pos _).le
        _ = (K : ℝ) * ((Δ : ℝ) ^ (2 * u) * (P : ℝ) ^ u *
              Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 32))) := by ring
        _ ≤ (K : ℝ) * Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 64)) :=
            mul_le_mul_of_nonneg_left hexp_comb (Nat.cast_nonneg K)
    calc prob μ (paletteIsExc F q P c)
        ≤ ∑ u ∈ uSet, ∑ U ∈ ConnU u, ∑ lam : Fin U.card → Fin P,
            prob μ (paletteBadMap F P U lam) := hmono.trans hsum_u
      _ ≤ ∑ u ∈ uSet, (K : ℝ) * Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 64)) :=
          Finset.sum_le_sum hterm_u
      _ = (K : ℝ) * ∑ u ∈ uSet, Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 64)) :=
          (Finset.mul_sum _ _ _).symm
      _ < 1 / 1000 := htail
  have hrew_mass : paletteExcMass F q P = fun ω =>
      ∑ c : F.ConnectedComponent,
        if paletteIsExc F q P c ω then ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ)
        else 0 := by
    funext ω; dsimp only [paletteExcMass]
  rw [hrew_mass, expect_sum]
  have hterm : ∀ c : F.ConnectedComponent,
      expect μ (fun ω => if paletteIsExc F q P c ω then
          ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) else 0) =
        ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) *
          prob μ (paletteIsExc F q P c) := by
    intro c
    have hrew : (fun ω => if paletteIsExc F q P c ω then
          ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) else 0) =
        fun ω => ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) *
          (if paletteIsExc F q P c ω then (1 : ℝ) else 0) := by
      funext ω; by_cases h : paletteIsExc F q P c ω <;> simp [h]
    rw [hrew, expect_const_mul, expect_indicator_eq_prob]
  simp_rw [hterm]
  have hsum_e : ∑ c : F.ConnectedComponent,
      ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) = (F.edgeSet.ncard : ℝ) := by
    exact_mod_cast sum_compVerts_edgeSet_ncard F
  have hne_c : ∃ c₀ : F.ConnectedComponent,
      0 < ((inducedFin F (compVerts F c₀)).edgeSet.ncard : ℝ) := by
    by_contra h0
    push Not at h0
    have hsum0 : ∑ c : F.ConnectedComponent,
        ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) = 0 :=
      Finset.sum_eq_zero fun c _ => le_antisymm (h0 c) (Nat.cast_nonneg _)
    linarith
  rcases hne_c with ⟨c₀, hc₀⟩
  calc ∑ c : F.ConnectedComponent,
          ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) * prob μ (paletteIsExc F q P c)
      < ∑ c : F.ConnectedComponent,
          ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) * (1 / 1000) := by
        refine Finset.sum_lt_sum (fun c _ =>
          mul_le_mul_of_nonneg_left (hprob_exc c).le (Nat.cast_nonneg _))
          ⟨c₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hprob_exc c₀) hc₀⟩
    _ = (F.edgeSet.ncard : ℝ) / 1000 := by
        rw [← Finset.sum_mul, hsum_e]; ring

private noncomputable def paletteCopyPairs {u₀ N P : ℕ} (B₀ : SimpleGraph (Fin u₀))
    [DecidableRel B₀.Adj] (J : SimpleGraph (Fin N)) (lab : Fin N → Fin P)
    (ψ : B₀.Copy J) : Finset (LabelPair P) :=
  Finset.univ.filter (fun e : LabelPair P =>
    ∃ a b : Fin u₀, B₀.Adj a b ∧ s(lab (ψ a), lab (ψ b)) = e.1)

private def paletteAllRed {u₀ N P : ℕ} (B₀ : SimpleGraph (Fin u₀)) [DecidableRel B₀.Adj]
    (J : SimpleGraph (Fin N)) (lab : Fin N → Fin P)
    (ψ : B₀.Copy J) (ω : LabelPair P → Bool) : Prop :=
  ∀ e ∈ paletteCopyPairs B₀ J lab ψ, ω e = false

private noncomputable def paletteRedSupport {u₀ N P : ℕ} (B₀ : SimpleGraph (Fin u₀))
    [DecidableRel B₀.Adj] (J : SimpleGraph (Fin N)) [DecidableRel J.Adj] (lab : Fin N → Fin P)
    (ω : LabelPair P → Bool) : Finset (Sym2 (Fin N)) := by
  classical
  exact J.edgeFinset.filter (fun e => ∃ ψ : B₀.Copy J,
    e ∈ B₀.edgeFinset.image (Sym2.map (fun x => ψ x)) ∧ paletteAllRed B₀ J lab ψ ω)

private lemma palette_red_support_expect_lt {n N q K τ D P : ℕ}
    (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (J : SimpleGraph (Fin N)) [DecidableRel J.Adj] (U₀ : Finset (Fin n)) (lab : Fin N → Fin P)
    (hq : 128 ≤ q) (hτ_pos : 0 < τ) (hD2 : 2 ≤ D) (hP2 : 2 ≤ P)
    (hsparse : ∀ U : Finset (Fin n), U.card ≤ K →
      (inducedFin F U).edgeSet.ncard ≤ τ * U.card)
    (hu₀_ge16 : 16 ≤ U₀.card) (hu₀_leK : U₀.card ≤ K)
    (hB₀_conn : (inducedFin F U₀).Connected)
    (hB₀_edges : q * U₀.card ≤ 8 * (inducedFin F U₀).edgeSet.ncard)
    (hJdeg : ∀ w : Fin N, J.degree w ≤ D)
    (hJe_le : (J.edgeFinset.card : ℝ) ≤ (D : ℝ) * (F.edgeSet.ncard : ℝ))
    (heF_r : (0 : ℝ) < (F.edgeSet.ncard : ℝ))
    (hlab_adj : ∀ x y : Fin N, J.Adj x y → lab x ≠ lab y)
    (hlab_rep : ∀ U : Finset (Fin N), 1 ≤ U.card → U.card ≤ K →
      (inducedFin J U).Connected →
      ((U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ lab v' = lab v)).card : ℝ) ≤
        2 * ((q : ℝ) / (256 * (τ : ℝ))) * (U.card : ℝ))
    (hlab_coll : ∀ U : Finset (Fin N), ∀ a b x y : Fin N,
      a ∈ U → b ∈ U → x ∈ U → y ∈ U → J.Adj a b → J.Adj x y →
      s(a, b) ≠ s(x, y) → s(lab a, lab b) = s(lab x, lab y) →
      (∃ a' ∈ U, a' ≠ a ∧ lab a' = lab a) ∧ (∃ b' ∈ U, b' ≠ b ∧ lab b' = lab b))
    (hp0 : 0 < 256 * Real.log (D : ℝ) / (q : ℝ))
    (hp1 : 256 * Real.log (D : ℝ) / (q : ℝ) ≤ 1) :
    expect (bernoulliDist (fun _ : LabelPair P => 256 * Real.log (D : ℝ) / (q : ℝ))
        (fun _ => hp0.le) (fun _ => hp1))
      (fun ω => ((paletteRedSupport (inducedFin F U₀) J lab ω).card : ℝ)) <
      (F.edgeSet.ncard : ℝ) / 1000 := by
  classical
  let u₀ : ℕ := U₀.card
  let B₀ : SimpleGraph (Fin u₀) := inducedFin F U₀
  set ε : ℝ := (q : ℝ) / (256 * (τ : ℝ))
  set p : ℝ := 256 * Real.log (D : ℝ) / (q : ℝ)
  set μ := bernoulliDist (fun _ : LabelPair P => p) (fun _ => hp0.le) (fun _ => hp1)
  have hP_pos : 0 < P := by omega
  have hfin_copies : Finite (B₀.Copy J) :=
    Finite.of_injective (fun ψ : B₀.Copy J => (ψ : Fin u₀ → Fin N))
      (fun _ _ h => SimpleGraph.Copy.ext (congrFun h))
  let allCopies : Finset (B₀.Copy J) := (Set.toFinite (Set.univ : Set (B₀.Copy J))).toFinset
  have hCopyPairs_ge : ∀ ψ : B₀.Copy J,
      ((q : ℝ) * (u₀ : ℝ)) / 32 ≤ ((paletteCopyPairs B₀ J lab ψ).card : ℝ) := by
    intro ψ
    let Uψ : Finset (Fin N) := Finset.univ.image (fun i : Fin u₀ => ψ i)
    have hUψ_card : Uψ.card = u₀ := by
      have hinj : Function.Injective (fun i : Fin u₀ => ψ i) := fun _ _ h => ψ.injective h
      dsimp only [Uψ]
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
    have hUψ_conn : (inducedFin J Uψ).Connected := by
      have : Nonempty (Fin Uψ.card) := ⟨⟨0, by omega⟩⟩
      let h := Uψ.orderEmbOfFin rfl
      refine SimpleGraph.Connected.mk fun a b => ?_
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem Uψ rfl a) with ⟨a', _, ha'⟩
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem Uψ rfl b) with ⟨b', _, hb'⟩
      rcases hB₀_conn a' b' with ⟨p⟩
      suffices hwalk : ∀ {x y : Fin u₀} (q : B₀.Walk x y) (u' v' : Fin Uψ.card),
          h u' = ψ x → h v' = ψ y → (inducedFin J Uψ).Reachable u' v' by
        exact hwalk p a b ha'.symm hb'.symm
      intro x y q
      induction q with
      | nil =>
        intro u' v' hu' hv'
        have : u' = v' := h.injective (hu'.trans hv'.symm)
        subst this
        exact SimpleGraph.Reachable.refl u'
      | @cons x z y hxz q' ih =>
        intro u' v' hu' hv'
        have hz_mem : ψ z ∈ Uψ := Finset.mem_image_of_mem ψ (Finset.mem_univ z)
        rcases (Finset.range_orderEmbOfFin Uψ rfl ▸ hz_mem : ψ z ∈ Set.range h) with ⟨z', hz'⟩
        have hadj : (inducedFin J Uψ).Adj u' z' := by
          change J.Adj (h u') (h z')
          rw [hu', hz']
          exact ψ.toHom.map_rel hxz
        exact (SimpleGraph.Adj.reachable hadj).trans (ih z' v' hz' hv')
    have hrep_Uψ := hlab_rep Uψ (by omega) (by omega) hUψ_conn
    let gU := U₀.orderEmbOfFin rfl
    let invU : ∀ v : Fin n, v ∈ U₀ → Fin u₀ := fun v hv =>
      Classical.choose (Finset.range_orderEmbOfFin U₀ rfl ▸ hv : v ∈ Set.range gU)
    have hinvU : ∀ (v : Fin n) (hv : v ∈ U₀), gU (invU v hv) = v := fun v hv =>
      Classical.choose_spec (Finset.range_orderEmbOfFin U₀ rfl ▸ hv : v ∈ Set.range gU)
    have hinvU_gU : ∀ (i : Fin u₀) (hi : gU i ∈ U₀), invU (gU i) hi = i :=
      fun i hi => gU.injective (hinvU (gU i) hi)
    let fψ : Fin n → Fin N := fun v =>
      if h : v ∈ U₀ then ψ (invU v h) else ψ ⟨0, by omega⟩
    have hfψ_val : ∀ i : Fin u₀, fψ (gU i) = ψ i := by
      intro i
      have hmem : gU i ∈ U₀ := Finset.orderEmbOfFin_mem U₀ rfl i
      dsimp only [fψ]
      rw [dite_eq_left hmem, hinvU_gU i hmem]
    let lab' : Fin n → Fin P := fun v => lab (fψ v)
    have hlab'_val : ∀ i : Fin u₀, lab' (gU i) = lab (ψ i) := fun i => by
      dsimp only [lab']; rw [hfψ_val i]
    have hrep_U₀ : ((U₀.filter (fun v => ∃ v' ∈ U₀, v' ≠ v ∧ lab' v' = lab' v)).card : ℝ) ≤
        2 * ε * (U₀.card : ℝ) := by
      have hbij : (U₀.filter (fun v => ∃ v' ∈ U₀, v' ≠ v ∧ lab' v' = lab' v)).card ≤
          (Uψ.filter (fun w => ∃ w' ∈ Uψ, w' ≠ w ∧ lab w' = lab w)).card := by
        refine Finset.card_le_card_of_injOn fψ ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvU, v', hv'U, hne, hleq⟩
          rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ hvU : v ∈ Set.range gU) with ⟨i, rfl⟩
          rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ hv'U : v' ∈ Set.range gU) with ⟨j, rfl⟩
          have hij : j ≠ i := fun h => hne (by rw [h])
          rw [hfψ_val i]
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ψ (Finset.mem_univ i),
            ψ j, Finset.mem_image_of_mem ψ (Finset.mem_univ j),
            fun heq => hij (ψ.injective heq), ?_⟩
          rw [← hlab'_val j, ← hlab'_val i]
          exact hleq
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 : v₁ ∈ U₀ := (Finset.mem_filter.mp hv₁).1
          have h2 : v₂ ∈ U₀ := (Finset.mem_filter.mp hv₂).1
          rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ h1 : v₁ ∈ Set.range gU) with ⟨i₁, rfl⟩
          rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ h2 : v₂ ∈ Set.range gU) with ⟨i₂, rfl⟩
          rw [hfψ_val i₁, hfψ_val i₂] at heq
          rw [ψ.injective heq]
      have h1 : ((U₀.filter (fun v => ∃ v' ∈ U₀, v' ≠ v ∧ lab' v' = lab' v)).card : ℝ) ≤
          ((Uψ.filter (fun w => ∃ w' ∈ Uψ, w' ≠ w ∧ lab w' = lab w)).card : ℝ) := by
        exact_mod_cast hbij
      rw [hUψ_card] at hrep_Uψ
      exact h1.trans hrep_Uψ
    have hge := card_distinct_label_pairs_ge F F le_rfl hsparse U₀ hu₀_leK lab'
      (fun u v hu hv huv => by
        rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ hu : u ∈ Set.range gU) with ⟨i, rfl⟩
        rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ hv : v ∈ Set.range gU) with ⟨j, rfl⟩
        rw [hlab'_val i, hlab'_val j]
        exact hlab_adj _ _ (ψ.toHom.map_rel huv))
      hrep_U₀
      (fun a b x y ha hb hx hy hab hxy hne hleq => by
        rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ ha : a ∈ Set.range gU) with ⟨ia, rfl⟩
        rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ hb : b ∈ Set.range gU) with ⟨ib, rfl⟩
        rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ hx : x ∈ Set.range gU) with ⟨ix, rfl⟩
        rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ hy : y ∈ Set.range gU) with ⟨iy, rfl⟩
        have hneψ : s(ψ ia, ψ ib) ≠ s(ψ ix, ψ iy) := by
          intro h
          apply hne
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [ψ.injective h1, ψ.injective h2]
          · rw [ψ.injective h1, ψ.injective h2, Sym2.eq_swap]
        rw [hlab'_val ia, hlab'_val ib, hlab'_val ix, hlab'_val iy] at hleq
        rcases hlab_coll Uψ (ψ ia) (ψ ib) (ψ ix) (ψ iy)
          (Finset.mem_image_of_mem ψ (Finset.mem_univ _))
          (Finset.mem_image_of_mem ψ (Finset.mem_univ _))
          (Finset.mem_image_of_mem ψ (Finset.mem_univ _))
          (Finset.mem_image_of_mem ψ (Finset.mem_univ _))
          (ψ.toHom.map_rel hab) (ψ.toHom.map_rel hxy) hneψ hleq with
          ⟨⟨wa, hwaU, hwa_ne, hwa_eq⟩, ⟨wb, hwbU, hwb_ne, hwb_eq⟩⟩
        rcases Finset.mem_image.mp hwaU with ⟨ja, _, rfl⟩
        rcases Finset.mem_image.mp hwbU with ⟨jb, _, rfl⟩
        refine ⟨⟨gU ja, Finset.orderEmbOfFin_mem U₀ rfl ja,
            fun heq => hwa_ne (by rw [gU.injective heq]),
            by rw [hlab'_val ja, hlab'_val ia]; exact hwa_eq⟩,
          ⟨gU jb, Finset.orderEmbOfFin_mem U₀ rfl jb,
            fun heq => hwb_ne (by rw [gU.injective heq]),
            by rw [hlab'_val jb, hlab'_val ib]; exact hwb_eq⟩⟩)
    have hsub_cp : (((F.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U₀)).image
        (Sym2.map lab')).filter (fun s => ¬s.IsDiag)).card ≤
        (paletteCopyPairs B₀ J lab ψ).card := by
      let dummyLP : LabelPair P :=
        ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
      refine Finset.card_le_card_of_injOn
        (fun s => if h : ¬s.IsDiag then ⟨s, h⟩ else dummyLP) ?_ ?_
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsim, hnd⟩
        rcases Finset.mem_image.mp hsim with ⟨e, he, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨heF, hallU⟩
        rw [SimpleGraph.mem_edgeFinset] at heF
        induction e using Sym2.ind with
        | _ u v =>
          rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ hallU u (Sym2.mem_mk_left u v) :
            u ∈ Set.range gU) with ⟨i, rfl⟩
          rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ hallU v (Sym2.mem_mk_right (gU i) v) :
            v ∈ Set.range gU) with ⟨j, rfl⟩
          dsimp only [paletteCopyPairs]
          rw [dite_eq_left hnd]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, heF, ?_⟩
          dsimp only
          rw [Sym2.map_mk]
          exact congrArg₂ (fun x y => s(x, y)) (hlab'_val i).symm (hlab'_val j).symm
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 : ¬s₁.IsDiag := (Finset.mem_filter.mp hs₁).2
        have h2 : ¬s₂.IsDiag := (Finset.mem_filter.mp hs₂).2
        dsimp only at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        exact congrArg Subtype.val heq
    have hsub_r : ((((F.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U₀)).image
        (Sym2.map lab')).filter (fun s => ¬s.IsDiag)).card : ℝ) ≤
        ((paletteCopyPairs B₀ J lab ψ).card : ℝ) := by exact_mod_cast hsub_cp
    have hB₀_r : (q : ℝ) * (u₀ : ℝ) ≤ 8 * (B₀.edgeSet.ncard : ℝ) := by exact_mod_cast hB₀_edges
    have h2τε : 2 * (τ : ℝ) * ε * (U₀.card : ℝ) = (q : ℝ) * (u₀ : ℝ) / 128 := by
      dsimp only [ε, u₀]
      have hτr : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ_pos).ne'
      field_simp [hτr]
      ring
    linarith
  have hprob_red : ∀ ψ : B₀.Copy J, prob μ (paletteAllRed B₀ J lab ψ) ≤
      (((D : ℝ) ^ (8 * u₀))⁻¹) := by
    intro ψ
    have heq_ar : prob μ (paletteAllRed B₀ J lab ψ) =
        prob μ (fun ω => ∀ e ∈ paletteCopyPairs B₀ J lab ψ, ω e = false) :=
      le_antisymm (prob_mono μ fun _ h => h) (prob_mono μ fun _ h => h)
    rw [heq_ar, prob_bernoulli_all_false, Finset.prod_const]
    have h1mp : 1 - p ≤ Real.exp (-p) := one_sub_le_exp_neg p
    have h1mp_nn : 0 ≤ 1 - p := by linarith
    calc (1 - p) ^ (paletteCopyPairs B₀ J lab ψ).card
        ≤ (Real.exp (-p)) ^ (paletteCopyPairs B₀ J lab ψ).card :=
          pow_le_pow_left₀ h1mp_nn h1mp _
      _ = Real.exp (-p * ((paletteCopyPairs B₀ J lab ψ).card : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_comm]
      _ ≤ Real.exp (-p * (((q : ℝ) * (u₀ : ℝ)) / 32)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hCopyPairs_ge ψ) (by linarith [hp0]))
      _ = (((D : ℝ) ^ (8 * u₀))⁻¹) := by
          have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
          have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
          have hexp_eq : -p * (((q : ℝ) * (u₀ : ℝ)) / 32) =
              -(((8 * u₀ : ℕ) : ℝ) * Real.log (D : ℝ)) := by
            dsimp only [p]
            push_cast
            field_simp [hq_ne]
            ring
          rw [hexp_eq, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hD_pos]
  let copiesWithEdge : Sym2 (Fin N) → Finset (B₀.Copy J) := fun e =>
    allCopies.filter (fun ψ : B₀.Copy J => e ∈ B₀.edgeFinset.image (Sym2.map (fun x => ψ x)))
  have hpt : ∀ ω, ((paletteRedSupport B₀ J lab ω).card : ℝ) ≤
      ∑ e ∈ J.edgeFinset, ∑ ψ ∈ copiesWithEdge e,
        if paletteAllRed B₀ J lab ψ ω then (1 : ℝ) else 0 := by
    intro ω
    dsimp only [paletteRedSupport]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with h
    · rcases h with ⟨ψ, heψ, hred⟩
      have hmem : ψ ∈ copiesWithEdge e :=
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), heψ⟩
      have hsingle := Finset.single_le_sum
        (f := fun ψ => if paletteAllRed B₀ J lab ψ ω then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hmem
      simpa [hred] using hsingle
    · rw [Nat.cast_zero]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hcopies_e : ∀ e ∈ J.edgeFinset, (copiesWithEdge e).card ≤ u₀ ^ 2 * D ^ (u₀ - 2) := by
    intro e _
    induction e using Sym2.ind with
    | _ x₀ y₀ =>
      let copiesMap : Sym2 (Fin u₀) → Finset (B₀.Copy J) := fun e₀ =>
        allCopies.filter (fun ψ : B₀.Copy J => Sym2.map (fun x => ψ x) e₀ = s(x₀, y₀))
      have hsub : copiesWithEdge s(x₀, y₀) ⊆ B₀.edgeFinset.biUnion copiesMap := by
        intro ψ hψ
        rcases Finset.mem_filter.mp hψ with ⟨hψA, him⟩
        rcases Finset.mem_image.mp him with ⟨e₀, he₀, heq⟩
        exact Finset.mem_biUnion.mpr ⟨e₀, he₀, Finset.mem_filter.mpr ⟨hψA, heq⟩⟩
      have hfib : ∀ e₀ ∈ B₀.edgeFinset, (copiesMap e₀).card ≤ 2 * D ^ (u₀ - 2) := by
        intro e₀ he₀
        rw [SimpleGraph.mem_edgeFinset] at he₀
        induction e₀ using Sym2.ind with
        | _ a b =>
          have hinj : Function.Injective (fun ψ : { ψ : B₀.Copy J // ψ ∈ copiesMap s(a, b) } =>
              (⟨ψ.1, by simpa only [copiesMap, Sym2.map_mk] using (Finset.mem_filter.mp ψ.2).2⟩ :
                { ψ : B₀.Copy J // s(ψ a, ψ b) = s(x₀, y₀) })) := by
            intro ψ₁ ψ₂ h
            exact Subtype.ext
              (congrArg (fun x : { ψ : B₀.Copy J // s(ψ a, ψ b) = s(x₀, y₀) } => x.1) h)
          calc (copiesMap s(a, b)).card
              = Nat.card { ψ : B₀.Copy J // ψ ∈ copiesMap s(a, b) } := by
                rw [Nat.card_eq_fintype_card, Fintype.card_coe]
            _ ≤ Nat.card { ψ : B₀.Copy J // s(ψ a, ψ b) = s(x₀, y₀) } :=
                Nat.card_le_card_of_injective _ hinj
            _ ≤ 2 * D ^ (u₀ - 2) :=
                card_copy_fixing_sym2_edge_le B₀ J hB₀_conn D hJdeg a b he₀ x₀ y₀
      have h2eB : 2 * B₀.edgeFinset.card ≤ u₀ ^ 2 := by
        have hnc : B₀.edgeFinset.card = B₀.edgeSet.ncard := by
          rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        rw [hnc, two_mul_edgeSet_ncard_eq_sum_degree]
        calc ∑ v : Fin u₀, B₀.degree v
            ≤ ∑ _v : Fin u₀, u₀ := Finset.sum_le_sum fun v _ => by
              rw [SimpleGraph.degree]
              exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin u₀)
          _ = u₀ ^ 2 := by simp [sq]
      calc (copiesWithEdge s(x₀, y₀)).card
          ≤ (B₀.edgeFinset.biUnion copiesMap).card := Finset.card_le_card hsub
        _ ≤ ∑ e₀ ∈ B₀.edgeFinset, (copiesMap e₀).card := Finset.card_biUnion_le
        _ ≤ ∑ _e₀ ∈ B₀.edgeFinset, (2 * D ^ (u₀ - 2)) := Finset.sum_le_sum hfib
        _ = (2 * B₀.edgeFinset.card) * D ^ (u₀ - 2) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ u₀ ^ 2 * D ^ (u₀ - 2) := Nat.mul_le_mul_right _ h2eB
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfactor : (D : ℝ) * ((u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2) * (((D : ℝ) ^ (8 * u₀))⁻¹)) <
      1 / 1000 := by
    have hu₀_le_2pow : (u₀ : ℝ) ≤ (2 : ℝ) ^ u₀ := by
      have hnat : u₀ < 2 ^ u₀ := Nat.lt_two_pow_self
      exact_mod_cast hnat.le
    have hu₀_sq : (u₀ : ℝ) ^ 2 ≤ (D : ℝ) ^ (2 * u₀) := by
      calc (u₀ : ℝ) ^ 2 ≤ ((2 : ℝ) ^ u₀) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hu₀_le_2pow 2
        _ = (2 : ℝ) ^ (2 * u₀) := by rw [← pow_mul, mul_comm]
        _ ≤ (D : ℝ) ^ (2 * u₀) := pow_le_pow_left₀ (by norm_num) (Nat.cast_le.mpr hD2) _
    have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by
      have : (2 : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hD2
      linarith
    have hnum : (D : ℝ) * ((u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2)) ≤ (D : ℝ) ^ (3 * u₀) := by
      have h1 : (D : ℝ) ^ (u₀ - 2) * (D : ℝ) = (D : ℝ) ^ (u₀ - 1) := by
        rw [← pow_succ]; congr 1; omega
      calc (D : ℝ) * ((u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2))
          = (u₀ : ℝ) ^ 2 * ((D : ℝ) ^ (u₀ - 2) * (D : ℝ)) := by ring
        _ = (u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 1) := by rw [h1]
        _ ≤ (D : ℝ) ^ (2 * u₀) * (D : ℝ) ^ u₀ :=
            mul_le_mul hu₀_sq (pow_le_pow_right₀ hD_ge1 (by omega))
              (by positivity) (by positivity)
        _ = (D : ℝ) ^ (3 * u₀) := by rw [← pow_add]; congr 1; omega
    have hratio : (D : ℝ) ^ (3 * u₀) * (((D : ℝ) ^ (8 * u₀))⁻¹) =
        (((D : ℝ) ^ (5 * u₀))⁻¹) := by
      have h8 : 8 * u₀ = 3 * u₀ + 5 * u₀ := by omega
      rw [h8, pow_add, mul_inv]
      field_simp [hD_pos.ne']
    have hD5 : (1000 : ℝ) < (D : ℝ) ^ (5 * u₀) := by
      have h2_10 : (1000 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
      calc (1000 : ℝ) < (2 : ℝ) ^ 10 := h2_10
        _ ≤ (2 : ℝ) ^ (5 * u₀) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (D : ℝ) ^ (5 * u₀) := pow_le_pow_left₀ (by norm_num) (Nat.cast_le.mpr hD2) _
    calc (D : ℝ) * ((u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2) * (((D : ℝ) ^ (8 * u₀))⁻¹))
        = ((D : ℝ) * ((u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2))) * (((D : ℝ) ^ (8 * u₀))⁻¹) := by ring
      _ ≤ (D : ℝ) ^ (3 * u₀) * (((D : ℝ) ^ (8 * u₀))⁻¹) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (((D : ℝ) ^ (5 * u₀))⁻¹) := hratio
      _ < 1 / 1000 := by
          rw [one_div, inv_lt_inv₀ (pow_pos hD_pos _) (by norm_num)]
          exact hD5
  calc expect μ (fun ω => ((paletteRedSupport B₀ J lab ω).card : ℝ))
      ≤ expect μ (fun ω => ∑ e ∈ J.edgeFinset,
          ∑ ψ ∈ copiesWithEdge e,
            if paletteAllRed B₀ J lab ψ ω then (1 : ℝ) else 0) := expect_mono μ hpt
    _ = ∑ e ∈ J.edgeFinset, ∑ ψ ∈ copiesWithEdge e,
          prob μ (paletteAllRed B₀ J lab ψ) := by
        rw [expect_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [expect_sum]
        exact Finset.sum_congr rfl fun ψ _ => expect_indicator_eq_prob μ _
    _ ≤ ∑ e ∈ J.edgeFinset, ((u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2) * (((D : ℝ) ^ (8 * u₀))⁻¹)) := by
        refine Finset.sum_le_sum fun e he => ?_
        calc ∑ ψ ∈ copiesWithEdge e, prob μ (paletteAllRed B₀ J lab ψ)
            ≤ ∑ _ψ ∈ copiesWithEdge e, (((D : ℝ) ^ (8 * u₀))⁻¹) :=
              Finset.sum_le_sum fun ψ _ => hprob_red ψ
          _ = ((copiesWithEdge e).card : ℝ) * (((D : ℝ) ^ (8 * u₀))⁻¹) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2)) * (((D : ℝ) ^ (8 * u₀))⁻¹) := by
              have hc : ((copiesWithEdge e).card : ℝ) ≤
                  (u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2) := by exact_mod_cast hcopies_e e he
              exact mul_le_mul_of_nonneg_right hc (by positivity)
          _ = (u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2) * (((D : ℝ) ^ (8 * u₀))⁻¹) := by ring
    _ = (J.edgeFinset.card : ℝ) *
          ((u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2) * (((D : ℝ) ^ (8 * u₀))⁻¹)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((D : ℝ) * (F.edgeSet.ncard : ℝ)) *
          ((u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2) * (((D : ℝ) ^ (8 * u₀))⁻¹)) :=
        mul_le_mul_of_nonneg_right hJe_le (by positivity)
    _ = (F.edgeSet.ncard : ℝ) *
          ((D : ℝ) * ((u₀ : ℝ) ^ 2 * (D : ℝ) ^ (u₀ - 2) * (((D : ℝ) ^ (8 * u₀))⁻¹))) := by ring
    _ < (F.edgeSet.ncard : ℝ) * (1 / 1000) := mul_lt_mul_of_pos_left hfactor heF_r
    _ = (F.edgeSet.ncard : ℝ) / 1000 := by ring

/-- Lemma 4.3 (The palette obstruction):
If `F` has minimum degree `q ≥ 128`, maximum degree `≤ Δ`, component orders `≤ K`, every set
of at most `K` vertices spans at most `τ |U|` edges (`τ ≥ q / 2`), and the palette-size and
tail-sum inequalities hold for `Λ ≥ 1`, then `sizeRamsey F F > Λ * e(F)`. -/
theorem palette_obstruction {n q Δ K τ : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hn : 0 < n) (hq : 128 ≤ q) (hmin : ∀ v : Fin n, q ≤ F.degree v)
    (hmax : ∀ v : Fin n, F.degree v ≤ Δ)
    (hcomp : ∀ c : F.ConnectedComponent, (compVerts F c).card ≤ K)
    (hτ : q ≤ 2 * τ)
    (hsparse : ∀ U : Finset (Fin n), U.card ≤ K →
      (inducedFin F U).edgeSet.ncard ≤ τ * U.card)
    {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hℓpos : 0 < Real.log (1 / (16 * Real.exp 1 *
      (256 * Real.log (Nat.ceil (128 * Λ * (Δ : ℝ)) : ℝ) / (q : ℝ)))))
    (hlogP : Real.log (((Nat.ceil (128 * Λ * (Δ : ℝ)) ^ 2 + 1) *
        Nat.ceil ((K : ℝ) * ((Nat.ceil (128 * Λ * (Δ : ℝ)) : ℝ) + 1) ^
          (12 / ((q : ℝ) / (256 * (τ : ℝ))))) : ℕ) : ℝ) +
        2 * Real.log (Δ : ℝ) ≤
      (q : ℝ) * Real.log (1 / (16 * Real.exp 1 *
        (256 * Real.log (Nat.ceil (128 * Λ * (Δ : ℝ)) : ℝ) / (q : ℝ)))) / 64)
    (htail : (K : ℝ) * ∑ u ∈ Finset.Icc ((q + 7) / 8) K,
        Real.exp (-((q : ℝ) * Real.log (1 / (16 * Real.exp 1 *
          (256 * Real.log (Nat.ceil (128 * Λ * (Δ : ℝ)) : ℝ) / (q : ℝ)))) *
          (u : ℝ) / 64)) < 1 / 1000) :
    Λ * (F.edgeSet.ncard : ℝ) < (sizeRamsey F F : ℝ) := by
  classical
  set D : ℕ := Nat.ceil (128 * Λ * (Δ : ℝ))
  set ε : ℝ := (q : ℝ) / (256 * (τ : ℝ))
  set p : ℝ := 256 * Real.log (D : ℝ) / (q : ℝ)
  set P₀ : ℕ := Nat.ceil ((K : ℝ) * ((D : ℝ) + 1) ^ (12 / ε))
  set P : ℕ := (D ^ 2 + 1) * P₀
  set ℓ : ℝ := Real.log (1 / (16 * Real.exp 1 * p))
  have hv₀ : Fin n := ⟨0, hn⟩
  have hqΔ : q ≤ Δ := (hmin hv₀).trans (hmax hv₀)
  have hΔ128 : 128 ≤ Δ := hq.trans hqΔ
  have hK_ge_q : q + 1 ≤ K := by
    let c₀ := F.connectedComponentMk hv₀
    have hsub : insert hv₀ (F.neighborFinset hv₀) ⊆ compVerts F c₀ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hw_eq | hnbr
      · rw [hw_eq]
        exact (mem_compVerts F c₀ hv₀).mpr rfl
      · exact compVerts_closed F c₀ ((mem_compVerts F c₀ hv₀).mpr rfl)
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hnbr)
    have hnotmem : hv₀ ∉ F.neighborFinset hv₀ := by
      rw [SimpleGraph.mem_neighborFinset]
      exact F.loopless.irrefl hv₀
    calc q + 1 ≤ F.degree hv₀ + 1 := Nat.add_le_add_right (hmin hv₀) 1
      _ = (insert hv₀ (F.neighborFinset hv₀)).card := by
          rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ (compVerts F c₀).card := Finset.card_le_card hsub
      _ ≤ K := hcomp c₀
  have hK1 : 1 ≤ K := by omega
  have hD_ge_real : 128 * Λ * (Δ : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
  have hD2 : 2 ≤ D := by
    have hΔr : (128 : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr hΔ128
    have : (16384 : ℝ) ≤ (D : ℝ) := by nlinarith
    have : (2 : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast this
  have hD_ge_Λ : Λ ≤ (D : ℝ) := by
    have hΔr : (128 : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr hΔ128
    nlinarith
  have hτ_pos : 0 < τ := by omega
  have hε0 : 0 < ε := by
    dsimp only [ε]
    have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ_pos
    positivity
  have hε1 : ε < 1 := by
    dsimp only [ε]
    rw [div_lt_one (by have : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ_pos; positivity)]
    have hqτ : (q : ℝ) ≤ 2 * (τ : ℝ) := by exact_mod_cast hτ
    have : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ_pos
    linarith
  have hP_pos : 0 < P := by
    have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    have hpow : (0 : ℝ) < ((D : ℝ) + 1) ^ (12 / ε) := Real.rpow_pos_of_pos hD1_pos _
    have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP₀_pos : 0 < P₀ := by
      have : (0 : ℝ) < (P₀ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
      exact_mod_cast this
    dsimp only [P]
    exact Nat.mul_pos (Nat.succ_pos _) hP₀_pos
  have hp0 : 0 < p := by
    dsimp only [p]
    have hD_gt1 : (1 : ℝ) < (D : ℝ) := by
      have : (2 : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hD2
      linarith
    have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD_gt1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hp1 : p ≤ 1 := by
    have hgt : 1 < 1 / (16 * Real.exp 1 * p) := by
      have := Real.exp_lt_exp.mpr hℓpos
      rw [Real.exp_zero, Real.exp_log (by positivity)] at this
      exact this
    have hlt : 16 * Real.exp 1 * p < 1 := (one_lt_div (by positivity)).mp hgt
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  have heF_pos : 0 < F.edgeSet.ncard := by
    have := minDeg_mul_card_le_two_mul_edges F hmin
    have hmul : 128 ≤ q * n := by
      calc 128 = 128 * 1 := by ring
        _ ≤ q * n := Nat.mul_le_mul hq hn
    omega
  have heF_r : (0 : ℝ) < (F.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr heF_pos
  rw [sizeRamsey_gt_iff]
  intro N H hH_le
  -- Step 1: Delete host vertices of degree > D to obtain J ≤ H with max degree ≤ D.
  let Bhi : Finset (Fin N) := Finset.univ.filter (fun w => D < H.degree w)
  let J : SimpleGraph (Fin N) :=
    { Adj := fun x y => H.Adj x y ∧ x ∉ Bhi ∧ y ∉ Bhi
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
  have hJH : J ≤ H := fun _ _ h => h.1
  have hJdeg : ∀ w : Fin N, J.degree w ≤ D := by
    intro w
    by_cases hw : w ∈ Bhi
    · have h0 : J.degree w = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        exact hu.2.1 hw
      omega
    · have hleD : H.degree w ≤ D := by
        have := Finset.mem_filter.not.mp hw
        simp only [Finset.mem_univ, true_and, not_lt] at this
        exact this
      have hJleH : J.degree w ≤ H.degree w := Finset.card_le_card fun u hu => by
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        exact hu.1
      omega
  have hBhi_card : (Bhi.card : ℝ) ≤ (F.edgeSet.ncard : ℝ) / (64 * (Δ : ℝ)) := by
    have hsum : D * Bhi.card ≤ 2 * H.edgeSet.ncard := by
      rw [two_mul_edgeSet_ncard_eq_sum_degree]
      calc D * Bhi.card = ∑ _w ∈ Bhi, D := by simp [mul_comm]
        _ ≤ ∑ w ∈ Bhi, H.degree w := Finset.sum_le_sum fun w hw => by
            have := (Finset.mem_filter.mp hw).2
            omega
        _ ≤ ∑ w : Fin N, H.degree w :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hsum_r : (D : ℝ) * (Bhi.card : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hsum
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ (by positivity)]
    have h1 : 128 * Λ * (Δ : ℝ) * (Bhi.card : ℝ) ≤ (D : ℝ) * (Bhi.card : ℝ) :=
      mul_le_mul_of_nonneg_right hD_ge_real (Nat.cast_nonneg _)
    have h2 : 2 * (H.edgeSet.ncard : ℝ) ≤ 2 * (Λ * (F.edgeSet.ncard : ℝ)) := by linarith
    have h3 : Λ * ((Bhi.card : ℝ) * (64 * (Δ : ℝ))) ≤ Λ * (F.edgeSet.ncard : ℝ) := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hcopy_hi_loss : ∀ φ : F.Copy H,
      ((F.edgeFinset.filter (fun e => ¬Sym2.map φ e ∈ J.edgeFinset)).card : ℝ) ≤
        (F.edgeSet.ncard : ℝ) / 64 := by
    intro φ
    let BadV : Finset (Fin n) := Finset.univ.filter (fun v => φ v ∈ Bhi)
    have hBadV_le : BadV.card ≤ Bhi.card := by
      refine Finset.card_le_card_of_injOn φ (fun v hv => (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h => φ.injective h)
    have hsub : F.edgeFinset.filter (fun e => ¬Sym2.map φ e ∈ J.edgeFinset) ⊆
        BadV.biUnion (fun v => F.incidenceFinset v) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heF, hnotJ⟩
      rw [SimpleGraph.mem_edgeFinset] at heF
      induction e using Sym2.ind with
      | _ u v =>
        have hHadj : H.Adj (φ u) (φ v) := φ.toHom.map_rel heF
        have hnotJ' : ¬J.Adj (φ u) (φ v) := by
          intro hJadj
          apply hnotJ
          rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset]
          exact hJadj
        have hor : φ u ∈ Bhi ∨ φ v ∈ Bhi := by
          by_contra hneither
          push Not at hneither
          exact hnotJ' ⟨hHadj, hneither.1, hneither.2⟩
        rcases hor with hu | hv
        · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            SimpleGraph.mem_incidenceFinset.mpr ⟨heF, Sym2.mem_mk_left u v⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
            SimpleGraph.mem_incidenceFinset.mpr ⟨heF, Sym2.mem_mk_right u v⟩⟩
    have hcard_le : (F.edgeFinset.filter (fun e => ¬Sym2.map φ e ∈ J.edgeFinset)).card ≤
        Bhi.card * Δ := by
      calc _ ≤ (BadV.biUnion (fun v => F.incidenceFinset v)).card := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ BadV, (F.incidenceFinset v).card := Finset.card_biUnion_le
        _ = ∑ v ∈ BadV, F.degree v :=
            Finset.sum_congr rfl fun v _ => SimpleGraph.card_incidenceFinset_eq_degree _ _
        _ ≤ ∑ _v ∈ BadV, Δ := Finset.sum_le_sum fun v _ => hmax v
        _ = BadV.card * Δ := by simp
        _ ≤ Bhi.card * Δ := Nat.mul_le_mul_right Δ hBadV_le
    have hcard_r : ((F.edgeFinset.filter (fun e => ¬Sym2.map φ e ∈ J.edgeFinset)).card : ℝ) ≤
        (Bhi.card : ℝ) * (Δ : ℝ) := by exact_mod_cast hcard_le
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    calc _ ≤ (Bhi.card : ℝ) * (Δ : ℝ) := hcard_r
      _ ≤ ((F.edgeSet.ncard : ℝ) / (64 * (Δ : ℝ))) * (Δ : ℝ) :=
          mul_le_mul_of_nonneg_right hBhi_card hΔpos.le
      _ = (F.edgeSet.ncard : ℝ) / 64 := by field_simp [hΔpos.ne']
  -- Step 2: Apply Lemma 4.2 to J.
  rcases exists_sparse_repeat_labeling J hJdeg hD2 hK1 hε0 hε1 with
    ⟨lab, hlab_adj, hlab_rep, hlab_coll⟩
  -- Step 3: Random Bernoulli(p) coloring of unordered distinct label pairs.
  let μ := bernoulliDist (fun _ : LabelPair P => p) (fun _ => hp0.le) (fun _ => hp1)
  -- Step 4: Exceptional components (blue bad events).
  let PairsOf := palettePairsOf F P
  let BadMap := paletteBadMap F P
  let IsExc := paletteIsExc F q P
  let ExcMass := paletteExcMass F q P
  have hexp_exc : expect μ ExcMass < (F.edgeSet.ncard : ℝ) / 1000 :=
    palette_exc_expect_lt F hq hmin hmax hcomp hΔ128 hP_pos heF_r hp0 hp1 hℓpos hlogP htail
  -- Step 5: Pick one dense connected ball B₀ in component c₀ and bound red-copy support.
  let c₀ : F.ConnectedComponent := F.connectedComponentMk hv₀
  let F₀ : SimpleGraph (Fin (compVerts F c₀).card) := inducedFin F (compVerts F c₀)
  have hF₀_n : 0 < (compVerts F c₀).card := Finset.card_pos.mpr (compVerts_nonempty F c₀)
  have hF₀_min : ∀ i : Fin (compVerts F c₀).card, q ≤ F₀.degree i := by
    intro i
    dsimp only [F₀]
    rw [inducedFin_degree_eq, compVerts_filter_adj_card F c₀ (Finset.orderEmbOfFin_mem _ rfl i)]
    exact hmin _
  rcases exists_relative_degree_dense_set F₀ F₀ hF₀_n (by omega) hF₀_min le_rfl (by omega) with
    ⟨U₀_sub, hU₀_sub_ne, hU₀_sub_conn, _, hU₀_sub_dense, hU₀_sub_card⟩
  let f₀ := (compVerts F c₀).orderEmbOfFin rfl
  let U₀ : Finset (Fin n) := U₀_sub.image f₀
  let u₀ : ℕ := U₀.card
  let B₀ : SimpleGraph (Fin u₀) := inducedFin F U₀
  have hu₀_eq : u₀ = U₀_sub.card := Finset.card_image_of_injective U₀_sub f₀.injective
  have hu₀_ge : q / 4 + 1 ≤ u₀ := hu₀_eq ▸ hU₀_sub_card
  have hu₀_ge16 : 16 ≤ u₀ := by omega
  have hU₀_sub_c₀ : U₀ ⊆ compVerts F c₀ := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem _ rfl i
  have hu₀_leK : u₀ ≤ K := (Finset.card_le_card hU₀_sub_c₀).trans (hcomp c₀)
  have hB₀_conn : B₀.Connected := by
    have : Nonempty (Fin u₀) := ⟨⟨0, by omega⟩⟩
    let g := U₀_sub.orderEmbOfFin rfl
    let h := U₀.orderEmbOfFin rfl
    refine SimpleGraph.Connected.mk fun a b => ?_
    have ha : h a ∈ U₀ := Finset.orderEmbOfFin_mem U₀ rfl a
    have hb : h b ∈ U₀ := Finset.orderEmbOfFin_mem U₀ rfl b
    rcases Finset.mem_image.mp ha with ⟨ia, hia, hfa⟩
    rcases Finset.mem_image.mp hb with ⟨ib, hib, hfb⟩
    rcases (Finset.range_orderEmbOfFin U₀_sub rfl ▸ hia : ia ∈ Set.range g) with ⟨a', ha'⟩
    rcases (Finset.range_orderEmbOfFin U₀_sub rfl ▸ hib : ib ∈ Set.range g) with ⟨b', hb'⟩
    rcases hU₀_sub_conn a' b' with ⟨p⟩
    suffices hwalk : ∀ {x y : Fin U₀_sub.card} (q : (inducedFin F₀ U₀_sub).Walk x y)
        (u' v' : Fin u₀), h u' = f₀ (g x) → h v' = f₀ (g y) → B₀.Reachable u' v' by
      exact hwalk p a b (by rw [ha', hfa]) (by rw [hb', hfb])
    intro x y q
    induction q with
    | nil =>
      intro u' v' hu' hv'
      have : u' = v' := h.injective (hu'.trans hv'.symm)
      subst this
      exact SimpleGraph.Reachable.refl u'
    | @cons x z y hxz q' ih =>
      intro u' v' hu' hv'
      have hz_mem : f₀ (g z) ∈ U₀ :=
        Finset.mem_image_of_mem f₀ (Finset.orderEmbOfFin_mem U₀_sub rfl z)
      rcases (Finset.range_orderEmbOfFin U₀ rfl ▸ hz_mem : f₀ (g z) ∈ Set.range h) with ⟨z', hz'⟩
      have hadj : B₀.Adj u' z' := by
        change F.Adj (h u') (h z')
        rw [hu', hz']
        exact hxz
      exact (SimpleGraph.Adj.reachable hadj).trans (ih z' v' hz' hv')
  have hB₀_edges : q * u₀ ≤ 8 * B₀.edgeSet.ncard := by
    have heq : B₀.edgeSet.ncard = (inducedFin F₀ U₀_sub).edgeSet.ncard :=
      (inducedFin_inducedFin_edgeSet_ncard F (compVerts F c₀) U₀_sub).symm
    have hsum_deg : q * u₀ ≤ ∑ i ∈ U₀_sub, F₀.degree i := by
      calc q * u₀ = ∑ _i ∈ U₀_sub, q := by rw [hu₀_eq]; simp [mul_comm]
        _ ≤ ∑ i ∈ U₀_sub, F₀.degree i := Finset.sum_le_sum fun i _ => hF₀_min i
    omega
  have hB₀_edge_pos : 0 < B₀.edgeSet.ncard := by
    have : 128 * 16 ≤ q * u₀ := Nat.mul_le_mul hq hu₀_ge16
    omega
  have hP2 : 2 ≤ P := by
    have hP₀_pos : 0 < P₀ := by
      have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
      have hpow : (0 : ℝ) < ((D : ℝ) + 1) ^ (12 / ε) := Real.rpow_pos_of_pos hD1_pos _
      have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < (P₀ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
      exact_mod_cast this
    have hDsq : 5 ≤ D ^ 2 + 1 := by
      have : 4 ≤ D * D := Nat.mul_le_mul hD2 hD2
      rw [sq]
      omega
    have hmul : 5 ≤ (D ^ 2 + 1) * P₀ :=
      calc 5 ≤ (D ^ 2 + 1) * 1 := by omega
        _ ≤ (D ^ 2 + 1) * P₀ := Nat.mul_le_mul_left _ hP₀_pos
    exact Nat.le_trans (by decide) hmul
  let CopyPairs := paletteCopyPairs B₀ J lab
  let AllRed := paletteAllRed B₀ J lab
  let RedSupport := paletteRedSupport B₀ J lab
  have hJe_le : (J.edgeFinset.card : ℝ) ≤ (D : ℝ) * (F.edgeSet.ncard : ℝ) := by
    have hnc : J.edgeFinset.card = J.edgeSet.ncard := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hJH_e : J.edgeSet.ncard ≤ H.edgeSet.ncard :=
      edgeSet_ncard_le_of_isContained (isContained_of_le hJH)
    have h1 : (J.edgeFinset.card : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
      rw [hnc]; exact_mod_cast hJH_e
    calc (J.edgeFinset.card : ℝ) ≤ (H.edgeSet.ncard : ℝ) := h1
      _ ≤ Λ * (F.edgeSet.ncard : ℝ) := hH_le
      _ ≤ (D : ℝ) * (F.edgeSet.ncard : ℝ) := mul_le_mul_of_nonneg_right hD_ge_Λ heF_r.le
  have hexp_red : expect μ (fun ω => ((RedSupport ω).card : ℝ)) < (F.edgeSet.ncard : ℝ) / 1000 :=
    palette_red_support_expect_lt F J U₀ lab hq hτ_pos hD2 hP2 hsparse hu₀_ge16 hu₀_leK
      hB₀_conn hB₀_edges hJdeg hJe_le heF_r hlab_adj hlab_rep hlab_coll hp0 hp1
  -- Step 6: Combined expectation < 1 yields a good palette ω₀.
  let Loss : (LabelPair P → Bool) → ℝ := fun ω =>
    64 * ((RedSupport ω).card : ℝ) / (F.edgeSet.ncard : ℝ) +
      4 * ExcMass ω / (F.edgeSet.ncard : ℝ)
  have hexp_loss : expect μ Loss < 1 := by
    have hrew : Loss = fun ω => (64 / (F.edgeSet.ncard : ℝ)) * ((RedSupport ω).card : ℝ) +
        (4 / (F.edgeSet.ncard : ℝ)) * ExcMass ω := by
      funext ω; dsimp only [Loss]; ring
    rw [hrew, expect_add, expect_const_mul, expect_const_mul]
    have h1 : (64 / (F.edgeSet.ncard : ℝ)) * expect μ (fun ω => ((RedSupport ω).card : ℝ)) <
        64 / 1000 := by
      have := mul_lt_mul_of_pos_left hexp_red (by positivity : (0 : ℝ) < 64 / (F.edgeSet.ncard : ℝ))
      rwa [show (64 / (F.edgeSet.ncard : ℝ)) * ((F.edgeSet.ncard : ℝ) / 1000) = 64 / 1000 by
        field_simp [heF_r.ne']] at this
    have h2 : (4 / (F.edgeSet.ncard : ℝ)) * expect μ ExcMass < 4 / 1000 := by
      have := mul_lt_mul_of_pos_left hexp_exc (by positivity : (0 : ℝ) < 4 / (F.edgeSet.ncard : ℝ))
      rwa [show (4 / (F.edgeSet.ncard : ℝ)) * ((F.edgeSet.ncard : ℝ) / 1000) = 4 / 1000 by
        field_simp [heF_r.ne']] at this
    linarith
  rcases exists_le_expect μ Loss with ⟨ω₀, hω₀⟩
  have hω₀_lt : Loss ω₀ < 1 := lt_of_le_of_lt hω₀ hexp_loss
  have hExc_nn : 0 ≤ ExcMass ω₀ :=
    Finset.sum_nonneg fun c _ => by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
  have hRed_le : ((RedSupport ω₀).card : ℝ) ≤ (F.edgeSet.ncard : ℝ) / 64 := by
    have h1 : 64 * ((RedSupport ω₀).card : ℝ) / (F.edgeSet.ncard : ℝ) < 1 := by
      have : 0 ≤ 4 * ExcMass ω₀ / (F.edgeSet.ncard : ℝ) := by positivity
      dsimp only [Loss] at hω₀_lt
      linarith
    have h2 : 64 * ((RedSupport ω₀).card : ℝ) < (F.edgeSet.ncard : ℝ) :=
      (div_lt_one heF_r).mp h1
    linarith
  have hExc_lt : ExcMass ω₀ < (F.edgeSet.ncard : ℝ) / 4 := by
    have h1 : 4 * ExcMass ω₀ / (F.edgeSet.ncard : ℝ) < 1 := by
      have : 0 ≤ 64 * ((RedSupport ω₀).card : ℝ) / (F.edgeSet.ncard : ℝ) := by positivity
      dsimp only [Loss] at hω₀_lt
      linarith
    have h2 : 4 * ExcMass ω₀ < (F.edgeSet.ncard : ℝ) := (div_lt_one heF_r).mp h1
    linarith
  -- Step 7: Define the altered 2-coloring (R, H \ R) and show neither contains F.
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ hJ : J.Adj x y,
        ω₀ ⟨s(lab x, lab y), by rw [Sym2.mk_isDiag_iff]; exact hlab_adj x y hJ⟩ = false ∧
        s(x, y) ∉ RedSupport ω₀
      symm := ⟨fun x y ⟨hJ, hcol, hns⟩ => ⟨hJ.symm,
        by convert hcol using 2; exact Subtype.ext Sym2.eq_swap,
        by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun x ⟨hJ, _⟩ => J.loopless.irrefl x hJ⟩ }
  have hRF : R ≤ H := fun _ _ ⟨hJ, _⟩ => hJH hJ
  refine ⟨R, hRF, ?_, ?_⟩
  · -- No red copy of F.
    rintro ⟨φ⟩
    let ψ : B₀.Copy J :=
      { toHom := ⟨fun i => φ (U₀.orderEmbOfFin rfl i), fun hab => (φ.toHom.map_rel hab).1⟩
        injective' := φ.injective.comp (U₀.orderEmbOfFin rfl).injective }
    have hψ_red : AllRed ψ ω₀ := by
      intro e he
      dsimp only [paletteCopyPairs] at he
      rcases (Finset.mem_filter.mp he).2 with ⟨a, b, hab, heq⟩
      rcases φ.toHom.map_rel hab with ⟨hJ, hcol, _⟩
      have he_eq : e = ⟨s(lab (ψ a), lab (ψ b)),
          by rw [Sym2.mk_isDiag_iff]; exact hlab_adj _ _ hJ⟩ := Subtype.ext heq.symm
      rw [he_eq]
      exact hcol
    have hene : B₀.edgeFinset.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have : B₀.edgeSet.ncard = 0 := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hempty, Finset.card_empty]
      omega
    rcases hene with ⟨e₀, he₀⟩
    have he₀' := SimpleGraph.mem_edgeFinset.mp he₀
    induction e₀ using Sym2.ind with
    | _ a b =>
      rcases φ.toHom.map_rel he₀' with ⟨hJ, _, hnot_sup⟩
      apply hnot_sup
      dsimp only [RedSupport, paletteRedSupport]
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hJ, ψ,
        Finset.mem_image.mpr ⟨s(a, b), he₀, rfl⟩, hψ_red⟩
  · -- No blue copy of F.
    rintro ⟨φ⟩
    let φH : F.Copy H :=
      { toHom := ⟨φ, fun hab => (φ.toHom.map_rel hab).1⟩
        injective' := φ.injective }
    let Ret : SimpleGraph (Fin n) :=
      { Adj := fun u v => F.Adj u v ∧ J.Adj (φ u) (φ v) ∧ s(φ u, φ v) ∉ RedSupport ω₀
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, by rw [Sym2.eq_swap]; exact h.2.2⟩⟩
        loopless := ⟨fun u h => F.loopless.irrefl u h.1⟩ }
    have hRet_le : Ret ≤ F := fun _ _ h => h.1
    have hRet_blue : ∀ u v : Fin n, Ret.Adj u v →
        ∀ hne : ¬(s(lab (φ u), lab (φ v))).IsDiag, ω₀ ⟨s(lab (φ u), lab (φ v)), hne⟩ = true := by
      intro u v ⟨hF, hJ, hns⟩ hne
      have hnotR : ¬R.Adj (φ u) (φ v) := (φ.toHom.map_rel hF).2
      cases hval : ω₀ ⟨s(lab (φ u), lab (φ v)), hne⟩ with
      | true => rfl
      | false => exfalso; exact hnotR ⟨hJ, hval, hns⟩
    -- Count total lost edges in F \ Ret.
    let Lost : Finset (Sym2 (Fin n)) := F.edgeFinset.filter (fun e => ¬e ∈ Ret.edgeFinset)
    have hLost_le : (Lost.card : ℝ) ≤ (F.edgeSet.ncard : ℝ) / 32 := by
      have hsub : Lost ⊆ F.edgeFinset.filter (fun e => ¬Sym2.map φH e ∈ J.edgeFinset) ∪
          F.edgeFinset.filter (fun e => Sym2.map φH e ∈ RedSupport ω₀) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heF, hnotRet⟩
        rw [SimpleGraph.mem_edgeFinset] at heF
        induction e using Sym2.ind with
        | _ u v =>
          by_cases hJ : J.Adj (φ u) (φ v)
          · refine Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heF, ?_⟩)
            by_contra hns
            apply hnotRet
            exact SimpleGraph.mem_edgeFinset.mpr ⟨heF, hJ, hns⟩
          · refine Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heF, ?_⟩)
            intro hmem
            rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset] at hmem
            exact hJ hmem
      have hpart2 : (F.edgeFinset.filter (fun e => Sym2.map φH e ∈ RedSupport ω₀)).card ≤
          (RedSupport ω₀).card :=
        Finset.card_le_card_of_injOn (Sym2.map φH) (fun e he => (Finset.mem_filter.mp he).2)
          (fun _ _ _ _ h => Sym2.map.injective φH.injective h)
      have hcard_nat : Lost.card ≤
          (F.edgeFinset.filter (fun e => ¬Sym2.map φH e ∈ J.edgeFinset)).card +
            (RedSupport ω₀).card :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left hpart2 _))
      have hcard_r : (Lost.card : ℝ) ≤
          ((F.edgeFinset.filter (fun e => ¬Sym2.map φH e ∈ J.edgeFinset)).card : ℝ) +
            ((RedSupport ω₀).card : ℝ) := by exact_mod_cast hcard_nat
      linarith [hcopy_hi_loss φH, hRed_le]
    -- Find a non-exceptional component retaining at least 3/4 of its edges.
    have hex_comp : ∃ c : F.ConnectedComponent, ¬IsExc c ω₀ ∧
        3 * (inducedFin F (compVerts F c)).edgeSet.ncard ≤
          4 * (inducedFin Ret (compVerts F c)).edgeSet.ncard := by
      by_contra hnone
      push Not at hnone
      let GoodC := (Finset.univ : Finset F.ConnectedComponent).filter (fun c => ¬IsExc c ω₀)
      have hGoodMass : (3 : ℝ) * (F.edgeSet.ncard : ℝ) / 4 <
          ∑ c ∈ GoodC, ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) := by
        have hsplit : ∑ c : F.ConnectedComponent,
            ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) =
            ExcMass ω₀ + ∑ c ∈ GoodC, ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) := by
          dsimp only [ExcMass, paletteExcMass, GoodC]
          rw [← Finset.sum_filter (s := Finset.univ) (p := fun c => IsExc c ω₀)]
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => IsExc c ω₀)
            (fun c => ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ))).symm
        have hsum_e : ∑ c : F.ConnectedComponent,
            ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) = (F.edgeSet.ncard : ℝ) := by
          exact_mod_cast sum_compVerts_edgeSet_ncard F
        linarith
      have hcomp_lost : ∑ c ∈ GoodC,
          ((inducedFin F (compVerts F c)).edgeSet.ncard -
            (inducedFin Ret (compVerts F c)).edgeSet.ncard) ≤ Lost.card := by
        let LC : F.ConnectedComponent → Finset (Sym2 (Fin n)) := fun c =>
          Lost.filter (fun e => ∀ v ∈ e, v ∈ compVerts F c)
        have hdisj : Set.PairwiseDisjoint (↑GoodC : Set F.ConnectedComponent) LC := by
          intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun, LC]
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          induction e using Sym2.ind with
          | _ u v =>
            have h1 := (Finset.mem_filter.mp he₁).2 u (Sym2.mem_mk_left u v)
            have h2 := (Finset.mem_filter.mp he₂).2 u (Sym2.mem_mk_left u v)
            exact hne (((mem_compVerts F c₁ u).mp h1).symm.trans ((mem_compVerts F c₂ u).mp h2))
        have hterm_lc : ∀ c ∈ GoodC,
            (inducedFin F (compVerts F c)).edgeSet.ncard -
              (inducedFin Ret (compVerts F c)).edgeSet.ncard ≤ (LC c).card := by
          intro c _
          rw [inducedFin_edgeSet_ncard F, inducedFin_edgeSet_ncard Ret]
          have hsub_c : F.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ compVerts F c) ⊆
              Ret.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ compVerts F c) ∪ LC c := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heF, hall⟩
            by_cases heR : e ∈ Ret.edgeFinset
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heR, hall⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heF, heR⟩, hall⟩)
          have hle := (Finset.card_le_card hsub_c).trans (Finset.card_union_le _ _)
          omega
        calc ∑ c ∈ GoodC, ((inducedFin F (compVerts F c)).edgeSet.ncard -
                (inducedFin Ret (compVerts F c)).edgeSet.ncard)
            ≤ ∑ c ∈ GoodC, (LC c).card := Finset.sum_le_sum hterm_lc
          _ = (GoodC.biUnion LC).card := (Finset.card_biUnion hdisj).symm
          _ ≤ Lost.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ =>
              Finset.filter_subset _ Lost)
      have hlost_gt : (∑ c ∈ GoodC, ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ)) / 4 ≤
          (Lost.card : ℝ) := by
        have hnat_sum : ∑ c ∈ GoodC, (inducedFin F (compVerts F c)).edgeSet.ncard ≤
            4 * ∑ c ∈ GoodC, ((inducedFin F (compVerts F c)).edgeSet.ncard -
              (inducedFin Ret (compVerts F c)).edgeSet.ncard) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun c hc => ?_
          have hlt := hnone c (Finset.mem_filter.mp hc).2
          omega
        have hr1 : ∑ c ∈ GoodC, ((inducedFin F (compVerts F c)).edgeSet.ncard : ℝ) ≤
            4 * (Lost.card : ℝ) := by
          have : ∑ c ∈ GoodC, (inducedFin F (compVerts F c)).edgeSet.ncard ≤ 4 * Lost.card :=
            hnat_sum.trans (Nat.mul_le_mul_left 4 hcomp_lost)
          exact_mod_cast this
        linarith
      linarith
    rcases hex_comp with ⟨c, hc_not_exc, hc_ret⟩
    -- Apply Lemma 4.1 to component c and its retained subgraph.
    let Fc := inducedFin F (compVerts F c)
    let Rc := inducedFin Ret (compVerts F c)
    have hFc_n : 0 < (compVerts F c).card := Finset.card_pos.mpr (compVerts_nonempty F c)
    have hFc_min : ∀ i : Fin (compVerts F c).card, q ≤ Fc.degree i := by
      intro i
      dsimp only [Fc]
      rw [inducedFin_degree_eq, compVerts_filter_adj_card F c (Finset.orderEmbOfFin_mem _ rfl i)]
      exact hmin _
    have hRc_le : Rc ≤ Fc := fun _ _ h => hRet_le h
    rcases exists_relative_degree_dense_set Fc Rc hFc_n (by omega) hFc_min hRc_le hc_ret with
      ⟨Uc_sub, hUc_ne, hUc_connR, hUc_connF, hUc_dense, hUc_card⟩
    let fc := (compVerts F c).orderEmbOfFin rfl
    let U : Finset (Fin n) := Uc_sub.image fc
    have hU_sub : U ⊆ compVerts F c := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem _ rfl i
    have hU_card : U.card = Uc_sub.card := Finset.card_image_of_injective Uc_sub fc.injective
    have hU_ge : (q + 7) / 8 ≤ U.card := by omega
    have hU_leK : U.card ≤ K := (Finset.card_le_card hU_sub).trans (hcomp c)
    have hU_connR : (inducedFin Ret U).Connected := by
      have : Nonempty (Fin U.card) := ⟨⟨0, by omega⟩⟩
      let g := Uc_sub.orderEmbOfFin rfl
      let h := U.orderEmbOfFin rfl
      refine SimpleGraph.Connected.mk fun a b => ?_
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem U rfl a) with ⟨ia, hia, hfa⟩
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem U rfl b) with ⟨ib, hib, hfb⟩
      rcases (Finset.range_orderEmbOfFin Uc_sub rfl ▸ hia : ia ∈ Set.range g) with ⟨a', ha'⟩
      rcases (Finset.range_orderEmbOfFin Uc_sub rfl ▸ hib : ib ∈ Set.range g) with ⟨b', hb'⟩
      rcases hUc_connR a' b' with ⟨p⟩
      suffices hwalk : ∀ {x y : Fin Uc_sub.card} (q : (inducedFin Rc Uc_sub).Walk x y)
          (u' v' : Fin U.card), h u' = fc (g x) → h v' = fc (g y) →
          (inducedFin Ret U).Reachable u' v' by
        exact hwalk p a b (by rw [ha', hfa]) (by rw [hb', hfb])
      intro x y q
      induction q with
      | nil =>
        intro u' v' hu' hv'
        have : u' = v' := h.injective (hu'.trans hv'.symm)
        subst this
        exact SimpleGraph.Reachable.refl u'
      | @cons x z y hxz q' ih =>
        intro u' v' hu' hv'
        have hz_mem : fc (g z) ∈ U :=
          Finset.mem_image_of_mem fc (Finset.orderEmbOfFin_mem Uc_sub rfl z)
        rcases (Finset.range_orderEmbOfFin U rfl ▸ hz_mem : fc (g z) ∈ Set.range h) with ⟨z', hz'⟩
        have hadj : (inducedFin Ret U).Adj u' z' := by
          change Ret.Adj (h u') (h z')
          rw [hu', hz']
          exact hxz
        exact (SimpleGraph.Adj.reachable hadj).trans (ih z' v' hz' hv')
    have hU_connF : (inducedFin F U).Connected := inducedFin_connected_mono hRet_le hU_connR
    -- Map U via φ into J; φ(U) is connected in J!
    let UJ : Finset (Fin N) := U.image φ
    have hUJ_card : UJ.card = U.card := Finset.card_image_of_injective U φ.injective
    have hUJ_conn : (inducedFin J UJ).Connected := by
      have : Nonempty (Fin UJ.card) := ⟨⟨0, by omega⟩⟩
      let g := U.orderEmbOfFin rfl
      let h := UJ.orderEmbOfFin rfl
      refine SimpleGraph.Connected.mk fun a b => ?_
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem UJ rfl a) with ⟨va, hva, hfa⟩
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem UJ rfl b) with ⟨vb, hvb, hfb⟩
      rcases (Finset.range_orderEmbOfFin U rfl ▸ hva : va ∈ Set.range g) with ⟨a', ha'⟩
      rcases (Finset.range_orderEmbOfFin U rfl ▸ hvb : vb ∈ Set.range g) with ⟨b', hb'⟩
      rcases hU_connR a' b' with ⟨p⟩
      suffices hwalk : ∀ {x y : Fin U.card} (q : (inducedFin Ret U).Walk x y)
          (u' v' : Fin UJ.card), h u' = φ (g x) → h v' = φ (g y) →
          (inducedFin J UJ).Reachable u' v' by
        exact hwalk p a b (by rw [ha', hfa]) (by rw [hb', hfb])
      intro x y q
      induction q with
      | nil =>
        intro u' v' hu' hv'
        have : u' = v' := h.injective (hu'.trans hv'.symm)
        subst this
        exact SimpleGraph.Reachable.refl u'
      | @cons x z y hxz q' ih =>
        intro u' v' hu' hv'
        have hz_mem : φ (g z) ∈ UJ :=
          Finset.mem_image_of_mem φ (Finset.orderEmbOfFin_mem U rfl z)
        rcases (Finset.range_orderEmbOfFin UJ rfl ▸ hz_mem : φ (g z) ∈ Set.range h) with ⟨z', hz'⟩
        have hadj : (inducedFin J UJ).Adj u' z' := by
          change J.Adj (h u') (h z')
          rw [hu', hz']
          exact hxz.2.1
        exact (SimpleGraph.Adj.reachable hadj).trans (ih z' v' hz' hv')
    have hrep_UJ := hlab_rep UJ (by omega) (by omega) hUJ_conn
    have hrep_U : ((U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ lab (φ v') = lab (φ v))).card : ℝ) ≤
        2 * ε * (U.card : ℝ) := by
      have hbij : (U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ lab (φ v') = lab (φ v))).card ≤
          (UJ.filter (fun w => ∃ w' ∈ UJ, w' ≠ w ∧ lab w' = lab w)).card := by
        refine Finset.card_le_card_of_injOn φ ?_ (fun _ _ _ _ h => φ.injective h)
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvU, v', hv'U, hne, hleq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φ hvU,
          φ v', Finset.mem_image_of_mem φ hv'U, fun h => hne (φ.injective h), hleq⟩
      have h1 : ((U.filter (fun v => ∃ v' ∈ U, v' ≠ v ∧ lab (φ v') = lab (φ v))).card : ℝ) ≤
          ((UJ.filter (fun w => ∃ w' ∈ UJ, w' ≠ w ∧ lab w' = lab w)).card : ℝ) := by
        exact_mod_cast hbij
      rw [hUJ_card] at hrep_UJ
      exact h1.trans hrep_UJ
    have hge_pairs := card_distinct_label_pairs_ge F Ret hRet_le hsparse U hU_leK (lab ∘ φ)
      (fun u v _ _ huv => hlab_adj _ _ huv.2.1)
      hrep_U
      (fun a b x y ha hb hx hy hab hxy hne hleq => by
        have hneφ : s(φ a, φ b) ≠ s(φ x, φ y) := by
          intro h
          apply hne
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [φ.injective h1, φ.injective h2]
          · rw [φ.injective h1, φ.injective h2, Sym2.eq_swap]
        rcases hlab_coll UJ (φ a) (φ b) (φ x) (φ y)
          (Finset.mem_image_of_mem φ ha) (Finset.mem_image_of_mem φ hb)
          (Finset.mem_image_of_mem φ hx) (Finset.mem_image_of_mem φ hy)
          hab.2.1 hxy.2.1 hneφ hleq with
          ⟨⟨wa, hwaU, hwa_ne, hwa_eq⟩, ⟨wb, hwbU, hwb_ne, hwb_eq⟩⟩
        rcases Finset.mem_image.mp hwaU with ⟨a', ha'U, rfl⟩
        rcases Finset.mem_image.mp hwbU with ⟨b', hb'U, rfl⟩
        exact ⟨⟨a', ha'U, fun h => hwa_ne (by rw [h]), hwa_eq⟩,
          ⟨b', hb'U, fun h => hwb_ne (by rw [h]), hwb_eq⟩⟩)
    -- Show U with lam = lab ∘ φ ∘ U.orderEmbOfFin makes c exceptional!
    apply hc_not_exc
    let lam : Fin U.card → Fin P := fun i => lab (φ (U.orderEmbOfFin rfl i))
    refine ⟨U, Finset.mem_powerset.mpr hU_sub, hU_ge, hU_connF, lam, ?_⟩
    dsimp only [BadMap, paletteBadMap]
    have hRetU_eq : (inducedFin Ret U).edgeSet.ncard = (inducedFin Rc Uc_sub).edgeSet.ncard :=
      (inducedFin_inducedFin_edgeSet_ncard Ret (compVerts F c) Uc_sub).symm
    have hwU_eq : ∑ v ∈ U, F.degree v = ∑ i ∈ Uc_sub, Fc.degree i := by
      dsimp only [U]
      rw [Finset.sum_image (fun _ _ _ _ h => fc.injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Fc]
      rw [inducedFin_degree_eq, compVerts_filter_adj_card F c (Finset.orderEmbOfFin_mem _ rfl i)]
    have hdense_U : ∑ v ∈ U, F.degree v ≤ 8 * (inducedFin Ret U).edgeSet.ncard := by
      rw [hwU_eq, hRetU_eq]; exact hUc_dense
    have hqU : q * U.card ≤ ∑ v ∈ U, F.degree v := by
      calc q * U.card = ∑ _v ∈ U, q := by simp [mul_comm]
        _ ≤ ∑ v ∈ U, F.degree v := Finset.sum_le_sum fun v _ => hmin v
    have hL_le : (((Ret.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)).image
        (Sym2.map (lab ∘ φ))).filter (fun s => ¬s.IsDiag)).card ≤
        ((PairsOf U lam).filter (fun e => ω₀ e = true)).card := by
      let gU := U.orderEmbOfFin rfl
      let dummyLP : LabelPair P :=
        ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
      refine Finset.card_le_card_of_injOn
        (fun s => if h : ¬s.IsDiag then ⟨s, h⟩ else dummyLP) ?_ ?_
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsim, hnd⟩
        rcases Finset.mem_image.mp hsim with ⟨e, he, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨heR, hallU⟩
        rw [SimpleGraph.mem_edgeFinset] at heR
        induction e using Sym2.ind with
        | _ u v =>
          rcases (Finset.range_orderEmbOfFin U rfl ▸ hallU u (Sym2.mem_mk_left u v) :
            u ∈ Set.range gU) with ⟨i, rfl⟩
          rcases (Finset.range_orderEmbOfFin U rfl ▸ hallU v (Sym2.mem_mk_right (gU i) v) :
            v ∈ Set.range gU) with ⟨j, rfl⟩
          dsimp only [PairsOf, palettePairsOf]
          rw [dite_eq_left hnd]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, i, j, hRet_le heR, rfl⟩, ?_⟩
          exact hRet_blue (gU i) (gU j) heR (by
            simpa only [Sym2.map_mk, Function.comp_apply, gU] using hnd)
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 : ¬s₁.IsDiag := (Finset.mem_filter.mp hs₁).2
        have h2 : ¬s₂.IsDiag := (Finset.mem_filter.mp hs₂).2
        dsimp only at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        exact congrArg Subtype.val heq
    have hL_r : ((((Ret.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)).image
        (Sym2.map (lab ∘ φ))).filter (fun s => ¬s.IsDiag)).card : ℝ) ≤
        (((PairsOf U lam).filter (fun e => ω₀ e = true)).card : ℝ) := by exact_mod_cast hL_le
    have hdense_r : (∑ v ∈ U, F.degree v : ℝ) ≤ 8 * ((inducedFin Ret U).edgeSet.ncard : ℝ) := by
      exact_mod_cast hdense_U
    have hqU_r : (q : ℝ) * (U.card : ℝ) ≤ (∑ v ∈ U, F.degree v : ℝ) := by exact_mod_cast hqU
    have h2τε : 2 * (τ : ℝ) * ε * (U.card : ℝ) = (q : ℝ) * (U.card : ℝ) / 128 := by
      dsimp only [ε]
      have hτr : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ_pos).ne'
      field_simp [hτr]
      ring
    have hcnt_r : ((∑ v ∈ U, F.degree v : ℕ) : ℝ) / 32 + 1 ≤
        (((PairsOf U lam).filter (fun e => ω₀ e = true)).card : ℝ) := by
      have hw_ge128 : (128 : ℝ) ≤ (∑ v ∈ U, F.degree v : ℝ) := by
        have : 128 ≤ q * U.card := by
          calc 128 = 128 * 1 := by ring
            _ ≤ q * U.card := Nat.mul_le_mul hq (by omega)
        have : (128 : ℝ) ≤ (q : ℝ) * (U.card : ℝ) := by exact_mod_cast this
        linarith only [this, hqU_r]
      have hcast : ((∑ v ∈ U, F.degree v : ℕ) : ℝ) = ∑ v ∈ U, (F.degree v : ℝ) := by
        push_cast; rfl
      rw [hcast]
      linarith only [hge_pairs, hL_r, hdense_r, hqU_r, h2τε, hw_ge128]
    have hceil : ((((∑ v ∈ U, F.degree v) + 31) / 32 : ℕ) : ℝ) ≤
        ((∑ v ∈ U, F.degree v : ℕ) : ℝ) / 32 + 1 := by
      have hnat : 32 * (((∑ v ∈ U, F.degree v) + 31) / 32) ≤ (∑ v ∈ U, F.degree v) + 31 :=
        Nat.mul_div_le _ 32
      have hr : 32 * ((((∑ v ∈ U, F.degree v) + 31) / 32 : ℕ) : ℝ) ≤
          ((∑ v ∈ U, F.degree v : ℕ) : ℝ) + 31 := by exact_mod_cast hnat
      linarith only [hr]
    have hfin_r : ((((∑ v ∈ U, F.degree v) + 31) / 32 : ℕ) : ℝ) ≤
        (((PairsOf U lam).filter (fun e => ω₀ e = true)).card : ℝ) := hceil.trans hcnt_r
    exact_mod_cast hfin_r

end Erdos911Ws44
