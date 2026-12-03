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
public import Erdos911.Ws44LocalSparsityBase

/-!
# WS44 Section 4 (Part 2): Bounded-Component Lower Bound and Local Sparsity Reduction

Formalization of Propositions 4.4 and 4.5 (`bounded_component_sizeRamsey_lower` and
`local_sparsity_reduction`) of Howe, Huffman, Kohlmeyer, and Kruer, *Size Ramsey Numbers
at High Average Degree*, building on `Ws44LocalSparsityBase.palette_obstruction`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open SimpleGraph Finset Erdos911

namespace Erdos911Ws44

/- ## 4. Greedy dense-core extraction, Proposition 4.4, and Proposition 4.5 -/

/-- Auxiliary induction: greedily peel pairwise disjoint nonempty cores `C ⊆ R` of order `≤ K`
and internal minimum degree `≥ s` until every subset of the remainder of order `≤ K` spans
fewer than `s` times its order edges. -/
private lemma greedy_dense_core_family {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {K s : ℕ} (hs : 1 ≤ s) (R : Finset (Fin n)) :
    ∃ 𝒞 : Finset (Finset (Fin n)),
      (∀ C ∈ 𝒞, C ⊆ R ∧ C.Nonempty ∧ C.card ≤ K ∧
        ∀ v ∈ C, s ≤ (C.filter (G.Adj v)).card) ∧
      (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      (∀ U : Finset (Fin n), U ⊆ R \ 𝒞.biUnion id → U.card ≤ K →
        (inducedFin G U).edgeSet.ncard ≤ s * U.card ∧
        (U.Nonempty → (inducedFin G U).edgeSet.ncard < s * U.card)) := by
  classical
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | _ m ih =>
    by_cases hex : ∃ U : Finset (Fin n), U ⊆ R ∧ U.Nonempty ∧ U.card ≤ K ∧
        s * U.card ≤ (inducedFin G U).edgeSet.ncard
    · rcases hex with ⟨U, hUR, hUne, hUK, hUe⟩
      let GU := inducedFin G U
      have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
      rcases exists_peeled_core_nonempty GU (by omega) hUpos hUe with
        ⟨S₀, hS₀ne, _, hS₀deg, _⟩
      let g := U.orderEmbOfFin rfl
      let C : Finset (Fin n) := S₀.image g
      have hCU : C ⊆ U := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact U.orderEmbOfFin_mem rfl i
      have hCR : C ⊆ R := hCU.trans hUR
      have hCne : C.Nonempty := hS₀ne.image g
      have hCK : C.card ≤ K := (Finset.card_le_card hCU).trans hUK
      have hCdeg : ∀ v ∈ C, s ≤ (C.filter (G.Adj v)).card := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        have hle := hS₀deg i hi
        have hcard_eq : (S₀.filter (GU.Adj i)).card ≤ (C.filter (G.Adj (g i))).card := by
          refine Finset.card_le_card_of_injOn g ?_ (fun a _ b _ h => g.injective h)
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjS, hadj⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g hjS, hadj⟩
        exact hle.trans hcard_eq
      have hlt : (R \ C).card < m := by
        subst hcard
        rw [Finset.card_sdiff_of_subset hCR]
        have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
        have hCle : C.card ≤ R.card := Finset.card_le_card hCR
        omega
      rcases ih (R \ C).card hlt (R \ C) rfl with ⟨𝒞', h𝒞'_prop, h𝒞'_disj, h𝒞'_rem⟩
      have hC_disj : ∀ C' ∈ 𝒞', Disjoint C C' := by
        intro C' hC'
        have hsub := (h𝒞'_prop C' hC').1
        exact Finset.disjoint_left.mpr fun x hxC hxC' => (Finset.mem_sdiff.mp (hsub hxC')).2 hxC
      refine ⟨insert C 𝒞', ?_, ?_, ?_⟩
      · intro D hD
        rcases Finset.mem_insert.mp hD with rfl | hD'
        · exact ⟨hCR, hCne, hCK, hCdeg⟩
        · rcases h𝒞'_prop D hD' with ⟨hDR', hDne, hDK, hDdeg⟩
          exact ⟨hDR'.trans Finset.sdiff_subset, hDne, hDK, hDdeg⟩
      · intro C₁ hC₁ C₂ hC₂ hne
        rcases Finset.mem_insert.mp hC₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hC₂ with rfl | h2
        · exact (hne rfl).elim
        · exact hC_disj C₂ h2
        · exact (hC_disj C₁ h1).symm
        · exact h𝒞'_disj C₁ h1 C₂ h2 hne
      · intro W hW hWK
        have hWsub : W ⊆ (R \ C) \ 𝒞'.biUnion id := by
          intro x hx
          have h1 := Finset.mem_sdiff.mp (hW hx)
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h1.1, ?_⟩, ?_⟩
          · intro hxC
            exact h1.2 (Finset.mem_biUnion.mpr ⟨C, Finset.mem_insert_self C 𝒞', hxC⟩)
          · intro hxU
            rcases Finset.mem_biUnion.mp hxU with ⟨D, hD, hxD⟩
            exact h1.2 (Finset.mem_biUnion.mpr ⟨D, Finset.mem_insert_of_mem hD, hxD⟩)
        exact h𝒞'_rem W hWsub hWK
    · push Not at hex
      refine ⟨∅, by simp, by simp, ?_⟩
      intro U hU hUK
      have hUR : U ⊆ R := by simpa using hU
      by_cases hUne : U.Nonempty
      · have hlt := hex U hUR hUne hUK
        exact ⟨hlt.le, fun _ => hlt⟩
      · have hemp : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
        subst hemp
        have h0 : 2 * (inducedFin G ∅).edgeSet.ncard = 0 := by
          rw [two_mul_inducedFin_edgeSet_ncard]; simp
        exact ⟨by omega, fun h => (hUne h).elim⟩

/-- Greedy extraction of a disjoint-core subgraph `W` (component orders `≤ K`, min degree `≥ s`)
and a locally `s`-sparse remainder `V_rem = univ \ V_W`. -/
private lemma greedy_dense_core_extraction {n Δ K s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : ∀ v : Fin n, G.degree v ≤ Δ) (hs : 1 ≤ s) :
    ∃ (V_rem V_W : Finset (Fin n)) (W : SimpleGraph (Fin V_W.card)) (_ : DecidableRel W.Adj),
      Disjoint V_rem V_W ∧ V_rem ∪ V_W = Finset.univ ∧
      W.IsContained G ∧
      (∀ i : Fin V_W.card, s ≤ W.degree i) ∧
      (∀ i : Fin V_W.card, W.degree i ≤ Δ) ∧
      (∀ c : W.ConnectedComponent, (compVerts W c).card ≤ K) ∧
      G.edgeSet.ncard ≤ (inducedFin G V_rem).edgeSet.ncard + Δ * V_W.card ∧
      s * V_W.card ≤ 2 * W.edgeSet.ncard ∧
      (∀ U : Finset (Fin n), U ⊆ V_rem → U.card ≤ K →
        (inducedFin G U).edgeSet.ncard ≤ s * U.card) := by
  classical
  rcases greedy_dense_core_family G hs Finset.univ with
    ⟨𝒞, h𝒞_prop, h𝒞_disj, h𝒞_rem⟩
  let V_W : Finset (Fin n) := 𝒞.biUnion id
  let V_rem : Finset (Fin n) := Finset.univ \ V_W
  let emb := V_W.orderEmbOfFin rfl
  let W : SimpleGraph (Fin V_W.card) :=
    { Adj := fun i j => ∃ C ∈ 𝒞, emb i ∈ C ∧ emb j ∈ C ∧ G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ ⟨C, hC, hi, hj, hadj⟩ => ⟨C, hC, hj, hi, hadj.symm⟩⟩
      loopless := ⟨fun i ⟨_, _, _, _, hadj⟩ => G.loopless.irrefl (emb i) hadj⟩ }
  have hdisj : Disjoint V_rem V_W := Finset.sdiff_disjoint
  have hunion : V_rem ∪ V_W = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hW_cont : W.IsContained G :=
    ⟨{ toHom := ⟨emb, fun ⟨_, _, _, _, hadj⟩ => hadj⟩
       injective' := emb.injective }⟩
  have hW_min : ∀ i : Fin V_W.card, s ≤ W.degree i := by
    intro i
    have hiW : emb i ∈ V_W := V_W.orderEmbOfFin_mem rfl i
    rcases Finset.mem_biUnion.mp hiW with ⟨C, hC, hiC⟩
    have hCdeg := (h𝒞_prop C hC).2.2.2 (emb i) hiC
    have hcard_le : (C.filter (G.Adj (emb i))).card ≤ W.degree i := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn
        (fun v => if hv : v ∈ V_W then
          Classical.choose (Finset.range_orderEmbOfFin V_W rfl ▸ hv : v ∈ Set.range emb)
          else i) ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvC, hadj⟩
        have hvW : v ∈ V_W := Finset.mem_biUnion.mpr ⟨C, hC, hvC⟩
        simp only [Finset.mem_coe, dite_eq_left hvW, SimpleGraph.mem_neighborFinset]
        have heq := Classical.choose_spec
          (Finset.range_orderEmbOfFin V_W rfl ▸ hvW : v ∈ Set.range emb)
        exact ⟨C, hC, hiC, heq.symm ▸ hvC, heq.symm ▸ hadj⟩
      · intro v₁ hv₁ v₂ hv₂ hEq
        have hv₁W : v₁ ∈ V_W :=
          Finset.mem_biUnion.mpr ⟨C, hC, (Finset.mem_filter.mp hv₁).1⟩
        have hv₂W : v₂ ∈ V_W :=
          Finset.mem_biUnion.mpr ⟨C, hC, (Finset.mem_filter.mp hv₂).1⟩
        simp only [dite_eq_left hv₁W, dite_eq_left hv₂W] at hEq
        have h1 := Classical.choose_spec
          (Finset.range_orderEmbOfFin V_W rfl ▸ hv₁W : v₁ ∈ Set.range emb)
        have h2 := Classical.choose_spec
          (Finset.range_orderEmbOfFin V_W rfl ▸ hv₂W : v₂ ∈ Set.range emb)
        calc v₁ = emb (Classical.choose _) := h1.symm
          _ = emb (Classical.choose _) := congrArg emb hEq
          _ = v₂ := h2
    exact hCdeg.trans hcard_le
  have hW_max : ∀ i : Fin V_W.card, W.degree i ≤ Δ := by
    intro i
    have hle : W.degree i ≤ G.degree (emb i) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn emb ?_ (fun _ _ _ _ h => emb.injective h)
      intro j hj
      rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hj with ⟨_, _, _, _, hadj⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    exact hle.trans (hmax (emb i))
  have hW_comp : ∀ c : W.ConnectedComponent, (compVerts W c).card ≤ K := by
    intro c
    rcases compVerts_nonempty W c with ⟨i₀, hi₀⟩
    have hi₀W : emb i₀ ∈ V_W := V_W.orderEmbOfFin_mem rfl i₀
    rcases Finset.mem_biUnion.mp hi₀W with ⟨C₀, hC₀, hi₀C₀⟩
    have hreach_mem : ∀ a b : Fin V_W.card,
        W.Reachable a b → emb a ∈ C₀ → emb b ∈ C₀ := by
      intro a b ⟨p⟩
      induction p with
      | nil => exact id
      | @cons u v w hadj _ ih =>
        intro huC₀
        rcases hadj with ⟨C, hC, huC, hvC, _⟩
        have hCeq : C = C₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (h𝒞_disj C hC C₀ hC₀ hne) huC huC₀
        exact ih (hCeq ▸ hvC)
    have hcard_le : (compVerts W c).card ≤ C₀.card := by
      refine Finset.card_le_card_of_injOn emb ?_ (fun _ _ _ _ h => emb.injective h)
      intro j hj
      have hreach : W.Reachable i₀ j := SimpleGraph.ConnectedComponent.exact
        (((mem_compVerts W c i₀).mp hi₀).trans ((mem_compVerts W c j).mp hj).symm)
      exact hreach_mem i₀ j hreach hi₀C₀
    exact hcard_le.trans (h𝒞_prop C₀ hC₀).2.2.1
  have hloss : G.edgeSet.ncard ≤ (inducedFin G V_rem).edgeSet.ncard + Δ * V_W.card := by
    let E_rem : Finset (Sym2 (Fin n)) :=
      G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ V_rem)
    let E_hit : Finset (Sym2 (Fin n)) :=
      V_W.biUnion (fun v => (G.neighborFinset v).image (fun w => s(v, w)))
    have hsub : G.edgeFinset ⊆ E_rem ∪ E_hit := by
      intro e he
      have hadj : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ u v =>
        by_cases hu : u ∈ V_W
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨u, hu, Finset.mem_image.mpr
              ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩⟩)
        · by_cases hv : v ∈ V_W
          · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv,
              Finset.mem_image.mpr
                ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm, ?_⟩⟩)
            exact Sym2.eq_swap
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun x hx => ?_⟩)
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
    have hErem_le : E_rem.card ≤ (inducedFin G V_rem).edgeSet.ncard := by
      by_cases hVne : V_rem.Nonempty
      · have hVpos : 0 < V_rem.card := Finset.card_pos.mpr hVne
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        let gr := V_rem.orderEmbOfFin rfl
        let inv : Fin n → Fin V_rem.card := fun v =>
          if hv : v ∈ V_rem then
            Classical.choose (Finset.range_orderEmbOfFin V_rem rfl ▸ hv : v ∈ Set.range gr)
          else ⟨0, hVpos⟩
        refine Finset.card_le_card_of_injOn (fun e => Sym2.map inv e) ?_ ?_
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heG, hall⟩
          have hadj : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp heG
          induction e using Sym2.ind with
          | _ u v =>
            have hu : u ∈ V_rem := hall u (Sym2.mem_mk_left u v)
            have hv : v ∈ V_rem := hall v (Sym2.mem_mk_right u v)
            change Sym2.map inv s(u, v) ∈ (inducedFin G V_rem).edgeFinset
            rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet]
            rw [SimpleGraph.mem_edgeSet] at hadj
            rw [inducedFin_adj]
            dsimp only [inv]
            simp only [dite_eq_left hu, dite_eq_left hv]
            have h1 := Classical.choose_spec
              (Finset.range_orderEmbOfFin V_rem rfl ▸ hu : u ∈ Set.range gr)
            have h2 := Classical.choose_spec
              (Finset.range_orderEmbOfFin V_rem rfl ▸ hv : v ∈ Set.range gr)
            rw [h1, h2]
            exact hadj
        · intro e₁ he₁ e₂ he₂ hEq
          have hall₁ := (Finset.mem_filter.mp he₁).2
          have hall₂ := (Finset.mem_filter.mp he₂).2
          have hmap : ∀ e, (∀ v ∈ e, v ∈ V_rem) → Sym2.map gr (Sym2.map inv e) = e := by
            intro e hall
            induction e using Sym2.ind with
            | _ u v =>
              have hu : u ∈ V_rem := hall u (Sym2.mem_mk_left u v)
              have hv : v ∈ V_rem := hall v (Sym2.mem_mk_right u v)
              simp only [Sym2.map_mk, inv, dite_eq_left hu, dite_eq_left hv]
              have h1 := Classical.choose_spec
                (Finset.range_orderEmbOfFin V_rem rfl ▸ hu : u ∈ Set.range gr)
              have h2 := Classical.choose_spec
                (Finset.range_orderEmbOfFin V_rem rfl ▸ hv : v ∈ Set.range gr)
              rw [h1, h2]
          calc e₁ = Sym2.map gr (Sym2.map inv e₁) := (hmap e₁ hall₁).symm
            _ = Sym2.map gr (Sym2.map inv e₂) := congrArg (Sym2.map gr) hEq
            _ = e₂ := hmap e₂ hall₂
      · have hemp : V_rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hVne
        have hE0 : E_rem = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Quot.exists_rep e with ⟨⟨u, v⟩, rfl⟩
          have hu : u ∈ V_rem := (Finset.mem_filter.mp he).2 u (Sym2.mem_mk_left u v)
          simp [hemp] at hu
        rw [hE0, Finset.card_empty]
        exact Nat.zero_le _
    have hEhit_le : E_hit.card ≤ Δ * V_W.card := by
      calc E_hit.card
          ≤ ∑ v ∈ V_W, ((G.neighborFinset v).image (fun w => s(v, w))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ v ∈ V_W, (G.neighborFinset v).card :=
            Finset.sum_le_sum fun v _ => Finset.card_image_le
        _ = ∑ v ∈ V_W, G.degree v :=
            Finset.sum_congr rfl fun v _ => SimpleGraph.card_neighborFinset_eq_degree _ _
        _ ≤ ∑ _v ∈ V_W, Δ := Finset.sum_le_sum fun v _ => hmax v
        _ = Δ * V_W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc G.edgeSet.ncard = G.edgeFinset.card := by
          rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      _ ≤ (E_rem ∪ E_hit).card := Finset.card_le_card hsub
      _ ≤ E_rem.card + E_hit.card := Finset.card_union_le _ _
      _ ≤ (inducedFin G V_rem).edgeSet.ncard + Δ * V_W.card :=
          Nat.add_le_add hErem_le hEhit_le
  have hW_edges : s * V_W.card ≤ 2 * W.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard_eq_sum_degree]
    calc s * V_W.card = ∑ _i : Fin V_W.card, s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin V_W.card, W.degree i := Finset.sum_le_sum fun i _ => hW_min i
  exact ⟨V_rem, V_W, W, inferInstance, hdisj, hunion, hW_cont, hW_min, hW_max, hW_comp,
    hloss, hW_edges, fun U hU hUK => (h𝒞_rem U hU hUK).1⟩

/-- Helper checking the three parameter inequalities of `palette_obstruction` from
Proposition 4.4's hypotheses at `q = d / 4`, `τ = 16 * d`, and multiplier `4 * Λ`. -/
private lemma prop44_palette_params {d Δ K : ℕ} {Λ : ℝ}
    (hdΔ : d ≤ Δ) (hK1 : 1 ≤ K) (hΛ : 1 ≤ Λ)
    (hd_ge : Real.exp 1 * (2 : ℝ) ^ 48 * (1 + Real.log (128 * Λ * (Δ : ℝ))) ≤ (d : ℝ))
    (hlogK : Real.log (K : ℝ) ≤
      ((d : ℝ) / 8192) *
        Real.log ((d : ℝ) / ((2 : ℝ) ^ 48 * (1 + Real.log (128 * Λ * (Δ : ℝ)))))) :
    let q : ℕ := d / 4
    let τ : ℕ := 16 * d
    let Λ' : ℝ := 4 * Λ
    let D : ℕ := Nat.ceil (128 * Λ' * (Δ : ℝ))
    let p : ℝ := 256 * Real.log (D : ℝ) / (q : ℝ)
    let ℓ : ℝ := Real.log (1 / (16 * Real.exp 1 * p))
    let P : ℕ := (D ^ 2 + 1) *
      Nat.ceil ((K : ℝ) * ((D : ℝ) + 1) ^ (12 / ((q : ℝ) / (256 * (τ : ℝ)))))
    128 ≤ q ∧ q ≤ 2 * τ ∧ 0 < ℓ ∧
    Real.log (P : ℝ) + 2 * Real.log (Δ : ℝ) ≤ (q : ℝ) * ℓ / 64 ∧
    (K : ℝ) * ∑ u ∈ Finset.Icc ((q + 7) / 8) K,
      Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 64)) < 1 / 1000 := by
  intro q τ Λ' D p ℓ P
  set B : ℝ := (2 : ℝ) ^ 48
  set T : ℝ := 1 + Real.log (128 * Λ * (Δ : ℝ))
  have hB_pos : 0 < B := by positivity
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have hΔ0 : Δ = 0 := by omega
    have hd0 : d = 0 := by omega
    have hT0 : T = 1 := by simp [T, hΔ0]
    have hd_ge' : Real.exp 1 * B * 1 ≤ 0 := by
      simpa [hΔ0, hd0, hT0] using hd_ge
    have hpos : (0 : ℝ) < Real.exp 1 * B * 1 := by positivity
    linarith only [hd_ge', hpos]
  have h128_ge : (128 : ℝ) ≤ 128 * Λ * (Δ : ℝ) := by
    have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    nlinarith only [hΛ, hΔr]
  have hlog128 : (4 : ℝ) ≤ Real.log (128 * Λ * (Δ : ℝ)) := by
    have h1 : Real.exp 4 ≤ 128 := by
      have he3 : Real.exp 1 ≤ 3 := le_trans (Real.exp_one_lt_d9.le) (by norm_num)
      calc Real.exp 4 = Real.exp ((4 : ℕ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
        _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 4
        _ ≤ 128 := by norm_num
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log (128 * Λ * (Δ : ℝ)) := Real.log_le_log (Real.exp_pos 4) (h1.trans h128_ge)
  have hT5 : 5 ≤ T := by dsimp [T]; linarith only [hlog128]
  have hT_pos : 0 < T := by linarith only [hT5]
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hd_ge_B : (2 : ℝ) ^ 49 ≤ (d : ℝ) := by
    have h1 : (2 : ℝ) ^ 49 ≤ Real.exp 1 * B * T := by
      dsimp [B]; nlinarith only [he_gt2, hT5]
    linarith only [h1, hd_ge]
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by norm_num) hd_ge_B
  have hd_nat : 2 ^ 49 ≤ d := by exact_mod_cast hd_ge_B
  have hq128 : 128 ≤ q := by dsimp [q]; omega
  have hq_tau : q ≤ 2 * τ := by dsimp [q, τ]; omega
  have hq_ge_d5 : (d : ℝ) / 5 ≤ (q : ℝ) := by
    have : d ≤ 5 * q := by dsimp [q]; omega
    have hr : (d : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast this
    linarith only [hr]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hD_ge : 512 * Λ * (Δ : ℝ) ≤ (D : ℝ) := by
    have : 128 * Λ' * (Δ : ℝ) = 512 * Λ * (Δ : ℝ) := by dsimp [Λ']; ring
    rw [← this]; exact Nat.le_ceil _
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith only [h128_ge, hD_ge]
  have hD_le : (D : ℝ) + 1 ≤ 6 * (128 * Λ * (Δ : ℝ)) := by
    have hceil : (D : ℝ) < 128 * Λ' * (Δ : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hΛ' : 128 * Λ' * (Δ : ℝ) = 4 * (128 * Λ * (Δ : ℝ)) := by dsimp [Λ']; ring
    linarith only [hceil, hΛ', h128_ge]
  have hlogD1 : Real.log ((D : ℝ) + 1) ≤ 2 * T := by
    have hlog6 : Real.log 6 ≤ 2 := by
      have h6 : (6 : ℝ) ≤ Real.exp 2 := by
        calc (6 : ℝ) ≤ 2.7 ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) 2
          _ = Real.exp ((2 : ℕ) * 1) := (Real.exp_nat_mul 1 2).symm
          _ = Real.exp 2 := by norm_num
      calc Real.log 6 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h6
        _ = 2 := Real.log_exp 2
    calc Real.log ((D : ℝ) + 1)
        ≤ Real.log (6 * (128 * Λ * (Δ : ℝ))) := Real.log_le_log (by positivity) hD_le
      _ = Real.log 6 + Real.log (128 * Λ * (Δ : ℝ)) :=
          Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 + Real.log (128 * Λ * (Δ : ℝ)) := by linarith only [hlog6]
      _ ≤ 2 * T := by dsimp [T]; linarith only [hlog128]
  have hlogD : Real.log (D : ℝ) ≤ 2 * T :=
    (Real.log_le_log hD_pos (by linarith only)).trans hlogD1
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by linarith only [h128_ge, hD_ge])
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le : 16 * Real.exp 1 * p ≤ B * T / (d : ℝ) := by
    have hp1 : p ≤ 2560 * T / (d : ℝ) := by
      dsimp [p]
      rw [div_le_div_iff₀ hq_pos (by positivity)]
      nlinarith only [hlogD, hq_ge_d5, hT_pos, hd_ge_B]
    have hmul : 16 * Real.exp 1 * (2560 * T / (d : ℝ)) ≤ B * T / (d : ℝ) := by
      rw [show 16 * Real.exp 1 * (2560 * T / (d : ℝ)) =
        (16 * Real.exp 1 * 2560) * T / (d : ℝ) by ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hcoef : 16 * Real.exp 1 * 2560 ≤ B := by dsimp [B]; linarith only [he_lt3]
      exact mul_le_mul_of_nonneg_right hcoef hT_pos.le
    exact le_trans (mul_le_mul_of_nonneg_left hp1 (by positivity)) hmul
  have hℓ_ge_base : Real.log ((d : ℝ) / (B * T)) ≤ ℓ := by
    dsimp [ℓ]
    have hinv : (d : ℝ) / (B * T) ≤ 1 / (16 * Real.exp 1 * p) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hp_le (show (0 : ℝ) ≤ (d : ℝ) by positivity)
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have h2 : (d : ℝ) * (B * T / (d : ℝ)) = B * T := mul_div_cancel₀ _ hd_ne
      linarith only [h1, h2]
    exact Real.log_le_log (by positivity) hinv
  have hbase_ge1 : 1 ≤ Real.log ((d : ℝ) / (B * T)) := by
    have hge : Real.exp 1 ≤ (d : ℝ) / (B * T) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hd_ge])
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((d : ℝ) / (B * T)) := Real.log_le_log (Real.exp_pos 1) hge
  have hℓ_ge1 : 1 ≤ ℓ := hbase_ge1.trans hℓ_ge_base
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_ge1]
  have hlogP : Real.log (P : ℝ) + 2 * Real.log (Δ : ℝ) ≤ (q : ℝ) * ℓ / 64 := by
    have hε_ge : (1 : ℝ) / 20480 ≤ (q : ℝ) / (256 * (τ : ℝ)) := by
      have hτr : (τ : ℝ) = 16 * (d : ℝ) := by dsimp [τ]; push_cast; ring
      rw [hτr, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hq_ge_d5]
    have h12ε : 12 / ((q : ℝ) / (256 * (τ : ℝ))) ≤ 245760 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hε_ge]
    have hε_pos : 0 < (q : ℝ) / (256 * (τ : ℝ)) := lt_of_lt_of_le (by norm_num) hε_ge
    have hexp_nn : 0 ≤ 12 / ((q : ℝ) / (256 * (τ : ℝ))) := div_nonneg (by norm_num) hε_pos.le
    have hD1_ge2 : (2 : ℝ) ≤ (D : ℝ) + 1 := by linarith only [h128_ge, hD_ge]
    have hD1_ge1 : (1 : ℝ) ≤ (D : ℝ) + 1 := le_trans (by norm_num) hD1_ge2
    have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hD1_ge1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    let rExp : ℝ := 12 / ((q : ℝ) / (256 * (τ : ℝ)))
    let bigPow : ℝ := ((D : ℝ) + 1) ^ (245760 : ℝ)
    let curPow : ℝ := ((D : ℝ) + 1) ^ rExp
    have hpow_le : curPow ≤ bigPow := Real.rpow_le_rpow_of_exponent_le hD1_ge1 h12ε
    have hpow_ge1 : (1 : ℝ) ≤ curPow := Real.one_le_rpow hD1_ge1 hexp_nn
    have hpow_pos : (0 : ℝ) < bigPow := Real.rpow_pos_of_pos hD1_pos _
    have hceil_le : (Nat.ceil ((K : ℝ) * curPow) : ℝ) ≤ 2 * (K : ℝ) * bigPow := by
      have h2 : (1 : ℝ) ≤ (K : ℝ) * curPow := one_le_mul_of_one_le_of_one_le hK_ge1 hpow_ge1
      have h1 : (Nat.ceil ((K : ℝ) * curPow) : ℝ) < (K : ℝ) * curPow + 1 :=
        Nat.ceil_lt_add_one (le_trans zero_le_one h2)
      have h3 : (K : ℝ) * curPow ≤ (K : ℝ) * bigPow :=
        mul_le_mul_of_nonneg_left hpow_le hK_pos.le
      calc (Nat.ceil ((K : ℝ) * curPow) : ℝ)
          ≤ (K : ℝ) * curPow + 1 := h1.le
        _ ≤ (K : ℝ) * curPow + (K : ℝ) * curPow := add_le_add le_rfl h2
        _ = 2 * ((K : ℝ) * curPow) := (two_mul _).symm
        _ ≤ 2 * ((K : ℝ) * bigPow) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = 2 * (K : ℝ) * bigPow := (mul_assoc _ _ _).symm
    have hD2_le : ((D ^ 2 + 1 : ℕ) : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith only [hD_pos]
    have hP_pos : (0 : ℝ) < (P : ℝ) := by
      have hP_nat : 0 < P := by
        dsimp [P]
        have h1 : 0 < D ^ 2 + 1 := Nat.succ_pos _
        have h2 : 0 < Nat.ceil ((K : ℝ) * curPow) :=
          Nat.ceil_pos.mpr (mul_pos hK_pos (lt_of_lt_of_le zero_lt_one hpow_ge1))
        exact Nat.mul_pos h1 h2
      exact_mod_cast hP_nat
    have hP_le : (P : ℝ) ≤ (K : ℝ) * ((D : ℝ) + 1) ^ (245763 : ℝ) := by
      have hP_eq : (P : ℝ) = ((D ^ 2 + 1 : ℕ) : ℝ) * (Nat.ceil ((K : ℝ) * curPow) : ℝ) :=
        Nat.cast_mul _ _
      rw [hP_eq]
      have h2_le : (2 : ℝ) ≤ ((D : ℝ) + 1) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; exact hD1_ge2
      have hpow_comb : ((D : ℝ) + 1) ^ 2 * (2 * (K : ℝ) * bigPow) ≤
          (K : ℝ) * ((D : ℝ) + 1) ^ (245763 : ℝ) := by
        have h1 : ((D : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ (1 : ℝ) * bigPow =
            ((D : ℝ) + 1) ^ (245763 : ℝ) := by
          dsimp only [bigPow]
          rw [← Real.rpow_natCast ((D : ℝ) + 1) 2,
            ← Real.rpow_add hD1_pos, ← Real.rpow_add hD1_pos]
          congr 1; norm_num
        have h2 : (2 : ℝ) * (((D : ℝ) + 1) ^ 2 * bigPow) ≤
            ((D : ℝ) + 1) ^ (1 : ℝ) * (((D : ℝ) + 1) ^ 2 * bigPow) :=
          mul_le_mul_of_nonneg_right h2_le (mul_nonneg (sq_nonneg _) hpow_pos.le)
        have h3 := mul_le_mul_of_nonneg_left h2 hK_pos.le
        have hL : ((D : ℝ) + 1) ^ 2 * (2 * (K : ℝ) * bigPow) =
            (K : ℝ) * ((2 : ℝ) * (((D : ℝ) + 1) ^ 2 * bigPow)) := by
          simp only [mul_assoc, mul_left_comm]
        have hR : (K : ℝ) * (((D : ℝ) + 1) ^ (1 : ℝ) * (((D : ℝ) + 1) ^ 2 * bigPow)) =
            (K : ℝ) * ((D : ℝ) + 1) ^ (245763 : ℝ) := by
          rw [← h1]; simp only [mul_assoc, mul_left_comm]
        rw [hL, ← hR]; exact h3
      have hmul : ((D ^ 2 + 1 : ℕ) : ℝ) * (Nat.ceil ((K : ℝ) * curPow) : ℝ) ≤
          ((D : ℝ) + 1) ^ 2 * (2 * (K : ℝ) * bigPow) :=
        mul_le_mul hD2_le hceil_le (Nat.cast_nonneg _) (sq_nonneg _)
      exact hmul.trans hpow_comb
    have hlogP_ub : Real.log (P : ℝ) ≤ Real.log (K : ℝ) + 491526 * T := by
      calc Real.log (P : ℝ)
          ≤ Real.log ((K : ℝ) * ((D : ℝ) + 1) ^ (245763 : ℝ)) :=
            Real.log_le_log hP_pos hP_le
        _ = Real.log (K : ℝ) + Real.log (((D : ℝ) + 1) ^ (245763 : ℝ)) :=
            Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hD1_pos _).ne'
        _ = Real.log (K : ℝ) + 245763 * Real.log ((D : ℝ) + 1) := by
            rw [Real.log_rpow hD1_pos]
        _ ≤ Real.log (K : ℝ) + 491526 * T := by linarith only [hlogD1]
    have hlogΔ : Real.log (Δ : ℝ) ≤ T := by
      have hΔ_le : (Δ : ℝ) ≤ 128 * Λ * (Δ : ℝ) := by
        have hΔr : (0 : ℝ) ≤ (Δ : ℝ) := by positivity
        nlinarith only [hΛ, hΔr]
      have h1 : Real.log (Δ : ℝ) ≤ Real.log (128 * Λ * (Δ : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < Δ by omega)) hΔ_le
      dsimp [T]; linarith only [h1]
    have hT_small : 491528 * T ≤ (d : ℝ) / 640 * ℓ := by
      have h1 : 491528 * T ≤ (d : ℝ) / 640 := by
        have hcoef : (491528 : ℝ) * 640 ≤ Real.exp 1 * B := by dsimp [B]; linarith only [he_gt2]
        have h2 := mul_le_mul_of_nonneg_right hcoef hT_pos.le
        linarith only [h2, hd_ge]
      have h2 : (d : ℝ) / 640 ≤ (d : ℝ) / 640 * ℓ := by nlinarith only [hd_ge_B, hℓ_ge1]
      linarith only [h1, h2]
    have hlogK_le : Real.log (K : ℝ) ≤ (d : ℝ) / 8192 * ℓ := by
      have h1 := mul_le_mul_of_nonneg_left hℓ_ge_base
        (show (0 : ℝ) ≤ (d : ℝ) / 8192 by positivity)
      linarith only [h1, hlogK]
    have hqℓ : (d : ℝ) / 320 * ℓ ≤ (q : ℝ) * ℓ / 64 := by
      have h1 := mul_le_mul_of_nonneg_right hq_ge_d5 hℓ_pos.le
      linarith only [h1]
    have hdℓ_pos : (0 : ℝ) ≤ (d : ℝ) * ℓ := by positivity
    linarith only [hlogP_ub, hlogΔ, hT_small, hlogK_le, hqℓ, hdℓ_pos]
  have htail : (K : ℝ) * ∑ u ∈ Finset.Icc ((q + 7) / 8) K,
      Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 64)) < 1 / 1000 := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hterm : ∀ u ∈ Finset.Icc ((q + 7) / 8) K,
        Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 64)) ≤ 1 / (1001 * (K : ℝ) ^ 2) := by
      intro u hu
      have hu_ge : (q + 7) / 8 ≤ u := (Finset.mem_Icc.mp hu).1
      have hu_d40 : (d : ℝ) / 40 ≤ (u : ℝ) := by
        have h1 : d ≤ 40 * u := by dsimp [q] at hu_ge; omega
        have h2 : (d : ℝ) ≤ 40 * (u : ℝ) := by exact_mod_cast h1
        linarith only [h2]
      have hexp_ge : 2 * Real.log (K : ℝ) + Real.log 1001 ≤
          (q : ℝ) * ℓ * (u : ℝ) / 64 := by
        have hlog1001 : Real.log 1001 ≤ 10 := by
          have h1001 : (1001 : ℝ) ≤ Real.exp 10 := by
            calc (1001 : ℝ) ≤ 2 ^ 10 := by norm_num
              _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he_gt2.le 10
              _ = Real.exp ((10 : ℕ) * 1) := (Real.exp_nat_mul 1 10).symm
              _ = Real.exp 10 := by norm_num
          calc Real.log 1001 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) h1001
            _ = 10 := Real.log_exp 10
        have hlogK_le : Real.log (K : ℝ) ≤ (d : ℝ) / 8192 * ℓ := by
          have h1 := mul_le_mul_of_nonneg_left hℓ_ge_base
            (show (0 : ℝ) ≤ (d : ℝ) / 8192 by positivity)
          linarith only [h1, hlogK]
        have hqu : (d : ℝ) * (d : ℝ) / 12800 * ℓ ≤ (q : ℝ) * ℓ * (u : ℝ) / 64 := by
          have h1 : (d : ℝ) / 5 * ((d : ℝ) / 40) ≤ (q : ℝ) * (u : ℝ) :=
            mul_le_mul hq_ge_d5 hu_d40 (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 hℓ_pos.le
          linarith only [h2]
        have hd_sq : (d : ℝ) ≤ (d : ℝ) * (d : ℝ) / 12800 := by nlinarith only [hd_ge_B]
        have hdℓ : (d : ℝ) * ℓ ≤ (d : ℝ) * (d : ℝ) / 12800 * ℓ :=
          mul_le_mul_of_nonneg_right hd_sq hℓ_pos.le
        nlinarith only [hlog1001, hlogK_le, hqu, hdℓ, hd_ge_B, hℓ_ge1]
      calc Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 64))
          ≤ Real.exp (-(2 * Real.log (K : ℝ) + Real.log 1001)) :=
            Real.exp_le_exp.mpr (by linarith only [hexp_ge])
        _ = (Real.exp (2 * Real.log (K : ℝ) + Real.log 1001))⁻¹ := Real.exp_neg _
        _ = (1001 * (K : ℝ) ^ 2)⁻¹ := by
            rw [Real.exp_add, Real.exp_log (by norm_num),
              show 2 * Real.log (K : ℝ) = ((2 : ℕ) : ℝ) * Real.log (K : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log hK_pos]
            ring
        _ = 1 / (1001 * (K : ℝ) ^ 2) := by rw [one_div]
    have hcard_Icc : ((Finset.Icc ((q + 7) / 8) K).card : ℝ) ≤ (K : ℝ) := by
      have h1 : (Finset.Icc ((q + 7) / 8) K).card ≤ K := by
        rw [Nat.card_Icc]; omega
      exact_mod_cast h1
    calc (K : ℝ) * ∑ u ∈ Finset.Icc ((q + 7) / 8) K,
          Real.exp (-((q : ℝ) * ℓ * (u : ℝ) / 64))
        ≤ (K : ℝ) * ∑ _u ∈ Finset.Icc ((q + 7) / 8) K, (1 / (1001 * (K : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hK_pos.le
      _ = (K : ℝ) * (((Finset.Icc ((q + 7) / 8) K).card : ℝ) *
            (1 / (1001 * (K : ℝ) ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ((K : ℝ) * (1 / (1001 * (K : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard_Icc (by positivity)) hK_pos.le
      _ = 1 / 1001 := by field_simp
      _ < 1 / 1000 := by norm_num
  exact ⟨hq128, hq_tau, hℓ_pos, hlogP, htail⟩

/-- Proposition 4.4 (Quantitative bounded-component size Ramsey lower bound).
With `B = 2 ^ 48` and `T = 1 + log (128 * Λ * Δ)`, if `d ≥ e * B * T` and
`log K ≤ (d / 8192) * log (d / (B * T))`, then every nonempty graph `G` with min degree `≥ d`,
max degree `≤ Δ`, and component orders `≤ K` satisfies `Λ * e(G) < sizeRamsey G G`. -/
theorem bounded_component_sizeRamsey_lower {Δ K : ℕ} :
    ∀ (d : ℕ), d ≤ Δ →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {Λ : ℝ},
        0 < n → 1 ≤ Λ →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, G.degree v ≤ Δ) →
        (∀ c : G.ConnectedComponent, (compVerts G c).card ≤ K) →
        Real.exp 1 * (2 : ℝ) ^ 48 * (1 + Real.log (128 * Λ * (Δ : ℝ))) ≤ (d : ℝ) →
        Real.log (K : ℝ) ≤
          ((d : ℝ) / 8192) *
            Real.log ((d : ℝ) / ((2 : ℝ) ^ 48 * (1 + Real.log (128 * Λ * (Δ : ℝ))))) →
        Λ * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
  classical
  suffices h : ∀ m d : ℕ, Δ - d = m → d ≤ Δ →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {Λ : ℝ},
        0 < n → 1 ≤ Λ →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, G.degree v ≤ Δ) →
        (∀ c : G.ConnectedComponent, (compVerts G c).card ≤ K) →
        Real.exp 1 * (2 : ℝ) ^ 48 * (1 + Real.log (128 * Λ * (Δ : ℝ))) ≤ (d : ℝ) →
        Real.log (K : ℝ) ≤
          ((d : ℝ) / 8192) *
            Real.log ((d : ℝ) / ((2 : ℝ) ^ 48 * (1 + Real.log (128 * Λ * (Δ : ℝ))))) →
        Λ * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) by
    intro d hdΔ
    exact h (Δ - d) d rfl hdΔ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro d hm hdΔ n G _ Λ hn hΛ hmin hmax hcomp hd_ge hlogK
    by_contra hnot
    push Not at hnot
    set B : ℝ := (2 : ℝ) ^ 48
    set T : ℝ := 1 + Real.log (128 * Λ * (Δ : ℝ))
    have hK1 : 1 ≤ K := by
      have hv₀ : Fin n := ⟨0, hn⟩
      have hne := compVerts_nonempty G (G.connectedComponentMk hv₀)
      exact (Finset.card_pos.mpr hne).trans_le (hcomp _)
    have hparams := prop44_palette_params hdΔ hK1 hΛ hd_ge hlogK
    rcases hparams with ⟨hq128, hq_tau, hℓ_pos, hlogP, htail⟩
    have hd_pos : 0 < d := by omega
    have hΔ_pos : 0 < Δ := by omega
    have heG_pos : 0 < G.edgeSet.ncard := by
      have hsum := two_mul_edgeSet_ncard_eq_sum_degree G
      have hlb : d * n ≤ ∑ v : Fin n, G.degree v := by
        calc d * n = ∑ _v : Fin n, d := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ => hmin v
      have : 0 < d * n := Nat.mul_pos hd_pos hn
      omega
    let s := 16 * d
    rcases greedy_dense_core_extraction (K := K) G hmax (show 1 ≤ s by dsimp [s]; omega) with
      ⟨V_rem, V_W, W, _, _, _, hW_cont, hW_min, hW_max, hW_comp, hloss, hW_edges, hrem_sparse⟩
    by_cases hbranch : (G.edgeSet.ncard : ℝ) / 4 ≤
        (G.edgeSet.ncard : ℝ) - ((inducedFin G V_rem).edgeSet.ncard : ℝ)
    · -- Dense-core removal cost ≥ e(G)/4: induct at degree s = 16 * d.
      have hΔVW : (G.edgeSet.ncard : ℝ) / 4 ≤ (Δ : ℝ) * (V_W.card : ℝ) := by
        have hloss_r : (G.edgeSet.ncard : ℝ) ≤
            ((inducedFin G V_rem).edgeSet.ncard : ℝ) + (Δ : ℝ) * (V_W.card : ℝ) := by
          exact_mod_cast hloss
        linarith
      have hVW_pos : 0 < V_W.card := by
        by_contra h0
        have h0' : V_W.card = 0 := by omega
        rw [h0'] at hΔVW
        have : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by exact_mod_cast heG_pos
        simp at hΔVW; linarith
      have hsΔ : s ≤ Δ := by
        have i₀ : Fin V_W.card := ⟨0, hVW_pos⟩
        exact (hW_min i₀).trans (hW_max i₀)
      have hWe_ge : (s : ℝ) * (G.edgeSet.ncard : ℝ) ≤
          8 * (Δ : ℝ) * (W.edgeSet.ncard : ℝ) := by
        have hWe_r : (s : ℝ) * (V_W.card : ℝ) ≤ 2 * (W.edgeSet.ncard : ℝ) := by
          exact_mod_cast hW_edges
        have h1 := mul_le_mul_of_nonneg_left hΔVW (show (0 : ℝ) ≤ (s : ℝ) by positivity)
        have h2 := mul_le_mul_of_nonneg_left hWe_r (show (0 : ℝ) ≤ (Δ : ℝ) by positivity)
        linarith
      set Λ₁ : ℝ := 8 * (Δ : ℝ) * Λ / (s : ℝ)
      have hΛ₁_ge1 : 1 ≤ Λ₁ := by
        dsimp [Λ₁]
        rw [le_div_iff₀ (by positivity)]
        have hsΔr : (s : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hsΔ
        have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := by positivity
        nlinarith only [hsΔr, hΛ, hΔnn]
      have hT1_le : 1 + Real.log (128 * Λ₁ * (Δ : ℝ)) ≤ 2 * T := by
        have h128_ge : (128 : ℝ) ≤ 128 * Λ * (Δ : ℝ) := by
          have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
          nlinarith only [hΛ, hΔr]
        have hprod : 128 * Λ₁ * (Δ : ℝ) ≤ (128 * Λ * (Δ : ℝ)) ^ 2 := by
          have h1 : 128 * Λ₁ * (Δ : ℝ) =
              (128 * Λ * (Δ : ℝ)) * (8 * (Δ : ℝ) / (s : ℝ)) := by
            dsimp [Λ₁]; ring
          rw [h1, sq]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by dsimp [s]; omega)
          have hΛs : (1 : ℝ) ≤ Λ * (s : ℝ) := one_le_mul_of_one_le_of_one_le hΛ hs1
          have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := by positivity
          nlinarith only [hΛs, hΔnn]
        have hlog1 : Real.log (128 * Λ₁ * (Δ : ℝ)) ≤
            2 * Real.log (128 * Λ * (Δ : ℝ)) := by
          calc Real.log (128 * Λ₁ * (Δ : ℝ))
              ≤ Real.log ((128 * Λ * (Δ : ℝ)) ^ 2) :=
                Real.log_le_log (by positivity) hprod
            _ = 2 * Real.log (128 * Λ * (Δ : ℝ)) := by rw [Real.log_pow]; norm_num
        dsimp [T]; linarith only [hlog1]
      set T₁ : ℝ := 1 + Real.log (128 * Λ₁ * (Δ : ℝ))
      have hB_pos : 0 < B := by positivity
      have hT_pos : 0 < T := by
        have h128_0 : (1 : ℝ) ≤ 128 * Λ * (Δ : ℝ) := by
          have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
          nlinarith only [hΛ, hΔr]
        have hlognn := Real.log_nonneg h128_0
        dsimp [T]; linarith only [hlognn]
      have hT₁_pos : 0 < T₁ := by
        have h128_1 : (1 : ℝ) ≤ 128 * Λ₁ * (Δ : ℝ) := by
          have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
          nlinarith only [hΛ₁_ge1, hΔr]
        have hlognn := Real.log_nonneg h128_1
        dsimp [T₁]; linarith only [hlognn]
      have hBT_pos : 0 < B * T := mul_pos hB_pos hT_pos
      have hBT₁_pos : 0 < B * T₁ := mul_pos hB_pos hT₁_pos
      have hs_r : (s : ℝ) = 16 * (d : ℝ) := by dsimp [s]; push_cast; ring
      have hs_ge : Real.exp 1 * B * T₁ ≤ (s : ℝ) := by
        have : Real.exp 1 * B * T₁ ≤ Real.exp 1 * B * (2 * T) :=
          mul_le_mul_of_nonneg_left hT1_le (by positivity)
        linarith
      have hratio_le : (d : ℝ) / (B * T) ≤ (s : ℝ) / (B * T₁) := by
        rw [div_le_div_iff₀ hBT_pos hBT₁_pos]
        have h1 : (d : ℝ) * (B * T₁) ≤ (d : ℝ) * (B * (2 * T)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hT1_le hB_pos.le) (by positivity)
        have h2 : (d : ℝ) * (B * (2 * T)) ≤ (s : ℝ) * (B * T) := by
          rw [hs_r]
          have hdBT : 0 ≤ (d : ℝ) * (B * T) := mul_nonneg (by positivity) hBT_pos.le
          linarith
        exact h1.trans h2
      have hlogK_s : Real.log (K : ℝ) ≤
          ((s : ℝ) / 8192) * Real.log ((s : ℝ) / (B * T₁)) := by
        have hlog_ge0 : 0 ≤ Real.log ((d : ℝ) / (B * T)) := by
          apply Real.log_nonneg
          rw [one_le_div hBT_pos]
          have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hBT_nn : (0 : ℝ) ≤ B * T := hBT_pos.le
          nlinarith only [he1, hBT_nn, hd_ge]
        have hlog_le : Real.log ((d : ℝ) / (B * T)) ≤ Real.log ((s : ℝ) / (B * T₁)) :=
          Real.log_le_log (div_pos (by exact_mod_cast hd_pos) hBT_pos) hratio_le
        calc Real.log (K : ℝ)
            ≤ ((d : ℝ) / 8192) * Real.log ((d : ℝ) / (B * T)) := hlogK
          _ ≤ ((s : ℝ) / 8192) * Real.log ((s : ℝ) / (B * T₁)) :=
              mul_le_mul (by linarith) hlog_le hlog_ge0 (by positivity)
      have hlt_m : Δ - s < m := by subst hm; dsimp [s]; omega
      have hW_ram := ih (Δ - s) hlt_m s rfl hsΔ W hVW_pos hΛ₁_ge1 hW_min hW_max hW_comp
        hs_ge hlogK_s
      have hW_le : (sizeRamsey W W : ℝ) ≤ (sizeRamsey G G : ℝ) := by
        exact_mod_cast sizeRamsey_mono_isContained hW_cont
      have hΛ₁W : (sizeRamsey G G : ℝ) ≤ Λ₁ * (W.edgeSet.ncard : ℝ) := by
        calc (sizeRamsey G G : ℝ) ≤ Λ * (G.edgeSet.ncard : ℝ) := hnot
          _ ≤ Λ₁ * (W.edgeSet.ncard : ℝ) := by
              dsimp [Λ₁]
              rw [show 8 * (Δ : ℝ) * Λ / (s : ℝ) * (W.edgeSet.ncard : ℝ) =
                Λ * (8 * (Δ : ℝ) * (W.edgeSet.ncard : ℝ)) / (s : ℝ) by ring,
                le_div_iff₀ (by positivity)]
              have := mul_le_mul_of_nonneg_left hWe_ge (show (0 : ℝ) ≤ Λ by positivity)
              linarith
      linarith
    · -- Residual branch: peel V_rem to min degree q = d / 4 and apply `palette_obstruction`.
      push Not at hbranch
      let q := d / 4
      let G_rem := inducedFin G V_rem
      rcases exists_peeled_core G_rem q with ⟨S₀, hS₀deg, hS₀edge⟩
      let gr := V_rem.orderEmbOfFin rfl
      let S : Finset (Fin n) := S₀.image gr
      have hSV : S ⊆ V_rem := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact V_rem.orderEmbOfFin_mem rfl i
      have hF_eq : (inducedFin G S).edgeSet.ncard = (inducedFin G_rem S₀).edgeSet.ncard := by
        have h1 := inducedFin_inducedFin_edgeSet_ncard G V_rem S₀
        simpa [S, gr, G_rem] using h1.symm
      have hVrem_le_n : V_rem.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ V_rem
      have hdn_le : d * n ≤ 2 * G.edgeSet.ncard := by
        rw [two_mul_edgeSet_ncard_eq_sum_degree]
        calc d * n = ∑ _v : Fin n, d := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ => hmin v
      have hpeel_loss : (q : ℝ) * (V_rem.card : ℝ) ≤ (G.edgeSet.ncard : ℝ) / 2 := by
        have h1 : 4 * q ≤ d := by dsimp [q]; omega
        have h2 : 4 * (q * V_rem.card) ≤ 2 * G.edgeSet.ncard := by
          calc 4 * (q * V_rem.card) = (4 * q) * V_rem.card := by ring
            _ ≤ d * n := Nat.mul_le_mul h1 hVrem_le_n
            _ ≤ 2 * G.edgeSet.ncard := hdn_le
        have h2r : 4 * ((q : ℝ) * (V_rem.card : ℝ)) ≤ 2 * (G.edgeSet.ncard : ℝ) := by
          exact_mod_cast h2
        linarith
      have heF_ge : (G.edgeSet.ncard : ℝ) / 4 ≤ ((inducedFin G S).edgeSet.ncard : ℝ) := by
        have hS₀_r : ((G_rem.edgeSet.ncard : ℤ) : ℝ) -
            ((q : ℤ) : ℝ) * (((V_rem.card : ℤ) - (S₀.card : ℤ) : ℤ) : ℝ) ≤
            (((inducedFin G_rem S₀).edgeSet.ncard : ℤ) : ℝ) := by
          exact_mod_cast hS₀edge
        push_cast at hS₀_r
        have hS₀_nn : (0 : ℝ) ≤ (q : ℝ) * (S₀.card : ℝ) := by positivity
        rw [hF_eq]
        linarith
      have heF_pos : 0 < (inducedFin G S).edgeSet.ncard := by
        have : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by exact_mod_cast heG_pos
        have : (0 : ℝ) < ((inducedFin G S).edgeSet.ncard : ℝ) := by linarith
        exact_mod_cast this
      have hS_pos : 0 < S.card := by
        by_contra h0
        have h0' : S.card = 0 := by omega
        have hemp : S = ∅ := Finset.card_eq_zero.mp h0'
        rw [hemp] at heF_pos
        have h2 : 2 * (inducedFin G ∅).edgeSet.ncard = 0 := by
          rw [two_mul_inducedFin_edgeSet_ncard]; simp
        omega
      let F := inducedFin G S
      have hF_min : ∀ i : Fin S.card, q ≤ F.degree i := by
        intro i
        rw [inducedFin_degree_eq]
        have hiS : S.orderEmbOfFin rfl i ∈ S := S.orderEmbOfFin_mem rfl i
        rcases Finset.mem_image.mp hiS with ⟨j, hjS₀, hgj⟩
        have hdeg := hS₀deg j hjS₀
        have hcard_le : (S₀.filter (G_rem.Adj j)).card ≤
            (S.filter (G.Adj (S.orderEmbOfFin rfl i))).card := by
          rw [← hgj]
          refine Finset.card_le_card_of_injOn gr ?_ (fun _ _ _ _ h => gr.injective h)
          intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hkS₀, hadj⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem gr hkS₀, hadj⟩
        exact hdeg.trans hcard_le
      have hF_max : ∀ i : Fin S.card, F.degree i ≤ Δ := fun i =>
        (inducedFin_degree_le G S i).trans (hmax _)
      have hF_cont : F.IsContained G := inducedFin_isContained G S
      have hF_comp : ∀ c : F.ConnectedComponent, (compVerts F c).card ≤ K := by
        rcases hF_cont with ⟨φ⟩
        exact fun c => compVerts_card_le_of_isContained φ hcomp c
      have hF_sparse : ∀ U : Finset (Fin S.card), U.card ≤ K →
          (inducedFin F U).edgeSet.ncard ≤ s * U.card := by
        intro U hUK
        rw [inducedFin_inducedFin_edgeSet_ncard]
        let U' := U.image (S.orderEmbOfFin rfl)
        have hU'V : U' ⊆ V_rem := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact hSV (S.orderEmbOfFin_mem rfl i)
        have hU'card : U'.card = U.card :=
          Finset.card_image_of_injective U (S.orderEmbOfFin rfl).injective
        simpa [hU'card] using hrem_sparse U' hU'V (hU'card.le.trans hUK)
      have hF_ram := palette_obstruction F hS_pos hq128 hF_min hF_max hF_comp hq_tau hF_sparse
        (show (1 : ℝ) ≤ 4 * Λ by linarith) hℓ_pos hlogP htail
      have hF_le : (sizeRamsey F F : ℝ) ≤ (sizeRamsey G G : ℝ) := by
        exact_mod_cast sizeRamsey_mono_isContained hF_cont
      have h4Λ : (sizeRamsey G G : ℝ) ≤ 4 * Λ * (F.edgeSet.ncard : ℝ) := by
        calc (sizeRamsey G G : ℝ) ≤ Λ * (G.edgeSet.ncard : ℝ) := hnot
          _ ≤ 4 * Λ * (F.edgeSet.ncard : ℝ) := by nlinarith only [hΛ, heF_ge]
      linarith only [hF_ram, hF_le, h4Λ]

/-- Proposition 4.5 (Local sparsity reduction): exact match to
`Ws44Main.LocalSparsityReductionHyp`. -/
theorem local_sparsity_reduction :
    ∀ (A B M : ℝ), 1 ≤ A → 1 ≤ B → 1 ≤ M →
      ∃ (C_AB : ℝ) (d₀ : ℕ), 1 ≤ C_AB ∧ 16 ≤ d₀ ∧
        ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          d₀ ≤ d → 0 < n →
          (∀ v : Fin n, d ≤ G.degree v) →
          (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ B) →
          (sizeRamsey G G : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ) →
          ∃ (S : Finset (Fin n)),
            S.Nonempty ∧
            (G.edgeSet.ncard : ℝ) / 4 ≤ ((inducedFin G S).edgeSet.ncard : ℝ) ∧
            (∀ i : Fin S.card, d / 4 ≤ (inducedFin G S).degree i) ∧
            (∀ i : Fin S.card, ((inducedFin G S).degree i : ℝ) ≤ (d : ℝ) ^ B) ∧
            (∀ U : Finset (Fin S.card), (U.card : ℝ) ≤ ((d / 4 : ℕ) : ℝ) ^ A →
              ((inducedFin (inducedFin G S) U).edgeSet.ncard : ℝ) ≤
                C_AB * Real.log ((d / 4 : ℕ) : ℝ) * (U.card : ℝ)) ∧
            (sizeRamsey (inducedFin G S) (inducedFin G S) : ℝ) ≤
              20 * M * ((d / 4 : ℕ) : ℝ) * ((inducedFin G S).edgeSet.ncard : ℝ) := by
  classical
  intro A B M hA hB hM
  let C_s : ℝ := (2 : ℝ) ^ 52 * (2 * B + 6) + 8192 * (A + 2)
  let C_AB : ℝ := 2 * (C_s + 1)
  have hCs_ge : (1 : ℝ) ≤ C_s := by dsimp [C_s]; linarith only [hA, hB]
  have hCAB_ge : (1 : ℝ) ≤ C_AB := by dsimp [C_AB]; linarith only [hCs_ge]
  let d₀ : ℕ := max 20 (Nat.ceil (8 * M + 1))
  refine ⟨C_AB, d₀, hCAB_ge, (show 16 ≤ 20 by omega).trans (le_max_left _ _), ?_⟩
  intro d n G _ hd₀ hn hmin hmax hram
  have hd20 : 20 ≤ d := (le_max_left _ _).trans hd₀
  have hd16 : 16 ≤ d := by omega
  have hd_gt_8M : 8 * M < (d : ℝ) := by
    have h1 : Nat.ceil (8 * M + 1) ≤ d := (le_max_right _ _).trans hd₀
    have h2 : 8 * M + 1 ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd_ge16 : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
  have hlogd_ge2 : (2 : ℝ) ≤ Real.log (d : ℝ) := by
    have h16 : Real.exp 2 ≤ 16 := by
      have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      calc Real.exp 2 = Real.exp ((2 : ℕ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 2
        _ ≤ 16 := by norm_num
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (Real.exp_pos 2) (h16.trans hd_ge16)
  have heG_pos : 0 < G.edgeSet.ncard := by
    have hsum := two_mul_edgeSet_ncard_eq_sum_degree G
    have hlb : d * n ≤ ∑ v : Fin n, G.degree v := by
      calc d * n = ∑ _v : Fin n, d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ => hmin v
    have : 0 < d * n := Nat.mul_pos (by omega) hn
    omega
  let Δ : ℕ := Nat.floor ((d : ℝ) ^ B)
  have hmaxΔ : ∀ v : Fin n, G.degree v ≤ Δ := fun v => Nat.le_floor (hmax v)
  have hΔ_le_r : (Δ : ℝ) ≤ (d : ℝ) ^ B := Nat.floor_le (by positivity)
  have hΔ_pos : 0 < Δ := by
    have hv₀ : Fin n := ⟨0, hn⟩
    have : 16 ≤ G.degree hv₀ := hd16.trans (hmin hv₀)
    have := hmaxΔ hv₀
    omega
  let K : ℕ := Nat.ceil ((d : ℝ) ^ (A + 1))
  let s : ℕ := Nat.ceil (C_s * Real.log (d : ℝ))
  have hs1 : 1 ≤ s := by
    have h1 : (1 : ℝ) ≤ C_s * Real.log (d : ℝ) := by nlinarith only [hCs_ge, hlogd_ge2]
    have : 0 < s := Nat.ceil_pos.mpr (by linarith only [h1])
    omega
  rcases greedy_dense_core_extraction (K := K) G hmaxΔ hs1 with
    ⟨V_rem, V_W, W, _, _, _, hW_cont, hW_min, hW_max, hW_comp, hloss, hW_edges, hrem_sparse⟩
  have hnot_dense : ¬((G.edgeSet.ncard : ℝ) / 4 ≤
      (G.edgeSet.ncard : ℝ) - ((inducedFin G V_rem).edgeSet.ncard : ℝ)) := by
    intro hbranch
    have hΔVW : (G.edgeSet.ncard : ℝ) / 4 ≤ (Δ : ℝ) * (V_W.card : ℝ) := by
      have hloss_r : (G.edgeSet.ncard : ℝ) ≤
          ((inducedFin G V_rem).edgeSet.ncard : ℝ) + (Δ : ℝ) * (V_W.card : ℝ) := by
        exact_mod_cast hloss
      linarith
    have hVW_pos : 0 < V_W.card := by
      by_contra h0
      have h0' : V_W.card = 0 := by omega
      rw [h0'] at hΔVW
      have : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by exact_mod_cast heG_pos
      simp at hΔVW; linarith
    have hsΔ : s ≤ Δ := by
      have i₀ : Fin V_W.card := ⟨0, hVW_pos⟩
      exact (hW_min i₀).trans (hW_max i₀)
    have hWe_ge : (s : ℝ) * (G.edgeSet.ncard : ℝ) ≤
        8 * (Δ : ℝ) * (W.edgeSet.ncard : ℝ) := by
      have hWe_r : (s : ℝ) * (V_W.card : ℝ) ≤ 2 * (W.edgeSet.ncard : ℝ) := by
        exact_mod_cast hW_edges
      have h1 := mul_le_mul_of_nonneg_left hΔVW (show (0 : ℝ) ≤ (s : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hWe_r (show (0 : ℝ) ≤ (Δ : ℝ) by positivity)
      linarith
    set Λ : ℝ := (d : ℝ) ^ (B + 3)
    have hΛ1 : 1 ≤ Λ := Real.one_le_rpow (by linarith) (by linarith)
    set T : ℝ := 1 + Real.log (128 * Λ * (Δ : ℝ))
    have hT_le : T ≤ (2 * B + 6) * Real.log (d : ℝ) := by
      have h128 : (128 : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith only [hd_ge16]
      have hprod : 128 * Λ * (Δ : ℝ) ≤ (d : ℝ) ^ (2 * B + 5) := by
        calc 128 * Λ * (Δ : ℝ)
            ≤ (d : ℝ) ^ (2 : ℝ) * (d : ℝ) ^ (B + 3) * (d : ℝ) ^ B := by
              have h1 := mul_le_mul_of_nonneg_right h128 (show (0 : ℝ) ≤ Λ by positivity)
              exact mul_le_mul h1 hΔ_le_r (by positivity) (by positivity)
          _ = (d : ℝ) ^ (2 * B + 5) := by
              rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]; ring_nf
      have hlog : Real.log (128 * Λ * (Δ : ℝ)) ≤ (2 * B + 5) * Real.log (d : ℝ) := by
        calc Real.log (128 * Λ * (Δ : ℝ))
            ≤ Real.log ((d : ℝ) ^ (2 * B + 5)) := Real.log_le_log (by positivity) hprod
          _ = (2 * B + 5) * Real.log (d : ℝ) := Real.log_rpow hd_pos _
      dsimp [T]; linarith
    have hT_pos : 0 < T := by
      have h128_1 : (1 : ℝ) ≤ 128 * Λ * (Δ : ℝ) := by
        have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
        nlinarith only [hΛ1, hΔr]
      have hlognn := Real.log_nonneg h128_1
      dsimp [T]; linarith only [hlognn]
    have hs_ge_Cs : C_s * Real.log (d : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
    have hs_ge_eBT : Real.exp 1 * (2 : ℝ) ^ 48 * T ≤ (s : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h1 : Real.exp 1 * (2 : ℝ) ^ 48 * T ≤
          (2 : ℝ) ^ 52 * (2 * B + 6) * Real.log (d : ℝ) := by
        have h2 : Real.exp 1 * (2 : ℝ) ^ 48 ≤ (2 : ℝ) ^ 52 := by linarith only [he3]
        have h3 := mul_le_mul h2 hT_le hT_pos.le (by positivity)
        linarith only [h3]
      have h4 : (2 : ℝ) ^ 52 * (2 * B + 6) * Real.log (d : ℝ) ≤ C_s * Real.log (d : ℝ) := by
        dsimp [C_s]
        have hA2 : (0 : ℝ) ≤ 8192 * (A + 2) := by linarith only [hA]
        have hlognn : (0 : ℝ) ≤ Real.log (d : ℝ) := by linarith only [hlogd_ge2]
        nlinarith only [hA2, hlognn]
      linarith only [h1, h4, hs_ge_Cs]
    have hlogK_le : Real.log (K : ℝ) ≤ (A + 2) * Real.log (d : ℝ) := by
      have hK_le : (K : ℝ) ≤ (d : ℝ) ^ (A + 2) := by
        have h1 : (K : ℝ) < (d : ℝ) ^ (A + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (1 : ℝ) ≤ (d : ℝ) ^ (A + 1) := Real.one_le_rpow (by linarith) (by linarith)
        have h3 : 2 * (d : ℝ) ^ (A + 1) ≤ (d : ℝ) * (d : ℝ) ^ (A + 1) := by
          nlinarith only [hd_ge16, h2]
        have h4 : (d : ℝ) * (d : ℝ) ^ (A + 1) = (d : ℝ) ^ (A + 2) := by
          rw [mul_comm, ← Real.rpow_add_one hd_pos.ne']; ring_nf
        linarith only [h1, h2, h3, h4]
      have hK_pos : (0 : ℝ) < (K : ℝ) := by
        have : 0 < K := Nat.ceil_pos.mpr (by positivity)
        exact_mod_cast this
      calc Real.log (K : ℝ) ≤ Real.log ((d : ℝ) ^ (A + 2)) := Real.log_le_log hK_pos hK_le
        _ = (A + 2) * Real.log (d : ℝ) := Real.log_rpow hd_pos _
    have hlogK_s : Real.log (K : ℝ) ≤
        ((s : ℝ) / 8192) * Real.log ((s : ℝ) / ((2 : ℝ) ^ 48 * T)) := by
      have hlog_ge1 : (1 : ℝ) ≤ Real.log ((s : ℝ) / ((2 : ℝ) ^ 48 * T)) := by
        have hge : Real.exp 1 ≤ (s : ℝ) / ((2 : ℝ) ^ 48 * T) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith only [hs_ge_eBT])
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((s : ℝ) / ((2 : ℝ) ^ 48 * T)) := Real.log_le_log (Real.exp_pos 1) hge
      have h1 : (A + 2) * Real.log (d : ℝ) ≤ (s : ℝ) / 8192 := by
        have h2 : 8192 * (A + 2) * Real.log (d : ℝ) ≤ C_s * Real.log (d : ℝ) := by
          dsimp [C_s]
          have hB6 : (0 : ℝ) ≤ (2 : ℝ) ^ 52 * (2 * B + 6) := by linarith only [hB]
          have hlognn : (0 : ℝ) ≤ Real.log (d : ℝ) := by linarith only [hlogd_ge2]
          nlinarith only [hB6, hlognn]
        linarith only [h2, hs_ge_Cs]
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) / 8192 := by positivity
      calc Real.log (K : ℝ) ≤ (A + 2) * Real.log (d : ℝ) := hlogK_le
        _ ≤ (s : ℝ) / 8192 := h1
        _ ≤ ((s : ℝ) / 8192) * Real.log ((s : ℝ) / ((2 : ℝ) ^ 48 * T)) := by
            nlinarith only [hs_nn, hlog_ge1]
    have hW_ram := bounded_component_sizeRamsey_lower s hsΔ W hVW_pos hΛ1
      hW_min hW_max hW_comp hs_ge_eBT hlogK_s
    have hW_le : (sizeRamsey W W : ℝ) ≤ (sizeRamsey G G : ℝ) := by
      exact_mod_cast sizeRamsey_mono_isContained hW_cont
    have hΛW_gt : M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < Λ * (W.edgeSet.ncard : ℝ) := by
      have hΛ_eq : Λ = (d : ℝ) ^ B * (d : ℝ) ^ (3 : ℕ) := by
        dsimp [Λ]
        rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_add hd_pos]; ring_nf
      have hW_lb : (s : ℝ) * (G.edgeSet.ncard : ℝ) / (8 * (d : ℝ) ^ B) ≤
          (W.edgeSet.ncard : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hWnn : (0 : ℝ) ≤ (W.edgeSet.ncard : ℝ) := by positivity
        have h1 : 8 * (Δ : ℝ) * (W.edgeSet.ncard : ℝ) ≤
            8 * (d : ℝ) ^ B * (W.edgeSet.ncard : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hΔ_le_r]) hWnn
        linarith only [hWe_ge, h1]
      have h1 : (s : ℝ) * (d : ℝ) ^ (3 : ℕ) / 8 * (G.edgeSet.ncard : ℝ) ≤
          Λ * (W.edgeSet.ncard : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hW_lb (show (0 : ℝ) ≤ Λ by positivity)
        have h3 : Λ * ((s : ℝ) * (G.edgeSet.ncard : ℝ) / (8 * (d : ℝ) ^ B)) =
            (s : ℝ) * (d : ℝ) ^ (3 : ℕ) / 8 * (G.edgeSet.ncard : ℝ) := by
          rw [hΛ_eq]
          have hdB_ne : (d : ℝ) ^ B ≠ 0 := by positivity
          field_simp [hdB_ne]
        linarith only [h2, h3]
      have h2 : M * (d : ℝ) < (s : ℝ) * (d : ℝ) ^ (3 : ℕ) / 8 := by
        have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        have hM_lt : 8 * M < (d : ℝ) ^ 2 := by nlinarith only [hd_gt_8M, hd_ge16]
        have hd3 : (d : ℝ) ^ (3 : ℕ) = (d : ℝ) * (d : ℝ) ^ 2 := by ring
        rw [hd3]
        have hM_d : 8 * M * (d : ℝ) < (d : ℝ) * (d : ℝ) ^ 2 := by nlinarith only [hM_lt, hd_pos]
        have hd3_nn : (0 : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ 2 := by positivity
        have hs_d3 : (d : ℝ) * (d : ℝ) ^ 2 ≤ (s : ℝ) * ((d : ℝ) * (d : ℝ) ^ 2) := by
          nlinarith only [hs_ge1, hd3_nn]
        linarith only [hM_d, hs_d3]
      have heG_r : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by exact_mod_cast heG_pos
      have h3 := mul_lt_mul_of_pos_right h2 heG_r
      linarith only [h1, h3]
    linarith only [hW_ram, hW_le, hΛW_gt, hram]
  push Not at hnot_dense
  -- Residual branch: peel V_rem to min degree q = d / 4.
  let q := d / 4
  let G_rem := inducedFin G V_rem
  rcases exists_peeled_core G_rem q with ⟨S₀, hS₀deg, hS₀edge⟩
  let gr := V_rem.orderEmbOfFin rfl
  let S : Finset (Fin n) := S₀.image gr
  have hSV : S ⊆ V_rem := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact V_rem.orderEmbOfFin_mem rfl i
  have hF_eq : (inducedFin G S).edgeSet.ncard = (inducedFin G_rem S₀).edgeSet.ncard := by
    have h1 := inducedFin_inducedFin_edgeSet_ncard G V_rem S₀
    simpa [S, gr, G_rem] using h1.symm
  have hVrem_le_n : V_rem.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ V_rem
  have hdn_le : d * n ≤ 2 * G.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard_eq_sum_degree]
    calc d * n = ∑ _v : Fin n, d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ => hmin v
  have hpeel_loss : (q : ℝ) * (V_rem.card : ℝ) ≤ (G.edgeSet.ncard : ℝ) / 2 := by
    have h1 : 4 * q ≤ d := by dsimp [q]; omega
    have h2 : 4 * (q * V_rem.card) ≤ 2 * G.edgeSet.ncard := by
      calc 4 * (q * V_rem.card) = (4 * q) * V_rem.card := by ring
        _ ≤ d * n := Nat.mul_le_mul h1 hVrem_le_n
        _ ≤ 2 * G.edgeSet.ncard := hdn_le
    have h2r : 4 * ((q : ℝ) * (V_rem.card : ℝ)) ≤ 2 * (G.edgeSet.ncard : ℝ) := by
      exact_mod_cast h2
    linarith
  have heF_ge : (G.edgeSet.ncard : ℝ) / 4 ≤ ((inducedFin G S).edgeSet.ncard : ℝ) := by
    have hS₀_r : ((G_rem.edgeSet.ncard : ℤ) : ℝ) -
        ((q : ℤ) : ℝ) * (((V_rem.card : ℤ) - (S₀.card : ℤ) : ℤ) : ℝ) ≤
        (((inducedFin G_rem S₀).edgeSet.ncard : ℤ) : ℝ) := by
      exact_mod_cast hS₀edge
    push_cast at hS₀_r
    have hS₀_nn : (0 : ℝ) ≤ (q : ℝ) * (S₀.card : ℝ) := by positivity
    rw [hF_eq]
    linarith
  have hSne : S.Nonempty := by
    by_contra h0
    have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
    rw [hemp] at heF_ge
    have h2 : 2 * (inducedFin G ∅).edgeSet.ncard = 0 := by
      rw [two_mul_inducedFin_edgeSet_ncard]; simp
    have h0' : (inducedFin G ∅).edgeSet.ncard = 0 := by omega
    rw [h0'] at heF_ge
    have : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by exact_mod_cast heG_pos
    simp at heF_ge; linarith
  have hF_min : ∀ i : Fin S.card, q ≤ (inducedFin G S).degree i := by
    intro i
    rw [inducedFin_degree_eq]
    have hiS : S.orderEmbOfFin rfl i ∈ S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_image.mp hiS with ⟨j, hjS₀, hgj⟩
    have hdeg := hS₀deg j hjS₀
    have hcard_le : (S₀.filter (G_rem.Adj j)).card ≤
        (S.filter (G.Adj (S.orderEmbOfFin rfl i))).card := by
      rw [← hgj]
      refine Finset.card_le_card_of_injOn gr ?_ (fun _ _ _ _ h => gr.injective h)
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkS₀, hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem gr hkS₀, hadj⟩
    exact hdeg.trans hcard_le
  have hF_max : ∀ i : Fin S.card, ((inducedFin G S).degree i : ℝ) ≤ (d : ℝ) ^ B := fun i =>
    le_trans (by exact_mod_cast inducedFin_degree_le G S i) (hmax _)
  have hF_sparse : ∀ U : Finset (Fin S.card), (U.card : ℝ) ≤ (q : ℝ) ^ A →
      ((inducedFin (inducedFin G S) U).edgeSet.ncard : ℝ) ≤
        C_AB * Real.log (q : ℝ) * (U.card : ℝ) := by
    intro U hU
    have hq_le_d : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show q ≤ d by dsimp [q]; omega)
    have hU_le_K : U.card ≤ K := by
      have h1 : (U.card : ℝ) ≤ (d : ℝ) ^ (A + 1) := by
        calc (U.card : ℝ) ≤ (q : ℝ) ^ A := hU
          _ ≤ (d : ℝ) ^ A := Real.rpow_le_rpow (by positivity) hq_le_d (by linarith)
          _ ≤ (d : ℝ) ^ (A + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact_mod_cast (h1.trans (Nat.le_ceil _))
    rw [inducedFin_inducedFin_edgeSet_ncard]
    let U' := U.image (S.orderEmbOfFin rfl)
    have hU'V : U' ⊆ V_rem := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hSV (S.orderEmbOfFin_mem rfl i)
    have hU'card : U'.card = U.card :=
      Finset.card_image_of_injective U (S.orderEmbOfFin rfl).injective
    have hnat : (inducedFin G U').edgeSet.ncard ≤ s * U.card :=
      (hrem_sparse U' hU'V (hU'card.le.trans hU_le_K)).trans_eq (by rw [hU'card])
    have hnat_r : ((inducedFin G U').edgeSet.ncard : ℝ) ≤ (s : ℝ) * (U.card : ℝ) := by
      exact_mod_cast hnat
    have hlogd_le_2logq : Real.log (d : ℝ) ≤ 2 * Real.log (q : ℝ) := by
      have hq5 : 5 ≤ q := by dsimp [q]; omega
      have hd_le_q2 : d ≤ q ^ 2 := by
        have h1 : d ≤ 4 * q + 3 := by dsimp [q]; omega
        have h2 : 4 * q + 3 ≤ q * q := by nlinarith only [hq5]
        simpa [sq] using h1.trans h2
      have hd_le_q2r : (d : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hd_le_q2
      calc Real.log (d : ℝ) ≤ Real.log ((q : ℝ) ^ 2) := Real.log_le_log hd_pos hd_le_q2r
        _ = 2 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
    have hs_le : (s : ℝ) ≤ C_AB * Real.log (q : ℝ) := by
      have h1 : (s : ℝ) < C_s * Real.log (d : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (s : ℝ) ≤ (C_s + 1) * Real.log (d : ℝ) := by linarith
      dsimp [C_AB]
      have h3 := mul_le_mul_of_nonneg_left hlogd_le_2logq (show (0 : ℝ) ≤ C_s + 1 by linarith)
      linarith
    exact hnat_r.trans (mul_le_mul_of_nonneg_right hs_le (by positivity))
  have hF_ram : (sizeRamsey (inducedFin G S) (inducedFin G S) : ℝ) ≤
      20 * M * (q : ℝ) * ((inducedFin G S).edgeSet.ncard : ℝ) := by
    have hmono : (sizeRamsey (inducedFin G S) (inducedFin G S) : ℝ) ≤
        (sizeRamsey G G : ℝ) := by
      exact_mod_cast sizeRamsey_mono_isContained (inducedFin_isContained G S)
    have hd_le_5q : (d : ℝ) ≤ 5 * (q : ℝ) := by
      have : d ≤ 5 * q := by dsimp [q]; omega
      exact_mod_cast this
    calc (sizeRamsey (inducedFin G S) (inducedFin G S) : ℝ)
        ≤ (sizeRamsey G G : ℝ) := hmono
      _ ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ) := hram
      _ ≤ M * (5 * (q : ℝ)) * (4 * ((inducedFin G S).edgeSet.ncard : ℝ)) := by
          have h1 : M * (d : ℝ) ≤ M * (5 * (q : ℝ)) := by nlinarith only [hM, hd_le_5q]
          have h2 : (G.edgeSet.ncard : ℝ) ≤
              4 * ((inducedFin G S).edgeSet.ncard : ℝ) := by linarith
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 20 * M * (q : ℝ) * ((inducedFin G S).edgeSet.ncard : ℝ) := by ring
  exact ⟨S, hSne, heF_ge, hF_min, hF_max, hF_sparse, hF_ram⟩

end Erdos911Ws44
