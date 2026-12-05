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
# Signed Fractional Localization for Chordal Graphs

This file formalizes Section 3.1–3.2 of the bounded-clique fractional localization argument
for chordal graphs (`s = 0`):
- Strong LP duality for the fractional `L`-clique partition number `qLStar G L` via
  `geometric_hahn_banach_closed_point`.
- Lemma 3.1: maximal positive clique-star estimate and quadratic stability bound.
- Lemma 3.2: signed fractional cover bound via uniform permutation averaging on forward cliques.
- Theorem 3.3: structural stability from `qLStar G L ≥ (1/6 - η₀) n²`.
-/

@[expose] public section

namespace Ws59Dual

open Finset SimpleGraph

/-- The finset of cliques of `G` with order in `[2, L]`. -/
def cliqueFam {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : ℕ) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun Q ↦ 2 ≤ Q.card ∧ Q.card ≤ L ∧ G.IsClique (Q : Set (Fin n)))

/-- Edges of `G` whose endpoints both lie in `S`. -/
def edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ S)

/-- A fractional `L`-clique edge partition of `G`. -/
def IsFracPartition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : ℕ)
    (x : Finset (Fin n) → ℝ) : Prop :=
  (∀ Q, 0 ≤ x Q) ∧
  (∀ Q, Q ∉ cliqueFam G L → x Q = 0) ∧
  ∀ e ∈ G.edgeFinset, ∑ Q ∈ (cliqueFam G L).filter (fun Q ↦ ∀ v ∈ e, v ∈ Q), x Q = 1

/-- Fractional `L`-clique partition number `q_L^*(G)`. -/
noncomputable def qLStar {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : ℕ) : ℝ :=
  sInf { t : ℝ | ∃ x, IsFracPartition G L x ∧ ∑ Q ∈ cliqueFam G L, x Q = t }

/-- A feasible dual edge-weighting for cliques of order `2 .. L`. -/
def IsDualFeasible {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : ℕ)
    (z : Sym2 (Fin n) → ℝ) : Prop :=
  ∀ Q ∈ cliqueFam G L, ∑ e ∈ edgesIn G Q, z e ≤ 1

/-- Every edge of `G` belongs to `cliqueFam G L` as a 2-clique when `2 ≤ L`. -/
lemma edge_toFinset_mem_cliqueFam {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : ℕ} (hL : 2 ≤ L) {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    e.toFinset ∈ cliqueFam G L := by
  induction e using Sym2.ind with
  | h a b =>
    have hab : G.Adj a b := mem_edgeFinset.mp he
    simp only [cliqueFam, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Sym2.toFinset_mk_eq, Finset.card_pair hab.ne, Finset.coe_pair]
    exact ⟨le_rfl, hL, SimpleGraph.isClique_pair.mpr (fun _ ↦ hab)⟩

lemma edgesIn_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    edgesIn G e.toFinset = {e} := by
  ext e'
  simp only [edgesIn, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he', hsub⟩
    induction e using Sym2.ind with
    | h a b =>
      induction e' using Sym2.ind with
      | h c d =>
        have hcd : c ≠ d := (mem_edgeFinset.mp he').ne
        have hc : c ∈ ({a, b} : Finset (Fin n)) := by
          simpa [Sym2.toFinset_mk_eq] using hsub c (by simp)
        have hd : d ∈ ({a, b} : Finset (Fin n)) := by
          simpa [Sym2.toFinset_mk_eq] using hsub d (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact (hcd rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hcd rfl).elim
  · rintro rfl
    exact ⟨he, fun v hv ↦ Sym2.mem_toFinset.mpr hv⟩

lemma dual_le_one_on_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : ℕ} (hL : 2 ≤ L) {z : Sym2 (Fin n) → ℝ} (hz : IsDualFeasible G L z)
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    z e ≤ 1 := by
  have h1 := hz e.toFinset (edge_toFinset_mem_cliqueFam G hL he)
  rwa [edgesIn_pair G he, Finset.sum_singleton] at h1

lemma isFracPartition_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : ℕ} (hL : 2 ≤ L) :
    ∃ x, IsFracPartition G L x ∧ ∑ Q ∈ cliqueFam G L, x Q = (G.edgeFinset.card : ℝ) := by
  classical
  refine ⟨fun Q ↦ if Q.card = 2 ∧ Q ∈ cliqueFam G L then 1 else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro Q; dsimp; split_ifs <;> norm_num
  · intro Q hQ; simp [hQ]
  · intro e he
    have hmem : e.toFinset ∈ (cliqueFam G L).filter (fun Q ↦ ∀ v ∈ e, v ∈ Q) := by
      simp only [Finset.mem_filter]
      exact ⟨edge_toFinset_mem_cliqueFam G hL he, fun v hv ↦ Sym2.mem_toFinset.mpr hv⟩
    rw [Finset.sum_eq_single e.toFinset]
    · have hcard : e.toFinset.card = 2 := by
        induction e using Sym2.ind with
        | h a b =>
          have hab : G.Adj a b := mem_edgeFinset.mp he
          rw [Sym2.toFinset_mk_eq, Finset.card_pair hab.ne]
      simp [hcard, edge_toFinset_mem_cliqueFam G hL he]
    · intro Q hQ hne
      simp only [Finset.mem_filter] at hQ
      split_ifs with h2
      · exfalso
        apply hne
        have hsub : e.toFinset ⊆ Q := fun v hv ↦ hQ.2 v (Sym2.mem_toFinset.mp hv)
        have hcard : e.toFinset.card = 2 := by
          induction e using Sym2.ind with
          | h a b =>
            have hab : G.Adj a b := mem_edgeFinset.mp he
            rw [Sym2.toFinset_mk_eq, Finset.card_pair hab.ne]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      · rfl
    · intro h; exact (h hmem).elim
  · have hbij : ((cliqueFam G L).filter (fun Q ↦ Q.card = 2)).card = G.edgeFinset.card := by
      refine (Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_).symm
      · intro e he
        simp only [Finset.mem_filter]
        refine ⟨edge_toFinset_mem_cliqueFam G hL he, ?_⟩
        induction e using Sym2.ind with
        | h a b =>
          have hab : G.Adj a b := mem_edgeFinset.mp he
          rw [Sym2.toFinset_mk_eq, Finset.card_pair hab.ne]
      · intro e₁ he₁ e₂ he₂ hEq
        induction e₁ using Sym2.ind with
        | h a b =>
          have hab : G.Adj a b := mem_edgeFinset.mp he₁
          have ha : a ∈ e₂ := Sym2.mem_toFinset.mp (by rw [← hEq]; simp)
          have hb : b ∈ e₂ := Sym2.mem_toFinset.mp (by rw [← hEq]; simp)
          exact ((Sym2.mem_and_mem_iff hab.ne).mp ⟨ha, hb⟩).symm
      · intro Q hQ
        simp only [Finset.mem_filter, cliqueFam, Finset.mem_univ, true_and] at hQ
        rcases Finset.card_eq_two.mp hQ.2 with ⟨a, b, hab, rfl⟩
        have hadj : G.Adj a b := hQ.1.2.2 (by simp) (by simp) hab
        exact ⟨s(a, b), mem_edgeFinset.mpr hadj, by simp [Sym2.toFinset_mk_eq]⟩
    calc ∑ Q ∈ cliqueFam G L, (if Q.card = 2 ∧ Q ∈ cliqueFam G L then (1 : ℝ) else 0)
        = ∑ Q ∈ (cliqueFam G L).filter (fun Q ↦ Q.card = 2), (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun Q hQ ↦ by simp [hQ]
      _ = (((cliqueFam G L).filter (fun Q ↦ Q.card = 2)).card : ℝ) := by simp
      _ = (G.edgeFinset.card : ℝ) := by rw [hbij]

lemma qLStar_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : ℕ) :
    0 ≤ qLStar G L := by
  unfold qLStar
  apply Real.sInf_nonneg
  rintro t ⟨x, hx, rfl⟩
  exact Finset.sum_nonneg fun Q _ ↦ hx.1 Q

/-- Strong LP Duality (via Hahn–Banach separation on the compact simplex image):
if `t < qLStar G L`, there exists a feasible dual vector `z` with `∑_{e ∈ E(G)} z e > t`. -/
theorem exists_dual_gt_of_lt_qLStar {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : ℕ} (_hL : 2 ≤ L) {t : ℝ} (ht : t < qLStar G L) :
    ∃ z : Sym2 (Fin n) → ℝ, IsDualFeasible G L z ∧ t < ∑ e ∈ G.edgeFinset, z e := by
  classical
  -- Handle `t ≤ 0` directly: if `t < 0`, `z = 0` suffices; if `t = 0`, `qLStar G L > 0` gives an edge.
  by_cases ht0 : t ≤ 0
  · by_cases hlt0 : t < 0
    · refine ⟨fun _ ↦ 0, fun Q _ ↦ by simp, by simpa using hlt0⟩
    · have ht_eq0 : t = 0 := le_antisymm ht0 (not_lt.mp hlt0)
      by_cases hE : G.edgeFinset.Nonempty
      · obtain ⟨e₀, he₀⟩ := hE
        refine ⟨fun e ↦ if e = e₀ then 1 else 0, ?_, ?_⟩
        · intro Q _
          have hle : ∑ e ∈ edgesIn G Q, (if e = e₀ then (1 : ℝ) else 0) ≤
              ∑ _e ∈ ({e₀} : Finset (Sym2 (Fin n))), (1 : ℝ) := by
            by_cases hm : e₀ ∈ edgesIn G Q
            · simp [hm]
            · simp [Finset.sum_ite_eq', hm]
          simpa using hle
        · rw [Finset.sum_ite_eq', ite_eq_left he₀]
          linarith
      · exfalso
        rw [Finset.not_nonempty_iff_eq_empty] at hE
        have hq0 : qLStar G L ≤ 0 := by
          unfold qLStar
          refine csInf_le ⟨0, ?_⟩ ⟨fun _ ↦ 0, ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun e he ↦ by simp [hE] at he⟩, by simp⟩
          rintro s ⟨x, hx, rfl⟩
          exact Finset.sum_nonneg fun Q _ ↦ hx.1 Q
        linarith
  push Not at ht0
  -- Now `0 < t < qLStar G L`. Work in finite-dimensional `E_idx → ℝ` where `E_idx = G.edgeFinset`.
  let EIdx := { e : Sym2 (Fin n) // e ∈ G.edgeFinset }
  let QIdx := { Q : Finset (Fin n) // Q ∈ cliqueFam G L }
  -- Simplex `S = { x : QIdx → ℝ | (∀ Q, 0 ≤ x Q) ∧ ∑ Q, x Q ≤ t }`.
  let S : Set (QIdx → ℝ) := { x | (∀ Q, 0 ≤ x Q) ∧ ∑ Q : QIdx, x Q ≤ t }
  -- Linear incidence map `A : (QIdx → ℝ) →ₗ[ℝ] (EIdx → ℝ)`.
  let A : (QIdx → ℝ) →ₗ[ℝ] (EIdx → ℝ) :=
    { toFun := fun x e ↦ ∑ Q : QIdx, if (∀ v ∈ e.1, v ∈ Q.1) then x Q else 0
      map_add' := fun x y ↦ by
        ext e; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Q _ ↦ by split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ ↦ by split_ifs <;> ring }
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun Q ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 Q)) (mul_nonneg hb (hy.1 Q)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]
  have hS_compact : IsCompact S := by
    have hbox : IsCompact (Set.pi Set.univ (fun _ : QIdx ↦ Set.Icc (0 : ℝ) t)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : S ⊆ Set.pi Set.univ (fun _ : QIdx ↦ Set.Icc (0 : ℝ) t) := by
      intro x hx Q _
      refine ⟨hx.1 Q, ?_⟩
      have hle : x Q ≤ ∑ Q' : QIdx, x Q' :=
        Finset.single_le_sum (fun Q' _ ↦ hx.1 Q') (Finset.mem_univ Q)
      linarith [hx.2]
    have hclosed : IsClosed S := by
      have h1 : IsClosed { x : QIdx → ℝ | ∀ Q, 0 ≤ x Q } := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun Q ↦ isClosed_le continuous_const (continuous_apply Q)
      have h2 : IsClosed { x : QIdx → ℝ | ∑ Q : QIdx, x Q ≤ t } :=
        isClosed_le (continuous_finsetSum _ fun Q _ ↦ continuous_apply Q) continuous_const
      exact h1.inter h2
    exact hbox.of_isClosed_subset hclosed hsub
  let K : Set (EIdx → ℝ) := A '' S
  have hK_conv : Convex ℝ K := hS_conv.linear_image A
  have hK_closed : IsClosed K := (hS_compact.image A.continuous_of_finiteDimensional).isClosed
  let ones : EIdx → ℝ := fun _ ↦ 1
  have hones_not_mem : ones ∉ K := by
    rintro ⟨x, hxS, hxA⟩
    -- Extend `x` by 0 outside `cliqueFam G L` to obtain a fractional partition of total weight `≤ t`.
    let xf : Finset (Fin n) → ℝ := fun Q ↦ if hQ : Q ∈ cliqueFam G L then x ⟨Q, hQ⟩ else 0
    have hxf : IsFracPartition G L xf := by
      refine ⟨?_, ?_, ?_⟩
      · intro Q; dsimp [xf]; split_ifs with hQ; exact hxS.1 ⟨Q, hQ⟩; exact le_rfl
      · intro Q hQ; simp [xf, hQ]
      · intro e he
        have hEq := congrFun hxA ⟨e, he⟩
        simp only [ones, A, LinearMap.coe_mk, AddHom.coe_mk] at hEq
        rw [← hEq, Finset.sum_filter]
        rw [← Finset.sum_coe_sort (cliqueFam G L)]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        simp [xf, Q.2]
    have hsum_eq : ∑ Q ∈ cliqueFam G L, xf Q = ∑ Q : QIdx, x Q := by
      rw [← Finset.sum_coe_sort (cliqueFam G L)]
      refine Finset.sum_congr rfl fun Q _ ↦ by simp [xf, Q.2]
    have hq_le : qLStar G L ≤ ∑ Q : QIdx, x Q := by
      unfold qLStar
      refine csInf_le ⟨0, ?_⟩ ⟨xf, hxf, hsum_eq⟩
      rintro s ⟨y, hy, rfl⟩
      exact Finset.sum_nonneg fun Q _ ↦ hy.1 Q
    linarith [hxS.2]
  obtain ⟨f, u, hfK, hfu⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hones_not_mem
  have h0K : (0 : EIdx → ℝ) ∈ K := by
    refine ⟨0, ⟨fun _ ↦ le_rfl, by simp [ht0.le]⟩, map_zero A⟩
  have hu_pos : 0 < u := by
    have := hfK 0 h0K
    rwa [map_zero] at this
  -- Define dual weights `z e = (t / u) * f (Pi.single ⟨e, he⟩ 1)`.
  let z : Sym2 (Fin n) → ℝ := fun e ↦
    if he : e ∈ G.edgeFinset then (t / u) * f (Pi.single ⟨e, he⟩ (1 : ℝ)) else 0
  have hf_eq : ∀ y : EIdx → ℝ, f y = ∑ e : EIdx, y e * f (Pi.single e (1 : ℝ)) := by
    intro y
    have hy : y = ∑ e : EIdx, y e • Pi.single e (1 : ℝ) := by
      ext e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, smul_eq_mul]
  refine ⟨z, ?_, ?_⟩
  · intro Q hQ
    let xQ : QIdx → ℝ := Pi.single ⟨Q, hQ⟩ t
    have hxQ_mem : xQ ∈ S := by
      refine ⟨fun Q' ↦ ?_, ?_⟩
      · simp only [xQ, Pi.single_apply]; split_ifs <;> linarith
      · simp [xQ]
    have hAQ_lt : f (A xQ) < u := hfK (A xQ) ⟨xQ, hxQ_mem, rfl⟩
    have hAQ_val : f (A xQ) = t * ∑ e ∈ edgesIn G Q,
        (if he : e ∈ G.edgeFinset then f (Pi.single ⟨e, he⟩ (1 : ℝ)) else 0) := by
      rw [hf_eq (A xQ)]
      have hterm : ∀ e : EIdx, A xQ e = if (∀ v ∈ e.1, v ∈ Q) then t else 0 := by
        intro e
        simp only [A, LinearMap.coe_mk, AddHom.coe_mk, xQ, Pi.single_apply]
        rw [Finset.sum_eq_single ⟨Q, hQ⟩]
        · simp
        · intro Q' _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [hterm]
      rw [Finset.mul_sum, edgesIn, Finset.sum_filter, ← Finset.sum_coe_sort G.edgeFinset]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hsub : ∀ v ∈ e.1, v ∈ Q
      · simp only [ite_eq_left hsub, dite_eq_left e.2]; rfl
      · simp only [ite_eq_right hsub, zero_mul]
    have hsum_z : ∑ e ∈ edgesIn G Q, z e = (t / u) * (f (A xQ) / t) := by
      rw [hAQ_val, mul_div_cancel_left₀ _ ht0.ne']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp he).1
      simp only [z, dite_eq_left heG]
    rw [hsum_z]
    have hdiv : (t / u) * (f (A xQ) / t) = f (A xQ) / u := by field_simp
    rw [hdiv, div_le_one hu_pos]
    exact hAQ_lt.le
  · have hsum_z : ∑ e ∈ G.edgeFinset, z e = (t / u) * f ones := by
      rw [hf_eq ones, Finset.mul_sum, ← Finset.sum_coe_sort G.edgeFinset]
      refine Finset.sum_congr rfl fun e _ ↦ by simp only [z, ones, dite_eq_left e.2, one_mul]
    rw [hsum_z]
    calc t = (t / u) * u := by field_simp
      _ < (t / u) * f ones := mul_lt_mul_of_pos_left hfu (div_pos ht0 hu_pos)

/-- Signed sum `Z(S) = ∑_{e ∈ S} z e`. -/
def Zsum {n : ℕ} (z : Sym2 (Fin n) → ℝ) (S : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ e ∈ S, z e

/-- Negative mass `Nz(S) = ∑_{e ∈ S} max (-z e) 0`. -/
def Nz {n : ℕ} (z : Sym2 (Fin n) → ℝ) (S : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ e ∈ S, max (-z e) 0

lemma Zsum_add_Nz {n : ℕ} (z : Sym2 (Fin n) → ℝ) (S : Finset (Sym2 (Fin n))) :
    Zsum z S + Nz z S = ∑ e ∈ S, max (z e) 0 := by
  unfold Zsum Nz
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases le_total (z e) 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

lemma Nz_nonneg {n : ℕ} (z : Sym2 (Fin n) → ℝ) (S : Finset (Sym2 (Fin n))) :
    0 ≤ Nz z S :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

lemma Nz_mono {n : ℕ} (z : Sym2 (Fin n) → ℝ) {S₁ S₂ : Finset (Sym2 (Fin n))} (h : S₁ ⊆ S₂) :
    Nz z S₁ ≤ Nz z S₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ le_max_right _ _

/-- A graph `G` has a perfect elimination ordering ending in any clique, hereditarily. -/
def HasHereditaryPEO {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (S : Finset (Fin n)) (C : Finset (Fin n)), C ⊆ S → G.IsClique (C : Set (Fin n)) →
    ∃ π : Fin S.card ≃ S,
      (∀ i : Fin S.card, (π i : Fin n) ∈ C ↔ S.card - C.card ≤ i.1) ∧
      ∀ i : Fin S.card,
        G.IsClique { u : Fin n | ∃ j : Fin S.card, i < j ∧ u = (π j : Fin n) ∧
          G.Adj (π i : Fin n) (π j : Fin n) }

/-- Helper: sum of `z` over `edgesIn G C` for a clique `C ⊆ N(v)` satisfies triangle bound (3.6). -/
lemma clique_triangle_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : ℕ} (hL : 3 ≤ L) {z : Sym2 (Fin n) → ℝ} (hz : IsDualFeasible G L z)
    {v : Fin n} {C : Finset (Fin n)} (hC_clique : G.IsClique (C : Set (Fin n)))
    (hC_nb : ∀ u ∈ C, G.Adj v u) :
    Zsum z (edgesIn G C) ≤
      (C.card : ℝ) * ((C.card : ℝ) - 1) / 2 - ((C.card : ℝ) - 1) * ∑ u ∈ C, z s(v, u) := by
  classical
  have hv_not : v ∉ C := fun hv ↦ G.loopless.irrefl v (hC_nb v hv)
  -- Sum triangle inequality `z s(v, u) + z s(v, w) + z s(u, w) ≤ 1` over ordered pairs `u ≠ w` in `C`.
  have htri : ∀ u ∈ C, ∀ w ∈ C, u ≠ w → z s(v, u) + z s(v, w) + z s(u, w) ≤ 1 := by
    intro u hu w hw huw
    let T : Finset (Fin n) := {v, u, w}
    have hvu : v ≠ u := (hC_nb u hu).ne
    have hvw : v ≠ w := (hC_nb w hw).ne
    have hT_card : T.card = 3 := by
      simp [T, hvu, hvw, huw]
    have hT_clique : G.IsClique (T : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
      · exact (hab (ha.trans hb.symm)).elim
      · exact hC_nb u hu
      · exact hC_nb w hw
      · exact (hC_nb u hu).symm
      · exact (hab (ha.trans hb.symm)).elim
      · exact hC_clique hu hw huw
      · exact (hC_nb w hw).symm
      · exact (hC_clique hu hw huw).symm
      · exact (hab (ha.trans hb.symm)).elim
    have hT_mem : T ∈ cliqueFam G L := by
      simp only [cliqueFam, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega, hT_clique⟩
    have hT_edges : edgesIn G T = {s(v, u), s(v, w), s(u, w)} := by
      ext e
      simp only [edgesIn, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hsub⟩
        induction e using Sym2.ind with
        | h a b =>
          have hab : a ≠ b := (mem_edgeFinset.mp he).ne
          have ha := hsub a (by simp)
          have hb := hsub b (by simp)
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl Sym2.eq_swap
          · exact (hab rfl).elim
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact (hab rfl).elim
      · rintro (rfl | rfl | rfl)
        · exact ⟨mem_edgeFinset.mpr (hC_nb u hu), fun x hx ↦ by
            simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [T]⟩
        · exact ⟨mem_edgeFinset.mpr (hC_nb w hw), fun x hx ↦ by
            simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [T]⟩
        · exact ⟨mem_edgeFinset.mpr (hC_clique hu hw huw), fun x hx ↦ by
            simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [T]⟩
    have hne1 : s(v, u) ≠ s(v, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact huw h2
      · exact hvw h1
    have hne2 : s(v, u) ≠ s(u, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hvu h1
      · exact hvw h1
    have hne3 : s(v, w) ≠ s(u, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hvu h1
      · exact huw h2.symm
    have hsum := hz T hT_mem
    rw [hT_edges, Finset.sum_insert (by simp [hne1, hne2]),
      Finset.sum_insert (by simp [hne3]), Finset.sum_singleton] at hsum
    linarith
  -- Sum over `C.offDiag`.
  have hoff : ∑ p ∈ C.offDiag, (z s(v, p.1) + z s(v, p.2) + z s(p.1, p.2)) ≤
      (C.offDiag.card : ℝ) := by
    calc ∑ p ∈ C.offDiag, (z s(v, p.1) + z s(v, p.2) + z s(p.1, p.2))
        ≤ ∑ _p ∈ C.offDiag, (1 : ℝ) :=
          Finset.sum_le_sum fun p hp ↦ by
            rw [Finset.mem_offDiag] at hp
            exact htri p.1 hp.1 p.2 hp.2.1 hp.2.2
      _ = (C.offDiag.card : ℝ) := by simp
  have hcard_off : (C.offDiag.card : ℝ) = (C.card : ℝ) * ((C.card : ℝ) - 1) := by
    rw [Finset.offDiag_card]
    by_cases h0 : C.card = 0
    · simp [h0]
    · have h1 : 1 ≤ C.card := Nat.pos_of_ne_zero h0
      have hcast : ((C.card * C.card - C.card : ℕ) : ℝ) =
          (C.card : ℝ) * (C.card : ℝ) - (C.card : ℝ) := by
        rw [Nat.cast_sub (Nat.le_mul_self C.card), Nat.cast_mul]
      rw [hcast]; ring
  have h1 : ∑ p ∈ C.offDiag, z s(v, p.1) = ((C.card : ℝ) - 1) * ∑ u ∈ C, z s(v, u) := by
    have hrewrite : ∑ p ∈ C.offDiag, z s(v, p.1) =
        ∑ u ∈ C, ∑ _w ∈ C.erase u, z s(v, u) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ (⟨p.1, p.2⟩ : Σ _ : Fin n, Fin n)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_offDiag] at hp
        exact Finset.mem_sigma.mpr ⟨hp.1, Finset.mem_erase.mpr ⟨hp.2.2.symm, hp.2.1⟩⟩
      · intro p₁ _ p₂ _ hEq
        exact Prod.ext (congrArg Sigma.fst hEq) (by simpa using congrArg Sigma.snd hEq)
      · intro ⟨u, w⟩ huw
        rw [Finset.mem_sigma, Finset.mem_erase] at huw
        exact ⟨(u, w), Finset.mem_offDiag.mpr ⟨huw.1, huw.2.2, huw.2.1.symm⟩, rfl⟩
      · intro _ _; rfl
    rw [hrewrite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hu]
    have h1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, hu⟩
    rw [Nat.cast_sub h1, Nat.cast_one]
  have h2 : ∑ p ∈ C.offDiag, z s(v, p.2) = ∑ p ∈ C.offDiag, z s(v, p.1) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro p hp
      rw [Finset.mem_offDiag] at hp
      exact ⟨(p.2, p.1), Finset.mem_offDiag.mpr ⟨hp.2.1, hp.1, hp.2.2.symm⟩, rfl⟩
    · intro _ _; rfl
  have h3 : ∑ p ∈ C.offDiag, z s(p.1, p.2) = 2 * Zsum z (edgesIn G C) := by
    unfold Zsum
    have hmap : ∑ p ∈ C.offDiag, z s(p.1, p.2) =
        ∑ e ∈ edgesIn G C, ∑ _p ∈ C.offDiag.filter (fun p ↦ s(p.1, p.2) = e), z e := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ s(p.1, p.2)) (t := edgesIn G C)]
      · refine Finset.sum_congr rfl fun e _ ↦
          Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      · intro p hp
        rw [Finset.mem_offDiag] at hp
        simp only [edgesIn, Finset.mem_filter, mem_edgeFinset]
        refine ⟨hC_clique hp.1 hp.2.1 hp.2.2, fun x hx ↦ ?_⟩
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> [exact hp.1; exact hp.2.1]
    rw [hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := (mem_edgeFinset.mp he'.1).ne
      have ha : a ∈ C := he'.2 a (by simp)
      have hb : b ∈ C := he'.2 b (by simp)
      have hfib : C.offDiag.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hb, ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfib, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1)]
      ring
  simp only [Finset.sum_add_distrib] at hoff
  rw [hcard_off, h2, h1, h3] at hoff
  linarith

/-- Averaging all 4-clique constraints inside a clique `C` of size `≥ 4`: `Z(E(C)) ≤ (1/6) C(c,2)`. -/
lemma clique_four_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : ℕ} (hL : 4 ≤ L) {z : Sym2 (Fin n) → ℝ} (hz : IsDualFeasible G L z)
    {C : Finset (Fin n)} (hC_clique : G.IsClique (C : Set (Fin n))) (hc : 4 ≤ C.card) :
    Zsum z (edgesIn G C) ≤ (1 / 6 : ℝ) * ((C.card : ℝ) * ((C.card : ℝ) - 1) / 2) := by
  classical
  -- Sum over all 4-subsets `Q ∈ C.powersetCard 4`.
  have hsum_le : ∑ Q ∈ C.powersetCard 4, Zsum z (edgesIn G Q) ≤ ((C.powersetCard 4).card : ℝ) := by
    calc ∑ Q ∈ C.powersetCard 4, Zsum z (edgesIn G Q)
        ≤ ∑ _Q ∈ C.powersetCard 4, (1 : ℝ) := by
          refine Finset.sum_le_sum fun Q hQ ↦ ?_
          rw [Finset.mem_powersetCard] at hQ
          apply hz Q
          simp only [cliqueFam, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, by omega, hC_clique.subset (Finset.coe_subset.mpr hQ.1)⟩
      _ = ((C.powersetCard 4).card : ℝ) := by simp
  -- Double count: each edge `e ∈ edgesIn G C` belongs to `(C.card - 2).choose 2` 4-subsets of `C`.
  have hdouble : ∑ Q ∈ C.powersetCard 4, Zsum z (edgesIn G Q) =
      ((Nat.choose (C.card - 2) 2 : ℕ) : ℝ) * Zsum z (edgesIn G C) := by
    unfold Zsum
    have hswap : ∑ Q ∈ C.powersetCard 4, ∑ e ∈ edgesIn G Q, z e =
        ∑ e ∈ edgesIn G C, ∑ _Q ∈ (C.powersetCard 4).filter (fun Q ↦ e ∈ edgesIn G Q), z e := by
      have h1 : ∀ Q ∈ C.powersetCard 4,
          ∑ e ∈ edgesIn G Q, z e = ∑ e ∈ edgesIn G C, if e ∈ edgesIn G Q then z e else 0 := by
        intro Q hQ
        rw [← Finset.sum_filter]
        congr 1
        ext e
        rw [Finset.mem_powersetCard] at hQ
        simp only [edgesIn, Finset.mem_filter]
        constructor
        · intro ⟨he, hsub⟩; exact ⟨⟨he, fun v hv ↦ hQ.1 (hsub v hv)⟩, he, hsub⟩
        · intro ⟨_, he, hsub⟩; exact ⟨he, hsub⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_filter]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Biject `{Q ∈ C.powersetCard 4 | e ∈ edgesIn G Q}` with `(C \ e.toFinset).powersetCard 2`.
    have he' := Finset.mem_filter.mp he
    have he_sub : e.toFinset ⊆ C := fun v hv ↦ he'.2 v (Sym2.mem_toFinset.mp hv)
    have he_card : e.toFinset.card = 2 := by
      induction e using Sym2.ind with
      | h a b =>
        have hab : G.Adj a b := mem_edgeFinset.mp he'.1
        rw [Sym2.toFinset_mk_eq, Finset.card_pair hab.ne]
    have hbij : ((C.powersetCard 4).filter (fun Q ↦ e ∈ edgesIn G Q)).card =
        ((C \ e.toFinset).powersetCard 2).card := by
      refine Finset.card_bij (fun Q _ ↦ Q \ e.toFinset) ?_ ?_ ?_
      · intro Q hQ
        simp only [Finset.mem_filter, Finset.mem_powersetCard, edgesIn] at hQ ⊢
        have hsub : e.toFinset ⊆ Q := fun v hv ↦ hQ.2.2 v (Sym2.mem_toFinset.mp hv)
        refine ⟨Finset.sdiff_subset_sdiff hQ.1.1 le_rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hsub, hQ.1.2, he_card]
      · intro Q₁ hQ₁ Q₂ hQ₂ hEq
        simp only [Finset.mem_filter, Finset.mem_powersetCard, edgesIn] at hQ₁ hQ₂
        have h1 : e.toFinset ⊆ Q₁ := fun v hv ↦ hQ₁.2.2 v (Sym2.mem_toFinset.mp hv)
        have h2 : e.toFinset ⊆ Q₂ := fun v hv ↦ hQ₂.2.2 v (Sym2.mem_toFinset.mp hv)
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq]
      · intro R hR
        rw [Finset.mem_powersetCard] at hR
        have hdisj : Disjoint R e.toFinset :=
          Finset.disjoint_of_subset_left hR.1 Finset.sdiff_disjoint
        refine ⟨R ∪ e.toFinset, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard, edgesIn]
          refine ⟨⟨Finset.union_subset (hR.1.trans Finset.sdiff_subset) he_sub, ?_⟩,
            he'.1, fun v hv ↦ Finset.mem_union_right R (Sym2.mem_toFinset.mpr hv)⟩
          rw [Finset.card_union_of_disjoint hdisj, hR.2, he_card]
        · exact Finset.union_sdiff_cancel_right hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset he_sub, he_card]
  rw [hdouble, Finset.card_powersetCard] at hsum_le
  -- Now `choose (c - 2) 2 * Z ≤ choose c 4`, and `6 * choose c 4 = choose c 2 * choose (c - 2) 2`.
  have hpos : (0 : ℝ) < ((Nat.choose (C.card - 2) 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ C.card - 2)
  have hid : (6 : ℝ) * ((Nat.choose C.card 4 : ℕ) : ℝ) =
      ((C.card : ℝ) * ((C.card : ℝ) - 1) / 2) * ((Nat.choose (C.card - 2) 2 : ℕ) : ℝ) := by
    have hnat : 12 * Nat.choose C.card 4 =
        C.card * (C.card - 1) * Nat.choose (C.card - 2) 2 := by
      have h4 : Nat.choose C.card 4 * 24 = C.card * (C.card - 1) * (C.card - 2) * (C.card - 3) := by
        have := Nat.descFactorial_eq_factorial_mul_choose C.card 4
        simp [Nat.descFactorial_succ, Nat.factorial] at this
        linarith
      have h2 : Nat.choose (C.card - 2) 2 * 2 = (C.card - 2) * (C.card - 3) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose (C.card - 2) 2
        simp [Nat.descFactorial_succ, Nat.factorial] at h
        have hsub : C.card - 2 - 1 = C.card - 3 := by omega
        rw [hsub] at h
        linarith
      have hmul : 2 * (12 * Nat.choose C.card 4) =
          2 * (C.card * (C.card - 1) * Nat.choose (C.card - 2) 2) := by
        calc 2 * (12 * Nat.choose C.card 4) = Nat.choose C.card 4 * 24 := by ring
          _ = C.card * (C.card - 1) * ((C.card - 2) * (C.card - 3)) := by linarith
          _ = C.card * (C.card - 1) * (Nat.choose (C.card - 2) 2 * 2) := by rw [← h2]
          _ = 2 * (C.card * (C.card - 1) * Nat.choose (C.card - 2) 2) := by ring
      omega
    have hcast : (12 : ℝ) * ((Nat.choose C.card 4 : ℕ) : ℝ) =
        (C.card : ℝ) * ((C.card - 1 : ℕ) : ℝ) * ((Nat.choose (C.card - 2) 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ C.card), Nat.cast_one] at hcast
    linarith
  nlinarith

/-- **Lemma 3.1** (`s = 0` chordal case): maximal positive clique-star estimate. -/
theorem lemma_3_1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpeo : HasHereditaryPEO G) (hn : 8 ≤ n) {L : ℕ} (hL : 4 ≤ L)
    {z : Sym2 (Fin n) → ℝ} (hz : IsDualFeasible G L z) :
    ∃ (v : Fin n) (C : Finset (Fin n)),
      G.IsClique (C : Set (Fin n)) ∧
      (∀ u ∈ C, G.Adj v u) ∧
      let c : ℝ := (C.card : ℝ)
      let α : ℝ := ∑ u ∈ C, z s(v, u)
      let W : ℝ := Zsum z G.edgeFinset
      let Nout : ℝ := Nz z (G.edgeFinset \ edgesIn G C)
      0 ≤ α ∧ α ≤ c ∧
      W + Nout ≤ ((n : ℝ) - c) * α + Zsum z (edgesIn G C) ∧
      (c ≤ ((n : ℝ) + 1) / 2 →
        (2 * (n : ℝ) + 1) ^ 2 / 24 - W ≥
          (3 / 2 : ℝ) * (c - (2 * (n : ℝ) + 1) / 6) ^ 2 +
          ((n : ℝ) - 2 * c + 1) * (c - α) + Nout) ∧
      (((n : ℝ) + 1) / 2 ≤ c →
        W + Nout ≤ 25 * (n : ℝ) ^ 2 / 192) := by
  classical
  -- Maximize `∑ u ∈ C, z s(v, u)` over all pairs `(v, C)` with `C ⊆ N(v)` a clique.
  let pairs : Finset (Fin n × Finset (Fin n)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦
      G.IsClique (p.2 : Set (Fin n)) ∧ ∀ u ∈ p.2, G.Adj p.1 u
  have hpairs_ne : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ∅), ?_⟩
    simp [pairs]
  obtain ⟨⟨v, C₀⟩, hmem₀, hmax₀⟩ :=
    Finset.exists_max_image pairs (fun p ↦ ∑ u ∈ p.2, z s(p.1, u)) hpairs_ne
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem₀
  -- Filter `C₀` to positive-weight entries `C = {u ∈ C₀ | 0 < z s(v, u)}`.
  let C : Finset (Fin n) := C₀.filter (fun u ↦ 0 < z s(v, u))
  have hC_sub : C ⊆ C₀ := Finset.filter_subset _ C₀
  have hC_clique : G.IsClique (C : Set (Fin n)) := hmem₀.1.subset (Finset.coe_subset.mpr hC_sub)
  have hC_nb : ∀ u ∈ C, G.Adj v u := fun u hu ↦ hmem₀.2 u (hC_sub hu)
  have hC_mem : (v, C) ∈ pairs := by
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hC_clique, hC_nb⟩
  have hmax : ∀ (w : Fin n) (K : Finset (Fin n)),
      G.IsClique (K : Set (Fin n)) → (∀ u ∈ K, G.Adj w u) →
      ∑ u ∈ K, z s(w, u) ≤ ∑ u ∈ C, z s(v, u) := by
    intro w K hK hKnb
    have h1 : ∑ u ∈ K, z s(w, u) ≤ ∑ u ∈ C₀, z s(v, u) :=
      hmax₀ (w, K) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hK, hKnb⟩)
    have h2 : ∑ u ∈ C₀, z s(v, u) ≤ ∑ u ∈ C, z s(v, u) := by
      rw [← Finset.sum_filter_add_sum_filter_not C₀ (fun u ↦ 0 < z s(v, u))]
      have hnonpos : ∑ u ∈ C₀.filter (fun u ↦ ¬ 0 < z s(v, u)), z s(v, u) ≤ 0 :=
        Finset.sum_nonpos fun u hu ↦ not_lt.mp (Finset.mem_filter.mp hu).2
      linarith
    linarith
  set c : ℝ := (C.card : ℝ)
  set α : ℝ := ∑ u ∈ C, z s(v, u)
  set W : ℝ := Zsum z G.edgeFinset
  set Nout : ℝ := Nz z (G.edgeFinset \ edgesIn G C)
  have hα_nonneg : 0 ≤ α :=
    Finset.sum_nonneg fun u hu ↦ (Finset.mem_filter.mp hu).2.le
  have hα_le_c : α ≤ c := by
    calc α = ∑ u ∈ C, z s(v, u) := rfl
      _ ≤ ∑ _u ∈ C, (1 : ℝ) := Finset.sum_le_sum fun u hu ↦
          dual_le_one_on_edge G (by omega) hz (mem_edgeFinset.mpr (hC_nb u hu))
      _ = c := by simp [c]
  -- Take a PEO of `G` ending in `C`.
  obtain ⟨π, hπC, hπcl⟩ := hpeo Finset.univ C (Finset.subset_univ C) hC_clique
  -- Bound `W + Nout ≤ (n - c) * α + Zsum z (edgesIn G C)`.
  have hW_Nout : W + Nout ≤ ((n : ℝ) - c) * α + Zsum z (edgesIn G C) := by
    have hsplit_W : W = Zsum z (edgesIn G C) + Zsum z (G.edgeFinset \ edgesIn G C) := by
      unfold W Zsum
      have hsub : edgesIn G C ⊆ G.edgeFinset := Finset.filter_subset _ _
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    have hpos_sum : Zsum z (G.edgeFinset \ edgesIn G C) + Nout =
        ∑ e ∈ G.edgeFinset \ edgesIn G C, max (z e) 0 := Zsum_add_Nz z _
    -- Map each edge `e ∈ G.edgeFinset \ edgesIn G C` to its earlier endpoint index in `Fin n`.
    let invπ : Fin n → Fin (Finset.univ : Finset (Fin n)).card := fun u ↦ π.symm ⟨u, Finset.mem_univ u⟩
    have hπ_inv : ∀ u : Fin n, (π (invπ u) : Fin n) = u := fun u ↦
      congrArg Subtype.val (π.apply_symm_apply ⟨u, Finset.mem_univ u⟩)
    have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := by simp
    -- Every edge outside `edgesIn G C` has an endpoint outside `C`, so its earlier endpoint is outside `C`.
    let outIdx : Finset (Fin (Finset.univ : Finset (Fin n)).card) :=
      Finset.univ.filter (fun i ↦ (π i : Fin n) ∉ C)
    have hout_card : (outIdx.card : ℝ) = (n : ℝ) - c := by
      have h1 : outIdx.card = (Finset.univ : Finset (Fin n)).card - C.card := by
        have hbij : outIdx.card = ((Finset.univ : Finset (Fin n)) \ C).card := by
          refine Finset.card_bij (fun i _ ↦ (π i : Fin n)) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi.2⟩
          · intro i₁ _ i₂ _ hEq
            exact π.injective (Subtype.ext hEq)
          · intro u hu
            rw [Finset.mem_sdiff] at hu
            exact ⟨π.symm ⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Equiv.apply_symm_apply]; exact hu.2⟩, by rw [Equiv.apply_symm_apply]⟩
        rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ C)]
      rw [h1, hcard_univ]
      have hCn : C.card ≤ n := by simpa using Finset.card_le_univ C
      rw [Nat.cast_sub hCn]
    have hbound_out : ∑ e ∈ G.edgeFinset \ edgesIn G C, max (z e) 0 ≤
        ∑ i ∈ outIdx, α := by
      -- Group edges `e ∈ G.edgeFinset \ edgesIn G C` by their earlier endpoint `i ∈ outIdx`.
      let ear : Sym2 (Fin n) → Fin (Finset.univ : Finset (Fin n)).card :=
        Sym2.lift ⟨fun a b ↦ min (invπ a) (invπ b), fun a b ↦ min_comm _ _⟩
      have hear_mem : ∀ e ∈ G.edgeFinset \ edgesIn G C, ear e ∈ outIdx := by
        intro e he
        simp only [Finset.mem_sdiff, edgesIn, Finset.mem_filter, not_and, not_forall] at he
        induction e using Sym2.ind with
        | h a b =>
          simp only [ear, Sym2.lift_mk, outIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨w, hw, hwC⟩ := he.2 he.1
          have hw_lt : (invπ w).1 < (Finset.univ : Finset (Fin n)).card - C.card := by
            by_contra hge
            push Not at hge
            have hmemw := (hπC (invπ w)).mpr hge
            rw [hπ_inv w] at hmemw
            exact hwC hmemw
          have hmin_lt : (min (invπ a) (invπ b)).1 < (Finset.univ : Finset (Fin n)).card - C.card := by
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact lt_of_le_of_lt (min_le_left _ _) hw_lt
            · exact lt_of_le_of_lt (min_le_right _ _) hw_lt
          intro hmem
          have := (hπC (min (invπ a) (invπ b))).mp hmem
          omega
      rw [← Finset.sum_fiberwise_of_maps_to hear_mem]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      -- Fiber of `i`: positive-weight forward neighbors of `π i` form a clique ⊆ N(π i).
      let Fpos : Finset (Fin n) :=
        Finset.univ.filter fun u ↦
          i < invπ u ∧ G.Adj (π i : Fin n) u ∧ 0 < z s((π i : Fin n), u)
      have hFpos_clique : G.IsClique (Fpos : Set (Fin n)) := by
        refine (hπcl i).subset ?_
        intro u hu
        simp only [Finset.mem_coe, Fpos, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨invπ u, hu.1, (hπ_inv u).symm, ?_⟩
        rw [hπ_inv u]
        exact hu.2.1
      have hFpos_nb : ∀ u ∈ Fpos, G.Adj (π i : Fin n) u := fun u hu ↦
        (Finset.mem_filter.mp hu).2.2.1
      have hfib_le : ∑ e ∈ (G.edgeFinset \ edgesIn G C).filter (fun e ↦ ear e = i), max (z e) 0 ≤
          ∑ u ∈ Fpos, z s((π i : Fin n), u) := by
        -- Inject positive edges in fiber into `Fpos`.
        have hpos_only : ∑ e ∈ (G.edgeFinset \ edgesIn G C).filter (fun e ↦ ear e = i), max (z e) 0 =
            ∑ e ∈ ((G.edgeFinset \ edgesIn G C).filter (fun e ↦ ear e = i)).filter (fun e ↦ 0 < z e), z e := by
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs with h
          · exact (max_eq_left h.le).symm
          · exact (max_eq_right (not_lt.mp h)).symm
        rw [hpos_only]
        have hmap_sub : (((G.edgeFinset \ edgesIn G C).filter (fun e ↦ ear e = i)).filter (fun e ↦ 0 < z e)) ⊆
            Fpos.image (fun u ↦ s((π i : Fin n), u)) := by
          intro e he
          simp only [Finset.mem_filter, Finset.mem_sdiff] at he
          induction e using Sym2.ind with
          | h a b =>
            have hab : G.Adj a b := mem_edgeFinset.mp he.1.1.1
            have hmin : min (invπ a) (invπ b) = i := he.1.2
            rcases le_total (invπ a) (invπ b) with hle | hle
            · rw [min_eq_left hle] at hmin
              have ha_eq : a = (π i : Fin n) := by rw [← hmin, hπ_inv a]
              have hlt : i < invπ b := lt_of_le_of_ne (by rwa [← hmin]) (by
                intro hEq; apply hab.ne
                have h' := congrArg (fun k ↦ (π k : Fin n)) (hmin.trans hEq)
                rw [hπ_inv a, hπ_inv b] at h'
                exact h')
              refine Finset.mem_image.mpr ⟨b, ?_, by rw [ha_eq]⟩
              simp only [Fpos, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hlt, ha_eq ▸ hab, ha_eq ▸ he.2⟩
            · rw [min_eq_right hle] at hmin
              have hb_eq : b = (π i : Fin n) := by rw [← hmin, hπ_inv b]
              have hlt : i < invπ a := lt_of_le_of_ne (by rwa [← hmin]) (by
                intro hEq; apply hab.ne.symm
                have h' := congrArg (fun k ↦ (π k : Fin n)) (hmin.trans hEq)
                rw [hπ_inv b, hπ_inv a] at h'
                exact h')
              refine Finset.mem_image.mpr ⟨a, ?_, by rw [hb_eq, Sym2.eq_swap]⟩
              simp only [Fpos, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hlt, hb_eq ▸ hab.symm, by rw [← hb_eq, Sym2.eq_swap]; exact he.2⟩
        calc ∑ e ∈ ((G.edgeFinset \ edgesIn G C).filter (fun e ↦ ear e = i)).filter (fun e ↦ 0 < z e), z e
            ≤ ∑ e ∈ Fpos.image (fun u ↦ s((π i : Fin n), u)), z e := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun e he _ ↦ ?_
              rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
              exact (Finset.mem_filter.mp hu).2.2.2.le
          _ = ∑ u ∈ Fpos, z s((π i : Fin n), u) := by
              refine Finset.sum_image fun u₁ _ u₂ _ hEq ↦ ?_
              rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
              · exact h
              · exact h2.trans h1
      exact hfib_le.trans (hmax (π i : Fin n) Fpos hFpos_clique hFpos_nb)
    rw [Finset.sum_const, nsmul_eq_mul, hout_card] at hbound_out
    linarith
  have htri_C := clique_triangle_bound G (by omega) hz hC_clique hC_nb
  refine ⟨v, C, hC_clique, hC_nb, hα_nonneg, hα_le_c, hW_Nout, ?_, ?_⟩
  · -- Case `c ≤ (n + 1) / 2`
    intro hc_le
    nlinarith
  · -- Case `(n + 1) / 2 ≤ c`
    intro hc_ge
    have hc4 : 4 ≤ C.card := by
      have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h4c : (4 : ℝ) ≤ (C.card : ℝ) := by change (4 : ℝ) ≤ c; linarith
      exact_mod_cast h4c
    have hfour := clique_four_bound G hL hz hC_clique hc4
    have hb1 : W + Nout ≤ ((n : ℝ) - 2 * c + 1) * α + c * (c - 1) / 2 := by linarith
    have hb2 : W + Nout ≤ ((n : ℝ) - c) * α + (1 / 6 : ℝ) * (c * (c - 1) / 2) := by linarith
    -- Weighted combination of `hb1` (weight `n - c ≥ 0`) and `hb2` (weight `2c - n - 1 ≥ 0`)
    -- eliminates `α`! Even simpler: compare `α ≤ 5c/12` vs `α ≥ 5c/12`!
    rcases le_total α (5 * c / 12) with hα | hα
    · have hn_ge_c : 0 ≤ (n : ℝ) - c := by
        have hcn : C.card ≤ n := by simpa using Finset.card_le_univ C
        have hcn' : (C.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn
        dsimp [c]; linarith
      have h1 : W + Nout ≤ ((n : ℝ) - c) * (5 * c / 12) + (1 / 6 : ℝ) * (c * (c - 1) / 2) := by
        nlinarith
      nlinarith [sq_nonneg (8 * c - (5 * (n : ℝ) - 1))]
    · have h1 : W + Nout ≤ ((n : ℝ) - 2 * c + 1) * (5 * c / 12) + c * (c - 1) / 2 := by
        nlinarith
      nlinarith [sq_nonneg (8 * c - (5 * (n : ℝ) - 1))]

/-- **Lemma 3.2** (`s = 0` chordal case): signed cover estimate via deterministic permutation
averaging on forward cliques of a PEO. -/
theorem lemma_3_2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpeo : HasHereditaryPEO G) {L : ℕ} (hL : 2 ≤ L)
    {z : Sym2 (Fin n) → ℝ} (hz : IsDualFeasible G L z)
    (R : Finset (Fin n)) {ξ : ℝ} (hξ : 0 < ξ) :
    Zsum z (edgesIn G R) ≤
      (ξ + 1 / (2 * ((L : ℝ) - 1))) * (n : ℝ) ^ 2 + 3 * (n : ℝ) +
      (((L : ℝ) - 2) / ξ) * Nz z (edgesIn G R) := by
  classical
  by_cases hR0 : R.card = 0
  · have hRemp : R = ∅ := Finset.card_eq_zero.mp hR0
    have hEemp : edgesIn G R = ∅ := by
      ext e; simp [edgesIn, hRemp]
      intro he; induction e using Sym2.ind with | h a b => exact ⟨a, by simp⟩
    simp only [Zsum, Nz, hEemp, Finset.sum_empty, mul_zero, add_zero]
    have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    positivity
  -- Take a PEO of `G[R]` (ending in the empty clique).
  set m := R.card
  obtain ⟨π, -, hπcl⟩ := hpeo R ∅ (Finset.empty_subset R) (by simp)
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    have : R.card ≤ n := by simpa using Finset.card_le_univ R
    exact_mod_cast this
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  -- For each `i : Fin m`, let `U i` be the forward neighbors of `π i` in `R`.
  let U : Fin m → Finset (Fin n) := fun i ↦
    Finset.univ.filter fun u ↦ ∃ j : Fin m, i < j ∧ u = (π j : Fin n) ∧ G.Adj (π i : Fin n) (π j : Fin n)
  have hU_clique : ∀ i, G.IsClique (U i : Set (Fin n)) := fun i ↦ by
    simpa [U] using hπcl i
  have hU_nb : ∀ i, ∀ u ∈ U i, G.Adj (π i : Fin n) u := by
    intro i u hu
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨j, _, rfl, hadj⟩
    exact hadj
  have hU_sub : ∀ i, U i ⊆ R := by
    intro i u hu
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨j, _, rfl, _⟩
    exact (π j).2
  -- Every edge `e ∈ edgesIn G R` has a unique earlier endpoint `i` and later endpoint in `U i`.
  have hstar_sum : Zsum z (edgesIn G R) =
      ∑ i : Fin m, ∑ u ∈ U i, z s((π i : Fin n), u) := by
    unfold Zsum
    have hbij : ∑ e ∈ edgesIn G R, z e =
        ∑ p ∈ Finset.univ.sigma (fun i : Fin m ↦ U i), z s((π p.1 : Fin n), p.2) := by
      refine (Finset.sum_bij (fun p _ ↦ s((π p.1 : Fin n), p.2)) ?_ ?_ ?_ ?_).symm
      · intro ⟨i, u⟩ hp
        rw [Finset.mem_sigma] at hp
        simp only [edgesIn, Finset.mem_filter, mem_edgeFinset]
        refine ⟨hU_nb i u hp.2, fun x hx ↦ ?_⟩
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact (π i).2
        · exact hU_sub i hp.2
      · intro ⟨i₁, u₁⟩ h1 ⟨i₂, u₂⟩ h2 hEq
        rw [Finset.mem_sigma] at h1 h2
        have h1' := (Finset.mem_filter.mp h1.2).2
        have h2' := (Finset.mem_filter.mp h2.2).2
        rcases h1' with ⟨j₁, hj₁, hu₁, _⟩
        rcases h2' with ⟨j₂, hj₂, hu₂, _⟩
        dsimp only at hj₁ hu₁ hj₂ hu₂ hEq
        rw [hu₁, hu₂] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hi : i₁ = i₂ := π.injective (Subtype.ext ha)
          exact Sigma.ext hi (heq_of_eq (hu₁.trans (hb.trans hu₂.symm)))
        · have h1'' : i₁ = j₂ := π.injective (Subtype.ext ha)
          have h2'' : j₁ = i₂ := π.injective (Subtype.ext hb)
          omega
      · intro e he
        simp only [edgesIn, Finset.mem_filter, mem_edgeFinset] at he
        induction e using Sym2.ind with
        | h a b =>
          have haR : a ∈ R := he.2 a (by simp)
          have hbR : b ∈ R := he.2 b (by simp)
          set ia := π.symm ⟨a, haR⟩
          set ib := π.symm ⟨b, hbR⟩
          have hne : ia ≠ ib := fun h ↦ he.1.ne (by
            have h' := congrArg (fun k ↦ (π k : Fin n)) h
            dsimp [ia, ib] at h'
            rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h')
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨⟨ia, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [ia]⟩
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨ib, hlt, by simp [ib], by simpa [ia, ib] using he.1⟩
          · refine ⟨⟨ib, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [ib, Sym2.eq_swap]⟩
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨ia, hgt, by simp [ia], by simpa [ia, ib] using he.1.symm⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_sigma]
  -- Total number of edges in `R`: `∑ i, (U i).card = (edgesIn G R).card ≤ n^2 / 2`.
  have hsum_U_card : ∑ i : Fin m, ((U i).card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hle : ∑ i : Fin m, (U i).card ≤ m * (m - 1) / 2 := by
      have hcard_i : ∀ i : Fin m, (U i).card ≤ m - 1 - i.1 := by
        intro i
        have hsub : U i ⊆ (Finset.univ.filter (fun j : Fin m ↦ i < j)).image (fun j ↦ (π j : Fin n)) := by
          intro u hu
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with ⟨j, hj, rfl, _⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
        calc (U i).card
            ≤ ((Finset.univ.filter (fun j : Fin m ↦ i < j)).image (fun j ↦ (π j : Fin n))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun j : Fin m ↦ i < j)).card := Finset.card_image_le
          _ = m - 1 - i.1 := by
              have hbij : (Finset.univ.filter (fun j : Fin m ↦ i < j)).card =
                  (Finset.Ioo i.1 m).card := by
                refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact Finset.mem_Ioo.mpr ⟨hj, j.2⟩
                · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
                · intro k hk
                  rw [Finset.mem_Ioo] at hk
                  exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
              rw [hbij, Nat.card_Ioo]
              omega
      have hsum_nat : 2 * ∑ i : Fin m, (m - 1 - i.1) = m * (m - 1) := by
        have : ∑ i : Fin m, (m - 1 - i.1) = ∑ k ∈ Finset.range m, k := by
          refine Finset.sum_bij (fun i _ ↦ m - 1 - i.1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_range.mpr (by omega)
          · intro i₁ _ i₂ _ hEq; ext; omega
          · intro k hk
            rw [Finset.mem_range] at hk
            exact ⟨⟨m - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
          · intro _ _; rfl
        rw [this, mul_comm, Finset.sum_range_id_mul_two]
      have h1 : ∑ i : Fin m, (U i).card ≤ ∑ i : Fin m, (m - 1 - i.1) :=
        Finset.sum_le_sum fun i _ ↦ hcard_i i
      omega
    have hcast : (∑ i : Fin m, ((U i).card : ℝ)) ≤ ((m * (m - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hle
    have h2 : ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
      have : 2 * (m * (m - 1) / 2) ≤ m * m := by
        have := Nat.mul_div_le (m * (m - 1)) 2
        have : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
        omega
      have hcast2 : (2 : ℝ) * ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
        exact_mod_cast this
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  -- Threshold `thresh := Nat.ceil (ξ * n)`.
  let thresh : ℕ := Nat.ceil (ξ * (n : ℝ))
  -- For each vertex `i : Fin m`, bound `∑ u ∈ U i, z s(π i, u)`!
  -- If `(U i).card ≤ thresh`, use `z e ≤ 1` directly: `≤ thresh`.
  -- If `thresh + 1 ≤ (U i).card`, average over all permutations of `U i` partitioned into blocks of size `≤ L - 1`!
  have hstar_bound : ∀ i : Fin m,
      ∑ u ∈ U i, z s((π i : Fin n), u) ≤
        (if (U i).card ≤ thresh then (thresh : ℝ)
         else ((U i).card : ℝ) / ((L : ℝ) - 1) + 1 +
           (((L : ℝ) - 2) / (((U i).card : ℝ) - 1)) * Nz z (edgesIn G (U i))) := by
    intro i
    split_ifs with hsmall
    · calc ∑ u ∈ U i, z s((π i : Fin n), u)
          ≤ ∑ _u ∈ U i, (1 : ℝ) := Finset.sum_le_sum fun u hu ↦
              dual_le_one_on_edge G hL hz (mem_edgeFinset.mpr (hU_nb i u hu))
        _ = ((U i).card : ℝ) := by simp
        _ ≤ (thresh : ℝ) := by exact_mod_cast hsmall
    · push Not at hsmall
      set ucard := (U i).card
      have hu_ge2 : 2 ≤ ucard := by
        have hth1 : 1 ≤ thresh := by
          have hn1 : 1 ≤ n := by
            have : 0 < R.card := Nat.pos_of_ne_zero hR0
            have : R.card ≤ n := by simpa using Finset.card_le_univ R
            omega
          have hpos : 0 < ξ * (n : ℝ) := mul_pos hξ (by exact_mod_cast hn1)
          exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        omega
      -- Enumerate `U i` by `eU : Fin ucard ≃ U i`.
      let eU : Fin ucard ≃ U i := (Fintype.equivFinOfCardEq (by simp [ucard])).symm
      -- Number of blocks of size `L - 1`: `numB = (ucard + (L - 1) - 1) / (L - 1)`.
      set bs := L - 1
      have hbs : 1 ≤ bs := by omega
      set numB := (ucard + bs - 1) / bs
      -- For any permutation `σ : Equiv.Perm (Fin ucard)` and block `b : Fin numB`,
      -- form the clique `Q(σ, b) = {π i} ∪ {eU (σ k) | k.1 / bs = b.1}`.
      let blk (σ : Equiv.Perm (Fin ucard)) (b : Fin numB) : Finset (Fin n) :=
        (Finset.univ.filter (fun k : Fin ucard ↦ k.1 / bs = b.1)).image (fun k ↦ (eU (σ k) : Fin n))
      have hblk_sub : ∀ σ b, blk σ b ⊆ U i := by
        intro σ b u hu
        rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
        exact (eU (σ k)).2
      have hblk_card : ∀ σ b, (blk σ b).card ≤ bs := by
        intro σ b
        calc (blk σ b).card
            ≤ (Finset.univ.filter (fun k : Fin ucard ↦ k.1 / bs = b.1)).card := Finset.card_image_le
          _ ≤ (Finset.Ico (b.1 * bs) (b.1 * bs + bs)).card := by
              refine Finset.card_le_card_of_injOn (fun k ↦ k.1) ?_ ?_
              · intro k hk
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                simp only [Finset.mem_coe, Finset.mem_Ico]
                have h1 := Nat.div_add_mod k.1 bs
                have h2 := Nat.mod_lt k.1 hbs
                rw [hk, mul_comm] at h1
                constructor <;> omega
              · intro k₁ _ k₂ _ hEq; exact Fin.ext hEq
          _ = bs := by simp
      have hblk_disj : ∀ σ (b₁ b₂ : Fin numB), b₁ ≠ b₂ → Disjoint (blk σ b₁) (blk σ b₂) := by
        intro σ b₁ b₂ hne
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        rcases Finset.mem_image.mp hu₁ with ⟨k₁, hk₁, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨k₂, hk₂, hEq⟩
        have hk : k₁ = k₂ := σ.injective (eU.injective (Subtype.ext hEq.symm))
        subst hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact hne (Fin.ext (hk₁.symm.trans hk₂))
      have hblk_cover : ∀ σ, (Finset.univ : Finset (Fin numB)).biUnion (blk σ) = U i := by
        intro σ
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b, hb⟩; exact hblk_sub σ b hb
        · intro hu
          set k := σ.symm (eU.symm ⟨u, hu⟩)
          have hb_lt : k.1 / bs < numB := by
            have hlt : k.1 < ucard := k.2
            have : k.1 / bs * bs ≤ k.1 := Nat.div_mul_le_self k.1 bs
            have hnum : ucard ≤ numB * bs := by
              have h1 := Nat.div_add_mod (ucard + bs - 1) bs
              have h2 := Nat.mod_lt (ucard + bs - 1) hbs
              rw [mul_comm] at h1
              change numB * bs + (ucard + bs - 1) % bs = ucard + bs - 1 at h1
              omega
            by_contra hge
            push Not at hge
            have : numB * bs ≤ k.1 / bs * bs := Nat.mul_le_mul_right bs hge
            omega
          refine ⟨⟨k.1 / bs, hb_lt⟩, ?_⟩
          refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
          simp [k]
      -- For each permutation `σ`, summing the dual constraints on `{π i} ∪ blk σ b` gives:
      have hperm_bound : ∀ σ : Equiv.Perm (Fin ucard),
          ∑ u ∈ U i, z s((π i : Fin n), u) ≤
            (numB : ℝ) + ∑ b : Fin numB, Nz z (edgesIn G (blk σ b)) := by
        intro σ
        have hblk_ineq : ∀ b : Fin numB,
            ∑ u ∈ blk σ b, z s((π i : Fin n), u) ≤ 1 + Nz z (edgesIn G (blk σ b)) := by
          intro b
          by_cases hbe : (blk σ b).Nonempty
          · let Q := insert (π i : Fin n) (blk σ b)
            have hnot : (π i : Fin n) ∉ blk σ b := fun hm ↦
              G.loopless.irrefl _ (hU_nb i _ (hblk_sub σ b hm))
            have hQ_card : 2 ≤ Q.card ∧ Q.card ≤ L := by
              rw [Finset.card_insert_of_notMem hnot]
              have h1 := Finset.card_pos.mpr hbe
              have h2 := hblk_card σ b
              omega
            have hQ_clique : G.IsClique (Q : Set (Fin n)) := by
              intro x hx y hy hxy
              simp only [Q, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact (hxy rfl).elim
              · exact hU_nb i y (hblk_sub σ b hy)
              · exact (hU_nb i x (hblk_sub σ b hx)).symm
              · exact hU_clique i (hblk_sub σ b hx) (hblk_sub σ b hy) hxy
            have hQ_mem : Q ∈ cliqueFam G L := by
              simp only [cliqueFam, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hQ_card.1, hQ_card.2, hQ_clique⟩
            have hQ_dual := hz Q hQ_mem
            -- Split `edgesIn G Q` into star edges from `π i` to `blk σ b` and internal `edgesIn G (blk σ b)`.
            have hstar_e : edgesIn G Q =
                ((blk σ b).image (fun u ↦ s((π i : Fin n), u))) ∪ edgesIn G (blk σ b) := by
              ext e
              simp only [edgesIn, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
              induction e using Sym2.ind with
              | h a b' =>
                constructor
                · rintro ⟨he, hsub⟩
                  have ha := hsub a (by simp)
                  have hb' := hsub b' (by simp)
                  simp only [Q, Finset.mem_insert] at ha hb'
                  have hab : a ≠ b' := (mem_edgeFinset.mp he).ne
                  rcases ha with rfl | ha <;> rcases hb' with rfl | hb'
                  · exact (hab rfl).elim
                  · exact Or.inl ⟨b', hb', rfl⟩
                  · exact Or.inl ⟨a, ha, Sym2.eq_swap⟩
                  · exact Or.inr ⟨he, fun x hx ↦ by
                      simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩
                · rintro (⟨u, hu, hEq⟩ | ⟨he, hsub⟩)
                  · rw [← hEq]
                    exact ⟨mem_edgeFinset.mpr (hU_nb i u (hblk_sub σ b hu)), fun x hx ↦ by
                      simp only [Sym2.mem_iff] at hx
                      rcases hx with rfl | rfl
                      · exact Finset.mem_insert_self _ _
                      · exact Finset.mem_insert_of_mem hu⟩
                  · exact ⟨he, fun x hx ↦ Finset.mem_insert_of_mem (hsub x hx)⟩
            have hdisj_e : Disjoint ((blk σ b).image (fun u ↦ s((π i : Fin n), u)))
                (edgesIn G (blk σ b)) := by
              rw [Finset.disjoint_left]
              intro e he1 he2
              rcases Finset.mem_image.mp he1 with ⟨u, _, rfl⟩
              exact hnot ((Finset.mem_filter.mp he2).2 (π i : Fin n) (by simp))
            rw [hstar_e, Finset.sum_union hdisj_e] at hQ_dual
            have hstar_eq : ∑ e ∈ (blk σ b).image (fun u ↦ s((π i : Fin n), u)), z e =
                ∑ u ∈ blk σ b, z s((π i : Fin n), u) := by
              refine Finset.sum_image fun u₁ _ u₂ _ hEq ↦ ?_
              rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
              · exact h
              · exact h2.trans h1
            rw [hstar_eq] at hQ_dual
            have hpos : 0 ≤ Zsum z (edgesIn G (blk σ b)) + Nz z (edgesIn G (blk σ b)) := by
              rw [Zsum_add_Nz]
              exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
            unfold Zsum at hpos
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hbe
            have h0 : 0 ≤ Nz z (edgesIn G ∅) := Nz_nonneg z _
            simp [hbe]; linarith
        calc ∑ u ∈ U i, z s((π i : Fin n), u)
            = ∑ b : Fin numB, ∑ u ∈ blk σ b, z s((π i : Fin n), u) := by
              rw [← hblk_cover σ, Finset.sum_biUnion fun b₁ _ b₂ _ hne ↦ hblk_disj σ b₁ b₂ hne]
          _ ≤ ∑ b : Fin numB, (1 + Nz z (edgesIn G (blk σ b))) :=
              Finset.sum_le_sum fun b _ ↦ hblk_ineq b
          _ = (numB : ℝ) + ∑ b : Fin numB, Nz z (edgesIn G (blk σ b)) := by
              rw [Finset.sum_add_distrib]; simp
      -- Average `hperm_bound` over all `σ ∈ Equiv.Perm (Fin ucard)`!
      let Pcard : ℕ := Fintype.card (Equiv.Perm (Fin ucard))
      have hPcard_pos : (0 : ℝ) < (Pcard : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin ucard))
      have havg : (Pcard : ℝ) * ∑ u ∈ U i, z s((π i : Fin n), u) ≤
          (Pcard : ℝ) * (numB : ℝ) +
          ∑ e ∈ edgesIn G (U i),
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
              ∃ b : Fin numB, e ∈ edgesIn G (blk σ b)).card : ℝ) * max (-z e) 0 := by
        have hsum_p := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin ucard))))
          fun σ _ ↦ hperm_bound σ
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_p
        refine hsum_p.trans_eq ?_
        congr 1
        -- Swap sums over `σ` and `e ∈ edgesIn G (U i)`.
        have hinner : ∀ σ : Equiv.Perm (Fin ucard),
            ∑ b : Fin numB, Nz z (edgesIn G (blk σ b)) =
            ∑ e ∈ edgesIn G (U i),
              if (∃ b : Fin numB, e ∈ edgesIn G (blk σ b)) then max (-z e) 0 else 0 := by
          intro σ
          unfold Nz
          have hdisj_eb : ∀ b₁ b₂ : Fin numB, b₁ ≠ b₂ →
              Disjoint (edgesIn G (blk σ b₁)) (edgesIn G (blk σ b₂)) := by
            intro b₁ b₂ hne
            rw [Finset.disjoint_left]
            intro e he1 he2
            induction e using Sym2.ind with
            | h a b' =>
              exact Finset.disjoint_left.mp (hblk_disj σ b₁ b₂ hne)
                ((Finset.mem_filter.mp he1).2 a (by simp))
                ((Finset.mem_filter.mp he2).2 a (by simp))
          rw [← Finset.sum_biUnion fun b₁ _ b₂ _ hne ↦ hdisj_eb b₁ b₂ hne]
          rw [← Finset.sum_filter]
          congr 1
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨b, hb⟩
            refine ⟨?_, ⟨b, hb⟩⟩
            simp only [edgesIn, Finset.mem_filter] at hb ⊢
            exact ⟨hb.1, fun v hv ↦ hblk_sub σ b (hb.2 v hv)⟩
          · rintro ⟨_, h⟩; exact h
        simp only [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      -- For each edge `e = s(a, b') ∈ edgesIn G (U i)`, count how many `σ` put `a, b'` in the same block:
      -- at most `(L - 2) / (ucard - 1) * Pcard`!
      have hcount_e : ∀ e ∈ edgesIn G (U i),
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
            ∃ b : Fin numB, e ∈ edgesIn G (blk σ b)).card : ℝ) ≤
          (((L : ℝ) - 2) / ((ucard : ℝ) - 1)) * (Pcard : ℝ) := by
        intro e he
        have he' := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | h a b' =>
          have hab : a ≠ b' := (mem_edgeFinset.mp he'.1).ne
          set x₁ : Fin ucard := eU.symm ⟨a, he'.2 a (by simp)⟩
          set x₂ : Fin ucard := eU.symm ⟨b', he'.2 b' (by simp)⟩
          have hx_ne : x₁ ≠ x₂ := fun h ↦ hab (by
            have := congrArg (fun k ↦ (eU k : Fin n)) h
            simpa [x₁, x₂] using this)
          -- `σ` puts `a, b'` in the same block iff `(σ.symm x₁).1 / bs = (σ.symm x₂).1 / bs`.
          let goodPairs : Finset (Fin ucard × Fin ucard) :=
            Finset.univ.offDiag.filter fun p ↦ p.1.1 / bs = p.2.1 / bs
          have hsub_fib : (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
              ∃ b : Fin numB, s(a, b') ∈ edgesIn G (blk σ b)) ⊆
              Finset.univ.filter (fun σ : Equiv.Perm (Fin ucard) ↦
                (σ.symm x₁, σ.symm x₂) ∈ goodPairs) := by
            intro σ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
            rcases hσ with ⟨b, hb⟩
            have hba := (Finset.mem_filter.mp hb).2 a (by simp)
            have hbb := (Finset.mem_filter.mp hb).2 b' (by simp)
            rcases Finset.mem_image.mp hba with ⟨k₁, hk₁, hEq₁⟩
            rcases Finset.mem_image.mp hbb with ⟨k₂, hk₂, hEq₂⟩
            have h1 : σ.symm x₁ = k₁ := by
              rw [Equiv.symm_apply_eq]
              exact eU.injective (Subtype.ext (by simpa [x₁] using hEq₁.symm))
            have h2 : σ.symm x₂ = k₂ := by
              rw [Equiv.symm_apply_eq]
              exact eU.injective (Subtype.ext (by simpa [x₂] using hEq₂.symm))
            simp only [goodPairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
            refine ⟨fun h ↦ hx_ne (σ.symm.injective h), ?_⟩
            rw [h1, h2]
            exact (Finset.mem_filter.mp hk₁).2.trans (Finset.mem_filter.mp hk₂).2.symm
          -- Every pair `(k₁, k₂) ∈ Finset.univ.offDiag` has the EXACT SAME number of permutations `σ`
          -- with `(σ.symm x₁, σ.symm x₂) = (k₁, k₂)` (by composing with swaps!).
          have hfib_eq : ∀ p₁ ∈ (Finset.univ : Finset (Fin ucard)).offDiag,
              ∀ p₂ ∈ (Finset.univ : Finset (Fin ucard)).offDiag,
              (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
                (σ.symm x₁, σ.symm x₂) = p₁).card =
              (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
                (σ.symm x₁, σ.symm x₂) = p₂).card := by
            intro p₁ hp₁ p₂ hp₂
            rw [Finset.mem_offDiag] at hp₁ hp₂
            -- Build a permutation `τ` taking `p₁.1 ↦ p₂.1` and `p₁.2 ↦ p₂.2`.
            let τ₁ : Equiv.Perm (Fin ucard) := Equiv.swap p₁.1 p₂.1
            let τ₂ : Equiv.Perm (Fin ucard) := Equiv.swap (τ₁ p₁.2) p₂.2
            let τ : Equiv.Perm (Fin ucard) := τ₂ * τ₁
            have hτ1 : τ p₁.1 = p₂.1 := by
              simp only [τ, Equiv.Perm.mul_apply, τ₁, τ₂, Equiv.swap_apply_left]
              have hne1 : p₂.1 ≠ Equiv.swap p₁.1 p₂.1 p₁.2 := by
                intro h
                have := Equiv.swap_apply_left p₁.1 p₂.1
                exact hp₁.2.2 ((Equiv.swap p₁.1 p₂.1).injective (this.trans h))
              exact Equiv.swap_apply_of_ne_of_ne hne1 hp₂.2.2
            have hτ2 : τ p₁.2 = p₂.2 := by
              simp only [τ, Equiv.Perm.mul_apply, τ₂, Equiv.swap_apply_left]
            refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹) ?_ ?_ ?_
            · intro σ hσ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
              have h1 : σ.symm x₁ = p₁.1 := congrArg Prod.fst hσ
              have h2 : σ.symm x₂ = p₁.2 := congrArg Prod.snd hσ
              have hinv : (σ * τ⁻¹).symm = τ * σ.symm := by
                change (σ * τ⁻¹)⁻¹ = τ * σ⁻¹
                rw [mul_inv_rev, inv_inv]
              rw [hinv]
              exact Prod.ext (by simp [Equiv.Perm.mul_apply, h1, hτ1])
                (by simp [Equiv.Perm.mul_apply, h2, hτ2])
            · intro σ₁ _ σ₂ _ hEq; exact mul_right_cancel hEq
            · intro σ hσ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
              have h1 : σ.symm x₁ = p₂.1 := congrArg Prod.fst hσ
              have h2 : σ.symm x₂ = p₂.2 := congrArg Prod.snd hσ
              refine ⟨σ * τ, ?_, by simp [mul_assoc]⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hinv : (σ * τ).symm = τ.symm * σ.symm := by
                change (σ * τ)⁻¹ = τ⁻¹ * σ⁻¹
                rw [mul_inv_rev]
              rw [hinv]
              exact Prod.ext (by simp [Equiv.Perm.mul_apply, h1, ← hτ1])
                (by simp [Equiv.Perm.mul_apply, h2, ← hτ2])
          -- Sum over all pairs in `offDiag` gives `Pcard = offDiag.card * c₀`.
          have hpair0 : (x₁, x₂) ∈ (Finset.univ : Finset (Fin ucard)).offDiag :=
            Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hx_ne⟩
          set c₀ := (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
            (σ.symm x₁, σ.symm x₂) = (x₁, x₂)).card
          have htotal : Pcard = (Finset.univ : Finset (Fin ucard)).offDiag.card * c₀ := by
            have h1 : Pcard = ∑ p ∈ (Finset.univ : Finset (Fin ucard)).offDiag,
                (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
                  (σ.symm x₁, σ.symm x₂) = p).card := by
              rw [← Finset.card_biUnion]
              · dsimp [Pcard]; rw [← Finset.card_univ]; congr 1; ext σ
                simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter,
                  Finset.mem_offDiag, true_and, true_iff]
                exact ⟨(σ.symm x₁, σ.symm x₂), fun h ↦ hx_ne (σ.symm.injective h), rfl⟩
              · intro p₁ _ p₂ _ hne
                exact Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
                  simp only [Finset.mem_filter] at h1 h2
                  exact hne (h1.2.symm.trans h2.2)
            rw [h1]
            calc ∑ p ∈ (Finset.univ : Finset (Fin ucard)).offDiag,
                  (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
                    (σ.symm x₁, σ.symm x₂) = p).card
                = ∑ _p ∈ (Finset.univ : Finset (Fin ucard)).offDiag, c₀ :=
                  Finset.sum_congr rfl fun p hp ↦ hfib_eq p hp (x₁, x₂) hpair0
              _ = (Finset.univ : Finset (Fin ucard)).offDiag.card * c₀ := by simp
          have hgood_cnt : (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
              (σ.symm x₁, σ.symm x₂) ∈ goodPairs).card = goodPairs.card * c₀ := by
            have h1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
                (σ.symm x₁, σ.symm x₂) ∈ goodPairs).card =
                ∑ p ∈ goodPairs, (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
                  (σ.symm x₁, σ.symm x₂) = p).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext σ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
                exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hp, hEq⟩ ↦ hEq ▸ hp⟩
              · intro p₁ _ p₂ _ hne
                exact Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
                  simp only [Finset.mem_filter] at h1 h2
                  exact hne (h1.2.symm.trans h2.2)
            rw [h1]
            calc ∑ p ∈ goodPairs, (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
                  (σ.symm x₁, σ.symm x₂) = p).card
                = ∑ _p ∈ goodPairs, c₀ := Finset.sum_congr rfl fun p hp ↦
                  hfib_eq p (Finset.mem_filter.mp hp).1 (x₁, x₂) hpair0
              _ = goodPairs.card * c₀ := by simp
          -- Bound `goodPairs.card ≤ ucard * (L - 2)`.
          have hgood_le : goodPairs.card ≤ ucard * (L - 2) := by
            have h1 : goodPairs.card = ∑ k₁ : Fin ucard,
                (Finset.univ.filter fun k₂ : Fin ucard ↦ k₁ ≠ k₂ ∧ k₁.1 / bs = k₂.1 / bs).card := by
              rw [← Finset.card_sigma]
              refine Finset.card_bij (fun p _ ↦ (⟨p.1, p.2⟩ : Σ _ : Fin ucard, Fin ucard)) ?_ ?_ ?_
              · intro p hp
                simp only [goodPairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
                  true_and] at hp
                exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2⟩⟩
              · intro p₁ _ p₂ _ hEq
                exact Prod.ext (congrArg Sigma.fst hEq) (by simpa using congrArg Sigma.snd hEq)
              · intro ⟨k₁, k₂⟩ hk
                rw [Finset.mem_sigma] at hk
                have hk2 := Finset.mem_filter.mp hk.2
                exact ⟨(k₁, k₂), Finset.mem_filter.mpr
                  ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hk2.2.1⟩, hk2.2.2⟩, rfl⟩
            rw [h1]
            calc ∑ k₁ : Fin ucard,
                  (Finset.univ.filter fun k₂ : Fin ucard ↦ k₁ ≠ k₂ ∧ k₁.1 / bs = k₂.1 / bs).card
                ≤ ∑ _k₁ : Fin ucard, (L - 2) := by
                  refine Finset.sum_le_sum fun k₁ _ ↦ ?_
                  set b₀ := k₁.1 / bs
                  have hsub : (Finset.univ.filter fun k₂ : Fin ucard ↦ k₁ ≠ k₂ ∧ k₁.1 / bs = k₂.1 / bs) ⊆
                      (Finset.univ.filter fun k₂ : Fin ucard ↦ k₂.1 / bs = b₀).erase k₁ := by
                    intro k₂ hk₂
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₂
                    exact Finset.mem_erase.mpr ⟨hk₂.1.symm,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂.2.symm⟩⟩
                  have hle_bs : (Finset.univ.filter fun k₂ : Fin ucard ↦ k₂.1 / bs = b₀).card ≤ bs := by
                    calc (Finset.univ.filter fun k₂ : Fin ucard ↦ k₂.1 / bs = b₀).card
                        ≤ (Finset.Ico (b₀ * bs) (b₀ * bs + bs)).card := by
                          refine Finset.card_le_card_of_injOn (fun k ↦ k.1) ?_ ?_
                          · intro k hk
                            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                            simp only [Finset.mem_coe, Finset.mem_Ico]
                            have h1 := Nat.div_add_mod k.1 bs
                            have h2 := Nat.mod_lt k.1 hbs
                            rw [hk, mul_comm] at h1
                            constructor <;> omega
                          · intro a _ b _ h; exact Fin.ext h
                      _ = bs := by simp
                  have hmem_k₁ : k₁ ∈ Finset.univ.filter fun k₂ : Fin ucard ↦ k₂.1 / bs = b₀ :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                  calc (Finset.univ.filter fun k₂ : Fin ucard ↦ k₁ ≠ k₂ ∧ k₁.1 / bs = k₂.1 / bs).card
                      ≤ ((Finset.univ.filter fun k₂ : Fin ucard ↦ k₂.1 / bs = b₀).erase k₁).card :=
                        Finset.card_le_card hsub
                    _ = (Finset.univ.filter fun k₂ : Fin ucard ↦ k₂.1 / bs = b₀).card - 1 :=
                        Finset.card_erase_of_mem hmem_k₁
                    _ ≤ bs - 1 := Nat.sub_le_sub_right hle_bs 1
                    _ = L - 2 := by omega
              _ = ucard * (L - 2) := by simp
          -- Combine: `card ≤ goodPairs.card * c₀ ≤ ucard * (L - 2) * c₀`,
          -- while `Pcard = ucard * (ucard - 1) * c₀`.
          have hoff_card : (Finset.univ : Finset (Fin ucard)).offDiag.card = ucard * (ucard - 1) := by
            rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
            cases ucard with
            | zero => omega
            | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ, Nat.add_sub_cancel]
          have hnat : (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
              ∃ b : Fin numB, s(a, b') ∈ edgesIn G (blk σ b)).card * (ucard - 1) ≤
              (L - 2) * Pcard := by
            calc (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
                  ∃ b : Fin numB, s(a, b') ∈ edgesIn G (blk σ b)).card * (ucard - 1)
                ≤ (Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
                  (σ.symm x₁, σ.symm x₂) ∈ goodPairs).card * (ucard - 1) :=
                  Nat.mul_le_mul_right _ (Finset.card_le_card hsub_fib)
              _ = goodPairs.card * c₀ * (ucard - 1) := by rw [hgood_cnt]
              _ ≤ ucard * (L - 2) * c₀ * (ucard - 1) := by gcongr
              _ = (L - 2) * (ucard * (ucard - 1) * c₀) := by ring
              _ = (L - 2) * Pcard := by rw [htotal, hoff_card]
          have hreal : ((Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
              ∃ b : Fin numB, s(a, b') ∈ edgesIn G (blk σ b)).card : ℝ) * ((ucard : ℝ) - 1) ≤
              ((L : ℝ) - 2) * (Pcard : ℝ) := by
            have hcast : ((Finset.univ.filter fun σ : Equiv.Perm (Fin ucard) ↦
                ∃ b : Fin numB, s(a, b') ∈ edgesIn G (blk σ b)).card : ℝ) * ((ucard - 1 : ℕ) : ℝ) ≤
                ((L - 2 : ℕ) : ℝ) * (Pcard : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_sub (by omega : 1 ≤ ucard), Nat.cast_one,
              Nat.cast_sub hL, Nat.cast_ofNat] at hcast
            exact hcast
          have hu1_pos : (0 : ℝ) < (ucard : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (ucard : ℝ) := by exact_mod_cast hu_ge2
            linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ hu1_pos]
          exact hreal
      -- Finish averaging bound and bound `numB ≤ ucard / (L - 1) + 1`.
      have havg2 : (Pcard : ℝ) * ∑ u ∈ U i, z s((π i : Fin n), u) ≤
          (Pcard : ℝ) * ((numB : ℝ) + (((L : ℝ) - 2) / ((ucard : ℝ) - 1)) * Nz z (edgesIn G (U i))) := by
        calc (Pcard : ℝ) * ∑ u ∈ U i, z s((π i : Fin n), u)
            ≤ (Pcard : ℝ) * (numB : ℝ) +
              ∑ e ∈ edgesIn G (U i),
                (((L : ℝ) - 2) / ((ucard : ℝ) - 1)) * (Pcard : ℝ) * max (-z e) 0 := by
              refine havg.trans ?_
              gcongr with e he
              exact hcount_e e he
          _ = (Pcard : ℝ) * ((numB : ℝ) + (((L : ℝ) - 2) / ((ucard : ℝ) - 1)) * Nz z (edgesIn G (U i))) := by
              unfold Nz
              rw [mul_add, ← mul_assoc, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun e _ ↦ by ring
      have hdiv_P : ∑ u ∈ U i, z s((π i : Fin n), u) ≤
          (numB : ℝ) + (((L : ℝ) - 2) / ((ucard : ℝ) - 1)) * Nz z (edgesIn G (U i)) :=
        le_of_mul_le_mul_left havg2 hPcard_pos
      have hnumB_le : (numB : ℝ) ≤ (ucard : ℝ) / ((L : ℝ) - 1) + 1 := by
        have hnat : numB * bs ≤ ucard + bs - 1 := Nat.div_mul_le_self (ucard + bs - 1) bs
        have hcast : (numB : ℝ) * (bs : ℝ) ≤ (ucard : ℝ) + (bs : ℝ) := by
          have : numB * bs ≤ ucard + bs := by omega
          exact_mod_cast this
        have hbs_eq : (bs : ℝ) = (L : ℝ) - 1 := by
          dsimp [bs]; rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
        rw [hbs_eq] at hcast
        have h1 : (numB : ℝ) ≤ ((ucard : ℝ) + ((L : ℝ) - 1)) / ((L : ℝ) - 1) :=
          (le_div_iff₀ hL1_pos).mpr hcast
        have h2 : ((ucard : ℝ) + ((L : ℝ) - 1)) / ((L : ℝ) - 1) = (ucard : ℝ) / ((L : ℝ) - 1) + 1 := by
          rw [add_div, div_self hL1_pos.ne']
        linarith
      linarith
  -- Sum `hstar_bound` over all `i : Fin m`!
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hstar_bound i
  -- Bound each `i` term uniformly by `(thresh : ℝ) + (U i).card / (L - 1) + 1 + ((L - 2) / (ξ * n)) * Nz z (edgesIn G R)`.
  have hterm_le : ∀ i : Fin m,
      (if (U i).card ≤ thresh then (thresh : ℝ)
       else ((U i).card : ℝ) / ((L : ℝ) - 1) + 1 +
         (((L : ℝ) - 2) / (((U i).card : ℝ) - 1)) * Nz z (edgesIn G (U i))) ≤
      (thresh : ℝ) + ((U i).card : ℝ) / ((L : ℝ) - 1) + 1 +
        (((L : ℝ) - 2) / (ξ * (n : ℝ))) * Nz z (edgesIn G R) := by
    intro i
    have hL2_nonneg : (0 : ℝ) ≤ (L : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < R.card := Nat.pos_of_ne_zero hR0
      have : R.card ≤ n := by simpa using Finset.card_le_univ R
      exact_mod_cast (by omega : 0 < n)
    have hNz_nonneg : 0 ≤ Nz z (edgesIn G R) := Nz_nonneg z _
    split_ifs with hsmall
    · have h1 : 0 ≤ ((U i).card : ℝ) / ((L : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hL1_pos.le
      have h2 : 0 ≤ (((L : ℝ) - 2) / (ξ * (n : ℝ))) * Nz z (edgesIn G R) :=
        mul_nonneg (div_nonneg hL2_nonneg (mul_pos hξ hn_pos).le) hNz_nonneg
      linarith
    · push Not at hsmall
      have hξn_le : ξ * (n : ℝ) ≤ ((U i).card : ℝ) - 1 := by
        have h1 : (thresh : ℝ) + 1 ≤ ((U i).card : ℝ) := by exact_mod_cast hsmall
        have h2 : ξ * (n : ℝ) ≤ (thresh : ℝ) := Nat.le_ceil _
        linarith
      have hdiv_le : ((L : ℝ) - 2) / (((U i).card : ℝ) - 1) ≤ ((L : ℝ) - 2) / (ξ * (n : ℝ)) :=
        div_le_div_of_nonneg_left hL2_nonneg (mul_pos hξ hn_pos) hξn_le
      have hNz_sub : Nz z (edgesIn G (U i)) ≤ Nz z (edgesIn G R) := by
        apply Nz_mono
        intro e he
        simp only [edgesIn, Finset.mem_filter] at he ⊢
        exact ⟨he.1, fun v hv ↦ hU_sub i (he.2 v hv)⟩
      have hmul : (((L : ℝ) - 2) / (((U i).card : ℝ) - 1)) * Nz z (edgesIn G (U i)) ≤
          (((L : ℝ) - 2) / (ξ * (n : ℝ))) * Nz z (edgesIn G R) :=
        mul_le_mul hdiv_le hNz_sub (Nz_nonneg z _)
          (div_nonneg hL2_nonneg (mul_pos hξ hn_pos).le)
      have hth_nonneg : (0 : ℝ) ≤ (thresh : ℝ) := Nat.cast_nonneg _
      linarith
  have hsum_step : Zsum z (edgesIn G R) ≤
      (m : ℝ) * (thresh : ℝ) + (∑ i : Fin m, ((U i).card : ℝ)) / ((L : ℝ) - 1) + (m : ℝ) +
      (m : ℝ) * (((L : ℝ) - 2) / (ξ * (n : ℝ))) * Nz z (edgesIn G R) := by
    calc Zsum z (edgesIn G R)
        = ∑ i : Fin m, ∑ u ∈ U i, z s((π i : Fin n), u) := hstar_sum
      _ ≤ ∑ i : Fin m, ((thresh : ℝ) + ((U i).card : ℝ) / ((L : ℝ) - 1) + 1 +
            (((L : ℝ) - 2) / (ξ * (n : ℝ))) * Nz z (edgesIn G R)) :=
          hsum_all.trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)
      _ = (m : ℝ) * (thresh : ℝ) + (∑ i : Fin m, ((U i).card : ℝ)) / ((L : ℝ) - 1) + (m : ℝ) +
          (m : ℝ) * (((L : ℝ) - 2) / (ξ * (n : ℝ))) * Nz z (edgesIn G R) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_div]
          ring
  have hth_lt : (thresh : ℝ) ≤ ξ * (n : ℝ) + 1 := by
    have := Nat.ceil_lt_add_one (mul_nonneg hξ.le (Nat.cast_nonneg n))
    linarith
  have h1 : (m : ℝ) * (thresh : ℝ) ≤ ξ * (n : ℝ) ^ 2 + (n : ℝ) := by
    have : (m : ℝ) * (thresh : ℝ) ≤ (n : ℝ) * (ξ * (n : ℝ) + 1) :=
      mul_le_mul hm_le_n hth_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have h2 : (∑ i : Fin m, ((U i).card : ℝ)) / ((L : ℝ) - 1) ≤
      (1 / (2 * ((L : ℝ) - 1))) * (n : ℝ) ^ 2 := by
    have := div_le_div_of_nonneg_right hsum_U_card hL1_pos.le
    calc (∑ i : Fin m, ((U i).card : ℝ)) / ((L : ℝ) - 1)
        ≤ ((n : ℝ) ^ 2 / 2) / ((L : ℝ) - 1) := this
      _ = (1 / (2 * ((L : ℝ) - 1))) * (n : ℝ) ^ 2 := by field_simp
  have h3 : (m : ℝ) * (((L : ℝ) - 2) / (ξ * (n : ℝ))) * Nz z (edgesIn G R) ≤
      (((L : ℝ) - 2) / ξ) * Nz z (edgesIn G R) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < R.card := Nat.pos_of_ne_zero hR0
      have : R.card ≤ n := by simpa using Finset.card_le_univ R
      exact_mod_cast (by omega : 0 < n)
    have hL2_nonneg : (0 : ℝ) ≤ (L : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hcoeff : (m : ℝ) * (((L : ℝ) - 2) / (ξ * (n : ℝ))) ≤ ((L : ℝ) - 2) / ξ := by
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hξ hn_pos) hξ]
      have : 0 ≤ ((L : ℝ) - 2) * ξ := mul_nonneg hL2_nonneg hξ.le
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (Nz_nonneg z _)
  linarith

/-- Missing cross-edges `D_C = |C| * |V \ C| - e_G(C, V \ C)`. -/
def missingCross {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) : ℕ :=
  ∑ x ∈ Finset.univ \ C, (C.filter (fun u ↦ ¬ G.Adj x u)).card

/-- Helper 1 for Theorem 3.3: cross-edge deficiency bound `B ≤ 7 * ϱ + Z(E(R))`. -/
private lemma theorem_3_3_cross_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : ℕ} (hL : 4 ≤ L) {z : Sym2 (Fin n) → ℝ} (hz : IsDualFeasible G L z)
    {v : Fin n} {C : Finset (Fin n)} (hC_clique : G.IsClique (C : Set (Fin n)))
    (hC_nb : ∀ u ∈ C, G.Adj v u)
    {ϱ : ℝ} (hϱ_eq : ϱ = (2 * (n : ℝ) + 1) ^ 2 / 24 - Zsum z G.edgeFinset)
    (hϱ_nonneg : 0 ≤ ϱ) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hc_le : (C.card : ℝ) ≤ 5 * (n : ℝ) / 12)
    (hα_le : ∑ u ∈ C, z s(v, u) ≤ (C.card : ℝ))
    (hca_le : (C.card : ℝ) - ∑ u ∈ C, z s(v, u) ≤ 6 * ϱ / (n : ℝ)) :
    let R := Finset.univ \ C
    let bx : Fin n → ℝ := fun x ↦ (C.card : ℝ) - ∑ u ∈ C.filter (fun u ↦ G.Adj x u), z s(x, u)
    ∑ x ∈ R, bx x ≤ 7 * ϱ + Zsum z (edgesIn G R) := by
  classical
  intro R bx
  set c : ℝ := (C.card : ℝ)
  set α : ℝ := ∑ u ∈ C, z s(v, u)
  set W : ℝ := Zsum z G.edgeFinset
  set B : ℝ := ∑ x ∈ R, bx x
  let Ecross : Finset (Sym2 (Fin n)) := (G.edgeFinset \ edgesIn G C) \ edgesIn G R
  have hW_split : W = Zsum z (edgesIn G C) + Zsum z Ecross + Zsum z (edgesIn G R) := by
    unfold W Zsum
    have hdisjCR : Disjoint (edgesIn G C) (edgesIn G R) := by
      rw [Finset.disjoint_left]
      intro e heC heR
      induction e using Sym2.ind with
      | h a b =>
        have haC := (Finset.mem_filter.mp heC).2 a (by simp)
        have haR := (Finset.mem_filter.mp heR).2 a (by simp)
        exact (Finset.mem_sdiff.mp haR).2 haC
    have hsub1 : edgesIn G C ⊆ G.edgeFinset := Finset.filter_subset _ _
    have hsub2 : edgesIn G R ⊆ G.edgeFinset \ edgesIn G C :=
      Finset.subset_sdiff.mpr ⟨Finset.filter_subset _ _, hdisjCR.symm⟩
    have h1 := Finset.sum_union Finset.disjoint_sdiff (f := z)
      (s₁ := edgesIn G C) (s₂ := G.edgeFinset \ edgesIn G C)
    rw [Finset.union_sdiff_of_subset hsub1] at h1
    have h2 := Finset.sum_union Finset.disjoint_sdiff (f := z)
      (s₁ := edgesIn G R) (s₂ := Ecross)
    rw [Finset.union_sdiff_of_subset hsub2] at h2
    linarith
  have hEcross_eq : Zsum z Ecross = c * ((n : ℝ) - c) - B := by
    have hR_card : (R.card : ℝ) = (n : ℝ) - c := by
      have h1 : R.card = n - C.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C)]; simp
      have hCn : C.card ≤ n := by simpa using Finset.card_le_univ C
      rw [h1, Nat.cast_sub hCn]
    have hsum_cross : Zsum z Ecross = ∑ x ∈ R, ∑ u ∈ C.filter (fun u ↦ G.Adj x u), z s(x, u) := by
      unfold Zsum
      trans ∑ p ∈ R.sigma (fun x ↦ C.filter (fun u ↦ G.Adj x u)), z s(p.1, p.2)
      · refine (Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_).symm
        · intro ⟨x, u⟩ hp
          rw [Finset.mem_sigma] at hp
          have huC := (Finset.mem_filter.mp hp.2).1
          have hadj := (Finset.mem_filter.mp hp.2).2
          have hx_notC : x ∉ C := (Finset.mem_sdiff.mp hp.1).2
          have hu_notR : u ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 huC
          simp only [Ecross, Finset.mem_sdiff, edgesIn, Finset.mem_filter, mem_edgeFinset]
          exact ⟨⟨hadj, fun h ↦ hx_notC (h.2 x (by simp))⟩, fun h ↦ hu_notR (h.2 u (by simp))⟩
        · intro ⟨x₁, u₁⟩ h1 ⟨x₂, u₂⟩ h2 hEq
          rw [Finset.mem_sigma] at h1 h2
          have hx1 := (Finset.mem_sdiff.mp h1.1).2
          have hu2 := (Finset.mem_filter.mp h2.2).1
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (hx1 hu2).elim
        · intro e he
          simp only [Ecross, Finset.mem_sdiff, edgesIn, Finset.mem_filter, mem_edgeFinset,
            not_and, not_forall] at he
          induction e using Sym2.ind with
          | h a b =>
            have hadj : G.Adj a b := he.1.1
            by_cases haC : a ∈ C
            · have hbC : b ∉ C := by
                intro hbC
                obtain ⟨w, hw, hwC⟩ := he.1.2 hadj
                simp only [Sym2.mem_iff] at hw
                rcases hw with rfl | rfl <;> contradiction
              refine ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbC⟩,
                Finset.mem_filter.mpr ⟨haC, hadj.symm⟩⟩, Sym2.eq_swap⟩
            · have hbC : b ∈ C := by
                by_contra hbC
                obtain ⟨w, hw, hwR⟩ := he.2 hadj
                simp only [Sym2.mem_iff] at hw
                rcases hw with rfl | rfl
                · exact hwR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haC⟩)
                · exact hwR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbC⟩)
              refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haC⟩,
                Finset.mem_filter.mpr ⟨hbC, hadj⟩⟩, rfl⟩
        · intro _ _; rfl
      · exact Finset.sum_sigma _ _ _
    have hB_def : B = (R.card : ℝ) * c - ∑ x ∈ R, ∑ u ∈ C.filter (fun u ↦ G.Adj x u), z s(x, u) := by
      dsimp [B, bx]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_cross, hB_def, hR_card]
    ring
  have htri := clique_triangle_bound G (by omega) hz hC_clique hC_nb
  have hca_prod : (c - 1) * (c - α) ≤ 6 * ϱ := by
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hca0 : 0 ≤ c - α := by linarith
    have h1 : (c - 1) * (c - α) ≤ c * (6 * ϱ / (n : ℝ)) := by nlinarith
    have h2 : c * (6 * ϱ / (n : ℝ)) ≤ 6 * ϱ := by
      rw [mul_div_assoc', div_le_iff₀ hn_pos]
      nlinarith
    linarith
  have hBn_le : c * ((n : ℝ) - c) - c * (c - 1) / 2 ≤ (2 * (n : ℝ) + 1) ^ 2 / 24 := by
    nlinarith [sq_nonneg (c - (2 * (n : ℝ) + 1) / 6)]
  linarith

/-- Helper 2 for Theorem 3.3: interior edge bound `e(G[R]) ≤ 32 * B + 2 * ϱ`. -/
private lemma theorem_3_3_edges_R_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : ℕ} (hL : 4 ≤ L) {z : Sym2 (Fin n) → ℝ} (hz : IsDualFeasible G L z)
    {C : Finset (Fin n)} {ϱ : ℝ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hc_ge : (n : ℝ) / 4 ≤ (C.card : ℝ))
    (hNzR : Nz z (edgesIn G (Finset.univ \ C)) ≤ ϱ) :
    let R := Finset.univ \ C
    let bx : Fin n → ℝ := fun x ↦ (C.card : ℝ) - ∑ u ∈ C.filter (fun u ↦ G.Adj x u), z s(x, u)
    ((edgesIn G R).card : ℝ) ≤ 32 * (∑ x ∈ R, bx x) + 2 * ϱ := by
  classical
  intro R bx
  set c : ℝ := (C.card : ℝ)
  set B : ℝ := ∑ x ∈ R, bx x
  have hbx_ge : ∀ x ∈ R, ((C.filter (fun u ↦ ¬ G.Adj x u)).card : ℝ) ≤ bx x := by
    intro x _
    dsimp [bx]
    have h1 : ∑ u ∈ C.filter (fun u ↦ G.Adj x u), z s(x, u) ≤
        ((C.filter (fun u ↦ G.Adj x u)).card : ℝ) := by
      calc ∑ u ∈ C.filter (fun u ↦ G.Adj x u), z s(x, u)
          ≤ ∑ _u ∈ C.filter (fun u ↦ G.Adj x u), (1 : ℝ) :=
            Finset.sum_le_sum fun u hu ↦
              dual_le_one_on_edge G (by omega) hz (mem_edgeFinset.mpr (Finset.mem_filter.mp hu).2)
        _ = ((C.filter (fun u ↦ G.Adj x u)).card : ℝ) := by simp
    have hcard_split : (C.filter (fun u ↦ G.Adj x u)).card + (C.filter (fun u ↦ ¬ G.Adj x u)).card =
        C.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h),
        Finset.filter_union_filter_not_eq]
    have hcast : ((C.filter (fun u ↦ G.Adj x u)).card : ℝ) +
        ((C.filter (fun u ↦ ¬ G.Adj x u)).card : ℝ) = (C.card : ℝ) := by exact_mod_cast hcard_split
    linarith
  let Rbad : Finset (Fin n) := R.filter (fun x ↦ c / 8 ≤ bx x)
  have hRbad_card : (Rbad.card : ℝ) ≤ 32 * B / (n : ℝ) := by
    have hsum_bad : (Rbad.card : ℝ) * (c / 8) ≤ B := by
      calc (Rbad.card : ℝ) * (c / 8)
          = ∑ _x ∈ Rbad, (c / 8) := by simp
        _ ≤ ∑ x ∈ Rbad, bx x := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x ∈ R, bx x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x hx _ ↦ le_trans (Nat.cast_nonneg _) (hbx_ge x hx)
    rw [le_div_iff₀ hn_pos]
    nlinarith
  let Ebad : Finset (Sym2 (Fin n)) := (edgesIn G R).filter (fun e ↦ ∃ x ∈ Rbad, x ∈ e)
  let Egood : Finset (Sym2 (Fin n)) := (edgesIn G R).filter (fun e ↦ ¬ ∃ x ∈ Rbad, x ∈ e)
  have hEbad_le : (Ebad.card : ℝ) ≤ 32 * B := by
    have h1 : Ebad ⊆ Rbad.biUnion (fun x ↦ (Finset.univ : Finset (Fin n)).image (fun y ↦ s(x, y))) := by
      intro e he
      simp only [Ebad, Finset.mem_filter] at he
      rcases he.2 with ⟨x, hx, hxe⟩
      induction e using Sym2.ind with
      | h a b =>
        simp only [Sym2.mem_iff] at hxe
        refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
        rcases hxe with rfl | rfl
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Sym2.eq_swap⟩
    have hcard : Ebad.card ≤ Rbad.card * n := by
      calc Ebad.card
          ≤ (Rbad.biUnion (fun x ↦ (Finset.univ : Finset (Fin n)).image (fun y ↦ s(x, y)))).card :=
            Finset.card_le_card h1
        _ ≤ ∑ x ∈ Rbad, ((Finset.univ : Finset (Fin n)).image (fun y ↦ s(x, y))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ Rbad, n := Finset.sum_le_sum fun _ _ ↦ by
            simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun y ↦ s(_, y)))
        _ = Rbad.card * n := by simp
    have hcast : (Ebad.card : ℝ) ≤ (Rbad.card : ℝ) * (n : ℝ) := by exact_mod_cast hcard
    have h2 : (Rbad.card : ℝ) * (n : ℝ) ≤ 32 * B := (le_div_iff₀ hn_pos).mp hRbad_card
    linarith
  have hEgood_le : (Egood.card : ℝ) ≤ 2 * ϱ := by
    have hze : ∀ e ∈ Egood, (3 / 4 : ℝ) ≤ max (-z e) 0 := by
      intro e he
      simp only [Egood, Finset.mem_filter] at he
      induction e using Sym2.ind with
      | h x y =>
        have hxy : G.Adj x y := mem_edgeFinset.mp (Finset.mem_filter.mp he.1).1
        have hxR : x ∈ R := (Finset.mem_filter.mp he.1).2 x (by simp)
        have hyR : y ∈ R := (Finset.mem_filter.mp he.1).2 y (by simp)
        have hbx_lt : bx x < c / 8 := by
          by_contra hge; push Not at hge
          exact he.2 ⟨x, Finset.mem_filter.mpr ⟨hxR, hge⟩, by simp⟩
        have hby_lt : bx y < c / 8 := by
          by_contra hge; push Not at hge
          exact he.2 ⟨y, Finset.mem_filter.mpr ⟨hyR, hge⟩, by simp⟩
        let defic : Fin n → ℝ := fun u ↦
          (if G.Adj x u then 1 - z s(x, u) else 1) + (if G.Adj y u then 1 - z s(y, u) else 1)
        have hsum_defic : ∑ u ∈ C, defic u = bx x + bx y := by
          have h1 : ∀ w : Fin n, ∑ u ∈ C, (if G.Adj w u then 1 - z s(w, u) else 1) = bx w := by
            intro w
            dsimp [bx]
            have : ∑ u ∈ C, (if G.Adj w u then (1 : ℝ) - z s(w, u) else 1) =
                ∑ u ∈ C, ((1 : ℝ) - if G.Adj w u then z s(w, u) else 0) :=
              Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
            rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.sum_filter]
          dsimp [defic]
          rw [Finset.sum_add_distrib, h1 x, h1 y]
        have hex_u : ∃ u ∈ C, defic u < 1 / 4 := by
          by_contra hall
          push Not at hall
          have hge : c * (1 / 4 : ℝ) ≤ ∑ u ∈ C, defic u := by
            calc c * (1 / 4 : ℝ) = ∑ _u ∈ C, (1 / 4 : ℝ) := by simp [c]
              _ ≤ ∑ u ∈ C, defic u := Finset.sum_le_sum hall
          linarith
        obtain ⟨u, _, hdu⟩ := hex_u
        have h1_nonneg : ∀ w : Fin n, 0 ≤ (if G.Adj w u then 1 - z s(w, u) else 1) := by
          intro w; split_ifs with h
          · linarith [dual_le_one_on_edge G (by omega) hz (mem_edgeFinset (e := s(w, u)).mpr h)]
          · norm_num
        have hxu : G.Adj x u := by
          by_contra hno
          have : 1 ≤ defic u := by dsimp [defic]; rw [ite_eq_right hno]; linarith [h1_nonneg y]
          linarith
        have hyu : G.Adj y u := by
          by_contra hno
          have : 1 ≤ defic u := by dsimp [defic]; rw [ite_eq_right hno]; linarith [h1_nonneg x]
          linarith
        have hsum_z : 7 / 4 < z s(x, u) + z s(y, u) := by
          dsimp [defic] at hdu; rw [ite_eq_left hxu, ite_eq_left hyu] at hdu; linarith
        have hux_ne : u ≠ x := hxu.ne.symm
        have huy_ne : u ≠ y := hyu.ne.symm
        have hxy_ne : x ≠ y := hxy.ne
        let T : Finset (Fin n) := {u, x, y}
        have hT_mem : T ∈ cliqueFam G L := by
          simp only [cliqueFam, Finset.mem_filter, Finset.mem_univ, true_and]
          have hcard : T.card = 3 := by simp [T, hux_ne, huy_ne, hxy_ne]
          refine ⟨by omega, by omega, ?_⟩
          intro a ha b hb hab
          simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
          · exact (hab (ha.trans hb.symm)).elim
          · exact hxu.symm
          · exact hyu.symm
          · exact hxu
          · exact (hab (ha.trans hb.symm)).elim
          · exact hxy
          · exact hyu
          · exact hxy.symm
          · exact (hab (ha.trans hb.symm)).elim
        have hT_edges : edgesIn G T = {s(x, u), s(y, u), s(x, y)} := by
          ext e'
          simp only [edgesIn, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨he', hsub⟩
            induction e' using Sym2.ind with
            | h a b =>
              have hab : a ≠ b := (mem_edgeFinset.mp he').ne
              have ha := hsub a (by simp)
              have hb := hsub b (by simp)
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
              · exact (hab rfl).elim
              · exact Or.inl Sym2.eq_swap
              · exact Or.inr (Or.inl Sym2.eq_swap)
              · exact Or.inl rfl
              · exact (hab rfl).elim
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr Sym2.eq_swap)
              · exact (hab rfl).elim
          · rintro (rfl | rfl | rfl)
            · exact ⟨mem_edgeFinset.mpr hxu, fun w hw ↦ by
                simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [T]⟩
            · exact ⟨mem_edgeFinset.mpr hyu, fun w hw ↦ by
                simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [T]⟩
            · exact ⟨mem_edgeFinset.mpr hxy, fun w hw ↦ by
                simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [T]⟩
        have hne1 : s(x, u) ≠ s(y, u) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxy_ne h1
          · exact hux_ne h1.symm
        have hne2 : s(x, u) ≠ s(x, y) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact huy_ne h2
          · exact hux_ne h2
        have hne3 : s(y, u) ≠ s(x, y) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hxy_ne h1.symm
          · exact hux_ne h2
        have hdual := hz T hT_mem
        rw [hT_edges, Finset.sum_insert (by simp [hne1, hne2]),
          Finset.sum_insert (by simp [hne3]), Finset.sum_singleton] at hdual
        have hz_lt : z s(x, y) < -3 / 4 := by linarith
        exact le_trans (by linarith) (le_max_left _ _)
    have hsum_good : (3 / 4 : ℝ) * (Egood.card : ℝ) ≤ Nz z (edgesIn G R) := by
      calc (3 / 4 : ℝ) * (Egood.card : ℝ)
          = ∑ _e ∈ Egood, (3 / 4 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ e ∈ Egood, max (-z e) 0 := Finset.sum_le_sum hze
        _ ≤ Nz z (edgesIn G R) := Nz_mono z (Finset.filter_subset _ _)
    linarith
  have hcard : (edgesIn G R).card = Ebad.card + Egood.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h),
      Finset.filter_union_filter_not_eq]
  have hcast : ((edgesIn G R).card : ℝ) = (Ebad.card : ℝ) + (Egood.card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- Helper 3 for Theorem 3.3: `missingCross G C ≤ ∑_{x ∈ univ \ C} bx x`. -/
private lemma theorem_3_3_missingCross_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : ℕ} (hL : 4 ≤ L) {z : Sym2 (Fin n) → ℝ} (hz : IsDualFeasible G L z)
    (C : Finset (Fin n)) :
    (missingCross G C : ℝ) ≤
      ∑ x ∈ Finset.univ \ C, ((C.card : ℝ) - ∑ u ∈ C.filter (fun u ↦ G.Adj x u), z s(x, u)) := by
  classical
  unfold missingCross
  push_cast
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have h1 : ∑ u ∈ C.filter (fun u ↦ G.Adj x u), z s(x, u) ≤
      ((C.filter (fun u ↦ G.Adj x u)).card : ℝ) := by
    calc ∑ u ∈ C.filter (fun u ↦ G.Adj x u), z s(x, u)
        ≤ ∑ _u ∈ C.filter (fun u ↦ G.Adj x u), (1 : ℝ) :=
          Finset.sum_le_sum fun u hu ↦
            dual_le_one_on_edge G (by omega) hz
              (mem_edgeFinset (e := s(x, u)).mpr (Finset.mem_filter.mp hu).2)
      _ = ((C.filter (fun u ↦ G.Adj x u)).card : ℝ) := by simp
  have hcard_split : (C.filter (fun u ↦ G.Adj x u)).card + (C.filter (fun u ↦ ¬ G.Adj x u)).card =
      C.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h),
      Finset.filter_union_filter_not_eq]
  have hcast : ((C.filter (fun u ↦ G.Adj x u)).card : ℝ) +
      ((C.filter (fun u ↦ ¬ G.Adj x u)).card : ℝ) = (C.card : ℝ) := by exact_mod_cast hcard_split
  linarith

/-- Helper 4 for Theorem 3.3: numeric combination given pre-chosen parameters. -/
private lemma theorem_3_3_core {n L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpeo : HasHereditaryPEO G) (hL4 : 4 ≤ L)
    {ε ε₁ ξ A₀ γ η₀ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ ε) (hε₁_small : ε₁ ≤ 1 / 100)
    (hξ_eq : ξ = ε₁ / 264) (hξ : 0 < ξ)
    (hL_bound : 1 / (2 * ((L : ℝ) - 1)) < ε₁ / 264)
    (hA₀_eq : A₀ = ((L : ℝ) - 2) / ξ) (hA₀_pos : 0 ≤ A₀)
    (hγ_pos : 0 < γ) (hγ_ε2 : γ ≤ ε₁ ^ 2 / 32)
    (hγ_A : (33 * (7 + A₀) + 2) * γ ≤ ε₁ / 4)
    (hη₀_pos : 0 < η₀) (hη₀_γ : 2 * η₀ ≤ γ / 2) (hη₀_small : η₀ ≤ 1 / 100)
    (hn100 : 100 ≤ n) (hn_γ : 2 / γ ≤ (n : ℝ)) (hn_ε : 2000 / ε₁ ≤ (n : ℝ))
    (hq : (1 / 6 - η₀) * (n : ℝ) ^ 2 ≤ qLStar G L) :
    ∃ C : Finset (Fin n), G.IsClique (C : Set (Fin n)) ∧
      |(C.card : ℝ) - (n : ℝ) / 3| ≤ ε * (n : ℝ) ∧
      ((missingCross G C : ℝ) + ((edgesIn G (Finset.univ \ C)).card : ℝ)) ≤
        ε * (n : ℝ) ^ 2 := by
  classical
  have hn8 : 8 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hn100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hlt_q : (1 / 6 - 2 * η₀) * (n : ℝ) ^ 2 < qLStar G L := by
    have : (1 / 6 - 2 * η₀) * (n : ℝ) ^ 2 < (1 / 6 - η₀) * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) hn2_pos
    exact lt_of_lt_of_le this hq
  obtain ⟨z, hz, hW_gt⟩ := exists_dual_gt_of_lt_qLStar G (by omega) hlt_q
  change (1 / 6 - 2 * η₀) * (n : ℝ) ^ 2 < Zsum z G.edgeFinset at hW_gt
  obtain ⟨v, C, hC_clique, hC_nb, _, hαc, _, hle_half, hge_half⟩ :=
    lemma_3_1 G hpeo hn8 hL4 hz
  have hN0 : 0 ≤ Nz z (G.edgeFinset \ edgesIn G C) := Nz_nonneg z _
  have hc_lt : (C.card : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
    by_contra hgt
    push Not at hgt
    have h35 := hge_half hgt.le
    have h1 : 25 * (n : ℝ) ^ 2 / 192 < (1 / 6 - 2 * η₀) * (n : ℝ) ^ 2 := by
      have : (25 / 192 : ℝ) < 1 / 6 - 2 * η₀ := by linarith
      have := mul_lt_mul_of_pos_right this hn2_pos
      linarith
    linarith
  have h34 := hle_half hc_lt
  let ϱ : ℝ := (2 * (n : ℝ) + 1) ^ 2 / 24 - Zsum z G.edgeFinset
  have hϱ_def : ϱ = (2 * (n : ℝ) + 1) ^ 2 / 24 - Zsum z G.edgeFinset := rfl
  have hsq0 : 0 ≤ (3 / 2 : ℝ) * ((C.card : ℝ) - (2 * (n : ℝ) + 1) / 6) ^ 2 := by positivity
  have hca0 : 0 ≤ (C.card : ℝ) - ∑ u ∈ C, z s(v, u) := by linarith
  have hprod0 : 0 ≤ ((n : ℝ) - 2 * (C.card : ℝ) + 1) * ((C.card : ℝ) - ∑ u ∈ C, z s(v, u)) :=
    mul_nonneg (by linarith) hca0
  have hϱ_nonneg : 0 ≤ ϱ := by linarith
  have hϱ_le : ϱ ≤ γ * (n : ℝ) ^ 2 := by
    have h1 : 2 ≤ (n : ℝ) * γ := (div_le_iff₀ hγ_pos).mp hn_γ
    have hlin : (n : ℝ) / 6 + 1 / 24 ≤ (γ / 2) * (n : ℝ) ^ 2 := by
      have h2 : (n : ℝ) / 6 + 1 / 24 ≤ (n : ℝ) := by linarith only [hn100R]
      have h3 : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) * γ / 2) := by
        have hhalf : (1 : ℝ) ≤ (n : ℝ) * γ / 2 := by linarith only [h1]
        have := mul_le_mul_of_nonneg_left hhalf hn_pos.le
        linarith only [this]
      have h4 : (n : ℝ) * ((n : ℝ) * γ / 2) = (γ / 2) * (n : ℝ) ^ 2 := by ring
      linarith only [h2, h3, h4]
    have h2ηn : 2 * η₀ * (n : ℝ) ^ 2 ≤ (γ / 2) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hη₀_γ hn2_pos.le
    have hexp : (2 * (n : ℝ) + 1) ^ 2 / 24 = (n : ℝ) ^ 2 / 6 + (n : ℝ) / 6 + 1 / 24 := by ring
    linarith only [hϱ_def, hW_gt, hlin, h2ηn, hexp]
  have hNout_le : Nz z (G.edgeFinset \ edgesIn G C) ≤ ϱ := by linarith only [h34, hϱ_def, hsq0, hprod0]
  have hc_abs : |(C.card : ℝ) - (2 * (n : ℝ) + 1) / 6| ≤ ε₁ * (n : ℝ) / 2 := by
    have hsq : ((C.card : ℝ) - (2 * (n : ℝ) + 1) / 6) ^ 2 ≤ (ε₁ * (n : ℝ) / 2) ^ 2 := by
      have h1 : ((C.card : ℝ) - (2 * (n : ℝ) + 1) / 6) ^ 2 ≤ (2 / 3) * (γ * (n : ℝ) ^ 2) := by
        linarith only [h34, hϱ_def, hprod0, hN0, hϱ_le]
      have h2 : (2 / 3) * (γ * (n : ℝ) ^ 2) ≤ (2 / 3) * ((ε₁ ^ 2 / 32) * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ_ε2 hn2_pos.le) (by norm_num)
      have h3 : (2 / 3) * ((ε₁ ^ 2 / 32) * (n : ℝ) ^ 2) ≤ (ε₁ * (n : ℝ) / 2) ^ 2 := by
        have hpos : 0 ≤ ε₁ ^ 2 * (n : ℝ) ^ 2 := by positivity
        have heq1 : (2 / 3 : ℝ) * ((ε₁ ^ 2 / 32) * (n : ℝ) ^ 2) = (1 / 48) * (ε₁ ^ 2 * (n : ℝ) ^ 2) := by ring
        have heq2 : (ε₁ * (n : ℝ) / 2) ^ 2 = (1 / 4) * (ε₁ ^ 2 * (n : ℝ) ^ 2) := by ring
        linarith only [hpos, heq1, heq2]
      linarith only [h1, h2, h3]
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have hc_range : (n : ℝ) / 4 ≤ (C.card : ℝ) ∧ (C.card : ℝ) ≤ 5 * (n : ℝ) / 12 := by
    have hεn : ε₁ * (n : ℝ) ≤ (1 / 100) * (n : ℝ) := mul_le_mul_of_nonneg_right hε₁_small hn_pos.le
    rw [abs_le] at hc_abs
    constructor <;> linarith only [hc_abs.1, hc_abs.2, hεn, hn100R]
  have hc_target : |(C.card : ℝ) - (n : ℝ) / 3| ≤ ε * (n : ℝ) := by
    have h16 : (1 / 6 : ℝ) ≤ ε₁ * (n : ℝ) / 2 := by
      have := (div_le_iff₀ hε₁_pos).mp hn_ε
      linarith only [this]
    have hεn : ε₁ * (n : ℝ) ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_right hε₁_le hn_pos.le
    rw [abs_le] at hc_abs ⊢
    constructor <;> linarith only [hc_abs.1, hc_abs.2, h16, hεn]
  have hca_le : (C.card : ℝ) - ∑ u ∈ C, z s(v, u) ≤ 6 * ϱ / (n : ℝ) := by
    have h1 : ((n : ℝ) - 2 * (C.card : ℝ) + 1) * ((C.card : ℝ) - ∑ u ∈ C, z s(v, u)) ≤ ϱ := by
      linarith only [h34, hϱ_def, hsq0, hN0]
    have hcoef : (n : ℝ) / 6 ≤ (n : ℝ) - 2 * (C.card : ℝ) + 1 := by linarith only [hc_range.2]
    rw [le_div_iff₀ hn_pos]
    have hmul := mul_le_mul_of_nonneg_right hcoef hca0
    linarith only [h1, hmul]
  let R : Finset (Fin n) := Finset.univ \ C
  let B : ℝ := ∑ x ∈ R, ((C.card : ℝ) - ∑ u ∈ C.filter (fun u ↦ G.Adj x u), z s(x, u))
  have hDC_le_B : (missingCross G C : ℝ) ≤ B := theorem_3_3_missingCross_le G hL4 hz C
  have hB_le : B ≤ 7 * ϱ + Zsum z (edgesIn G R) :=
    theorem_3_3_cross_bound G hL4 hz hC_clique hC_nb rfl hϱ_nonneg hn_pos hc_range.2 hαc hca_le
  have hNzR : Nz z (edgesIn G R) ≤ ϱ := by
    have hsub : edgesIn G R ⊆ G.edgeFinset \ edgesIn G C := by
      intro e he
      simp only [edgesIn, Finset.mem_filter, Finset.mem_sdiff] at he ⊢
      refine ⟨he.1, fun h ↦ ?_⟩
      induction e using Sym2.ind with
      | h a b =>
        exact (Finset.mem_sdiff.mp (he.2 a (by simp))).2 (h.2 a (by simp))
    exact (Nz_mono z hsub).trans hNout_le
  have h32 := lemma_3_2 G hpeo (by omega) hz R hξ
  have hB_upper : B ≤ (ξ + 1 / (2 * ((L : ℝ) - 1))) * (n : ℝ) ^ 2 + 3 * (n : ℝ) +
      (7 + A₀) * γ * (n : ℝ) ^ 2 := by
    have h1 : A₀ * Nz z (edgesIn G R) ≤ A₀ * (γ * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (hNzR.trans hϱ_le) hA₀_pos
    rw [← hA₀_eq] at h32
    linarith only [hB_le, h32, hϱ_le, h1]
  have heR_le : ((edgesIn G R).card : ℝ) ≤ 32 * B + 2 * ϱ :=
    theorem_3_3_edges_R_bound G hL4 hz hn_pos hc_range.1 hNzR
  have hcomb : (missingCross G C : ℝ) + ((edgesIn G R).card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    have h2 : 33 * (ξ + 1 / (2 * ((L : ℝ) - 1))) ≤ ε₁ / 4 := by linarith only [hξ_eq, hL_bound]
    have h2n : 33 * (ξ + 1 / (2 * ((L : ℝ) - 1))) * (n : ℝ) ^ 2 ≤ (ε₁ / 4) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hn2_pos.le
    have h3n : (33 * (7 + A₀) + 2) * γ * (n : ℝ) ^ 2 ≤ (ε₁ / 4) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hγ_A hn2_pos.le
    have h4 : 99 * (n : ℝ) ≤ (ε₁ / 4) * (n : ℝ) ^ 2 := by
      have hmul : 2000 ≤ (n : ℝ) * ε₁ := (div_le_iff₀ hε₁_pos).mp hn_ε
      have : 99 ≤ (ε₁ / 4) * (n : ℝ) := by linarith only [hmul]
      have h5 := mul_le_mul_of_nonneg_right this hn_pos.le
      have h6 : (ε₁ / 4) * (n : ℝ) * (n : ℝ) = (ε₁ / 4) * (n : ℝ) ^ 2 := by ring
      linarith only [h5, h6]
    have hε_pos : 0 ≤ (ε₁ / 4) * (n : ℝ) ^ 2 := by positivity
    have h6 : ε₁ * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hε₁_le hn2_pos.le
    linarith only [hDC_le_B, heR_le, hB_upper, hϱ_le, h2n, h3n, h4, hε_pos, h6]
  exact ⟨C, hC_clique, hc_target, hcomb⟩

/-- **Theorem 3.3** (`s = 0` chordal case): near-extremal `qLStar G L` forces a clique `C`
of size `≈ n/3` with `missingCross G C + (edgesIn G (univ \ C)).card ≤ ε * n²`. -/
theorem theorem_3_3 (ε : ℝ) (hε : 0 < ε) :
    ∃ L ≥ 4, ∃ η₀ > 0, ∃ n₀ : ℕ,
      ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        HasHereditaryPEO G →
        (1 / 6 - η₀) * (n : ℝ) ^ 2 ≤ qLStar G L →
        ∃ C : Finset (Fin n), G.IsClique (C : Set (Fin n)) ∧
          |(C.card : ℝ) - (n : ℝ) / 3| ≤ ε * (n : ℝ) ∧
          ((missingCross G C : ℝ) + ((edgesIn G (Finset.univ \ C)).card : ℝ)) ≤
            ε * (n : ℝ) ^ 2 := by
  let ε₁ : ℝ := min ε (1 / 100)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hε₁_small : ε₁ ≤ 1 / 100 := min_le_right _ _
  let ξ : ℝ := ε₁ / 264
  have hξ : 0 < ξ := by positivity
  let L : ℕ := max 4 (Nat.ceil (264 / ε₁) + 2)
  have hL4 : 4 ≤ L := le_max_left _ _
  have hL_bound : 1 / (2 * ((L : ℝ) - 1)) < ε₁ / 264 := by
    have h1 : (Nat.ceil (264 / ε₁) : ℝ) + 1 ≤ (L : ℝ) - 1 := by
      have h2 : Nat.ceil (264 / ε₁) + 2 ≤ L := le_max_right _ _
      have h3 : ((Nat.ceil (264 / ε₁) + 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
      push_cast at h3; linarith
    have h2 : 264 / ε₁ < (L : ℝ) - 1 := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
      linarith [div_pos (by norm_num : (0 : ℝ) < 264) hε₁_pos]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := (div_lt_iff₀ hε₁_pos).mp h2
    linarith
  let A₀ : ℝ := ((L : ℝ) - 2) / ξ
  have hA₀_pos : 0 ≤ A₀ := div_nonneg (by
    have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    linarith) hξ.le
  let γ : ℝ := min (1 / 1000) (min (ε₁ ^ 2 / 32) (ε₁ / (8 * (33 * (7 + A₀) + 2))))
  have hγ_pos : 0 < γ := by positivity
  have hγ_ε2 : γ ≤ ε₁ ^ 2 / 32 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hγ_A : (33 * (7 + A₀) + 2) * γ ≤ ε₁ / 4 := by
    have hγ_le : γ ≤ ε₁ / (8 * (33 * (7 + A₀) + 2)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hden_pos : (0 : ℝ) < 33 * (7 + A₀) + 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hγ_le hden_pos.le
    have hsimpl : (33 * (7 + A₀) + 2) * (ε₁ / (8 * (33 * (7 + A₀) + 2))) = ε₁ / 8 := by
      field_simp
    linarith
  let η₀ : ℝ := min (γ / 4) (1 / 100)
  have hη₀_pos : 0 < η₀ := by positivity
  have hη₀_γ : 2 * η₀ ≤ γ / 2 := by linarith [min_le_left (γ / 4) (1 / 100)]
  have hη₀_small : η₀ ≤ 1 / 100 := min_le_right _ _
  let n₀ : ℕ := max 100 (max (Nat.ceil (2 / γ)) (Nat.ceil (2000 / ε₁)))
  refine ⟨L, hL4, η₀, hη₀_pos, n₀, fun n hn G _ hpeo hq ↦ ?_⟩
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hn_γ : 2 / γ ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hn_ε : 2000 / ε₁ ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  exact theorem_3_3_core G hpeo hL4 hε₁_pos hε₁_le hε₁_small rfl hξ hL_bound rfl hA₀_pos
    hγ_pos hγ_ε2 hγ_A hη₀_pos hη₀_γ hη₀_small hn100 hn_γ hn_ε hq

end Ws59Dual
