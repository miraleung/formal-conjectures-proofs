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

public import Erdos573.CycleFree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Erdos573Clean

section Counting

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 659) K]
variable {φ : K →ₗ[ZMod 659] ZMod 659}

/-- The fiber of `φ` at `c : ZMod 659`. -/
def fiber (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 659) K]
    (φ : K →ₗ[ZMod 659] ZMod 659) (c : ZMod 659) : Finset K :=
  Finset.univ.filter fun x => φ x = c

lemma fiber_card_eq (hφ : Function.Surjective φ) (c : ZMod 659) :
    (fiber K φ c).card = (fiber K φ 0).card := by
  rcases hφ c with ⟨x₀, rfl⟩
  refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
  · intro x hx
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_sub, hx, sub_self]
  · intro x₁ _ x₂ _ h
    exact sub_left_inj.mp h
  · intro y hy
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨y + x₀, ?_, add_sub_cancel_right y x₀⟩
    rw [map_add, hy, zero_add]

lemma card_eq_659_mul_fiber (hφ : Function.Surjective φ) :
    Fintype.card K = 659 * (fiber K φ 0).card := by
  have hpart : (Finset.univ : Finset K) = Finset.biUnion Finset.univ (fiber K φ) := by
    ext x
    simp [fiber]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 659)) (fiber K φ) := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  calc Fintype.card K
      = (Finset.univ : Finset K).card := rfl
    _ = (Finset.biUnion Finset.univ (fiber K φ)).card := by rw [hpart]
    _ = ∑ c : ZMod 659, (fiber K φ c).card := Finset.card_biUnion hdisj
    _ = ∑ _c : ZMod 659, (fiber K φ 0).card := Finset.sum_congr rfl (fun c _ => fiber_card_eq hφ c)
    _ = 659 * (fiber K φ 0).card := by simp [ZMod.card]

lemma card_filter_mem_finset (hφ : Function.Surjective φ) (S : Finset (ZMod 659)) :
    (Finset.univ.filter fun x : K => φ x ∈ S).card = S.card * (fiber K φ 0).card := by
  have hpart : (Finset.univ.filter fun x : K => φ x ∈ S) = S.biUnion (fiber K φ) := by
    ext x
    simp [fiber]
  have hdisj : Set.PairwiseDisjoint (S : Set (ZMod 659)) (fiber K φ) := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  rw [hpart, Finset.card_biUnion hdisj]
  calc ∑ c ∈ S, (fiber K φ c).card
      = ∑ _c ∈ S, (fiber K φ 0).card := Finset.sum_congr rfl (fun c _ => fiber_card_eq hφ c)
    _ = S.card * (fiber K φ 0).card := by simp

lemma USet_card (hφ : Function.Surjective φ) :
    (USet K φ).card = 649 * (fiber K φ 0).card - 1 := by
  set r := (fiber K φ 0).card
  have hq : Fintype.card K = 659 * r := card_eq_659_mul_fiber hφ
  have hbij : (USet K φ).card =
      (Finset.univ.filter fun u : K => u ≠ 0 ∧ φ u ∉ FSet).card := by
    refine Finset.card_bij (fun u _ => u⁻¹) ?_ ?_ ?_
    · intro u hu
      simp only [USet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨inv_ne_zero hu.1, hu.2⟩
    · intro u₁ _ u₂ _ h
      exact inv_injective h
    · intro u hu
      simp only [USet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨u⁻¹, ⟨inv_ne_zero hu.1, by simpa using hu.2⟩, inv_inv u⟩
  rw [hbij]
  have hsplit : (Finset.univ.filter fun u : K => u ≠ 0) =
      (Finset.univ.filter fun u : K => u ≠ 0 ∧ φ u ∉ FSet) ∪
      (Finset.univ.filter fun u : K => φ u ∈ FSet) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu
      by_cases hF : φ u ∈ FSet
      · exact Or.inr hF
      · exact Or.inl ⟨hu, hF⟩
    · rintro (⟨hu, _⟩ | hF)
      · exact hu
      · intro h0
        rw [h0, map_zero] at hF
        exact zero_not_mem_FSet hF
  have hdisj : Disjoint (Finset.univ.filter fun u : K => u ≠ 0 ∧ φ u ∉ FSet)
      (Finset.univ.filter fun u : K => φ u ∈ FSet) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2 h2
  have htot : (Finset.univ.filter fun u : K => u ≠ 0).card = Fintype.card K - 1 := by
    have h0 : (Finset.univ : Finset K) = insert 0 (Finset.univ.filter fun u : K => u ≠ 0) := by
      ext u
      simp [em]
    have hnot : (0 : K) ∉ Finset.univ.filter (fun u : K => u ≠ 0) := by simp
    have hc := congrArg Finset.card h0
    rw [Finset.card_insert_of_notMem hnot, Finset.card_univ] at hc
    omega
  have hFcard : (Finset.univ.filter fun u : K => φ u ∈ FSet).card = 10 * r := by
    rw [card_filter_mem_finset hφ FSet, FSet_card]
  have hsum := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdisj, htot, hFcard, hq] at hsum
  omega

lemma pieceXSet_card (hφ : Function.Surjective φ) {m : ZMod 659} (hm : m ∈ MSet) (b : Bool) :
    (pieceXSet K φ m b).card = 7 * (fiber K φ 0).card := by
  rw [pieceXSet, card_filter_mem_finset hφ (pieceLabels m b), pieceLabels_card hm b]

lemma vertex_card (hφ : Function.Surjective φ) :
    Fintype.card (Vertex K φ) = (1307 * (fiber K φ 0).card - 1) * Fintype.card K := by
  set r := (fiber K φ 0).card
  have hr_pos : 1 ≤ r := by
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    have hq := card_eq_659_mul_fiber hφ
    omega
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    USet_card hφ, Fintype.card_sigma]
  have hpiece : (∑ idx : PieceIdx, Fintype.card (pieceXSet K φ idx.1.1 idx.2)) = 658 * r := by
    have h1 : ∀ idx : PieceIdx, Fintype.card (pieceXSet K φ idx.1.1 idx.2) = 7 * r := by
      intro ⟨⟨m, hm⟩, b⟩
      rw [Fintype.card_coe, pieceXSet_card hφ hm b]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, MSet_card,
      Fintype.card_bool, smul_eq_mul]
    ring
  rw [hpiece]
  have h1 : 649 * r - 1 + 658 * r = 1307 * r - 1 := by omega
  rw [← add_mul, h1]

/-- Root-to-piece edges as an explicit type. -/
private abbrev RootEdgeIdx (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 659) K] (φ : K →ₗ[ZMod 659] ZMod 659) :=
  RootV K φ × (Σ idx : PieceIdx, pieceXSet K φ idx.1.1 idx.2)

/-- Internal piece-to-piece edges as an explicit type. -/
private abbrev InternalEdgeIdx (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 659) K] (φ : K →ₗ[ZMod 659] ZMod 659) :=
  (Σ m : MSet, { p : pieceXSet K φ m.1 true × pieceXSet K φ m.1 false //
    φ (m.1⁻¹ • p.1.1) - φ (m.1⁻¹ • p.2.1) ∈ FSet }) × K

private def edgeEmbed (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 659) K] (φ : K →ₗ[ZMod 659] ZMod 659) :
    RootEdgeIdx K φ ⊕ InternalEdgeIdx K φ ↪ Sym2 (Vertex K φ) where
  toFun
    | Sum.inl ((u, v), ⟨idx, x⟩) =>
        s(Sum.inl (u, v), Sum.inr (⟨idx, x⟩, v - u.1 * x.1⁻¹))
    | Sum.inr (⟨m, ⟨(x, z), _⟩⟩, y) =>
        s(Sum.inr (⟨(m, true), x⟩, y),
          Sum.inr (⟨(m, false), z⟩, y - m.1 • (x.1⁻¹ * z.1⁻¹)))
  inj' := by
    rintro (⟨⟨u₁, v₁⟩, ⟨idx₁, x₁⟩⟩ | ⟨⟨m₁, ⟨⟨x₁, z₁⟩, h₁⟩⟩, y₁⟩)
           (⟨⟨u₂, v₂⟩, ⟨idx₂, x₂⟩⟩ | ⟨⟨m₂, ⟨⟨x₂, z₂⟩, h₂⟩⟩, y₂⟩) heq
    · simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨hL, hR⟩ | ⟨hL, _⟩
      · cases hL
        have hidx : (⟨idx₁, x₁⟩ : Σ idx : PieceIdx, pieceXSet K φ idx.1.1 idx.2) = ⟨idx₂, x₂⟩ :=
          (Prod.mk.inj (Sum.inr.inj hR)).1
        rw [hidx]
      · cases hL
    · simp at heq
    · simp at heq
    · simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨hL, hR⟩ | ⟨hL, _⟩
      · have hL' := Prod.mk.inj (Sum.inr.inj hL)
        have hR' := Prod.mk.inj (Sum.inr.inj hR)
        have hy : y₁ = y₂ := hL'.2
        subst hy
        have hm : m₁ = m₂ := by
          have := congrArg (fun p : Σ idx : PieceIdx, pieceXSet K φ idx.1.1 idx.2 => p.1.1) hL'.1
          exact this
        subst hm
        have hx : x₁ = x₂ := by
          have := hL'.1
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
          exact this
        have hz : z₁ = z₂ := by
          have := hR'.1
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
          exact this
        subst hx hz
        rfl
      · have hL' := Prod.mk.inj (Sum.inr.inj hL)
        have hb := congrArg (fun p : Σ idx : PieceIdx, pieceXSet K φ idx.1.1 idx.2 => p.1.2) hL'.1
        simp at hb

private lemma edgeEmbed_mem (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 659) K] (φ : K →ₗ[ZMod 659] ZMod 659)
    (e : RootEdgeIdx K φ ⊕ InternalEdgeIdx K φ) :
    edgeEmbed K φ e ∈ (affineGraph K φ).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  rcases e with ⟨⟨u, v⟩, ⟨idx, x⟩⟩ | ⟨⟨m, ⟨⟨x, z⟩, hF⟩⟩, y⟩
  · change v - (v - u.1 * x.1⁻¹) = u.1 * x.1⁻¹
    ring
  · refine ⟨rfl, by decide, ?_⟩
    change internalAdj (φ := φ) m.1 x.1 y z.1 (y - m.1 • (x.1⁻¹ * z.1⁻¹))
    refine ⟨?_, hF⟩
    ring

private lemma internal_pairs_for_m_card (hφ : Function.Surjective φ) {m : ZMod 659}
    (hm : m ∈ MSet) :
    Fintype.card { p : pieceXSet K φ m true × pieceXSet K φ m false //
      φ (m⁻¹ • p.1.1) - φ (m⁻¹ • p.2.1) ∈ FSet } = 39 * (fiber K φ 0).card ^ 2 := by
  set r := (fiber K φ 0).card
  have hm0 : m ≠ 0 := ne_zero_of_mem_MSet hm
  let P : Finset (K × K) := Finset.univ.filter fun p =>
    φ p.1 ∈ pieceLabels m true ∧ φ p.2 ∈ pieceLabels m false ∧
      φ (m⁻¹ • p.1) - φ (m⁻¹ • p.2) ∈ FSet
  have hcard1 : Fintype.card { p : pieceXSet K φ m true × pieceXSet K φ m false //
      φ (m⁻¹ • p.1.1) - φ (m⁻¹ • p.2.1) ∈ FSet } = P.card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [pieceXSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hz
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx, hz, hp⟩
    · intro ⟨⟨x₁, _⟩, ⟨z₁, _⟩⟩ _ ⟨⟨x₂, _⟩, ⟨z₂, _⟩⟩ _ heq
      cases heq
      rfl
    · intro ⟨x, z⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(⟨x, by simp [pieceXSet, hp.1]⟩, ⟨z, by simp [pieceXSet, hp.2.1]⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp.2.2
  rw [hcard1]
  let Q : Finset (ZMod 659 × ZMod 659) := (SSet ×ˢ TSet).filter fun p => p.1 - p.2 ∈ FSet
  have hP : P = Q.biUnion (fun q => fiber K φ (m * q.1) ×ˢ fiber K φ (m * q.2)) := by
    ext ⟨x, z⟩
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, fiber, pieceLabels, ↓reduceIte, Bool.false_eq_true, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, hxs⟩, ⟨t, ht, hzt⟩, hF⟩
      refine ⟨(s, t), ⟨⟨hs, ht⟩, ?_⟩, hxs.symm, hzt.symm⟩
      dsimp only
      rw [map_smul, smul_eq_mul, ← hxs, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul,
          map_smul, smul_eq_mul, ← hzt, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul] at hF
      exact hF
    · rintro ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, hF⟩, hxs, hzt⟩
      dsimp only at hF hxs hzt
      refine ⟨⟨s, hs, hxs.symm⟩, ⟨t, ht, hzt.symm⟩, ?_⟩
      rw [map_smul, smul_eq_mul, hxs, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul,
          map_smul, smul_eq_mul, hzt, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
      exact hF
  have hdisj : Set.PairwiseDisjoint (Q : Set (ZMod 659 × ZMod 659))
      (fun q => fiber K φ (m * q.1) ×ˢ fiber K φ (m * q.2)) := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨x, z⟩ h1 h2
    simp only [Finset.mem_product, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hq1 : q₁.1 = q₂.1 := mul_left_cancel₀ hm0 (h1.1.symm.trans h2.1)
    have hq2 : q₁.2 = q₂.2 := mul_left_cancel₀ hm0 (h1.2.symm.trans h2.2)
    exact hne (Prod.ext hq1 hq2)
  rw [hP, Finset.card_biUnion hdisj]
  have hfib : ∀ q : ZMod 659 × ZMod 659,
      (fiber K φ (m * q.1) ×ˢ fiber K φ (m * q.2)).card = r * r := by
    intro q
    rw [Finset.card_product]
    simp_rw [fiber_card_eq hφ]
    rfl
  simp_rw [hfib]
  rw [Finset.sum_const, smul_eq_mul, show Q.card = 39 from internal_pairs_card]
  ring

lemma edge_card_ge (hφ : Function.Surjective φ) :
    (428875 * (fiber K φ 0).card ^ 2 - 658 * (fiber K φ 0).card) * Fintype.card K ≤
      (affineGraph K φ).edgeFinset.card := by
  set r := (fiber K φ 0).card
  have hinj : Fintype.card (RootEdgeIdx K φ ⊕ InternalEdgeIdx K φ) ≤
      (affineGraph K φ).edgeFinset.card := by
    calc Fintype.card (RootEdgeIdx K φ ⊕ InternalEdgeIdx K φ)
        = (Finset.univ.map (edgeEmbed K φ)).card := (Finset.card_map (edgeEmbed K φ)).symm
      _ ≤ (affineGraph K φ).edgeFinset.card := by
          refine Finset.card_le_card ?_
          intro e he
          simp only [Finset.mem_map, Finset.mem_univ, true_and] at he
          rcases he with ⟨x, rfl⟩
          exact edgeEmbed_mem K φ x
  have hroot : Fintype.card (RootEdgeIdx K φ) = (649 * r - 1) * Fintype.card K * (658 * r) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, USet_card hφ, Fintype.card_sigma]
    have hpiece : (∑ idx : PieceIdx, Fintype.card (pieceXSet K φ idx.1.1 idx.2)) = 658 * r := by
      have h1 : ∀ idx : PieceIdx, Fintype.card (pieceXSet K φ idx.1.1 idx.2) = 7 * r := by
        intro ⟨⟨m, hm⟩, b⟩
        rw [Fintype.card_coe, pieceXSet_card hφ hm b]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, MSet_card,
        Fintype.card_bool, smul_eq_mul]
      ring
    rw [hpiece]
  have hint : Fintype.card (InternalEdgeIdx K φ) = 47 * (39 * r ^ 2) * Fintype.card K := by
    rw [Fintype.card_prod, Fintype.card_sigma]
    have h1 : ∀ m : MSet, Fintype.card { p : pieceXSet K φ m.1 true × pieceXSet K φ m.1 false //
        φ (m.1⁻¹ • p.1.1) - φ (m.1⁻¹ • p.2.1) ∈ FSet } = 39 * r ^ 2 := by
      intro ⟨m, hm⟩
      exact internal_pairs_for_m_card hφ hm
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, MSet_card, smul_eq_mul]
  rw [Fintype.card_sum, hroot, hint] at hinj
  have hr_pos : 1 ≤ r := by
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    have hq := card_eq_659_mul_fiber hφ
    omega
  have halg : (428875 * r ^ 2 - 658 * r) * Fintype.card K =
      (649 * r - 1) * Fintype.card K * (658 * r) + 47 * (39 * r ^ 2) * Fintype.card K := by
    zify [hr_pos]
    have h1 : 1 ≤ 649 * r := by omega
    have h2 : 658 * r ≤ 428875 * r ^ 2 := by nlinarith
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    push_cast
    ring
  omega

end Counting

end Erdos573Clean
