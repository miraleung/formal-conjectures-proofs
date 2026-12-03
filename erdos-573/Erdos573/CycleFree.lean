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

public import Erdos573.AffineGraph
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos573Clean

open SimpleGraph

section CycleFree

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 659) K]
variable {φ : K →ₗ[ZMod 659] ZMod 659}

omit [Fintype K] [DecidableEq K] in
private lemma algebraMap_ne_zero_of_mem_MSet {m : ZMod 659} (hm : m ∈ MSet) :
    (algebraMap (ZMod 659) K m) ≠ 0 := by
  have hm0 : m ≠ 0 := ne_zero_of_mem_MSet hm
  intro h0
  apply hm0
  exact (RingHom.injective (algebraMap (ZMod 659) K)) (h0.trans (map_zero _).symm)

omit [DecidableEq K] in
private lemma pieceX_same_idx_of_eq {m₁ m₂ : ZMod 659} (hm₁ : m₁ ∈ MSet) (hm₂ : m₂ ∈ MSet)
    {b₁ b₂ : Bool} {x : K}
    (hx₁ : x ∈ pieceXSet K φ m₁ b₁) (hx₂ : x ∈ pieceXSet K φ m₂ b₂) :
    m₁ = m₂ ∧ b₁ = b₂ := by
  simp only [pieceXSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
  by_contra hne
  have hne' : (m₁, b₁) ≠ (m₂, b₂) := fun h => hne (Prod.ext_iff.mp h)
  exact Finset.disjoint_left.mp (pieceLabels_disjoint m₁ hm₁ m₂ hm₂ b₁ b₂ hne') hx₁ hx₂

omit [DecidableEq K] in
private lemma phi_inv_mem_FSet_of_SSet {m : ZMod 659} (hm : m ∈ MSet) {x : K}
    (hx : x ∈ pieceXSet K φ m true) : φ (m⁻¹ • x) ∈ FSet := by
  simp only [pieceXSet, Finset.mem_filter, Finset.mem_univ, true_and, pieceLabels,
    ↓reduceIte, Finset.mem_image] at hx
  rcases hx with ⟨s, hs, hφ⟩
  rw [map_smul, smul_eq_mul, ← hφ, ← mul_assoc, inv_mul_cancel₀ (ne_zero_of_mem_MSet hm), one_mul]
  exact mem_FSet_of_mem_SSet hs

omit [DecidableEq K] in
private lemma phi_neg_inv_mem_FSet_of_TSet {m : ZMod 659} (hm : m ∈ MSet) {z : K}
    (hz : z ∈ pieceXSet K φ m false) : φ (-(m⁻¹ • z)) ∈ FSet := by
  simp only [pieceXSet, Finset.mem_filter, Finset.mem_univ, true_and, pieceLabels,
    Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hz
  rcases hz with ⟨t, ht, hφ⟩
  rw [map_neg, map_smul, smul_eq_mul, ← hφ, ← mul_assoc,
    inv_mul_cancel₀ (ne_zero_of_mem_MSet hm), one_mul]
  exact neg_mem_FSet_of_mem_TSet ht

private lemma no_C3_root (a : RootV K φ) (b c : PieceV K φ)
    (hab : (affineGraph K φ).Adj (Sum.inl a) (Sum.inr b))
    (hbc : (affineGraph K φ).Adj (Sum.inr b) (Sum.inr c))
    (hca : (affineGraph K φ).Adj (Sum.inr c) (Sum.inl a)) : False := by
  rcases a with ⟨⟨u, hu⟩, v⟩
  rcases b with ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x, hx⟩⟩, y⟩
  rcases c with ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨z, hz⟩⟩, w⟩
  change v - y = u * x⁻¹ at hab
  change v - w = u * z⁻¹ at hca
  rcases hbc with ⟨rfl, hb, hadj⟩
  have hu0 : u ≠ 0 := rootU_ne_zero hu
  have hx0 : x ≠ 0 := pieceX_ne_zero hm₁ hx
  have hz0 : z ≠ 0 := pieceX_ne_zero hm₁ hz
  have hm0 : (algebraMap (ZMod 659) K m₁) ≠ 0 := algebraMap_ne_zero_of_mem_MSet hm₁
  cases b₁ <;> cases b₂ <;> simp only [ne_eq, not_true_eq_false, Bool.false_eq_true] at hb
  · -- b₁ = false, b₂ = true
    dsimp only [Bool.false_eq_true, ↓reduceIte, internalAdj] at hadj
    rcases hadj with ⟨hyw, hF⟩
    have hxz : z ≠ x := by
      intro heq
      subst heq
      have := (pieceX_same_idx_of_eq hm₁ hm₁ hz hx).2
      contradiction
    have h1 : w - y = (algebraMap (ZMod 659) K m₁) * z⁻¹ * x⁻¹ := by
      rw [hyw, Algebra.smul_def]
      ring
    have h2 : w - y = u * (x⁻¹ - z⁻¹) := by
      calc w - y = (v - y) - (v - w) := by ring
        _ = u * x⁻¹ - u * z⁻¹ := by rw [hab, hca]
        _ = u * (x⁻¹ - z⁻¹) := by ring
    have h3 : u * (z - x) = algebraMap (ZMod 659) K m₁ := by
      have hmul := congrArg (· * (z * x)) (h2.symm.trans h1)
      have hl : u * (x⁻¹ - z⁻¹) * (z * x) = u * (z - x) := by
        field_simp [hx0, hz0]
      have hr : (algebraMap (ZMod 659) K m₁) * z⁻¹ * x⁻¹ * (z * x) =
          algebraMap (ZMod 659) K m₁ := by
        field_simp [hx0, hz0]
      rw [hl, hr] at hmul
      exact hmul
    have hzx0 : z - x ≠ 0 := sub_ne_zero.mpr hxz
    have huinv : u⁻¹ = m₁⁻¹ • (z - x) := by
      rw [Algebra.smul_def, map_inv₀]
      have : u * ((algebraMap (ZMod 659) K m₁)⁻¹ * (z - x)) = 1 := by
        calc u * ((algebraMap (ZMod 659) K m₁)⁻¹ * (z - x))
            = (algebraMap (ZMod 659) K m₁)⁻¹ * (u * (z - x)) := by ring
          _ = (algebraMap (ZMod 659) K m₁)⁻¹ * (algebraMap (ZMod 659) K m₁) := by rw [h3]
          _ = 1 := inv_mul_cancel₀ hm0
      exact inv_eq_of_mul_eq_one_right this
    have hnot := rootU_inv_not_mem hu
    rw [huinv, smul_sub, map_sub] at hnot
    exact hnot hF
  · -- b₁ = true, b₂ = false
    dsimp only [↓reduceIte, internalAdj] at hadj
    rcases hadj with ⟨hyw, hF⟩
    have hxz : x ≠ z := by
      intro heq
      subst heq
      have := (pieceX_same_idx_of_eq hm₁ hm₁ hx hz).2
      contradiction
    have h1 : y - w = (algebraMap (ZMod 659) K m₁) * x⁻¹ * z⁻¹ := by
      rw [hyw, Algebra.smul_def]
      ring
    have h2 : y - w = u * (z⁻¹ - x⁻¹) := by
      calc y - w = (v - w) - (v - y) := by ring
        _ = u * z⁻¹ - u * x⁻¹ := by rw [hca, hab]
        _ = u * (z⁻¹ - x⁻¹) := by ring
    have h3 : u * (x - z) = algebraMap (ZMod 659) K m₁ := by
      have hmul := congrArg (· * (x * z)) (h2.symm.trans h1)
      have hl : u * (z⁻¹ - x⁻¹) * (x * z) = u * (x - z) := by
        field_simp [hx0, hz0]
      have hr : (algebraMap (ZMod 659) K m₁) * x⁻¹ * z⁻¹ * (x * z) =
          algebraMap (ZMod 659) K m₁ := by
        field_simp [hx0, hz0]
      rw [hl, hr] at hmul
      exact hmul
    have huinv : u⁻¹ = m₁⁻¹ • (x - z) := by
      rw [Algebra.smul_def, map_inv₀]
      have : u * ((algebraMap (ZMod 659) K m₁)⁻¹ * (x - z)) = 1 := by
        calc u * ((algebraMap (ZMod 659) K m₁)⁻¹ * (x - z))
            = (algebraMap (ZMod 659) K m₁)⁻¹ * (u * (x - z)) := by ring
          _ = (algebraMap (ZMod 659) K m₁)⁻¹ * (algebraMap (ZMod 659) K m₁) := by rw [h3]
          _ = 1 := inv_mul_cancel₀ hm0
      exact inv_eq_of_mul_eq_one_right this
    have hnot := rootU_inv_not_mem hu
    rw [huinv, smul_sub, map_sub] at hnot
    exact hnot hF

private lemma no_C3 (v₀ v₁ v₂ : Vertex K φ)
    (h01 : (affineGraph K φ).Adj v₀ v₁)
    (h12 : (affineGraph K φ).Adj v₁ v₂)
    (h20 : (affineGraph K φ).Adj v₂ v₀) : False := by
  rcases v₀ with a₀ | p₀ <;> rcases v₁ with a₁ | p₁ <;> rcases v₂ with a₂ | p₂
  · exact h01
  · exact h01
  · exact h20
  · exact no_C3_root a₀ p₁ p₂ h01 h12 h20
  · exact h12
  · exact no_C3_root a₁ p₂ p₀ h12 h20 h01
  · exact no_C3_root a₂ p₀ p₁ h20 h01 h12
  · rcases p₀ with ⟨⟨⟨⟨m₀, _⟩, b₀⟩, _⟩, _⟩
    rcases p₁ with ⟨⟨⟨⟨m₁, _⟩, b₁⟩, _⟩, _⟩
    rcases p₂ with ⟨⟨⟨⟨m₂, _⟩, b₂⟩, _⟩, _⟩
    have hb01 : b₀ ≠ b₁ := h01.2.1
    have hb12 : b₁ ≠ b₂ := h12.2.1
    have hb20 : b₂ ≠ b₀ := h20.2.1
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp at hb01 hb12 hb20

theorem affineGraph_free_C3 : (cycleGraph 3).Free (affineGraph K φ) := by
  intro ⟨f⟩
  have h01 : (affineGraph K φ).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h12 : (affineGraph K φ).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have h20 : (affineGraph K φ).Adj (f 2) (f 0) := f.toHom.map_adj (by decide)
  exact no_C3 (f 0) (f 1) (f 2) h01 h12 h20

private lemma two_roots_no_C4 (a₁ a₂ : RootV K φ) (p₁ p₂ : PieceV K φ)
    (ha : a₁ ≠ a₂) (hp : p₁ ≠ p₂)
    (h1 : (affineGraph K φ).Adj (Sum.inl a₁) (Sum.inr p₁))
    (h2 : (affineGraph K φ).Adj (Sum.inr p₁) (Sum.inl a₂))
    (h3 : (affineGraph K φ).Adj (Sum.inl a₂) (Sum.inr p₂))
    (h4 : (affineGraph K φ).Adj (Sum.inr p₂) (Sum.inl a₁)) : False := by
  rcases a₁ with ⟨⟨u₁, hu₁⟩, v₁⟩
  rcases a₂ with ⟨⟨u₂, hu₂⟩, v₂⟩
  rcases p₁ with ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x₁, hx₁⟩⟩, y₁⟩
  rcases p₂ with ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨x₂, hx₂⟩⟩, y₂⟩
  change v₁ - y₁ = u₁ * x₁⁻¹ at h1
  change v₂ - y₁ = u₂ * x₁⁻¹ at h2
  change v₂ - y₂ = u₂ * x₂⁻¹ at h3
  change v₁ - y₂ = u₁ * x₂⁻¹ at h4
  have hx12 : x₁ ≠ x₂ := by
    intro heq
    subst heq
    obtain ⟨rfl, rfl⟩ := pieceX_same_idx_of_eq hm₁ hm₂ hx₁ hx₂
    have hy : y₁ = y₂ := by
      have : v₁ - y₁ = v₁ - y₂ := by rw [h1, h4]
      exact sub_right_inj.mp this
    subst hy
    exact hp rfl
  have hmul : (u₁ - u₂) * (x₁⁻¹ - x₂⁻¹) = 0 := by
    have e1 : v₁ - v₂ = (u₁ - u₂) * x₁⁻¹ := by
      calc v₁ - v₂ = (v₁ - y₁) - (v₂ - y₁) := by ring
        _ = u₁ * x₁⁻¹ - u₂ * x₁⁻¹ := by rw [h1, h2]
        _ = (u₁ - u₂) * x₁⁻¹ := by ring
    have e2 : v₁ - v₂ = (u₁ - u₂) * x₂⁻¹ := by
      calc v₁ - v₂ = (v₁ - y₂) - (v₂ - y₂) := by ring
        _ = u₁ * x₂⁻¹ - u₂ * x₂⁻¹ := by rw [h4, h3]
        _ = (u₁ - u₂) * x₂⁻¹ := by ring
    calc (u₁ - u₂) * (x₁⁻¹ - x₂⁻¹) = (u₁ - u₂) * x₁⁻¹ - (u₁ - u₂) * x₂⁻¹ := by ring
      _ = (v₁ - v₂) - (v₁ - v₂) := by rw [← e1, ← e2]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hmul with hu | hxinv
  · have hu_eq : u₁ = u₂ := sub_eq_zero.mp hu
    subst hu_eq
    have hv_eq : v₁ = v₂ := by
      have : v₁ - v₂ = (u₁ - u₁) * x₁⁻¹ := by
        calc v₁ - v₂ = (v₁ - y₁) - (v₂ - y₁) := by ring
          _ = u₁ * x₁⁻¹ - u₁ * x₁⁻¹ := by rw [h1, h2]
          _ = (u₁ - u₁) * x₁⁻¹ := by ring
      rw [sub_self, zero_mul] at this
      exact sub_eq_zero.mp this
    subst hv_eq
    exact ha rfl
  · exact hx12 (inv_injective (sub_eq_zero.mp hxinv))

private lemma four_pieces_no_C4 (p₀ p₁ p₂ p₃ : PieceV K φ)
    (h02 : p₀ ≠ p₂) (h13 : p₁ ≠ p₃)
    (h01 : (affineGraph K φ).Adj (Sum.inr p₀) (Sum.inr p₁))
    (h12 : (affineGraph K φ).Adj (Sum.inr p₁) (Sum.inr p₂))
    (h23 : (affineGraph K φ).Adj (Sum.inr p₂) (Sum.inr p₃))
    (h30 : (affineGraph K φ).Adj (Sum.inr p₃) (Sum.inr p₀)) : False := by
  rcases p₀ with ⟨⟨⟨⟨m₀, hm₀⟩, b₀⟩, ⟨x₀, hx₀⟩⟩, y₀⟩
  rcases p₁ with ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x₁, hx₁⟩⟩, y₁⟩
  rcases p₂ with ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨x₂, hx₂⟩⟩, y₂⟩
  rcases p₃ with ⟨⟨⟨⟨m₃, hm₃⟩, b₃⟩, ⟨x₃, hx₃⟩⟩, y₃⟩
  rcases h01 with ⟨rfl, hb01, hadj01⟩
  rcases h12 with ⟨rfl, hb12, hadj12⟩
  rcases h23 with ⟨rfl, hb23, hadj23⟩
  rcases h30 with ⟨hmem_eq, hb30, hadj30⟩
  have hm0_ne : (algebraMap (ZMod 659) K m₀) ≠ 0 := algebraMap_ne_zero_of_mem_MSet hm₀
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true] at hb01 hb12 hb23 hb30
  · -- b₀ = false, b₁ = true, b₂ = false, b₃ = true
    dsimp only [Bool.false_eq_true, ↓reduceIte, internalAdj] at hadj01 hadj12 hadj23 hadj30
    have e01 : y₁ - y₀ = (algebraMap (ZMod 659) K m₀) * x₁⁻¹ * x₀⁻¹ := by
      rw [hadj01.1, Algebra.smul_def]; ring
    have e12 : y₁ - y₂ = (algebraMap (ZMod 659) K m₀) * x₁⁻¹ * x₂⁻¹ := by
      rw [hadj12.1, Algebra.smul_def]; ring
    have e23 : y₃ - y₂ = (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * x₂⁻¹ := by
      rw [hadj23.1, Algebra.smul_def]; ring
    have e30 : y₃ - y₀ = (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * x₀⁻¹ := by
      rw [hadj30.1, Algebra.smul_def]; ring
    have hprod : (algebraMap (ZMod 659) K m₀) * (x₁⁻¹ - x₃⁻¹) * (x₀⁻¹ - x₂⁻¹) = 0 := by
      have d1 : y₀ - y₂ = (algebraMap (ZMod 659) K m₀) * x₁⁻¹ * (x₂⁻¹ - x₀⁻¹) := by
        calc y₀ - y₂ = (y₁ - y₂) - (y₁ - y₀) := by ring
          _ = _ := by rw [e12, e01]; ring
      have d2 : y₀ - y₂ = (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * (x₂⁻¹ - x₀⁻¹) := by
        calc y₀ - y₂ = (y₃ - y₂) - (y₃ - y₀) := by ring
          _ = _ := by rw [e23, e30]; ring
      calc (algebraMap (ZMod 659) K m₀) * (x₁⁻¹ - x₃⁻¹) * (x₀⁻¹ - x₂⁻¹)
          = -((algebraMap (ZMod 659) K m₀) * x₁⁻¹ * (x₂⁻¹ - x₀⁻¹) -
              (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * (x₂⁻¹ - x₀⁻¹)) := by ring
        _ = -((y₀ - y₂) - (y₀ - y₂)) := by rw [← d1, ← d2]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with hm | hx13
      · exact hm0_ne hm
      · have heq : x₁ = x₃ := inv_injective (sub_eq_zero.mp hx13)
        subst heq
        have hy : y₁ = y₃ := by
          have : y₁ - y₀ = y₃ - y₀ := by rw [e01, e30]
          exact sub_left_inj.mp this
        subst hy
        exact h13 rfl
    · have heq : x₀ = x₂ := inv_injective (sub_eq_zero.mp h2)
      subst heq
      have hy : y₀ = y₂ := by
        have : y₁ - y₀ = y₁ - y₂ := by rw [e01, e12]
        exact sub_right_inj.mp this
      subst hy
      exact h02 rfl
  · -- b₀ = true, b₁ = false, b₂ = true, b₃ = false
    dsimp only [Bool.false_eq_true, ↓reduceIte, internalAdj] at hadj01 hadj12 hadj23 hadj30
    have e01 : y₀ - y₁ = (algebraMap (ZMod 659) K m₀) * x₀⁻¹ * x₁⁻¹ := by
      rw [hadj01.1, Algebra.smul_def]; ring
    have e12 : y₂ - y₁ = (algebraMap (ZMod 659) K m₀) * x₂⁻¹ * x₁⁻¹ := by
      rw [hadj12.1, Algebra.smul_def]; ring
    have e23 : y₂ - y₃ = (algebraMap (ZMod 659) K m₀) * x₂⁻¹ * x₃⁻¹ := by
      rw [hadj23.1, Algebra.smul_def]; ring
    have e30 : y₀ - y₃ = (algebraMap (ZMod 659) K m₀) * x₀⁻¹ * x₃⁻¹ := by
      rw [hadj30.1, Algebra.smul_def]; ring
    have hprod : (algebraMap (ZMod 659) K m₀) * (x₀⁻¹ - x₂⁻¹) * (x₁⁻¹ - x₃⁻¹) = 0 := by
      have d1 : y₀ - y₂ = (algebraMap (ZMod 659) K m₀) * x₁⁻¹ * (x₀⁻¹ - x₂⁻¹) := by
        calc y₀ - y₂ = (y₀ - y₁) - (y₂ - y₁) := by ring
          _ = _ := by rw [e01, e12]; ring
      have d2 : y₀ - y₂ = (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * (x₀⁻¹ - x₂⁻¹) := by
        calc y₀ - y₂ = (y₀ - y₃) - (y₂ - y₃) := by ring
          _ = _ := by rw [e30, e23]; ring
      calc (algebraMap (ZMod 659) K m₀) * (x₀⁻¹ - x₂⁻¹) * (x₁⁻¹ - x₃⁻¹)
          = (algebraMap (ZMod 659) K m₀) * x₁⁻¹ * (x₀⁻¹ - x₂⁻¹) -
            (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * (x₀⁻¹ - x₂⁻¹) := by ring
        _ = (y₀ - y₂) - (y₀ - y₂) := by rw [← d1, ← d2]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with hm | hx02
      · exact hm0_ne hm
      · have heq : x₀ = x₂ := inv_injective (sub_eq_zero.mp hx02)
        subst heq
        have hy : y₀ = y₂ := by
          have : y₀ - y₁ = y₂ - y₁ := by rw [e01, e12]
          exact sub_left_inj.mp this
        subst hy
        exact h02 rfl
    · have heq : x₁ = x₃ := inv_injective (sub_eq_zero.mp h2)
      subst heq
      have hy : y₁ = y₃ := by
        have : y₀ - y₁ = y₀ - y₃ := by rw [e01, e30]
        exact sub_right_inj.mp this
      subst hy
      exact h13 rfl

private lemma one_root_no_C4 (a : RootV K φ) (p₁ p₂ p₃ : PieceV K φ)
    (hp : p₁ ≠ p₃)
    (h1 : (affineGraph K φ).Adj (Sum.inl a) (Sum.inr p₁))
    (h2 : (affineGraph K φ).Adj (Sum.inr p₁) (Sum.inr p₂))
    (h3 : (affineGraph K φ).Adj (Sum.inr p₂) (Sum.inr p₃))
    (h4 : (affineGraph K φ).Adj (Sum.inr p₃) (Sum.inl a)) : False := by
  rcases a with ⟨⟨u, hu⟩, v⟩
  rcases p₁ with ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x₁, hx₁⟩⟩, y₁⟩
  rcases p₂ with ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨x₂, hx₂⟩⟩, y₂⟩
  rcases p₃ with ⟨⟨⟨⟨m₃, hm₃⟩, b₃⟩, ⟨x₃, hx₃⟩⟩, y₃⟩
  change v - y₁ = u * x₁⁻¹ at h1
  change v - y₃ = u * x₃⁻¹ at h4
  rcases h2 with ⟨rfl, hb12, hadj12⟩
  rcases h3 with ⟨rfl, hb23, hadj23⟩
  have hu0 : u ≠ 0 := rootU_ne_zero hu
  have hm0 : (algebraMap (ZMod 659) K m₁) ≠ 0 := algebraMap_ne_zero_of_mem_MSet hm₁
  have hx13 : x₁ ≠ x₃ := by
    intro heq
    subst heq
    have hb13 : b₁ = b₃ := by
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at hb12 hb23 <;> rfl
    subst hb13
    have hy : y₁ = y₃ := by
      have : v - y₁ = v - y₃ := by rw [h1, h4]
      exact sub_right_inj.mp this
    subst hy
    exact hp rfl
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true] at hb12 hb23
  · -- b₁ = false, b₂ = true, b₃ = false
    dsimp only [Bool.false_eq_true, ↓reduceIte, internalAdj] at hadj12 hadj23
    have e1 : v - y₂ = (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₁⁻¹ := by
      calc v - y₂ = (v - y₁) + (y₁ - y₂) := by ring
        _ = u * x₁⁻¹ - (y₂ - y₁) := by rw [h1]; ring
        _ = u * x₁⁻¹ - (algebraMap (ZMod 659) K m₁ * x₂⁻¹ * x₁⁻¹) := by
            rw [hadj12.1, Algebra.smul_def]; ring
        _ = _ := by ring
    have e3 : v - y₂ = (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₃⁻¹ := by
      calc v - y₂ = (v - y₃) + (y₃ - y₂) := by ring
        _ = u * x₃⁻¹ - (y₂ - y₃) := by rw [h4]; ring
        _ = u * x₃⁻¹ - (algebraMap (ZMod 659) K m₁ * x₂⁻¹ * x₃⁻¹) := by
            rw [hadj23.1, Algebra.smul_def]; ring
        _ = _ := by ring
    have hmul : (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * (x₁⁻¹ - x₃⁻¹) = 0 := by
      calc (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * (x₁⁻¹ - x₃⁻¹)
          = (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₁⁻¹ -
            (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₃⁻¹ := by ring
        _ = (v - y₂) - (v - y₂) := by rw [← e1, ← e3]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hmul with hcoeff | hxdiff
    · have hu_eq : u = algebraMap (ZMod 659) K m₁ * x₂⁻¹ := sub_eq_zero.mp hcoeff
      have hx20 : x₂ ≠ 0 := pieceX_ne_zero hm₁ hx₂
      have huinv : u⁻¹ = m₁⁻¹ • x₂ := by
        rw [Algebra.smul_def, map_inv₀]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [hu_eq]
        field_simp [hm0, hx20]
      have hnot := rootU_inv_not_mem hu
      rw [huinv] at hnot
      exact hnot (phi_inv_mem_FSet_of_SSet hm₁ hx₂)
    · exact hx13 (inv_injective (sub_eq_zero.mp hxdiff))
  · -- b₁ = true, b₂ = false, b₃ = true
    dsimp only [↓reduceIte, internalAdj] at hadj12 hadj23
    have e1 : v - y₂ = (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₁⁻¹ := by
      calc v - y₂ = (v - y₁) + (y₁ - y₂) := by ring
        _ = u * x₁⁻¹ + algebraMap (ZMod 659) K m₁ * x₁⁻¹ * x₂⁻¹ := by
            rw [h1, hadj12.1, Algebra.smul_def]; ring
        _ = _ := by ring
    have e3 : v - y₂ = (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₃⁻¹ := by
      calc v - y₂ = (v - y₃) + (y₃ - y₂) := by ring
        _ = u * x₃⁻¹ + algebraMap (ZMod 659) K m₁ * x₃⁻¹ * x₂⁻¹ := by
            rw [h4, hadj23.1, Algebra.smul_def]; ring
        _ = _ := by ring
    have hmul : (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * (x₁⁻¹ - x₃⁻¹) = 0 := by
      calc (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * (x₁⁻¹ - x₃⁻¹)
          = (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₁⁻¹ -
            (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₃⁻¹ := by ring
        _ = (v - y₂) - (v - y₂) := by rw [← e1, ← e3]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hmul with hcoeff | hxdiff
    · have hu_eq : u = -(algebraMap (ZMod 659) K m₁ * x₂⁻¹) := eq_neg_of_add_eq_zero_left hcoeff
      have hx20 : x₂ ≠ 0 := pieceX_ne_zero hm₁ hx₂
      have huinv : u⁻¹ = -(m₁⁻¹ • x₂) := by
        rw [Algebra.smul_def, map_inv₀]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [hu_eq]
        field_simp [hm0, hx20]
      have hnot := rootU_inv_not_mem hu
      rw [huinv] at hnot
      exact hnot (phi_neg_inv_mem_FSet_of_TSet hm₁ hx₂)
    · exact hx13 (inv_injective (sub_eq_zero.mp hxdiff))

private lemma no_C4 (v₀ v₁ v₂ v₃ : Vertex K φ)
    (h02 : v₀ ≠ v₂) (h13 : v₁ ≠ v₃)
    (h01 : (affineGraph K φ).Adj v₀ v₁)
    (h12 : (affineGraph K φ).Adj v₁ v₂)
    (h23 : (affineGraph K φ).Adj v₂ v₃)
    (h30 : (affineGraph K φ).Adj v₃ v₀) : False := by
  rcases v₀ with a₀ | p₀ <;> rcases v₁ with a₁ | p₁ <;>
  rcases v₂ with a₂ | p₂ <;> rcases v₃ with a₃ | p₃
  · exact h01
  · exact h01
  · exact h01
  · exact h01
  · exact h30
  · exact two_roots_no_C4 a₀ a₂ p₁ p₃ (by simpa using h02) (by simpa using h13) h01 h12 h23 h30
  · exact h30
  · exact one_root_no_C4 a₀ p₁ p₂ p₃ (by simpa using h13) h01 h12 h23 h30
  · exact h12
  · exact h12
  · exact two_roots_no_C4 a₁ a₃ p₂ p₀ (by simpa using h13) (by simpa using h02.symm) h12 h23 h30 h01
  · exact one_root_no_C4 a₁ p₂ p₃ p₀ (by simpa using h02.symm) h12 h23 h30 h01
  · exact h23
  · exact one_root_no_C4 a₂ p₃ p₀ p₁ (by simpa using h13.symm) h23 h30 h01 h12
  · exact one_root_no_C4 a₃ p₀ p₁ p₂ (by simpa using h02) h30 h01 h12 h23
  · exact four_pieces_no_C4 p₀ p₁ p₂ p₃ (by simpa using h02) (by simpa using h13) h01 h12 h23 h30

theorem affineGraph_free_C4 : (cycleGraph 4).Free (affineGraph K φ) := by
  intro ⟨f⟩
  have h01 : (affineGraph K φ).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h12 : (affineGraph K φ).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have h23 : (affineGraph K φ).Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  have h30 : (affineGraph K φ).Adj (f 3) (f 0) := f.toHom.map_adj (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  exact no_C4 (f 0) (f 1) (f 2) (f 3) h02 h13 h01 h12 h23 h30

end CycleFree

end Erdos573Clean
