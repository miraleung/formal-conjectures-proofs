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

public import Erdos573.FieldData
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Algebra.Basic

@[expose] public section

namespace Erdos573Clean

section Construction

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 659) K]
variable (φ : K →ₗ[ZMod 659] ZMod 659)

/-- Allowed `u`-coordinates in the root part `A`: `u ≠ 0` and `φ(u⁻¹) ∉ FSet`. -/
def USet : Finset K :=
  Finset.univ.filter fun u => u ≠ 0 ∧ φ u⁻¹ ∉ FSet

/-- Allowed `x`-coordinates in piece `(m, b)`: `φ(x) ∈ pieceLabels m b`. -/
def pieceXSet (m : ZMod 659) (b : Bool) : Finset K :=
  Finset.univ.filter fun x => φ x ∈ pieceLabels m b

/-- Root part vertices `A = U × K`. -/
abbrev RootV := USet K φ × K

/-- Piece index `(m, b)` with `m ∈ MSet` and `b : Bool`. -/
abbrev PieceIdx := MSet × Bool

/-- Piece part vertices `⨆_{m ∈ M} (B_m ⊔ C_m)`. -/
abbrev PieceV := (Σ idx : PieceIdx, pieceXSet K φ idx.1.1 idx.2) × K

/-- Vertex type of the counterexample graph `G_q`. -/
abbrev Vertex := RootV K φ ⊕ PieceV K φ

variable {K φ}

omit [DecidableEq K] in
lemma pieceX_ne_zero {m : ZMod 659} (hm : m ∈ MSet) {b : Bool} {x : K}
    (hx : x ∈ pieceXSet K φ m b) : x ≠ 0 := by
  simp only [pieceXSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  intro h0
  rw [h0, map_zero] at hx
  exact ne_zero_of_mem_pieceLabels hm b hx rfl

lemma rootU_ne_zero {u : K} (hu : u ∈ USet K φ) : u ≠ 0 := by
  simp only [USet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact hu.1

lemma rootU_inv_not_mem {u : K} (hu : u ∈ USet K φ) : φ u⁻¹ ∉ FSet := by
  simp only [USet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact hu.2

/-- Internal adjacency condition between a `true`-piece vertex `(x, y)` and a
`false`-piece vertex `(z, w)` in the same piece `m ∈ MSet`. -/
def internalAdj (m : ZMod 659) (x y z w : K) : Prop :=
  y - w = m • (x⁻¹ * z⁻¹) ∧ φ (m⁻¹ • x) - φ (m⁻¹ • z) ∈ FSet

instance (m : ZMod 659) (x y z w : K) : Decidable (internalAdj (φ := φ) m x y z w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Adjacency relation of the counterexample graph `G_q`. -/
def graphAdj : Vertex K φ → Vertex K φ → Prop
  | Sum.inl (u, v), Sum.inr (⟨_, ⟨x, _⟩⟩, y) => v - y = u.1 * x⁻¹
  | Sum.inr (⟨_, ⟨x, _⟩⟩, y), Sum.inl (u, v) => v - y = u.1 * x⁻¹
  | Sum.inr (⟨⟨⟨m₁, _⟩, b₁⟩, ⟨x₁, _⟩⟩, y₁), Sum.inr (⟨⟨⟨m₂, _⟩, b₂⟩, ⟨x₂, _⟩⟩, y₂) =>
      m₁ = m₂ ∧ b₁ ≠ b₂ ∧
        if b₁ then internalAdj (φ := φ) m₁ x₁ y₁ x₂ y₂
        else internalAdj (φ := φ) m₂ x₂ y₂ x₁ y₁
  | Sum.inl _, Sum.inl _ => False

lemma graphAdj_symm : Std.Symm (graphAdj (K := K) (φ := φ)) := by
  refine ⟨?_⟩
  rintro (⟨u, v⟩ | ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x₁, hx₁⟩⟩, y₁⟩)
         (⟨u', v'⟩ | ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨x₂, hx₂⟩⟩, y₂⟩) h
  · exact h
  · exact h
  · exact h
  · rcases h with ⟨rfl, hb, hadj⟩
    refine ⟨rfl, hb.symm, ?_⟩
    cases b₁ <;> cases b₂ <;> simp only [ne_eq, not_true_eq_false, Bool.false_eq_true] at hb
    · simpa using hadj
    · simpa using hadj

lemma graphAdj_loopless : Std.Irrefl (graphAdj (K := K) (φ := φ)) := by
  refine ⟨fun v h => ?_⟩
  rcases v with ⟨u, v⟩ | ⟨⟨⟨⟨m, hm⟩, b⟩, ⟨x, hx⟩⟩, y⟩
  · exact h
  · exact h.2.1 rfl

variable (K φ)

/-- The clean-room counterexample graph `G_q` over `(K, φ)`. -/
def affineGraph : SimpleGraph (Vertex K φ) where
  Adj := graphAdj
  symm := graphAdj_symm
  loopless := graphAdj_loopless

instance : DecidableRel (affineGraph K φ).Adj := by
  intro a b
  rcases a with ⟨u, v⟩ | ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x₁, hx₁⟩⟩, y₁⟩ <;>
  rcases b with ⟨u', v'⟩ | ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨x₂, hx₂⟩⟩, y₂⟩
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (v - y₂ = u.1 * x₂⁻¹))
  · exact inferInstanceAs (Decidable (v' - y₁ = u'.1 * x₁⁻¹))
  · exact inferInstanceAs (Decidable (m₁ = m₂ ∧ b₁ ≠ b₂ ∧
      if b₁ then internalAdj (φ := φ) m₁ x₁ y₁ x₂ y₂
      else internalAdj (φ := φ) m₂ x₂ y₂ x₁ y₁))

end Construction

end Erdos573Clean
