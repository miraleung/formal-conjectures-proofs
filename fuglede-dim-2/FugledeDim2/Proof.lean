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

public import FugledeDim2.Defs
public import FugledeDim2.Bridge
public import FugledeDim2.Finite
public import FugledeDim2.Transfer

@[expose] public section

namespace Fuglede

/- ## Final Assembly: Disproof of `FugledeConjectureFor 2` -/

namespace FugledeDim2

open FugledeDim2.Bridge
open FugledeDim2.Finite
open FugledeDim2.Transfer

/-- General assembly lemma parameterized by abstract `n₁ n₂ k N` so Lean never unfolds `Fin N`. -/
theorem not_fugledeConjectureFor_two_of_finite_group
    {n₁ n₂ k N : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk3 : 3 ≤ k)
    (A Λ : Finset (ZMod n₁ × ZMod n₂))
    (hA_ne : A.Nonempty)
    (hA_card : A.card * k ^ 2 = N)
    (hΛ_card : Λ.card * k ^ 2 = N)
    (hN : 0 < N)
    (hα : 8 * n₁ * n₂ < A.card * k)
    (h_orth_fin : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
      ∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((((v.1.val : ℝ) - (u.1.val : ℝ)) / n₁) * (a.1.val : ℝ) +
         (((v.2.val : ℝ) - (u.2.val : ℝ)) / n₂) * (a.2.val : ℝ))) = 0)
    (h_not_tiles : ¬ ∃ B : Finset (ZMod n₁ × ZMod n₂),
      ∀ g : ZMod n₁ × ZMod n₂, ∃! p : {a // a ∈ A} × {b // b ∈ B}, p.1.1 + p.2.1 = g) :
    ¬ FugledeConjectureFor 2 := by
  have hk0 : 0 < k := by omega
  let Q : Finset (Fin k × Fin k) :=
    (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))
  have hQ_card : Q.card = k ^ 2 := by
    simp [Q, sq]
  let PA : Finset ((ZMod n₁ × ZMod n₂) × (Fin k × Fin k)) := A ×ˢ Q
  let PΛ : Finset ((ZMod n₁ × ZMod n₂) × (Fin k × Fin k)) := Λ ×ˢ Q
  have hPA_card : Fintype.card {p // p ∈ PA} = N := by
    rw [Fintype.card_coe, Finset.card_product, hQ_card, hA_card]
  have hPΛ_card : Fintype.card {p // p ∈ PΛ} = N := by
    rw [Fintype.card_coe, Finset.card_product, hQ_card, hΛ_card]
  let eA : Fin N ≃ {p // p ∈ PA} := (Fintype.equivFinOfCardEq hPA_card).symm
  let eΛ : Fin N ≃ {p // p ∈ PΛ} := (Fintype.equivFinOfCardEq hPΛ_card).symm
  let a : Fin N → ℤ × ℤ := fun idx => liftPoint n₁ n₂ (eA idx).1.1 (eA idx).1.2
  let b : Fin N → ℝ × ℝ := fun idx => liftFreq n₁ n₂ k (eΛ idx).1.1 (eΛ idx).1.2
  have ha_inj : Function.Injective a := by
    intro i j hij
    have hpair := liftPoint_injective (n₁ := n₁) (n₂ := n₂) (k := k) hn₁ hn₂ hij
    exact eA.injective (Subtype.ext hpair)
  have h_img : Finset.univ.image a = liftSet n₁ n₂ k A := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, liftSet]
    constructor
    · rintro ⟨idx, rfl⟩
      exact ⟨(eA idx).1, (eA idx).2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨eA.symm ⟨p, hp⟩, ?_⟩
      simp [a]
  have hb_mod : ∀ i j : Fin N, i ≠ j →
      ¬ (∃ m : ℤ × ℤ, (b i).1 - (b j).1 = m.1 ∧ (b i).2 - (b j).2 = m.2) := by
    intro i j hij
    have hne : (eΛ i).1 ≠ (eΛ j).1 := fun h => hij (eΛ.injective (Subtype.ext h))
    exact liftFreq_mod_ne hn₁ hn₂ hk0 hne
  have h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ idx : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a idx).1 + ((b j).2 - (b i).2) * (a idx).2)) = 0 := by
    intro i j hij
    have hne : (eΛ i).1 ≠ (eΛ j).1 := fun h => hij (eΛ.injective (Subtype.ext h))
    have hsum_eq :
        (∑ idx : Fin N, Complex.exp (2 * Real.pi * Complex.I *
          (((b j).1 - (b i).1) * (a idx).1 + ((b j).2 - (b i).2) * (a idx).2))) =
        ∑ x ∈ liftSet n₁ n₂ k A, Complex.exp (2 * Real.pi * Complex.I *
          (((b j).1 - (b i).1) * (x.1 : ℝ) + ((b j).2 - (b i).2) * (x.2 : ℝ))) := by
      rw [← h_img, Finset.sum_image (fun x _ y _ hxy => ha_inj hxy)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [Complex.ofReal_intCast]
    rw [hsum_eq]
    have hiΛ : (eΛ i).1.1 ∈ Λ := (Finset.mem_product.mp (eΛ i).2).1
    have hjΛ : (eΛ j).1.1 ∈ Λ := (Finset.mem_product.mp (eΛ j).2).1
    exact liftFreq_orth hn₁ hn₂ hk0 h_orth_fin hiΛ hjΛ hne
  have h_not_tile : ¬ Bridge.DiscreteTiles (Finset.univ.image a) := by
    rw [h_img]
    exact not_discreteTiles_liftSet hn₁ hn₂ hk3 hA_ne hα h_not_tiles
  exact not_fugledeConjectureFor_two_of_discrete hN a ha_inj b hb_mod h_orth h_not_tile

/-- Disproof of 2-dimensional Fuglede's conjecture (`Fuglede.FugledeConjecture.variants.dim_2`):
the bounded measurable positive-measure set `Ω = squareUnion (liftSet 60 12 97 A_plus)` in `ℝ²`
is spectral (`isSpectral Ω`) yet does not tile `ℝ²` by translations (`¬ tilesByTranslation Ω`). -/
lemma fuglede_dim_2_disproof : ¬ FugledeConjectureFor 2 := by
  refine not_fugledeConjectureFor_two_of_finite_group
    (n₁ := 60) (n₂ := 12) (k := 97) (N := 60 * 97 ^ 2)
    (by decide) (by decide) (by decide) A_plus Λ_plus
    ?_ ?_ ?_ (by decide) ?_ Λ_plus_orth A_plus_not_tiles
  · rw [← Finset.card_pos, A_plus_card]; decide
  · rw [A_plus_card]
  · rw [Λ_plus_card]
  · rw [A_plus_card]; decide

end FugledeDim2

/-- Disproof of 2-dimensional Fuglede's conjecture. -/
theorem fuglede_dim_2_proof : ¬ FugledeConjectureFor 2 :=
  FugledeDim2.fuglede_dim_2_disproof

end Fuglede
