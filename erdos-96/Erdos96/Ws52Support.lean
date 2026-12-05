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

public import Erdos96.Defs

/-!
# Support-function criterion and rotation-product construction for Erdős Problem 96

This module provides the geometric support-function criterion for convex independence in
$\mathbb{R}^2$ and the bipartite rotation-product construction used in the disproof of
Erdős Problem 96.
-/

@[expose] public section

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos96

/-- Embedding of $\mathbb{C}$ into $\mathbb{R}^2$ via real and imaginary parts. -/
noncomputable def cToR2 (z : ℂ) : ℝ² :=
  WithLp.toLp 2 ![z.re, z.im]

/-- The embedding `cToR2` is injective. -/
theorem cToR2_injective : Function.Injective cToR2 := by
  intro z w h
  apply Complex.ext
  · simpa [cToR2] using congrFun (congrArg WithLp.ofLp h) 0
  · simpa [cToR2] using congrFun (congrArg WithLp.ofLp h) 1

/-- `cToR2` preserves Euclidean distances. -/
theorem dist_cToR2 (z w : ℂ) : dist (cToR2 z) (cToR2 w) = ‖z - w‖ := by
  rw [EuclideanSpace.dist_eq, Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp [cToR2, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring

/-- `cToR2` translates the Euclidean inner product to $\operatorname{Re}(z \overline{w})$. -/
theorem inner_cToR2 (z w : ℂ) :
    @inner ℝ ℝ² _ (cToR2 z) (cToR2 w) = (z * star w).re := by
  simp [cToR2, PiLp.inner_apply, Fin.sum_univ_two, Complex.mul_re]
  ring

/-- Support-hyperplane test function $\operatorname{Re}(z \overline{w - z}) = \langle z, w - z \rangle$. -/
def supportH (z w : ℂ) : ℝ :=
  (z * star (w - z)).re

/-- Identity expressing `2 * supportH z w` in terms of squared norms. -/
theorem supportH_eq_normSq (z w : ℂ) :
    2 * supportH z w = ‖w‖ ^ 2 - ‖z‖ ^ 2 - ‖w - z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp [supportH, Complex.normSq_apply, Complex.mul_re]
  ring

/-- Distinct complex numbers of equal norm have strictly negative `supportH`. -/
theorem supportH_eq_norm_neg {z w : ℂ} (hne : z ≠ w) (hnorm : ‖z‖ = ‖w‖) :
    supportH z w < 0 := by
  have hsq : 0 < ‖w - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have h := supportH_eq_normSq z w
  rw [hnorm] at h
  linarith

/-- Perturbation bound for `supportH` under unit-modulus rotations. -/
theorem supportH_rot_sub (z w u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |supportH (z * u) (w * v) - supportH z w| ≤ ‖z‖ * ‖w‖ * (‖u - 1‖ + ‖v - 1‖) := by
  have hdiff : supportH (z * u) (w * v) - supportH z w = (z * star w * (u * star v - 1)).re := by
    have hu2 : (u * star u).re = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
      rw [Complex.sq_norm] at h1
      simpa [Complex.normSq_apply, Complex.mul_re] using h1
    have hsu : (z * u * star (z * u)).re = (z * star z).re := by
      have hmul : z * u * star (z * u) = (z * star z) * (u * star u) := by
        simp [star_mul]
        ring
      have hzz_im : (z * star z).im = 0 := by
        simp [Complex.mul_im]
        ring
      rw [hmul, Complex.mul_re, hzz_im, hu2]
      ring
    have hexpand1 : supportH (z * u) (w * v) =
        (z * u * star (w * v)).re - (z * u * star (z * u)).re := by
      simp [supportH, sub_mul, mul_sub]
    have hexpand2 : supportH z w = (z * star w).re - (z * star z).re := by
      simp [supportH, mul_sub]
    have hcancel : (z * u * star (w * v)).re - (z * star z).re -
        ((z * star w).re - (z * star z).re) = (z * u * star (w * v) - z * star w).re := by
      rw [Complex.sub_re]
      ring
    have hfactor : z * u * star (w * v) - z * star w = z * star w * (u * star v - 1) := by
      simp [star_mul]
      ring
    rw [hexpand1, hexpand2, hsu, hcancel, hfactor]
  rw [hdiff]
  calc
    |(z * star w * (u * star v - 1)).re|
        ≤ ‖z * star w * (u * star v - 1)‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖w‖ * ‖u * star v - 1‖ := by
          rw [norm_mul, norm_mul, norm_star]
    _ ≤ ‖z‖ * ‖w‖ * (‖u - 1‖ + ‖v - 1‖) := by
          gcongr
          calc
            ‖u * star v - 1‖ = ‖(u - 1) * star v + (star v - 1)‖ := by ring_nf
            _ ≤ ‖(u - 1) * star v‖ + ‖star v - 1‖ := norm_add_le _ _
            _ = ‖u - 1‖ * ‖v‖ + ‖v - 1‖ := by
                  rw [norm_mul, norm_star]
                  have hsv : star v - 1 = star (v - 1) := by simp
                  rw [hsv, norm_star]
            _ = ‖u - 1‖ + ‖v - 1‖ := by rw [hv, mul_one]

/-- `supportH` is continuous on $\mathbb{C} \times \mathbb{C}$. -/
theorem continuous_supportH : Continuous (fun p : ℂ × ℂ => supportH p.1 p.2) := by
  unfold supportH
  exact Complex.continuous_re.comp
    (continuous_fst.mul (continuous_star.comp (continuous_snd.sub continuous_fst)))

open Classical in
/-- If every pair of distinct points in `S` has strictly negative `supportH`, then the image of
`S` under `cToR2` is convex-independent. -/
theorem convexIndep_of_supportH (S : Finset ℂ)
    (hH : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → supportH z w < 0) :
    ConvexIndep (S.image cToR2 : Set ℝ²) := by
  intro a ha
  rw [Finset.coe_image] at ha ⊢
  rcases ha with ⟨z, hz, rfl⟩
  let H : Set ℝ² := {x : ℝ² | @inner ℝ ℝ² _ (cToR2 z) x < @inner ℝ ℝ² _ (cToR2 z) (cToR2 z)}
  have hH_convex : Convex ℝ H := by
    intro x hx y hy s t hs ht hst
    change @inner ℝ ℝ² _ (cToR2 z) (s • x + t • y) < @inner ℝ ℝ² _ (cToR2 z) (cToR2 z)
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    change @inner ℝ ℝ² _ (cToR2 z) x < @inner ℝ ℝ² _ (cToR2 z) (cToR2 z) at hx
    change @inner ℝ ℝ² _ (cToR2 z) y < @inner ℝ ℝ² _ (cToR2 z) (cToR2 z) at hy
    by_cases hs0 : s = 0
    · have ht1 : t = 1 := by linarith
      rw [hs0, ht1]
      linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have h1 : s * @inner ℝ ℝ² _ (cToR2 z) x < s * @inner ℝ ℝ² _ (cToR2 z) (cToR2 z) :=
        mul_lt_mul_of_pos_left hx hs_pos
      have h2 : t * @inner ℝ ℝ² _ (cToR2 z) y ≤ t * @inner ℝ ℝ² _ (cToR2 z) (cToR2 z) :=
        mul_le_mul_of_nonneg_left (le_of_lt hy) ht
      have h3 : s * @inner ℝ ℝ² _ (cToR2 z) (cToR2 z) + t * @inner ℝ ℝ² _ (cToR2 z) (cToR2 z) =
          @inner ℝ ℝ² _ (cToR2 z) (cToR2 z) := by
        rw [← add_mul, hst, one_mul]
      linarith
  have hsub : (cToR2 '' (S : Set ℂ)) \ {cToR2 z} ⊆ H := by
    rintro x ⟨⟨w, hw, rfl⟩, hne⟩
    have hzw : z ≠ w := fun h => hne (by simp [h])
    change @inner ℝ ℝ² _ (cToR2 z) (cToR2 w) < @inner ℝ ℝ² _ (cToR2 z) (cToR2 z)
    rw [inner_cToR2, inner_cToR2]
    have hneg : supportH z w < 0 := hH z hz w hw hzw
    have hsub_eq : (z * star w).re - (z * star z).re = supportH z w := by
      simp [supportH, mul_sub]
    linarith
  intro hmem
  have h_in_H : cToR2 z ∈ H := convexHull_min hsub hH_convex hmem
  change @inner ℝ ℝ² _ (cToR2 z) (cToR2 z) < @inner ℝ ℝ² _ (cToR2 z) (cToR2 z) at h_in_H
  exact lt_irrefl _ h_in_H

/-- Helper lemma: the distance between the chosen representatives of `s(x, y)` equals `dist x y`. -/
private theorem dist_sym2_out {X : Type*} [MetricSpace X] (x y : X) :
    dist (s(x, y)).out.1 (s(x, y)).out.2 = dist x y := by
  have h : s((s(x, y)).out.1, (s(x, y)).out.2) = s(x, y) := Quot.out_eq s(x, y)
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

/-- Helper lemma: norm deviation of a product of unit-modulus complex numbers from `1`. -/
private theorem norm_prod_sub_one_le {E : Type*} [DecidableEq E] (w : E → ℂ)
    (hw_unit : ∀ e, ‖w e‖ = 1) (S : Finset E) :
    ‖(∏ e ∈ S, w e) - 1‖ ≤ ∑ e ∈ S, ‖w e - 1‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [Finset.prod_insert he, Finset.sum_insert he]
    have hprod_norm : ‖∏ e' ∈ S, w e'‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun e' _ => hw_unit e'
    calc
      ‖w e * (∏ e' ∈ S, w e') - 1‖
          = ‖(w e - 1) * (∏ e' ∈ S, w e') + ((∏ e' ∈ S, w e') - 1)‖ := by ring_nf
      _ ≤ ‖(w e - 1) * (∏ e' ∈ S, w e')‖ + ‖(∏ e' ∈ S, w e') - 1‖ := norm_add_le _ _
      _ = ‖w e - 1‖ + ‖(∏ e' ∈ S, w e') - 1‖ := by rw [norm_mul, hprod_norm, mul_one]
      _ ≤ ‖w e - 1‖ + ∑ e' ∈ S, ‖w e' - 1‖ := by linarith

open Classical in
/-- Rotation-product construction producing a convex-independent point set in $\mathbb{R}^2$
of cardinality $|V| \cdot 2^{|E|}$ with at least $|E| \cdot 2^{|E|-1}$ unit-distance pairs. -/
theorem rotation_product_construction
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ℓ r : E → V)
    (hLR : ∀ e₁ e₂, ℓ e₁ ≠ r e₂)
    (hSimple : ∀ e₁ e₂, ℓ e₁ = ℓ e₂ → r e₁ = r e₂ → e₁ = e₂)
    (b : V → ℂ) (w : E → ℂ)
    (hb_ne : ∀ i, b i ≠ 0)
    (hb_le : ∀ i, ‖b i‖ ≤ 1)
    (hb_norm_inj : Function.Injective (fun i => ‖b i‖))
    (hw_unit : ∀ e, ‖w e‖ = 1)
    (hdist : ∀ e, ‖b (ℓ e) - b (r e) * w e‖ = 1)
    (hH : ∀ i j, i ≠ j → supportH (b i) (b j) < -2 * ∑ e : E, ‖w e - 1‖)
    (hProd_inj : Function.Injective (fun S : Finset E => ∏ e ∈ S, w e)) :
    ∃ P : Finset ℝ²,
      ConvexIndep (P : Set ℝ²) ∧
      P.card = Fintype.card V * 2 ^ Fintype.card E ∧
      Fintype.card E * 2 ^ (Fintype.card E - 1) ≤ unitDistNum P := by
  let W : Finset E → ℂ := fun S => ∏ e ∈ S, w e
  let ptC : V × Finset E → ℂ := fun p => b p.1 * W p.2
  let SC : Finset ℂ := (Finset.univ : Finset (V × Finset E)).image ptC
  let P : Finset ℝ² := SC.image cToR2
  have hW_norm : ∀ S : Finset E, ‖W S‖ = 1 := fun S => by
    dsimp only [W]
    rw [norm_prod]
    exact Finset.prod_eq_one fun e _ => hw_unit e
  have hW_sub : ∀ S : Finset E, ‖W S - 1‖ ≤ ∑ e : E, ‖w e - 1‖ := fun S =>
    (norm_prod_sub_one_le w hw_unit S).trans
      (Finset.sum_le_univ_sum_of_nonneg fun e => norm_nonneg (w e - 1))
  have hptC_inj : Function.Injective ptC := by
    rintro ⟨i₁, S₁⟩ ⟨i₂, S₂⟩ h
    dsimp only [ptC] at h
    have hnorm : ‖b i₁‖ = ‖b i₂‖ := by
      have h1 := congrArg norm h
      rw [norm_mul, norm_mul, hW_norm S₁, hW_norm S₂, mul_one, mul_one] at h1
      exact h1
    have hi : i₁ = i₂ := hb_norm_inj hnorm
    subst hi
    have hW_eq : W S₁ = W S₂ := mul_left_cancel₀ (hb_ne i₁) h
    have hS : S₁ = S₂ := hProd_inj hW_eq
    subst hS
    rfl
  refine ⟨P, ?_, ?_, ?_⟩
  · -- Convex independence
    apply convexIndep_of_supportH SC
    intro z hz z' hz' hne
    rcases Finset.mem_image.mp hz with ⟨⟨i, S⟩, -, rfl⟩
    rcases Finset.mem_image.mp hz' with ⟨⟨j, T⟩, -, rfl⟩
    dsimp only [ptC] at hne ⊢
    by_cases hij : i = j
    · subst hij
      apply supportH_eq_norm_neg hne
      rw [norm_mul, norm_mul, hW_norm S, hW_norm T]
    · have hrot := supportH_rot_sub (b i) (b j) (W S) (W T) (hW_norm S) (hW_norm T)
      have hprod_le : ‖b i‖ * ‖b j‖ ≤ 1 := by
        nlinarith [hb_le i, hb_le j, norm_nonneg (b i), norm_nonneg (b j)]
      have hsum_nonneg : 0 ≤ ‖W S - 1‖ + ‖W T - 1‖ :=
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsum_le : ‖W S - 1‖ + ‖W T - 1‖ ≤ 2 * ∑ e : E, ‖w e - 1‖ := by
        linarith [hW_sub S, hW_sub T]
      have hbound : ‖b i‖ * ‖b j‖ * (‖W S - 1‖ + ‖W T - 1‖) ≤ 2 * ∑ e : E, ‖w e - 1‖ := by
        nlinarith
      have habs : supportH (b i * W S) (b j * W T) - supportH (b i) (b j) ≤
          2 * ∑ e : E, ‖w e - 1‖ :=
        (le_abs_self _).trans (hrot.trans hbound)
      linarith [hH i j hij]
  · -- Cardinality of P
    have hP_card : P.card = SC.card :=
      Finset.card_image_of_injective SC cToR2_injective
    have hSC_card : SC.card = (Finset.univ : Finset (V × Finset E)).card :=
      Finset.card_image_of_injective _ hptC_inj
    rw [hP_card, hSC_card, Finset.card_univ, Fintype.card_prod, Fintype.card_finset]
  · -- Lower bound on unitDistNum P
    let pairs : Finset (E × Finset E) := Finset.univ.filter (fun p : E × Finset E => p.1 ∉ p.2)
    have hpairs_card : pairs.card = Fintype.card E * 2 ^ (Fintype.card E - 1) := by
      have hdecomp : pairs = (Finset.univ : Finset E).biUnion
          (fun e => ((Finset.univ : Finset E).erase e).powerset.image (fun S => (e, S))) := by
        ext ⟨e, S⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_powerset]
        constructor
        · intro heS
          refine ⟨e, S, ?_, rfl⟩
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxe => heS (hxe ▸ hx), Finset.mem_univ x⟩
        · rintro ⟨e', S', hsub, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          intro he'
          exact (Finset.mem_erase.mp (hsub he')).1 rfl
      rw [hdecomp, Finset.card_biUnion]
      · trans ∑ _e : E, 2 ^ (Fintype.card E - 1)
        · refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
        · simp [Finset.sum_const, smul_eq_mul]
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨S₁, -, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨S₂, -, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
    let f : E × Finset E → Sym2 ℝ² := fun p =>
      s(cToR2 (ptC (ℓ p.1, p.2)), cToR2 (ptC (r p.1, insert p.1 p.2)))
    have hf_mem : ∀ p ∈ pairs, f p ∈ P.sym2.filter (fun q => dist q.out.1 q.out.2 = 1) := by
      rintro ⟨e, S⟩ hp
      have heS : e ∉ S := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mk_mem_sym2_iff]
        refine ⟨?_, ?_⟩
        · exact Finset.mem_image_of_mem cToR2
            (Finset.mem_image_of_mem ptC (Finset.mem_univ (ℓ e, S)))
        · exact Finset.mem_image_of_mem cToR2
            (Finset.mem_image_of_mem ptC (Finset.mem_univ (r e, insert e S)))
      · dsimp only [f]
        rw [dist_sym2_out, dist_cToR2]
        dsimp only [ptC, W]
        rw [Finset.prod_insert heS]
        have hfac : b (ℓ e) * (∏ x ∈ S, w x) - b (r e) * (w e * ∏ x ∈ S, w x) =
            (b (ℓ e) - b (r e) * w e) * (∏ x ∈ S, w x) := by ring
        rw [hfac, norm_mul, hdist e, hW_norm S, mul_one]
    have hf_inj : Set.InjOn f pairs := by
      rintro ⟨e₁, S₁⟩ _ ⟨e₂, S₂⟩ _ h
      dsimp only [f] at h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hp1 := hptC_inj (cToR2_injective h1)
        have hp2 := hptC_inj (cToR2_injective h2)
        have hℓ : ℓ e₁ = ℓ e₂ := congrArg Prod.fst hp1
        have hS : S₁ = S₂ := congrArg Prod.snd hp1
        have hr : r e₁ = r e₂ := congrArg Prod.fst hp2
        have he : e₁ = e₂ := hSimple e₁ e₂ hℓ hr
        exact Prod.ext he hS
      · have hp1 := hptC_inj (cToR2_injective h1)
        exact absurd (congrArg Prod.fst hp1) (hLR e₁ e₂)
    rw [← hpairs_card, unitDistNum]
    exact Finset.card_le_card_of_injOn f hf_mem hf_inj

end Erdos96
