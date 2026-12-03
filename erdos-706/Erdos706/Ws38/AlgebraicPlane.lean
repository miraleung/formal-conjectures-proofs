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
public import Erdos706.Defs

/-!
# Algebraic Plane and Compact Dual Group for Erdős Problem 706

Constructs the countable algebraically closed subfield `EAlg ⊆ ℂ`, its real subfield `FAlg ⊆ ℝ`,
the countable divisible unit-circle subgroup `KAlg ⊆ Circle`, the compact metrizable dual group
`D := AddChar EAlg Circle`, the continuous injective embedding `j : ℝ² →+ D` with Borel range
and measurable inverse, and Stone-Weierstrass + Haar orthogonality on `D`.
-/

@[expose] public section


open Complex MeasureTheory Filter Topology
open scoped EuclideanGeometry InnerProductSpace

namespace Erdos706.Ws38

/-! ### 1. Algebraic subfields `EAlg`, `FAlg`, and unit circle subgroup `KAlg` -/

/-- The subfield of `ℂ` consisting of algebraic numbers over `ℚ`. -/
noncomputable def EAlg : Subfield ℂ where
  toSubring := (integralClosure ℚ ℂ).toSubring
  inv_mem' _ hx := IsIntegral.inv hx

lemma mem_EAlg_iff_isIntegral (z : ℂ) : z ∈ EAlg ↔ IsIntegral ℚ z := Iff.rfl

lemma mem_EAlg_iff_isAlgebraic (z : ℂ) : z ∈ EAlg ↔ IsAlgebraic ℚ z :=
  isAlgebraic_iff_isIntegral.symm

lemma rat_mem_EAlg (q : ℚ) : (q : ℂ) ∈ EAlg :=
  (mem_EAlg_iff_isIntegral _).mpr isIntegral_algebraMap

lemma i_mem_EAlg : Complex.I ∈ EAlg := by
  rw [mem_EAlg_iff_isIntegral]
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
  · simp [Complex.I_sq]

lemma star_mem_EAlg {z : ℂ} (hz : z ∈ EAlg) : star z ∈ EAlg := by
  rw [mem_EAlg_iff_isAlgebraic] at hz ⊢
  obtain ⟨p, hp0, hpa⟩ := hz
  refine ⟨p, hp0, ?_⟩
  have h1 : Polynomial.aeval (star z) p = star (Polynomial.aeval z p) := by
    change Polynomial.eval₂ (algebraMap ℚ ℂ) (star z) p =
      starRingEnd ℂ (Polynomial.eval₂ (algebraMap ℚ ℂ) z p)
    rw [Polynomial.hom_eval₂]
    congr 1
    ext q
    simp
  rw [h1, hpa, star_zero]

instance : Star EAlg where
  star z := ⟨star (z : ℂ), star_mem_EAlg z.2⟩

@[simp]
lemma coe_star_EAlg (z : EAlg) : ((star z : EAlg) : ℂ) = star (z : ℂ) := rfl

instance : Countable (Polynomial ℚ) :=
  Function.Injective.countable
    (f := fun p : Polynomial ℚ => p.support.image fun i => (i, p.coeff i))
    fun p q hpq => by
      dsimp only at hpq
      ext n
      by_cases hpn : n ∈ p.support
      · have hmem : (n, p.coeff n) ∈ q.support.image fun i => (i, q.coeff i) := by
          rw [← hpq]
          exact Finset.mem_image_of_mem _ hpn
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
        obtain ⟨rfl, hc⟩ := Prod.mk.inj hm
        exact hc.symm
      · have hqn : n ∉ q.support := by
          intro hq
          have hmem : (n, q.coeff n) ∈ p.support.image fun i => (i, p.coeff i) := by
            rw [hpq]
            exact Finset.mem_image_of_mem _ hq
          obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hmem
          obtain ⟨rfl, _⟩ := Prod.mk.inj hm_eq
          exact hpn hm
        rw [Polynomial.notMem_support_iff.mp hpn, Polynomial.notMem_support_iff.mp hqn]

instance : Countable EAlg := by
  let S : Set ℂ := ⋃ (p : {p : Polynomial ℚ // p ≠ 0}),
    ((p.1.map (algebraMap ℚ ℂ)).roots.toFinset : Set ℂ)
  have hS : Countable S := by
    refine Set.countable_coe_iff.mpr (Set.countable_iUnion fun p => ?_)
    exact Finset.countable_toSet _
  have hsub : (EAlg : Set ℂ) ⊆ S := by
    intro z hz
    rw [SetLike.mem_coe, mem_EAlg_iff_isAlgebraic] at hz
    obtain ⟨p, hp0, hpa⟩ := hz
    refine Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
    · simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hpa
    · exact Polynomial.map_ne_zero hp0
  exact Function.Injective.countable (f := fun z : EAlg => (⟨z.1, hsub z.2⟩ : S))
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : S → ℂ) h)

instance : IsAlgClosed EAlg := by
  refine IsAlgClosed.of_exists_root _ fun p hp_monic hp_irr => ?_
  have hp_deg : p.degree ≠ 0 := by
    intro h0
    have h1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic
      (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le)
    exact hp_irr.not_isUnit (h1 ▸ isUnit_one)
  let pC : Polynomial ℂ := p.map EAlg.subtype
  have hpC_deg : pC.degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective EAlg.subtype_injective]
    exact hp_deg
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root pC hpC_deg
  have hr_int : IsIntegral ℚ r := by
    let : Algebra EAlg ℂ :=
      { algebraMap := EAlg.subtype
        commutes' := fun x y => mul_comm (x : ℂ) y
        smul_def' := fun _ _ => rfl }
    have : IsScalarTower ℚ EAlg ℂ := ⟨fun q x y => by
      simp [Algebra.smul_def, mul_assoc]⟩
    have : Algebra.IsIntegral ℚ EAlg := ⟨fun x => by
      obtain ⟨q, hq_monic, hq_eval⟩ := x.2
      refine ⟨q, hq_monic, ?_⟩
      change Polynomial.eval₂ (algebraMap ℚ EAlg) x q = 0
      apply EAlg.subtype_injective
      have hcomp : EAlg.subtype.comp (algebraMap ℚ EAlg) = algebraMap ℚ ℂ := by
        ext t; simp
      rw [Polynomial.hom_eval₂, hcomp, map_zero]
      exact hq_eval⟩
    have hrE : IsIntegral EAlg r := by
      refine ⟨p, hp_monic, ?_⟩
      change Polynomial.eval₂ (algebraMap EAlg ℂ) r p = 0
      have hmap : algebraMap EAlg ℂ = EAlg.subtype := rfl
      rw [hmap]
      simpa [pC, Polynomial.eval_map] using hr
    exact isIntegral_trans r hrE
  refine ⟨⟨r, hr_int⟩, ?_⟩
  apply EAlg.subtype_injective
  change EAlg.subtype (Polynomial.eval ⟨r, hr_int⟩ p) = EAlg.subtype 0
  rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, map_zero]
  simpa [pC, Polynomial.eval_map] using hr

/-- The real subfield `FAlg ⊆ ℝ` of real algebraic numbers. -/
noncomputable def FAlg : Subfield ℝ where
  carrier := {x : ℝ | (x : ℂ) ∈ EAlg}
  mul_mem' hx hy := by simp [EAlg.mul_mem hx hy]
  one_mem' := by simp [EAlg.one_mem]
  add_mem' hx hy := by simp [EAlg.add_mem hx hy]
  zero_mem' := by simp [EAlg.zero_mem]
  neg_mem' hx := by simp [EAlg.neg_mem hx]
  inv_mem' _ hx := by simp [EAlg.inv_mem hx]

instance : Countable FAlg :=
  Function.Injective.countable (f := fun x : FAlg => (⟨(x.1 : ℂ), x.2⟩ : EAlg))
    fun _ _ h => Subtype.ext (Complex.ofReal_injective (congrArg (Subtype.val : EAlg → ℂ) h))

lemma rat_mem_FAlg (q : ℚ) : (q : ℝ) ∈ FAlg := by
  change ((q : ℝ) : ℂ) ∈ EAlg
  simp [rat_mem_EAlg q]

lemma dense_FAlg : Dense (FAlg : Set ℝ) := by
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_subset _ (Rat.denseRange_cast.closure_range)
  exact closure_mono fun _ ⟨q, hq⟩ => hq ▸ rat_mem_FAlg q

/-- The countable divisible subgroup `KAlg ⊆ Circle` of algebraic unit-norm complex numbers. -/
noncomputable def KAlg : Subgroup Circle where
  carrier := {u : Circle | (u : ℂ) ∈ EAlg}
  mul_mem' hu hv := by simp [Circle.coe_mul, EAlg.mul_mem hu hv]
  one_mem' := by simp [EAlg.one_mem]
  inv_mem' hu := by simp [Circle.coe_inv, EAlg.inv_mem hu]

/-- Coercion from `KAlg` to `EAlg`. -/
noncomputable def KAlg.toEAlg : KAlg →* EAlg where
  toFun u := ⟨(u : ℂ), u.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma KAlg.toEAlg_injective : Function.Injective KAlg.toEAlg := fun _ _ h =>
  Subtype.ext (Circle.coe_injective (congrArg (Subtype.val : EAlg → ℂ) h))

instance : Countable KAlg :=
  Function.Injective.countable KAlg.toEAlg_injective

theorem kAlg_divisible (n : ℕ) (hn : 0 < n) (u : KAlg) : ∃ v : KAlg, v ^ n = u := by
  let p : Polynomial EAlg := Polynomial.X ^ n - Polynomial.C (KAlg.toEAlg u)
  have hp_deg : p.degree ≠ 0 := by
    have h1 : (Polynomial.X ^ n : Polynomial EAlg).degree = n := Polynomial.degree_X_pow n
    have h0 : (Polynomial.C (KAlg.toEAlg u)).degree ≤ 0 := Polynomial.degree_C_le
    have hn0 : (n : WithBot ℕ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [Polynomial.degree_sub_eq_left_of_degree_lt
      (by rw [h1]; exact lt_of_le_of_lt h0 (by simpa))]
    rw [h1]
    exact hn0
  obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_root p hp_deg
  have hv₀_pow : v₀ ^ n = KAlg.toEAlg u := by
    simpa [p, sub_eq_zero] using hv₀
  have hnorm_pow : ‖(v₀ : ℂ)‖ ^ n = 1 := by
    rw [← norm_pow]
    have h1 : ((v₀ ^ n : EAlg) : ℂ) = (u : ℂ) := congrArg Subtype.val hv₀_pow
    simpa [← h1] using Circle.norm_coe (u : Circle)
  have hnorm : ‖(v₀ : ℂ)‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖(v₀ : ℂ)‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg _) hlt hn.ne'
      linarith
    · have : 1 < ‖(v₀ : ℂ)‖ ^ n := one_lt_pow₀ hgt hn.ne'
      linarith
  let vCircle : Circle := ⟨(v₀ : ℂ), mem_sphere_zero_iff_norm.mpr hnorm⟩
  refine ⟨⟨vCircle, v₀.2⟩, ?_⟩
  ext1
  apply Circle.coe_injective
  have h1 : ((⟨vCircle, v₀.2⟩ ^ n : KAlg) : ℂ) = (v₀ : ℂ) ^ n := by
    push_cast [vCircle]
    rfl
  rw [h1]
  exact congrArg Subtype.val hv₀_pow

lemma dense_KAlg : Dense (KAlg : Set Circle) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hnot_open : ¬ IsOpen ({(-1 : Circle)} : Set Circle) := by
    intro hopen
    have hnhds : {(-1 : Circle)} ∈ 𝓝 (-1 : Circle) := hopen.mem_nhds rfl
    have hpre : Circle.exp ⁻¹' {(-1 : Circle)} ∈ 𝓝 Real.pi := by
      apply Circle.exp.continuous.continuousAt.preimage_mem_nhds
      have hpi : Circle.exp Real.pi = -1 := by
        apply Circle.coe_injective
        simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      rwa [hpi]
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨δ, hδ, hsub⟩ := hpre
    let θ := Real.pi + min (δ / 2) 1
    have hdist : dist θ Real.pi < δ := by
      simp only [θ, dist_self_add_left, Real.norm_eq_abs]
      have hpos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
      rw [abs_of_pos hpos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have heq : Circle.exp θ = -1 := hsub hdist
    have h1 : Circle.exp θ = Circle.exp Real.pi := by
      have hpi : Circle.exp Real.pi = -1 := by
        apply Circle.coe_injective
        simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      rw [heq, hpi]
    rw [Circle.exp_eq_exp] at h1
    obtain ⟨k, hk⟩ := h1
    have hk' : min (δ / 2) 1 = k * (2 * Real.pi) := by
      simp only [θ] at hk
      linarith
    have hpos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
    have hle1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
    have hk_pos : (0 : ℝ) < k := by
      by_contra hk0
      have : (k : ℝ) ≤ 0 := not_lt.mp hk0
      have : (k : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (by positivity)
      linarith
    have hk_ge1 : (1 : ℤ) ≤ k := by exact_mod_cast (by exact_mod_cast hk_pos : 0 < k)
    have : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by
      nlinarith [Real.pi_gt_three, show (1 : ℝ) ≤ k from by exact_mod_cast hk_ge1]
    linarith [Real.pi_gt_three]
  have hy_exists : ∃ y ∈ Metric.ball x (ε / 2), y ≠ (-1 : Circle) := by
    by_contra hno
    push Not at hno
    have hsub : Metric.ball x (ε / 2) ⊆ {(-1 : Circle)} := fun y hy => hno y hy
    have hx_mem : x ∈ Metric.ball x (ε / 2) := Metric.mem_ball_self (half_pos hε)
    have hx_eq : x = -1 := hsub hx_mem
    rw [hx_eq] at hsub
    have hopen : IsOpen ({(-1 : Circle)} : Set Circle) := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact Filter.mem_of_superset (Metric.ball_mem_nhds _ (half_pos hε)) hsub
    exact hnot_open hopen
  obtain ⟨y, hy_ball, hy_ne⟩ := hy_exists
  let c : ℂ := (y : ℂ)
  have hc_norm : ‖c‖ = 1 := Circle.norm_coe y
  have hc_sq : c.re ^ 2 + c.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hc_norm
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simpa [c, sq] using h
  have hdenom : 1 + c.re ≠ 0 := by
    intro h0
    have hre : c.re = -1 := by linarith
    have him : c.im = 0 := by nlinarith [hc_sq]
    apply hy_ne
    apply Circle.coe_injective
    apply Complex.ext
    · simpa [c] using hre
    · simpa [c] using him
  let t0 : ℝ := c.im / (1 + c.re)
  let cayley : ℝ → ℂ := fun t =>
    (((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ)
  have hcayley_norm : ∀ t : ℝ, ‖cayley t‖ = 1 := by
    intro t
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    simp only [cayley, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hnum : ‖((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I‖ = 1 + t ^ 2 := by
      have hsq : ‖((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I‖ ^ 2 = (1 + t ^ 2) ^ 2 := by
        rw [Complex.sq_norm]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        ring
      have hnn : 0 ≤ ‖((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I‖ := norm_nonneg _
      nlinarith
    rw [hnum, div_self hpos.ne']
  have hcayley_t0 : cayley t0 = c := by
    have h1t : 1 + t0 ^ 2 = 2 / (1 + c.re) := by
      simp only [t0]
      field_simp [hdenom]
      nlinarith [hc_sq]
    have hnum_re : 1 - t0 ^ 2 = 2 * c.re / (1 + c.re) := by
      simp only [t0]
      field_simp [hdenom]
      nlinarith [hc_sq]
    have h2t : 2 * t0 = 2 * c.im / (1 + c.re) := by
      simp only [t0]
      ring
    apply Complex.ext
    · simp only [cayley, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, add_zero]
      rw [hnum_re, h1t]
      field_simp [hdenom]
    · simp only [cayley, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one,
        zero_add, add_zero]
      rw [h2t, h1t]
      field_simp [hdenom]
  let cayleyCircle : ℝ → Circle := fun t =>
    ⟨cayley t, mem_sphere_zero_iff_norm.mpr (hcayley_norm t)⟩
  have hcont : Continuous cayley := by
    refine Continuous.div ?_ ?_ fun t => ?_
    · continuity
    · continuity
    · exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  have hcontC : Continuous cayleyCircle := Continuous.subtype_mk hcont _
  have hnhds : cayleyCircle ⁻¹' Metric.ball y (ε / 2) ∈ 𝓝 t0 := by
    apply hcontC.continuousAt.preimage_mem_nhds
    have : cayleyCircle t0 = y := Circle.coe_injective hcayley_t0
    rw [this]
    exact Metric.ball_mem_nhds y (half_pos hε)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
    isOpen_interior ⟨t0, mem_interior_iff_mem_nhds.mpr hnhds⟩
  have hq_ball : dist (cayleyCircle q) y < ε / 2 :=
    Metric.mem_ball.mp (interior_subset hq : (q : ℝ) ∈ cayleyCircle ⁻¹' Metric.ball y (ε / 2))
  have hq_mem : cayleyCircle q ∈ KAlg := by
    change cayley (q : ℝ) ∈ EAlg
    simp only [cayley]
    push_cast
    refine EAlg.div_mem (EAlg.add_mem ?_ ?_) ?_
    · exact EAlg.sub_mem EAlg.one_mem (EAlg.pow_mem (rat_mem_EAlg q) 2)
    · exact EAlg.mul_mem
        (EAlg.mul_mem (by exact_mod_cast rat_mem_EAlg 2) (rat_mem_EAlg q)) i_mem_EAlg
    · exact EAlg.add_mem EAlg.one_mem (EAlg.pow_mem (rat_mem_EAlg q) 2)
  refine ⟨cayleyCircle q, ?_, hq_mem⟩
  rw [Metric.mem_ball]
  exact lt_of_le_of_lt (dist_triangle (cayleyCircle q) y x)
    (by linarith [Metric.mem_ball.mp hy_ball])

/-! ### 2. Map `toR2 : EAlg →+ ℝ²` and orthogonal action of `KAlg` on `ℝ²` -/

/-- Canonical additive isomorphism from `ℂ` to `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
noncomputable def cToR2 : ℂ ≃ₗᵢ[ℝ] ℝ² where
  toFun z := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  map_add' z w := by
    ext i
    fin_cases i <;> simp
  map_smul' r z := by
    ext i
    fin_cases i <;> simp
  left_inv z := by
    apply Complex.ext <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq]
    simp [Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two, sq]

/-- Additive homomorphism from `EAlg` to `ℝ²` preserving norms and distances. -/
noncomputable def toR2 : EAlg →+ ℝ² where
  toFun z := cToR2 (z : ℂ)
  map_zero' := cToR2.map_zero
  map_add' z w := cToR2.map_add (z : ℂ) (w : ℂ)

lemma norm_toR2 (z : EAlg) : ‖toR2 z‖ = ‖(z : ℂ)‖ := cToR2.norm_map (z : ℂ)

lemma dist_toR2 (z w : EAlg) : dist (toR2 z) (toR2 w) = dist (z : ℂ) (w : ℂ) := by
  simp only [dist_eq_norm, ← map_sub]
  exact norm_toR2 (z - w)

lemma toR2_rat (q : ℚ) :
    toR2 ⟨(q : ℂ), rat_mem_EAlg q⟩ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(q : ℝ), 0] := by
  ext i
  fin_cases i <;> simp [toR2, cToR2]

lemma toR2_rat_mul_I (q : ℚ) :
    toR2 ⟨(q : ℂ) * Complex.I, EAlg.mul_mem (rat_mem_EAlg q) i_mem_EAlg⟩ =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, (q : ℝ)] := by
  ext i
  fin_cases i <;> simp [toR2, cToR2]

/-- Orthogonal action of `KAlg` on `ℝ²` induced by complex multiplication. -/
noncomputable def rotKAlg (u : KAlg) : ℝ² →ₗᵢ[ℝ] ℝ² where
  toLinearMap := cToR2.toLinearEquiv.toLinearMap.comp
    (((LinearMap.mul ℂ ℂ ((u : Circle) : ℂ)).restrictScalars ℝ).comp
      cToR2.symm.toLinearEquiv.toLinearMap)
  norm_map' ξ := by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.coe_restrictScalars, LinearMap.mul_apply']
    rw [cToR2.norm_map, norm_mul, Circle.norm_coe, one_mul, cToR2.symm.norm_map]

lemma rotKAlg_toR2 (u : KAlg) (z : EAlg) :
    rotKAlg u (toR2 z) = toR2 (KAlg.toEAlg u * z) := by
  simp only [rotKAlg, toR2, LinearIsometry.coe_mk, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearMap.coe_restrictScalars, LinearMap.mul_apply']
  rfl

lemma rotKAlg_adjoint (u : KAlg) (ξ η : ℝ²) :
    ⟪ξ, rotKAlg u η⟫_ℝ = ⟪rotKAlg u⁻¹ ξ, η⟫_ℝ := by
  have h1 : ⟪rotKAlg u⁻¹ ξ, η⟫_ℝ = ⟪rotKAlg u (rotKAlg u⁻¹ ξ), rotKAlg u η⟫_ℝ :=
    (rotKAlg u).inner_map_map _ _ |>.symm
  rw [h1]
  congr 1
  simp only [rotKAlg, LinearIsometry.coe_mk, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearMap.coe_restrictScalars, LinearMap.mul_apply', LinearIsometryEquiv.symm_apply_apply]
  have hmul : ((u : Circle) : ℂ) * (((u⁻¹ : KAlg) : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul]
    exact congrArg (fun (x : KAlg) => ((x : Circle) : ℂ)) (mul_inv_cancel u)
  rw [← mul_assoc, hmul, one_mul, cToR2.apply_symm_apply]

/-! ### 3. Compact metrizable dual group `D := AddChar EAlg Circle` -/

/-- The compact dual group of `EAlg` with values in `Circle`. -/
abbrev D := AddChar EAlg Circle

noncomputable instance : TopologicalSpace D :=
  TopologicalSpace.induced (fun (d : D) (z : EAlg) => d z) inferInstance

lemma isInducing_coeFn_D : IsInducing (fun (d : D) (z : EAlg) => d z) := ⟨rfl⟩

lemma coeFn_D_injective : Function.Injective (fun (d : D) (z : EAlg) => d z) :=
  fun _ _ h => DFunLike.ext _ _ fun z => congrFun h z

lemma range_coeFn_D_eq :
    Set.range (fun (d : D) (z : EAlg) => d z) =
      {f : EAlg → Circle | f 0 = 1 ∧ ∀ x y, f (x + y) = f x * f y} := by
  ext f
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.map_zero_eq_one, fun x y => d.map_add_eq_mul x y⟩
  · rintro ⟨h0, hadd⟩
    exact ⟨⟨f, h0, hadd⟩, rfl⟩

lemma isClosed_range_coeFn_D : IsClosed (Set.range (fun (d : D) (z : EAlg) => d z)) := by
  rw [range_coeFn_D_eq]
  have h0 : IsClosed {f : EAlg → Circle | f 0 = 1} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have hadd : IsClosed {f : EAlg → Circle | ∀ x y, f (x + y) = f x * f y} := by
    have : {f : EAlg → Circle | ∀ x y, f (x + y) = f x * f y} =
        ⋂ x : EAlg, ⋂ y : EAlg, {f : EAlg → Circle | f (x + y) = f x * f y} := by
      ext f; simp
    rw [this]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_eq (continuous_apply (x + y))
      ((continuous_apply x).mul (continuous_apply y))
  exact h0.inter hadd

instance : CompactSpace D := by
  rw [← isCompact_univ_iff]
  rw [isInducing_coeFn_D.isCompact_iff, Set.image_univ]
  exact isClosed_range_coeFn_D.isCompact

instance : T2Space D := IsEmbedding.t2Space ⟨isInducing_coeFn_D, coeFn_D_injective⟩

instance : SecondCountableTopology D := isInducing_coeFn_D.secondCountableTopology

instance : IsTopologicalGroup D where
  continuous_mul := by
    rw [isInducing_coeFn_D.continuous_iff]
    refine continuous_pi fun z => ?_
    exact ((continuous_apply z).comp (isInducing_coeFn_D.continuous.comp continuous_fst)).mul
      ((continuous_apply z).comp (isInducing_coeFn_D.continuous.comp continuous_snd))
  continuous_inv := by
    rw [isInducing_coeFn_D.continuous_iff]
    refine continuous_pi fun z => ?_
    simp only [Function.comp_def, AddChar.inv_apply]
    exact (continuous_apply (-z)).comp isInducing_coeFn_D.continuous

noncomputable instance : MeasurableSpace D := borel D

instance : BorelSpace D := ⟨rfl⟩

/-- Continuous action of `KAlg` on `D` via `(u • d) z = d (KAlg.toEAlg u * z)`. -/
noncomputable instance : SMul KAlg D where
  smul u d :=
    { toFun := fun z => d (KAlg.toEAlg u * z)
      map_zero_eq_one' := by simp [mul_zero]
      map_add_eq_mul' := fun x y => by simp [mul_add, AddChar.map_add_eq_mul] }

@[simp]
lemma smul_D_apply (u : KAlg) (d : D) (z : EAlg) :
    (u • d) z = d (KAlg.toEAlg u * z) := rfl

noncomputable instance : MulAction KAlg D where
  one_smul d := by ext z; simp
  mul_smul u v d := by
    ext z
    simp only [smul_D_apply, map_mul]
    rw [mul_comm (KAlg.toEAlg u) (KAlg.toEAlg v), mul_assoc]

instance : ContinuousConstSMul KAlg D where
  continuous_const_smul u := by
    rw [isInducing_coeFn_D.continuous_iff]
    refine continuous_pi fun z => ?_
    exact (continuous_apply (KAlg.toEAlg u * z)).comp isInducing_coeFn_D.continuous

/-- Coordinate character `ψ z : C(D, ℂ)` given by `ψ z d = (d z : ℂ)`. -/
noncomputable def ψ (z : EAlg) : C(D, ℂ) where
  toFun d := (d z : ℂ)
  continuous_toFun :=
    continuous_subtype_val.comp ((continuous_apply z).comp isInducing_coeFn_D.continuous)

@[simp]
lemma ψ_apply (z : EAlg) (d : D) : ψ z d = (d z : ℂ) := rfl

lemma ψ_zero : ψ 0 = 1 := by
  ext d; simp

lemma ψ_add (z w : EAlg) : ψ (z + w) = ψ z * ψ w := by
  ext d; simp [AddChar.map_add_eq_mul, Circle.coe_mul]

lemma star_ψ (z : EAlg) : star (ψ z) = ψ (-z) := by
  ext d
  simp only [ContinuousMap.coe_star, Pi.star_apply, ψ_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv]
  have h1 : ((d z : Circle) : ℂ) * star ((d z : Circle) : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj]
    norm_cast
    simp [Complex.normSq_eq_norm_sq, Circle.norm_coe]
  exact eq_inv_of_mul_eq_one_right h1

/-! ### 4. Continuous injective embedding `j : ℝ² →+ D` with Borel range -/

/-- The canonical embedding `j : ℝ² →+ D` given by `j ξ z = Circle.exp ⟪ξ, toR2 z⟫_ℝ`. -/
noncomputable def j : ℝ² →+ D where
  toFun ξ :=
    { toFun := fun z => Circle.exp ⟪ξ, toR2 z⟫_ℝ
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by simp [inner_add_right, Circle.exp_add] }
  map_zero' := by ext z; simp
  map_add' ξ η := by ext z; simp [inner_add_left, Circle.exp_add]

@[simp]
lemma j_apply (ξ : ℝ²) (z : EAlg) : j ξ z = Circle.exp ⟪ξ, toR2 z⟫_ℝ := rfl

lemma continuous_j : Continuous j := by
  rw [isInducing_coeFn_D.continuous_iff]
  refine continuous_pi fun z => ?_
  exact Circle.exp.continuous.comp (continuous_id.inner continuous_const)

lemma injective_j : Function.Injective j := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have h_all : ∀ z : EAlg, ∃ k : ℤ, ⟪ξ, toR2 z⟫_ℝ = k * (2 * Real.pi) := by
    intro z
    have hz : j ξ z = 1 := by simpa using congrArg (fun d : D => d z) hξ
    rw [j_apply, ← Circle.exp_zero, Circle.exp_eq_exp] at hz
    obtain ⟨k, hk⟩ := hz
    exact ⟨k, by linarith⟩
  have h_zero_of_rat : ∀ v : ℝ², (∀ q : ℚ, ∃ k : ℤ, (q : ℝ) * ⟪ξ, v⟫_ℝ = k * (2 * Real.pi)) →
      ⟪ξ, v⟫_ℝ = 0 := by
    intro v hv
    by_contra hne
    obtain ⟨k1, hk1⟩ := hv 1
    have hk1_ne : k1 ≠ 0 := by
      intro hk0; subst hk0; simp at hk1; exact hne hk1
    let q : ℚ := 1 / (2 * k1)
    obtain ⟨k2, hk2⟩ := hv q
    have hq_val : (q : ℝ) * ⟪ξ, v⟫_ℝ = Real.pi := by
      simp only [q, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast]
      simp only [Rat.cast_one, one_mul] at hk1
      rw [hk1]
      have hk1R : (k1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk1_ne
      field_simp [hk1R]
    rw [hq_val] at hk2
    have hk2_eq : (1 : ℝ) = 2 * k2 := by
      have h1 : (1 : ℝ) * Real.pi = (2 * (k2 : ℝ)) * Real.pi := by linarith
      exact mul_right_cancel₀ Real.pi_ne_zero h1
    have h12 : (1 : ℤ) = 2 * k2 := by exact_mod_cast hk2_eq
    omega
  have h0 : ξ 0 = 0 := by
    let e0 : ℝ² := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    have hinner : ⟪ξ, e0⟫_ℝ = ξ 0 := by
      simp [e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    rw [← hinner]
    apply h_zero_of_rat e0
    intro q
    obtain ⟨k, hk⟩ := h_all ⟨(q : ℂ), rat_mem_EAlg q⟩
    refine ⟨k, ?_⟩
    rw [← hk, toR2_rat]
    have : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(q : ℝ), 0] = (q : ℝ) • e0 := by
      ext i; fin_cases i <;> simp [e0]
    rw [this, inner_smul_right]
  have h1 : ξ 1 = 0 := by
    let e1 : ℝ² := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    have hinner : ⟪ξ, e1⟫_ℝ = ξ 1 := by
      simp [e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    rw [← hinner]
    apply h_zero_of_rat e1
    intro q
    obtain ⟨k, hk⟩ := h_all ⟨(q : ℂ) * Complex.I, EAlg.mul_mem (rat_mem_EAlg q) i_mem_EAlg⟩
    refine ⟨k, ?_⟩
    rw [← hk, toR2_rat_mul_I]
    have : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, (q : ℝ)] = (q : ℝ) • e1 := by
      ext i; fin_cases i <;> simp [e1]
    rw [this, inner_smul_right]
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The range of `j` in `D`. -/
def C_sub : Set D := Set.range j

lemma C_sub_eq_iUnion : C_sub = ⋃ n : ℕ, j '' Metric.closedBall (0 : ℝ²) n := by
  ext d
  simp only [C_sub, Set.mem_range, Set.mem_iUnion, Set.mem_image, Metric.mem_closedBall,
    dist_zero_right]
  constructor
  · rintro ⟨ξ, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖ξ‖
    exact ⟨n, ξ, hn, rfl⟩
  · rintro ⟨n, ξ, _, rfl⟩
    exact ⟨ξ, rfl⟩

lemma measurableSet_C_sub : MeasurableSet C_sub := by
  rw [C_sub_eq_iUnion]
  refine MeasurableSet.iUnion fun n => ?_
  exact ((isCompact_closedBall (0 : ℝ²) n).image continuous_j).isClosed.measurableSet

/-- Measurable inverse of `j`, equal to `j.symm` on `C_sub` and `0` outside. -/
noncomputable def j_inv (d : D) : ℝ² :=
  open Classical in if h : d ∈ C_sub then Classical.choose h else 0

lemma j_inv_j (ξ : ℝ²) : j_inv (j ξ) = ξ := by
  classical
  have h : j ξ ∈ C_sub := ⟨ξ, rfl⟩
  rw [j_inv, dite_eq_left h]
  exact injective_j (Classical.choose_spec h)

lemma j_j_inv {d : D} (hd : d ∈ C_sub) : j (j_inv d) = d := by
  classical
  rw [j_inv, dite_eq_left hd]
  exact Classical.choose_spec hd

lemma measurable_j_inv : Measurable j_inv := by
  classical
  refine measurable_of_isClosed fun F hF => ?_
  have himg : MeasurableSet (j '' F) := by
    have hF_eq : F = ⋃ n : ℕ, F ∩ Metric.closedBall (0 : ℝ²) n := by
      ext ξ
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hξ
        obtain ⟨n, hn⟩ := exists_nat_ge ‖ξ‖
        exact ⟨n, hξ, hn⟩
      · rintro ⟨_, hξ, _⟩; exact hξ
    rw [hF_eq, Set.image_iUnion]
    refine MeasurableSet.iUnion fun n => ?_
    have hc : IsCompact (F ∩ Metric.closedBall (0 : ℝ²) n) :=
      (isCompact_closedBall (0 : ℝ²) n).inter_left hF
    exact (hc.image continuous_j).isClosed.measurableSet
  have hpre : j_inv ⁻¹' F = if (0 : ℝ²) ∈ F then (j '' F) ∪ C_subᶜ else j '' F := by
    split_ifs with h0
    · ext d
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff]
      constructor
      · intro hd
        by_cases hc : d ∈ C_sub
        · left; exact ⟨j_inv d, hd, j_j_inv hc⟩
        · right; exact hc
      · rintro (⟨ξ, hξ, rfl⟩ | hc)
        · rwa [j_inv_j]
        · simpa [j_inv, dite_eq_right hc] using h0
    · ext d
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hd
        by_cases hc : d ∈ C_sub
        · exact ⟨j_inv d, hd, j_j_inv hc⟩
        · simp [j_inv, dite_eq_right hc] at hd
          exact absurd hd h0
      · rintro ⟨ξ, hξ, rfl⟩
        rwa [j_inv_j]
  rw [hpre]
  split_ifs
  · exact himg.union measurableSet_C_sub.compl
  · exact himg

lemma smul_j (u : KAlg) (ξ : ℝ²) : u • j ξ = j (rotKAlg u⁻¹ ξ) := by
  ext z
  simp only [smul_D_apply, j_apply]
  rw [← rotKAlg_toR2, rotKAlg_adjoint]

lemma smul_mem_C_sub {u : KAlg} {d : D} (hd : d ∈ C_sub) : u • d ∈ C_sub := by
  obtain ⟨ξ, rfl⟩ := hd
  rw [smul_j]
  exact ⟨rotKAlg u⁻¹ ξ, rfl⟩

/-! ### 5. Stone-Weierstrass and Haar orthogonality on `D` -/

theorem haar_integral_psi_ne_zero {z : EAlg} (hz : z ≠ 0) :
    ∫ d, ψ z d ∂(MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts D)) =
      0 := by
  let μ := MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts D)
  have hR2 : toR2 z ≠ 0 := by
    intro h0
    apply hz
    apply Subtype.ext
    have : ‖(z : ℂ)‖ = 0 := by rw [← norm_toR2 z, h0, norm_zero]
    exact norm_eq_zero.mp this
  let ξ : ℝ² := (1 / ‖toR2 z‖ ^ 2) • toR2 z
  let d₀ : D := j ξ
  have hd₀_val : ⟪ξ, toR2 z⟫_ℝ = 1 := by
    simp only [ξ, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    have hnorm : ‖toR2 z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hR2)
    field_simp [hnorm]
  have hd₀_ne : (d₀ z : ℂ) ≠ 1 := by
    simp only [d₀, j_apply, hd₀_val, Circle.coe_exp, Complex.ofReal_one, one_mul]
    intro h1
    have h2 : ∃ k : ℤ, (1 : ℝ) = k * (2 * Real.pi) := by
      have : Circle.exp 1 = Circle.exp 0 :=
        Circle.coe_injective (by simpa [Circle.coe_exp] using h1)
      rw [Circle.exp_eq_exp] at this
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by linarith⟩
    obtain ⟨k, hk⟩ := h2
    have hpi : 2 * Real.pi > 6 := by linarith [Real.pi_gt_three]
    rcases le_or_gt k 0 with hk0 | hk1
    · have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk0) (by positivity)
      linarith
    · have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith
  have hinv : ∫ d, ψ z d ∂μ = (d₀ z : ℂ) * ∫ d, ψ z d ∂μ := by
    calc ∫ d, ψ z d ∂μ
        = ∫ d, ψ z (d₀ * d) ∂μ := (integral_mul_left_eq_self (ψ z) d₀).symm
      _ = ∫ d, (d₀ z : ℂ) * ψ z d ∂μ := by
          simp only [ψ_apply, AddChar.mul_apply, Circle.coe_mul]
      _ = (d₀ z : ℂ) * ∫ d, ψ z d ∂μ := integral_const_mul _ _
  have hzero : (1 - (d₀ z : ℂ)) * ∫ d, ψ z d ∂μ = 0 := by
    rw [sub_mul, one_mul, ← hinv, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hd₀_ne.symm)

/-- The `StarSubalgebra` of `C(D, ℂ)` spanned by the coordinate characters `ψ z`. -/
noncomputable def psiStarSubalgebra : StarSubalgebra ℂ C(D, ℂ) where
  carrier := (Submodule.span ℂ (Set.range ψ) : Set C(D, ℂ))
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  one_mem' := Submodule.subset_span ⟨0, ψ_zero⟩
  mul_mem' := by
    intro f g hf hg
    induction hf using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨z, rfl⟩ := hu
      induction hg using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨w, rfl⟩ := hv
        rw [← ψ_add]
        exact Submodule.subset_span (Set.mem_range_self _)
      | zero => simp
      | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
      | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx
    | zero => simp
    | add x y _ _ ihx ihy => rw [add_mul]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihx
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, ψ_zero⟩)
  star_mem' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨z, rfl⟩ := hu
      rw [star_ψ]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => simp
    | add x y _ _ ihx ihy => rw [star_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [star_smul]; exact Submodule.smul_mem _ (star c) ihx

lemma psiStarSubalgebra_separatesPoints : psiStarSubalgebra.SeparatesPoints := by
  intro d₁ d₂ hne
  have hex : ∃ z : EAlg, d₁ z ≠ d₂ z := by
    by_contra hall
    push Not at hall
    exact hne (DFunLike.ext d₁ d₂ hall)
  obtain ⟨z, hz⟩ := hex
  refine ⟨ψ z, ?_, ?_⟩
  · exact ⟨ψ z, Submodule.subset_span (Set.mem_range_self z), rfl⟩
  · simpa [ψ_apply] using Circle.coe_injective.ne hz

lemma psiStarSubalgebra_topologicalClosure_eq_top :
    psiStarSubalgebra.topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    psiStarSubalgebra psiStarSubalgebra_separatesPoints

theorem measure_ext_psi (ν₁ ν₂ : Measure D) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ z : EAlg, ∫ d, ψ z d ∂ν₁ = ∫ d, ψ z d ∂ν₂) : ν₁ = ν₂ := by
  have hint_alg : ∀ f ∈ psiStarSubalgebra, ∫ d, f d ∂ν₁ = ∫ d, f d ∂ν₂ := by
    intro f hf
    have hf' : f ∈ Submodule.span ℂ (Set.range ψ) := hf
    clear hf
    induction hf' using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨z, rfl⟩ := hg
      exact h z
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have hg₁ : Integrable g₁ ν₁ := g₁.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hg₂ : Integrable g₂ ν₁ := g₂.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hg₁' : Integrable g₁ ν₂ := g₁.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hg₂' : Integrable g₂ ν₂ := g₂.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      simp only [ContinuousMap.coe_add, Pi.add_apply]
      rw [integral_add hg₁ hg₂, integral_add hg₁' hg₂', ih₁, ih₂]
    | smul c g _ ih =>
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, ih]
  have hint_cont : ∀ f : C(D, ℂ), ∫ d, f d ∂ν₁ = ∫ d, f d ∂ν₂ := by
    intro f
    have hf : f ∈ (psiStarSubalgebra.topologicalClosure : Set C(D, ℂ)) := by
      rw [psiStarSubalgebra_topologicalClosure_eq_top]
      trivial
    change f ∈ closure (psiStarSubalgebra : Set C(D, ℂ)) at hf
    have h_tendsto : ∀ (ν : Measure D) [IsFiniteMeasure ν],
        Continuous (fun g : C(D, ℂ) => ∫ d, g d ∂ν) := by
      intro ν _
      rw [Metric.continuous_iff]
      intro g ε hε
      let M : ℝ := (ν Set.univ).toReal + 1
      have hM : 0 < M := by positivity
      refine ⟨ε / M, div_pos hε hM, fun g' hg' => ?_⟩
      have hsub : Integrable (fun d => g' d - g d) ν :=
        (g'.continuous.sub g.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hg_int : Integrable g ν := g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hg'_int : Integrable g' ν := g'.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      rw [dist_eq_norm, ← integral_sub hg'_int hg_int]
      calc ‖∫ d, (g' d - g d) ∂ν‖
          ≤ ∫ d, ‖g' d - g d‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _, dist g' g ∂ν := by
            refine integral_mono hsub.norm (integrable_const _) fun d => ?_
            simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (g' - g) d
        _ = dist g' g * (ν Set.univ).toReal := by
            simp [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
        _ ≤ dist g' g * M := by
            have hle : (ν Set.univ).toReal ≤ M := by simp [M]
            exact mul_le_mul_of_nonneg_left hle dist_nonneg
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hg' hM
        _ = ε := div_mul_cancel₀ ε hM.ne'
    have h_eq : ∀ g ∈ closure (psiStarSubalgebra : Set C(D, ℂ)),
        ∫ d, g d ∂ν₁ = ∫ d, g d ∂ν₂ :=
      isClosed_eq (h_tendsto ν₁) (h_tendsto ν₂) |>.closure_subset_iff.mpr hint_alg
    exact h_eq f hf
  have hint_real : ∀ g : C(D, ℝ), ∫ d, g d ∂ν₁ = ∫ d, g d ∂ν₂ := by
    intro g
    let gC : C(D, ℂ) := ⟨fun d => (g d : ℂ), continuous_ofReal.comp g.continuous⟩
    have hC := congrArg Complex.re (hint_cont gC)
    have hre : ∀ (ν : Measure D) [IsFiniteMeasure ν],
        (∫ d, gC d ∂ν).re = ∫ d, g d ∂ν := by
      intro ν _
      have hg_int : Integrable gC ν := gC.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      simpa [gC] using (Complex.reCLM.integral_comp_comm hg_int).symm
    rwa [hre ν₁, hre ν₂] at hC
  refine Measure.ext_of_generateFrom_of_iUnion {s : Set D | IsClosed s} (fun _ => Set.univ)
    borel_eq_generateFrom_isClosed isPiSystem_isClosed (Set.iUnion_const Set.univ)
    (fun _ => isClosed_univ) (fun _ => measure_ne_top ν₁ _) fun F hF => ?_
  by_cases hFne : F.Nonempty
  · let m : MetricSpace D := TopologicalSpace.metrizableSpaceMetric D
    let infD : D → ℝ := fun d => @Metric.infDist D m.toPseudoMetricSpace d F
    have hcont_infD : Continuous infD := @Metric.continuous_infDist_pt D m.toPseudoMetricSpace F
    let fn : ℕ → C(D, ℝ) := fun n =>
      ⟨fun d => max 0 (1 - (n : ℝ) * infD d),
        continuous_const.max (continuous_const.sub (continuous_const.mul hcont_infD))⟩
    have hbound : ∀ n, ∀ᵐ d ∂ν₁, ‖fn n d‖ ≤ (1 : ℝ) := by
      intro n
      refine ae_of_all _ fun d => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact neg_one_lt_zero.le.trans (le_max_left 0 _)
      · apply max_le zero_le_one
        have hnn : 0 ≤ (n : ℝ) * infD d :=
          mul_nonneg (Nat.cast_nonneg n) (@Metric.infDist_nonneg D m.toPseudoMetricSpace F d)
        linarith
    have hbound2 : ∀ n, ∀ᵐ d ∂ν₂, ‖fn n d‖ ≤ (1 : ℝ) := by
      intro n
      refine ae_of_all _ fun d => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact neg_one_lt_zero.le.trans (le_max_left 0 _)
      · apply max_le zero_le_one
        have hnn : 0 ≤ (n : ℝ) * infD d :=
          mul_nonneg (Nat.cast_nonneg n) (@Metric.infDist_nonneg D m.toPseudoMetricSpace F d)
        linarith
    have hlim : ∀ d, Tendsto (fun n => fn n d) atTop (nhds (F.indicator 1 d)) := by
      intro d
      by_cases hd : d ∈ F
      · have hinf : infD d = 0 := @Metric.infDist_zero_of_mem D m.toPseudoMetricSpace F d hd
        simp only [fn, ContinuousMap.coe_mk, hinf, mul_zero, sub_zero, max_eq_right zero_le_one,
          Set.indicator_of_mem hd, Pi.one_apply]
        exact tendsto_const_nhds
      · have hF_m : @IsClosed D m.toUniformSpace.toTopologicalSpace F := hF
        have hpos : 0 < infD d := (hF_m.notMem_iff_infDist_pos hFne).mp hd
        simp only [Set.indicator_of_notMem hd]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / infD d)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hle : 1 ≤ (n : ℝ) * infD d := by
          have hn' : (1 / infD d) < n := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
          exact (div_lt_iff₀ hpos).mp hn' |>.le
        simp [fn, max_eq_left (sub_nonpos.mpr hle)]
    have ht1 : Tendsto (fun n => ∫ d, fn n d ∂ν₁) atTop (nhds (∫ d, F.indicator 1 d ∂ν₁)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (fn n).continuous.aestronglyMeasurable) (integrable_const 1) hbound
        (ae_of_all _ hlim)
    have ht2 : Tendsto (fun n => ∫ d, fn n d ∂ν₂) atTop (nhds (∫ d, F.indicator 1 d ∂ν₂)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (fn n).continuous.aestronglyMeasurable) (integrable_const 1) hbound2
        (ae_of_all _ hlim)
    have heq_fn : (fun n => ∫ d, fn n d ∂ν₁) = (fun n => ∫ d, fn n d ∂ν₂) :=
      funext fun n => hint_real (fn n)
    rw [heq_fn] at ht1
    have hind : ∫ d, F.indicator 1 d ∂ν₁ = ∫ d, F.indicator 1 d ∂ν₂ := tendsto_nhds_unique ht1 ht2
    simp only [integral_indicator hF.measurableSet, Pi.one_apply, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def] at hind
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁ _) (measure_ne_top ν₂ _)).mp hind
  · rw [Set.not_nonempty_iff_eq_empty.mp hFne]
    simp

end Erdos706.Ws38
