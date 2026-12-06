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
# Measurable center without moment assumptions (Lemma 2.7)

This file formalizes Lemma 2.7 from Howe et al. (2026, https://hexagonmath.org/2611.00779): for any Borel probability measure
$\lambda$ on $\mathbb{R}^2$, the objective
$$J_\lambda(s) = \int_{\mathbb{R}^2} \left(\sqrt{1 + \|s - t\|^2} - \sqrt{1 + \|t\|^2}\right)
\, d\lambda(t)$$
is well-defined without moment assumptions, continuous, strictly convex, and coercive, hence
admits a unique global minimizer `center λ : R2`. Moreover, `center` is equivariant under
translations and orthogonal transformations, and measurable with respect to the Borel
$\sigma$-algebra on `ProbabilityMeasure R2`.
-/


@[expose] public section

open Filter MeasureTheory TopologicalSpace
open scoped Topology EuclideanGeometry RealInnerProductSpace

namespace Erdos706.Ws38

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- The smoothed norm function $g(u) = \sqrt{1 + \|u\|^2}$. -/
noncomputable def g (u : R2) : ℝ := Real.sqrt (1 + ‖u‖ ^ 2)

lemma g_pos (u : R2) : 0 < g u := by
  unfold g
  positivity

lemma one_le_g (u : R2) : 1 ≤ g u := by
  unfold g
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u‖])

lemma norm_le_g (u : R2) : ‖u‖ ≤ g u := by
  unfold g
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma g_sq (u : R2) : g u ^ 2 = 1 + ‖u‖ ^ 2 := by
  unfold g
  exact Real.sq_sqrt (by positivity)

lemma g_neg (u : R2) : g (-u) = g u := by
  simp [g, norm_neg]

/-- $g$ is $1$-Lipschitz: $|g(u) - g(v)| \le \|u - v\|$. -/
lemma abs_g_sub_g_le (u v : R2) : |g u - g v| ≤ ‖u - v‖ := by
  have hpos : 0 < g u + g v := add_pos (g_pos u) (g_pos v)
  have hle : g u + g v ≥ ‖u‖ + ‖v‖ := add_le_add (norm_le_g u) (norm_le_g v)
  have hsq : |g u - g v| * (g u + g v) = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
    rw [← abs_of_pos hpos, ← abs_mul]
    have hnn : 0 ≤ ‖u‖ + ‖v‖ := add_nonneg (norm_nonneg u) (norm_nonneg v)
    rw [← abs_of_nonneg hnn, ← abs_mul]
    congr 1
    nlinarith [g_sq u, g_sq v]
  have hbound : |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) ≤ ‖u - v‖ * (g u + g v) := by
    calc |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖)
        ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
          gcongr
          exact abs_norm_sub_norm_le u v
      _ ≤ ‖u - v‖ * (g u + g v) := by gcongr
  rw [← hsq] at hbound
  exact le_of_mul_le_mul_right hbound hpos

lemma g_lipschitz : LipschitzWith 1 g := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simpa [Real.dist_eq, dist_eq_norm] using abs_g_sub_g_le u v

lemma continuous_g : Continuous g := g_lipschitz.continuous

/-- Strict convexity of $g(u) = \sqrt{1 + \|u\|^2}$ on $\mathbb{R}^2$. -/
lemma strictConvexOn_g : StrictConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ huv a b ha hb hab
  have hcs : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 ≥ 0 := by
    have h := abs_real_inner_le_norm u v
    have h2 : |⟪u, v⟫| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at h2
    linarith
  have hdiff_pos : 0 < ‖u - v‖ ^ 2 := by
    rw [sq_pos_iff]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv)
  have hnorm_sub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 :=
    norm_sub_sq_real u v
  have hinner_lt : 1 + ⟪u, v⟫ < g u * g v := by
    have hsq_lt : (1 + ⟪u, v⟫) ^ 2 < (g u * g v) ^ 2 := by
      rw [mul_pow, g_sq u, g_sq v]
      linarith
    have hguv : 0 < g u * g v := mul_pos (g_pos u) (g_pos v)
    nlinarith [sq_nonneg (g u * g v - (1 + ⟪u, v⟫))]
  have hcomb_sq : ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 + 2 * a * b * ⟪u, v⟫ := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  have hstrict_sq : g (a • u + b • v) ^ 2 < (a * g u + b * g v) ^ 2 := by
    rw [g_sq, hcomb_sq]
    have h1 : (a * g u + b * g v) ^ 2 =
        a ^ 2 * (1 + ‖u‖ ^ 2) + b ^ 2 * (1 + ‖v‖ ^ 2) + 2 * a * b * (g u * g v) := by
      have hu := g_sq u
      have hv := g_sq v
      nlinarith
    have h2 : a ^ 2 + b ^ 2 - 1 = -(2 * a * b) := by nlinarith
    have hdiff : (a * g u + b * g v) ^ 2 -
        (1 + (a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 + 2 * a * b * ⟪u, v⟫)) =
        2 * a * b * (g u * g v - (1 + ⟪u, v⟫)) := by
      rw [h1]
      linear_combination h2
    have hpos_sub : 0 < g u * g v - (1 + ⟪u, v⟫) := sub_pos.mpr hinner_lt
    have hpos_rhs : 0 < 2 * a * b * (g u * g v - (1 + ⟪u, v⟫)) :=
      mul_pos (mul_pos (mul_pos two_pos ha) hb) hpos_sub
    linarith
  have hpos_lhs : 0 < a * g u + b * g v :=
    add_pos (mul_pos ha (g_pos u)) (mul_pos hb (g_pos v))
  simp only [smul_eq_mul]
  nlinarith [g_pos (a • u + b • v)]

/-- The center objective $J_\mu(s) = \int (g(s - t) - g(t)) \, d\mu(t)$. -/
noncomputable def J (μ : ProbabilityMeasure R2) (s : R2) : ℝ :=
  ∫ t, (Real.sqrt (1 + ‖s - t‖ ^ 2) - Real.sqrt (1 + ‖t‖ ^ 2)) ∂(μ : Measure R2)

lemma J_eq_g (μ : ProbabilityMeasure R2) (s : R2) :
    J μ s = ∫ t, (g (s - t) - g t) ∂(μ : Measure R2) := rfl

lemma abs_g_sub_le_norm (s t : R2) : |g (s - t) - g t| ≤ ‖s‖ := by
  calc |g (s - t) - g t|
      = |g (s - t) - g (-t)| := by rw [g_neg]
    _ ≤ ‖(s - t) - (-t)‖ := abs_g_sub_g_le (s - t) (-t)
    _ = ‖s‖ := by simp

lemma continuous_J_integrand (s : R2) : Continuous (fun t : R2 ↦ g (s - t) - g t) :=
  (continuous_g.comp (continuous_const.sub continuous_id)).sub continuous_g

lemma integrable_J (μ : ProbabilityMeasure R2) (s : R2) :
    Integrable (fun t : R2 ↦ g (s - t) - g t) (μ : Measure R2) := by
  refine Integrable.of_bound (continuous_J_integrand s).aestronglyMeasurable ‖s‖ ?_
  filter_upwards with t
  simpa [Real.norm_eq_abs] using abs_g_sub_le_norm s t

lemma J_lipschitz (μ : ProbabilityMeasure R2) : LipschitzWith 1 (J μ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s₁ s₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, J_eq_g]
  rw [← integral_sub (integrable_J μ s₁) (integrable_J μ s₂)]
  have hle : ∀ t : R2, ‖(g (s₁ - t) - g t) - (g (s₂ - t) - g t)‖ ≤ ‖s₁ - s₂‖ := by
    intro t
    have hsub : (g (s₁ - t) - g t) - (g (s₂ - t) - g t) = g (s₁ - t) - g (s₂ - t) := by ring
    rw [hsub, Real.norm_eq_abs]
    calc |g (s₁ - t) - g (s₂ - t)|
        ≤ ‖(s₁ - t) - (s₂ - t)‖ := abs_g_sub_g_le (s₁ - t) (s₂ - t)
      _ = ‖s₁ - s₂‖ := by simp
  calc |∫ t, ((g (s₁ - t) - g t) - (g (s₂ - t) - g t)) ∂(μ : Measure R2)|
      ≤ ‖s₁ - s₂‖ * (μ : Measure R2).real Set.univ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_of_norm_le_const (μ := (μ : Measure R2)) (ae_of_all _ hle)
    _ = ‖s₁ - s₂‖ := by simp

lemma continuous_J (μ : ProbabilityMeasure R2) : Continuous (J μ) :=
  (J_lipschitz μ).continuous

lemma J_zero (μ : ProbabilityMeasure R2) : J μ 0 = 0 := by
  simp [J]

/-- Strict convexity of $J_\mu$ on $\mathbb{R}^2$. -/
lemma strictConvexOn_J (μ : ProbabilityMeasure R2) : StrictConvexOn ℝ Set.univ (J μ) := by
  refine ⟨convex_univ, ?_⟩
  intro s₁ _ s₂ _ hs a b ha hb hab
  let h : R2 → ℝ := fun t ↦
    a * (g (s₁ - t) - g t) + b * (g (s₂ - t) - g t) - (g (a • s₁ + b • s₂ - t) - g t)
  have h_pos : ∀ t : R2, 0 < h t := by
    intro t
    have hne : s₁ - t ≠ s₂ - t := fun heq ↦ hs (sub_left_inj.mp heq)
    have hcomb : a • (s₁ - t) + b • (s₂ - t) = a • s₁ + b • s₂ - t := by
      calc a • (s₁ - t) + b • (s₂ - t)
          = a • s₁ + b • s₂ - (a + b) • t := by module
        _ = a • s₁ + b • s₂ - t := by rw [hab, one_smul]
    have hlt := strictConvexOn_g.2 (Set.mem_univ (s₁ - t)) (Set.mem_univ (s₂ - t)) hne ha hb hab
    rw [hcomb] at hlt
    simp only [smul_eq_mul] at hlt
    have hgt : a * g t + b * g t = g t := by rw [← add_mul, hab, one_mul]
    dsimp only [h]
    linarith
  have hint_h : Integrable h (μ : Measure R2) :=
    ((integrable_J μ s₁).const_mul a).add ((integrable_J μ s₂).const_mul b) |>.sub
      (integrable_J μ (a • s₁ + b • s₂))
  have hsupp : Function.support h = Set.univ := by
    ext t
    simp [(h_pos t).ne']
  have hint_pos : 0 < ∫ t, h t ∂(μ : Measure R2) := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t ↦ (h_pos t).le) hint_h, hsupp]
    simp
  have hint_eq : ∫ t, h t ∂(μ : Measure R2) =
      a * J μ s₁ + b * J μ s₂ - J μ (a • s₁ + b • s₂) := by
    have hs1 := integral_sub
      (((integrable_J μ s₁).const_mul a).add ((integrable_J μ s₂).const_mul b))
      (integrable_J μ (a • s₁ + b • s₂))
    have hs2 := integral_add ((integrable_J μ s₁).const_mul a) ((integrable_J μ s₂).const_mul b)
    have hm1 := integral_const_mul a (fun t ↦ g (s₁ - t) - g t) (μ := (μ : Measure R2))
    have hm2 := integral_const_mul b (fun t ↦ g (s₂ - t) - g t) (μ := (μ : Measure R2))
    dsimp only [h] at hs1 ⊢
    dsimp only [Pi.add_apply] at hs1
    simp only [J_eq_g]
    linarith
  simp only [smul_eq_mul]
  linarith

/-- Coercivity of $J_\mu$: $J_\mu(s) \to +\infty$ as $\|s\| \to \infty$. -/
lemma tendsto_J_cocompact (μ : ProbabilityMeasure R2) :
    Tendsto (J μ) (cocompact R2) atTop := by
  have htend : Tendsto (fun n : ℕ ↦ (μ : Measure R2) (Metric.closedBall (0 : R2) n))
      atTop (nhds ((μ : Measure R2) Set.univ)) := by
    rw [← Metric.iUnion_closedBall_nat (0 : R2)]
    exact tendsto_measure_iUnion_atTop (fun m n hmn ↦
      Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
  have hmem : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ENNReal) < (μ : Measure R2) (Metric.closedBall (0 : R2) n) := by
    have hlt : (1 / 2 : ENNReal) < (μ : Measure R2) Set.univ := by simp
    exact htend.eventually (lt_mem_nhds hlt)
  obtain ⟨N, hN⟩ := hmem.exists
  let B : Set R2 := Metric.closedBall (0 : R2) N
  let p : ℝ := (μ : Measure R2).real B
  have hp_gt : 1 / 2 < p := by
    have hne : (μ : Measure R2) B ≠ ⊤ := measure_ne_top _ _
    have hlt : ((1 / 2 : ENNReal).toReal) < ((μ : Measure R2) B).toReal :=
      (ENNReal.toReal_lt_toReal (by simp) hne).mpr hN
    have hhalf : ((1 / 2 : ENNReal).toReal) = 1 / 2 := by norm_num
    rw [hhalf] at hlt
    exact hlt
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hbound : ∀ s : R2,
      (2 * p - 1) * ‖s‖ - p * ((N : ℝ) + Real.sqrt (1 + (N : ℝ) ^ 2)) ≤ J μ s := by
    intro s
    rw [J_eq_g, ← integral_add_compl hB_meas (integrable_J μ s)]
    have h1 : p * (‖s‖ - (N : ℝ) - Real.sqrt (1 + (N : ℝ) ^ 2)) ≤
        ∫ t in B, (g (s - t) - g t) ∂(μ : Measure R2) := by
      have hconst : ∫ _ in B, (‖s‖ - (N : ℝ) - Real.sqrt (1 + (N : ℝ) ^ 2)) ∂(μ : Measure R2) =
          p * (‖s‖ - (N : ℝ) - Real.sqrt (1 + (N : ℝ) ^ 2)) := by
        simp [p, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const) (integrable_J μ s).integrableOn hB_meas ?_
      intro t ht
      have htn : ‖t‖ ≤ (N : ℝ) := by simpa [B, Metric.mem_closedBall, dist_zero_right] using ht
      have hgt : g t ≤ Real.sqrt (1 + (N : ℝ) ^ 2) := by
        unfold g
        exact Real.sqrt_le_sqrt (by gcongr)
      have hgst : ‖s‖ - (N : ℝ) ≤ g (s - t) := by
        calc ‖s‖ - (N : ℝ)
            ≤ ‖s‖ - ‖t‖ := by linarith
          _ ≤ ‖s - t‖ := norm_sub_norm_le s t
          _ ≤ g (s - t) := norm_le_g (s - t)
      linarith
    have h2 : (1 - p) * (-‖s‖) ≤ ∫ t in Bᶜ, (g (s - t) - g t) ∂(μ : Measure R2) := by
      have hBc_real : (μ : Measure R2).real Bᶜ = 1 - p := by
        rw [measureReal_compl hB_meas]
        simp [p]
      have hconst : ∫ _ in Bᶜ, (-‖s‖) ∂(μ : Measure R2) = (1 - p) * (-‖s‖) := by
        simp [hBc_real, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const) (integrable_J μ s).integrableOn
        hB_meas.compl ?_
      intro t _
      have := (abs_le.mp (abs_g_sub_le_norm s t)).1
      linarith
    linarith
  have hlin : Tendsto (fun s : R2 ↦ (2 * p - 1) * ‖s‖ +
      (-p * ((N : ℝ) + Real.sqrt (1 + (N : ℝ) ^ 2)))) (cocompact R2) atTop := by
    have h2p : 0 < 2 * p - 1 := by linarith
    exact (tendsto_norm_cocompact_atTop.const_mul_atTop h2p).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun s ↦ ?_) hlin
  linarith [hbound s]

/-- Existence and uniqueness of the global minimizer of $J_\mu$. -/
lemma existsUnique_isMin_J (μ : ProbabilityMeasure R2) :
    ∃! s₀ : R2, ∀ s : R2, J μ s₀ ≤ J μ s := by
  have hev : {s : R2 | J μ 0 < J μ s} ∈ cocompact R2 :=
    (tendsto_J_cocompact μ).eventually_gt_atTop (J μ 0)
  rw [← Metric.cobounded_eq_cocompact] at hev
  have hbdd : Bornology.IsBounded ({s : R2 | J μ 0 < J μ s}ᶜ) :=
    Bornology.isBounded_compl_iff.mpr hev
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  let R := max C 0
  let K : Set R2 := Metric.closedBall (0 : R2) R
  have hK_compact : IsCompact K := isCompact_closedBall 0 R
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (le_max_right C 0)⟩
  obtain ⟨s₀, _, hs₀⟩ := hK_compact.exists_isMinOn hK_ne (continuous_J μ).continuousOn
  have hs₀_all : ∀ s : R2, J μ s₀ ≤ J μ s := by
    intro s
    by_cases hs : s ∈ K
    · exact hs₀ hs
    · have hgt : R < dist s 0 := by simpa [K, Metric.mem_closedBall, not_le] using hs
      have hgtC : C < dist s 0 := lt_of_le_of_lt (le_max_left C 0) hgt
      have hnotC : s ∉ Metric.closedBall (0 : R2) C := by
        simpa [Metric.mem_closedBall, not_le] using hgtC
      have h0K : (0 : R2) ∈ K := Metric.mem_closedBall_self (le_max_right C 0)
      have hlt0 : J μ 0 < J μ s := by
        by_contra hle
        exact hnotC (hC (by simpa using hle))
      exact le_trans (hs₀ h0K) hlt0.le
  refine ⟨s₀, hs₀_all, ?_⟩
  intro s₁ hs₁
  by_contra hne
  have hmid : J μ ((1 / 2 : ℝ) • s₁ + (1 / 2 : ℝ) • s₀) <
      (1 / 2 : ℝ) * J μ s₁ + (1 / 2 : ℝ) * J μ s₀ :=
    (strictConvexOn_J μ).2 (Set.mem_univ s₁) (Set.mem_univ s₀) hne
      (by norm_num) (by norm_num) (by norm_num)
  have hle1 := hs₁ ((1 / 2 : ℝ) • s₁ + (1 / 2 : ℝ) • s₀)
  have heq : J μ s₁ = J μ s₀ := le_antisymm (hs₁ s₀) (hs₀_all s₁)
  linarith

/-- The unique global minimizer of $J_\mu$. -/
noncomputable def center (μ : ProbabilityMeasure R2) : R2 :=
  Classical.choose (existsUnique_isMin_J μ)

lemma center_isMin (μ : ProbabilityMeasure R2) (s : R2) : J μ (center μ) ≤ J μ s :=
  (Classical.choose_spec (existsUnique_isMin_J μ)).1 s

lemma center_eq_of_isMin (μ : ProbabilityMeasure R2) {s₀ : R2}
    (h : ∀ s : R2, J μ s₀ ≤ J μ s) : center μ = s₀ :=
  ((Classical.choose_spec (existsUnique_isMin_J μ)).2 s₀ h).symm

/-- Translation equivariance of `center`. -/
lemma center_map_add (μ : ProbabilityMeasure R2) (a : R2) :
    center (μ.map (fun t : R2 ↦ t + a)) =
      center μ + a := by
  let f : R2 → R2 := fun t ↦ t + a
  have hf_meas : Measurable f := (continuous_id.add (continuous_const (y := a))).measurable
  let μ' := μ.map f
  have hJ : ∀ s : R2, J μ' s = J μ (s - a) - J μ (-a) := by
    intro s
    simp only [J_eq_g, μ', ProbabilityMeasure.toMeasure_map]
    rw [integral_map hf_meas.aemeasurable (continuous_J_integrand s).aestronglyMeasurable]
    have heq : (fun t : R2 ↦ g (s - f t) - g (f t)) =
        (fun t : R2 ↦ (g ((s - a) - t) - g t) - (g ((-a) - t) - g t)) := by
      ext t
      have h1 : s - (t + a) = (s - a) - t := by abel
      have h2 : g (t + a) = g ((-a) - t) := by
        rw [← g_neg (t + a)]
        congr 1
        abel
      dsimp only [f]
      rw [h1, h2]
      ring
    rw [heq, integral_sub (integrable_J μ (s - a)) (integrable_J μ (-a))]
  refine center_eq_of_isMin μ' ?_
  intro s
  rw [hJ (center μ + a), hJ s, add_sub_cancel_right]
  linarith [center_isMin μ (s - a)]

/-- Orthogonal equivariance of `center`. -/
lemma center_map_linearIsometryEquiv (μ : ProbabilityMeasure R2) (U : R2 ≃ₗᵢ[ℝ] R2) :
    center (μ.map U) = U (center μ) := by
  let μ' := μ.map U
  have hJ : ∀ s : R2, J μ' (U s) = J μ s := by
    intro s
    simp only [J_eq_g, μ', ProbabilityMeasure.toMeasure_map]
    rw [integral_map U.continuous.measurable.aemeasurable
      (continuous_J_integrand (U s)).aestronglyMeasurable]
    congr 1
    ext t
    have h1 : g (U s - U t) = g (s - t) := by
      rw [← map_sub U s t, g, g, U.norm_map]
    have h2 : g (U t) = g t := by
      rw [g, g, U.norm_map]
    rw [h1, h2]
  refine center_eq_of_isMin μ' ?_
  intro s'
  have hs' : s' = U (U.symm s') := (U.apply_symm_apply s').symm
  rw [hs', hJ (center μ), hJ (U.symm s')]
  exact center_isMin μ (U.symm s')

/-- For fixed $s \in \mathbb{R}^2$, $\mu \mapsto J_\mu(s)$ is measurable on
`ProbabilityMeasure R2`. -/
lemma measurable_J_apply (s : R2) : Measurable (fun μ : ProbabilityMeasure R2 ↦ J μ s) := by
  let f : R2 → ℝ := fun t ↦ g (s - t) - g t
  have hf_nonneg : ∀ t : R2, 0 ≤ f t + ‖s‖ := by
    intro t
    have := (abs_le.mp (abs_g_sub_le_norm s t)).1
    linarith
  have heq : ∀ μ : ProbabilityMeasure R2,
      J μ s = (∫⁻ t, ENNReal.ofReal (f t + ‖s‖) ∂(μ : Measure R2)).toReal - ‖s‖ := by
    intro μ
    have hint1 : Integrable (fun t ↦ f t + ‖s‖) (μ : Measure R2) :=
      (integrable_J μ s).add (integrable_const ‖s‖)
    have hadd : ∫ t, (f t + ‖s‖) ∂(μ : Measure R2) = J μ s + ‖s‖ := by
      rw [integral_add (integrable_J μ s) (integrable_const ‖s‖)]
      simp [J_eq_g]
    have hlint : ∫ t, (f t + ‖s‖) ∂(μ : Measure R2) =
        (∫⁻ t, ENNReal.ofReal (f t + ‖s‖) ∂(μ : Measure R2)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg) hint1.aestronglyMeasurable
    linarith
  simp_rw [heq]
  have hcoe : Measurable (fun μ : ProbabilityMeasure R2 ↦ (μ : Measure R2)) :=
    measurable_subtype_coe
  have hfun : Measurable (fun t : R2 ↦ ENNReal.ofReal (f t + ‖s‖)) :=
    ENNReal.measurable_ofReal.comp ((continuous_J_integrand s).measurable.add_const ‖s‖)
  exact ((Measure.measurable_lintegral hfun).comp hcoe).ennreal_toReal.sub_const ‖s‖

/-- Measurability of `center : ProbabilityMeasure R2 → R2`. -/
lemma measurable_center : Measurable (center : ProbabilityMeasure R2 → R2) := by
  classical
  let d : ℕ → R2 := TopologicalSpace.denseSeq R2
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq R2
  let infJ : ProbabilityMeasure R2 → ℝ := fun μ ↦ ⨅ n : ℕ, J μ (d n)
  have hinf_eq : ∀ μ : ProbabilityMeasure R2, infJ μ = J μ (center μ) := by
    intro μ
    have hbdd : BddBelow (Set.range (fun n ↦ J μ (d n))) :=
      ⟨J μ (center μ), by rintro _ ⟨n, rfl⟩; exact center_isMin μ (d n)⟩
    refine le_antisymm ?_ (le_ciInf fun n ↦ center_isMin μ (d n))
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := (hd.exists_dist_lt (center μ) hε)
    have hlip := (J_lipschitz μ).dist_le_mul (d n) (center μ)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    have hle : infJ μ ≤ J μ (d n) := ciInf_le hbdd n
    have hlt : J μ (d n) < J μ (center μ) + ε := by
      rw [dist_comm] at hn
      linarith [(abs_lt.mp (lt_of_le_of_lt hlip hn)).2]
    linarith
  have hmeas_inf : Measurable infJ := Measurable.iInf (fun n ↦ measurable_J_apply (d n))
  have hex : ∀ (k : ℕ) (μ : ProbabilityMeasure R2),
      ∃ n : ℕ, J μ (d n) < infJ μ + 1 / ((k : ℝ) + 1) := by
    intro k μ
    have hlt : infJ μ < infJ μ + 1 / ((k : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    exact exists_lt_of_ciInf_lt hlt
  let idx : ℕ → ProbabilityMeasure R2 → ℕ := fun k μ ↦ Nat.find (hex k μ)
  have hmeas_idx : ∀ k : ℕ, Measurable (idx k) := by
    intro k
    refine measurable_to_nat fun ν ↦ ?_
    let m := idx k ν
    have heq : idx k ⁻¹' {m} =
        {μ | J μ (d m) < infJ μ + 1 / ((k : ℝ) + 1)} ∩
          ⋂ j ∈ Finset.range m, {μ | ¬ (J μ (d j) < infJ μ + 1 / ((k : ℝ) + 1))} := by
      ext μ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range]
      exact Nat.find_eq_iff (hex k μ)
    rw [heq]
    refine (measurableSet_lt (measurable_J_apply (d m)) (hmeas_inf.add_const _)).inter ?_
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (measurableSet_lt (measurable_J_apply (d j)) (hmeas_inf.add_const _)).compl
  let approx : ℕ → ProbabilityMeasure R2 → R2 := fun k μ ↦ d (idx k μ)
  have hmeas_approx : ∀ k : ℕ, Measurable (approx k) :=
    fun k ↦ Measurable.of_discrete.comp (hmeas_idx k)
  have htend : ∀ μ : ProbabilityMeasure R2,
      Tendsto (fun k ↦ approx k μ) atTop (nhds (center μ)) := by
    intro μ
    have hev : {s : R2 | J μ (center μ) + 1 < J μ s} ∈ cocompact R2 :=
      (tendsto_J_cocompact μ).eventually_gt_atTop (J μ (center μ) + 1)
    rw [← Metric.cobounded_eq_cocompact] at hev
    have hbdd : Bornology.IsBounded ({s : R2 | J μ (center μ) + 1 < J μ s}ᶜ) :=
      Bornology.isBounded_compl_iff.mpr hev
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
    let K : Set R2 := {s : R2 | J μ s ≤ J μ (center μ) + 1}
    have hK_sub : K ⊆ Metric.closedBall (0 : R2) (max C 0) := by
      intro s hs
      by_contra hnot
      have hgt : max C 0 < dist s 0 := by simpa [Metric.mem_closedBall, not_le] using hnot
      have hgtC : C < dist s 0 := lt_of_le_of_lt (le_max_left C 0) hgt
      have hnotC : s ∉ Metric.closedBall (0 : R2) C := by
        simpa [Metric.mem_closedBall, not_le] using hgtC
      have hs' : s ∈ ({s : R2 | J μ (center μ) + 1 < J μ s}ᶜ) := by
        simpa [K, not_lt] using hs
      exact hnotC (hC hs')
    have hK_closed : IsClosed K :=
      isClosed_le (continuous_J μ) continuous_const
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : R2) (max C 0)).of_isClosed_subset hK_closed hK_sub
    have happrox_mem : ∀ k : ℕ, approx k μ ∈ K := by
      intro k
      have hspec := Nat.find_spec (hex k μ)
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      change J μ (approx k μ) ≤ J μ (center μ) + 1
      dsimp only [approx, idx]
      linarith [hinf_eq μ]
    by_contra hnot_tend
    rw [Metric.tendsto_atTop] at hnot_tend
    push Not at hnot_tend
    obtain ⟨ε, hε, hfreq⟩ := hnot_tend
    let φ : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ k ↦ (hfreq (k + 1)).choose)
    have hφ_mono : StrictMono φ :=
      strictMono_nat_of_lt_succ fun n ↦ (hfreq (φ n + 1)).choose_spec.1
    have hφ_dist : ∀ j : ℕ, ε ≤ dist (approx (φ j) μ) (center μ) := by
      intro j
      cases j with
      | zero => exact (hfreq 0).choose_spec.2
      | succ n => exact (hfreq (φ n + 1)).choose_spec.2
    obtain ⟨x, hxK, ψ, hψ_mono, hψ_tend⟩ := hK_compact.tendsto_subseq (fun j ↦ happrox_mem (φ j))
    have hdist_x : ε ≤ dist x (center μ) := by
      have hle : ∀ j : ℕ, ε ≤ dist (approx (φ (ψ j)) μ) (center μ) := fun j ↦ hφ_dist (ψ j)
      exact ge_of_tendsto (hψ_tend.dist tendsto_const_nhds) (Eventually.of_forall hle)
    have hx_ne : x ≠ center μ := by
      intro heq
      rw [heq, dist_self] at hdist_x
      linarith
    have hJ_tend : Tendsto (fun j ↦ J μ (approx (φ (ψ j)) μ)) atTop (nhds (J μ x)) :=
      (continuous_J μ).continuousAt.tendsto.comp hψ_tend
    have hJ_le : ∀ j : ℕ,
        J μ (approx (φ (ψ j)) μ) ≤ J μ (center μ) + 1 / ((Nat.cast (φ (ψ j)) : ℝ) + 1) := by
      intro j
      have hspec := Nat.find_spec (hex (φ (ψ j)) μ)
      linarith [hinf_eq μ]
    have hinv_tend : Tendsto (fun j : ℕ ↦ J μ (center μ) + 1 / ((Nat.cast (φ (ψ j)) : ℝ) + 1))
        atTop (nhds (J μ (center μ))) := by
      have hmono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
      have hnat : Tendsto (fun j : ℕ ↦ ((Nat.cast (φ (ψ j)) : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop).atTop_add tendsto_const_nhds
      have h := tendsto_const_nhds (x := J μ (center μ)) |>.add
        (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hnat)
      simpa using h
    have hJx_le : J μ x ≤ J μ (center μ) :=
      le_of_tendsto_of_tendsto hJ_tend hinv_tend (Eventually.of_forall hJ_le)
    have hx_min : ∀ s : R2, J μ x ≤ J μ s := fun s ↦ le_trans hJx_le (center_isMin μ s)
    exact hx_ne (center_eq_of_isMin μ hx_min).symm
  exact measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr htend)

/-- Measurability of `a ↦ center (κ a)` for any measurable map `κ : α → ProbabilityMeasure R2`. -/
lemma measurable_center_comp {α : Type*} [MeasurableSpace α]
    {κ : α → ProbabilityMeasure R2} (hκ : Measurable κ) :
    Measurable (fun a ↦ center (κ a)) :=
  measurable_center.comp hκ

end Erdos706.Ws38
